import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit033355
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
-- true indexes odd holes (the two even ports).
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
def region (b : Bool) := common b ++ exclL b ++ exclR b
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def outside (b : Bool) := (columns b).filter (fun x => !(region b).contains x)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem missing_append (w a b : List Nat) :
    missing w (a++b) = missing w a + missing w b := by simp [missing,List.filter_append]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem demand (w ns : List Nat) (x : Nat) (nsOk : ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y)
    (degree : w.countP (adjacent x) ≤ 2) : 4 ≤ missing w ns := by
  have part := partition ns w (adjacent x)
  have all (l : List Nat) (h : ∀ y ∈ l, adjacent x y) : l.countP (adjacent x) = l.length := by
    induction l with
    | nil => rfl
    | cons y ys ih =>
      simp [h y (by simp),ih (fun z hz => h z (by simp [hz]))]
  have sub := subsetCount ns w (adjacent x) nsOk.1
  rw [all ns nsOk.2.2,all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1),
    all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at part
  rw [all _ (fun y hy => nsOk.2.2 y (List.mem_filter.mp hy).1)] at sub
  unfold missing; omega

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

end Q7.Orbit033355
namespace Cert033355
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  limit : ∀ b xs cs, xs.Nodup → cs.Nodup → xs ⊆ outside b → cs ⊆ common b →
    xs.length + cs.length = 3 → (∀ y ∈ cs, present f y) → ∃ x ∈ xs, present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
def regionList (b : Bool) : List Nat :=
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem poolC (b : Bool) (xs cs : List Nat) (s t : Nat)
    (h : xs.Nodup ∧ cs.Nodup ∧ xs ⊆ regionList b ∧ cs ⊆ common b ∧
      xs.length + cs.length = 3 ∧ s<2 ∧ t<2) :
    Valid f (lits both xs ||| lits (fun y => neg (slot y (which s t y))) cs) := by
  obtain ⟨nx,nc,xo,cc,len,hs,ht⟩ := h
  have sub : regionList b ⊆ outside b := by cases b <;> decide
  by_cases a : ∀ y ∈ cs, f (slot y (which s t y)) = true
  · have pc : ∀ y ∈ cs, present f y := by
      intro y hy
      have e := a y hy
      have dy : which s t y < 2 := by unfold which; split <;> assumption
      rcases (show which s t y = 0 ∨ which s t y = 1 by omega) with g|g
      · rw [g] at e; exact Or.inl e
      · rw [g] at e; exact Or.inr e
    obtain ⟨x,hx,p⟩ := m.limit b xs cs nx nc (fun _ h => sub (xo h)) cc len pc
    apply left
    apply anyOk hx
    exact p.elim (fun u => left (posOk u)) (fun u => right (posOk u))
  · apply right
    apply Classical.byContradiction
    intro no
    apply a
    intro y hy
    exact Classical.byContradiction (fun ne =>
      no (anyOk (g:=fun z => neg (slot z (which s t z))) hy (negOk ne)))
end Model
end Cert033355
namespace Q7.Orbit033355
open Cert033355
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

-- A pair of ports has a two-column intersection. If k of these are occupied,
-- at most 2-k columns can be missing outside the two neighborhoods.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.limit (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b)
    (b : Bool) (xs cs : List Nat) (nx : xs.Nodup) (nc : cs.Nodup)
    (xo : xs ⊆ outside b) (cc : cs ⊆ common b)
    (len : xs.length + cs.length = 3) (pc : ∀ y ∈ cs, present (assign p) y) :
    ∃ x ∈ xs, present (assign p) x := by
  apply Classical.byContradiction
  intro no
  let w := walk t p
  have xm : xs.length ≤ missing w (outside b) := by
    apply nx.length_le_of_subset
    intro x hx
    have o := xo hx
    have bx := List.mem_range.mp (List.mem_filter.mp (List.mem_filter.mp o).1).1
    have nw : x ∉ w := fun yes => no ⟨x,hx,(h.present_iff bx).mpr yes⟩
    exact List.mem_filter.mpr ⟨o,by simp [nw]⟩
  let vacant := (common b).filter (fun x => !w.contains x)
  have nd : (common b).Nodup := by cases b <;> decide
  have both : (cs ++ vacant).Nodup := by
    refine List.nodup_append.mpr ⟨nc,nd.sublist List.filter_sublist,?_⟩
    intro x hx y hy e
    subst y
    have bx : x<64 := List.mem_range.mp ((show common b ⊆ List.range 64 by cases b <;> decide) (cc hx))
    have mem : x ∈ w := (h.present_iff bx).mp (pc x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [mem] at miss
  have sub : cs ++ vacant ⊆ common b := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun u => cc u) (fun u => (List.mem_filter.mp u).1)
  have sum := both.length_le_of_subset sub
  rw [List.length_append,show (common b).length = 2 by cases b <;> decide] at sum
  change cs.length + missing w (common b) ≤ 2 at sum
  have bound : missing w (outside b) ≤ missing w (common b) := (cut b).outer
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.limit cut⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s30668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 8560280153176907939914) (lf 57349)) (node (lf 6510092321) (lf 8265006121918684200988) (lf 6510092321) (lf 6510092321)) (node (lf 1974417) (lf 122608834625548) (lf 1974417) (lf 1974417)) (node (lf 16577781943) (lf 828743699054886924) (lf 16577781943) (lf 16577781943))) (node (node (lf 1138699) (lf 548916) (lf 1138699) (lf 1138699)) (node (lf 16174817455) (lf 1080987063388209192) (lf 16174817455) (lf 16174817455)) (node (lf 68725718605853) (lf 107758515421226) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 1099005860212703244) (lf 1056863) (lf 1056863))) (node (node (lf 1220629) (lf 837748699420753936) (lf 1220629) (lf 1220629)) (node (lf 66524279119913) (lf 136351656640566) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443580645) (lf 108858027212870) (lf 16443580645) (lf 16443580645)) (node (lf 3408145) (lf 882796793678037030) (lf 3408145) (lf 3408145))) (node (node (lf 6107389979) (lf 8264925054926368129048) (lf 6107389979) (lf 6107389979)) (node (lf 15369543813) (lf 9298167937122211463254) (lf 15369543813) (lf 15369543813)) (node (lf 16040911023) (lf 7231790284410349322248) (lf 16040911023) (lf 16040911023)) (node (lf 3506497) (lf 882806687940509752) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 8265105201110486532124) (lf 1368103) (lf 1368103)) (node (lf 1089988771729391762) (lf 14966161420) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554745) (lf 127550328487948) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9887580933094851559428) (lf 1008911876090257472) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1089971177395601554) (lf 117659421818926) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1826911) (lf 97862910935090) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 7453286327881157722132) (lf 2056415) (lf 2056415))) (node (node (lf 85772108734596) (lf 7084369458605781860368) (lf 85772108734596) (lf 85772108734596)) (node (lf 1531963) (lf 9298086860234290741312) (lf 1531963) (lf 1531963)) (node (lf 16577781927) (lf 122609103372362) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 882803388063301674) (lf 3473693) (lf 3473693))) (node (node (lf 85837127537679366701088780) (lf 8043645190834743672856) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15637995657) (lf 860278797419986952) (lf 15637995657) (lf 15637995657)) (node (lf 1974505) (lf 9002758780282980319240) (lf 1974505) (lf 1974505)) (node (lf 3359055) (lf 945857084065988664) (lf 3359055) (lf 3359055)))) (node (node (node (lf 107762072748165) (lf 927831143100301328) (lf 107762072748165) (lf 107762072748165)) (node (lf 8486322024707295297670) (lf 123151745187880) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 66526963769431) (lf 1004413777510744084) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255266875) (lf 101162317971468) (lf 8255266875) (lf 8255266875))) (node (node (lf 1187857) (lf 15033720928) (lf 1187857) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 12482723892) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1153045214564941984) (lf 105015709204536) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 8117459186528457113620) (lf 8657969249) (lf 8657969249))) (node (node (lf 7896026202252887867526) (lf 9298086833846011674640) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 2072733) (lf 9298239982621621616704) (lf 2072733) (lf 2072733)) (node (lf 16712016103) (lf 7248535640) (lf 16712016103) (lf 16712016103)) (node (lf 3211559) (lf 7748515314347014651954) (lf 3211559) (lf 3211559))) (node (node (lf 778273) (lf 9298122867041077215256) (lf 778273) (lf 778273)) (node (lf 8634058124478159274122) (lf 945860934235734024) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 7748461248061741924360) (lf 16846315731) (lf 16846315731)) (node (lf 3277145) (lf 909834882774548548) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11208417415) (lf 927831143905607708) (lf 11208417415) (lf 11208417415)) (node (lf 1342130966160039946) (lf 1008911876090232872) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 138003542139083) (lf 882810541465698342) (lf 138003542139083) (lf 138003542139083)) (node (lf 14020102025499227619436) (lf 945866977925742604) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3422724115) (lf 5756068777307456864272) (lf 3422724115) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 14362001460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1990891) (lf 990899682979577924) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 1044926379994726438) (lf 3285391) (lf 3285391))) (node (node (lf 88520954912905) (lf 85772107743256) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581241) (lf 123159664394326) (lf 1581241) (lf 1581241)) (node (lf 68727060930661) (lf 666607512983797768) (lf 68727060930661) (lf 68727060930661)) (node (lf 3359031) (lf 8117513246216660074546) (lf 3359031) (lf 3359031))) (node (node (lf 1237135) (lf 95667980976156) (lf 1237135) (lf 1237135)) (node (lf 12322920488879339946054) (lf 1099000913752653832) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1135043461982863588) (lf 8560199052099731406856) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3162467) (lf 8560199086184591867974) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 548871) (lf 3178869) (lf 1098989367538319434) (lf 548871)) (node (lf 15100813469) (lf 113260167282716) (lf 15100813469) (lf 15100813469)) (node (lf 63227757748243) (lf 12818513932) (lf 63227757748243) (lf 63227757748243)) (node (lf 66528440393833) (lf 990873288056143884) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2885804043) (lf 138549404860468) (lf 2885804043) (lf 2885804043)) (node (lf 16174817425) (lf 819750793317351470) (lf 16174817425) (lf 16174817425)) (node (lf 8389369885) (lf 14965997610) (lf 8389369885) (lf 8389369885)) (node (lf 1007711) (lf 7231871355800711905300) (lf 1007711) (lf 1007711))) (node (node (lf 29139004497941) (lf 981863889644093456) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524816023577) (lf 113262180548666) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892455) (lf 1044943972181205062) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 8117477210822571278374) (lf 3522833) (lf 3522833))) (node (node (lf 14698127515) (lf 10200973336) (lf 14698127515) (lf 14698127515)) (node (lf 12027736550504854511682) (lf 9298167939321234718810) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856946281) (lf 666607518889443336) (lf 62129856946281) (lf 62129856946281)) (node (lf 3195205) (lf 9002893914660080746552) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 3473789) (lf 1409359877) (lf 1409359877)) (node (lf 30239724199943) (lf 864786790262095912) (lf 30239724199943) (lf 30239724199943)) (node (lf 48934106587207) (lf 860278798225293332) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905641238713) (lf 945853783786012684) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3154255887) (lf 1135012670153392192) (lf 3154255887) (lf 3154255887)) (node (lf 31339638579221) (lf 136351119769646) (lf 31339638579221) (lf 31339638579221)) (node (lf 778319) (lf 1044940128856637490) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 801722104780570644) (lf 2023615) (lf 2023615))) (node (node (lf 3691175955) (lf 102264245534736) (lf 3691175955) (lf 3691175955)) (node (lf 11585104751532957843482) (lf 131954281152576) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66528037642343) (lf 1004423677276291154) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408159) (lf 101160975794218) (lf 3408159) (lf 3408159))) (node (node (lf 10478164982626875768844) (lf 9298023787849274884120) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1908873) (lf 801715506838388744) (lf 1908873) (lf 1908873)) (node (lf 7852679251) (lf 7231925392399170682888) (lf 7852679251) (lf 7852679251)) (node (lf 3490127) (lf 101162318233656) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2617319431) (lf 981874338628845584) (lf 2617319431) (lf 2617319431)) (node (lf 31338833174537) (lf 963870381587218472) (lf 31338833174537) (lf 31338833174537)) (node (lf 1549304248956297302) (lf 81370236518420) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16980599003) (lf 945863679390810124) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 16107724912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 927847081589604404) (lf 101717107957927) (lf 101717107957927)) (node (lf 942183) (lf 1098983324787834936) (lf 942183) (lf 942183)) (node (lf 17249050865) (lf 8560199058696801173524) (lf 17249050865) (lf 17249050865))) (node (node (lf 31337759285257) (lf 131951059927056) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 123159127523406) (lf 516155) (lf 516155)) (node (lf 16712081641) (lf 1044956066809110620) (lf 16712081641) (lf 16712081641)) (node (lf 3195179) (lf 882803390747803698) (lf 3195179) (lf 3195179))) (node (node (lf 188431) (lf 9150666008041444212760) (lf 188431) (lf 188431)) (node (lf 7315628107) (lf 74773166751752) (lf 7315628107) (lf 7315628107)) (node (lf 2007157) (lf 828737105475076104) (lf 2007157) (lf 2007157)) (node (lf 3391835) (lf 9002920942854914785348) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 1008892084880957468) (lf 1122313) (lf 1122313)) (node (lf 25841409253391) (lf 13825065000) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003407790235) (lf 1004413778718703654) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025498824900700) (lf 111057922768908) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 5570453523) (lf 83572547584016) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 16643981364) (lf 31339772813337) (lf 31339772813337)) (node (lf 8929278100447367282850) (lf 1044942872669577284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 8560090982201348735014) (lf 3350935) (lf 3350935))) (node (node (lf 6789122479188201341064) (lf 83566373699608) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526433) (lf 123159932829786) (lf 12953526433) (lf 12953526433)) (node (lf 7584211051) (lf 882780298318807048) (lf 7584211051) (lf 7584211051)) (node (lf 3506487) (lf 1044932977064869938) (lf 3506487) (lf 3506487))) (node (node (lf 1826959) (lf 10469408796) (lf 1826959) (lf 1826959)) (node (lf 16040714443) (lf 105014500835340) (lf 16040714443) (lf 16040714443)) (node (lf 138555110105316) (lf 990866690986934280) (lf 138555110105316) (lf 138555110105316)) (node (lf 3309923) (lf 1044943972181147718) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1106053) (lf 3342709) (lf 1098999263142838360) (lf 1106053)) (node (lf 15101075617) (lf 9298086840443081441308) (lf 15101075617) (lf 15101075617)) (node (lf 12470512453668770955282) (lf 120952655151116) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 66528305946681) (lf 801731996492808204) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 13624270987) (lf 927843788759089210) (lf 13624270987) (lf 13624270987)) (node (lf 32439150206995) (lf 100067235512366) (lf 32439150206995) (lf 32439150206995)) (node (lf 139103053766813) (lf 882803388063408178) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 747678909252026388) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182836931262867980292) (lf 1134986279256391696) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 136901614297241) (lf 138550948364346) (lf 136901614297241) (lf 136901614297241)) (node (lf 7449927751) (lf 1099000917913403462) (lf 7449927751) (lf 7449927751)) (node (lf 3195157) (lf 9002956955159259398182) (lf 3195157) (lf 3195157))) (node (node (lf 14698111115) (lf 1116976278525083672) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821735768159698950) (lf 12818571276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657386792662171752) (lf 7231871349203642138632) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3162439) (lf 891813888537444408) (lf 3162439) (lf 3162439)))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 10847144912192706764806) (lf 1135002771930857512) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 118211661586583) (lf 801722103908155412) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284664) (lf 1098976173398310924) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731956871) (lf 1008919577168183374) (lf 9731956871) (lf 9731956871)) (node (lf 3825639445) (lf 8855446057362144362542) (lf 3825639445) (lf 3825639445)) (node (lf 1827023) (lf 1099000916571226162) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 8560117993903508357140) (lf 2105473) (lf 2105473))) (node (node (lf 10268893319) (lf 8043645186436697161744) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109979) (lf 8855401031261475225664) (lf 138001260109979) (lf 138001260109979)) (node (lf 13282196226605860044900) (lf 1099000918718709842) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 1099005860212703274) (lf 3522847) (lf 3522847))) (node (node (lf 10805813397) (lf 9150512885654113337368) (lf 10805813397) (lf 10805813397)) (node (lf 99740291233317385788735498) (lf 1004403881100640264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 801715506368626696) (lf 7718199347) (lf 7718199347)) (node (lf 3277139) (lf 9003002001051137835064) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4765048839) (lf 1134996725959720976) (lf 4765048839) (lf 4765048839)) (node (lf 7046897705) (lf 864793387331960872) (lf 7046897705) (lf 7046897705)) (node (lf 1794139) (lf 81371108990996) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 107759387836428) (lf 16846250203) (lf 16846250203))) (node (node (lf 1224996691971768328) (lf 16913031292) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669479) (lf 1080969471201902644) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 1004411581708681284) (lf 1892581) (lf 1892581)) (node (lf 17249018049) (lf 81371108933652) (lf 17249018049) (lf 17249018049))) (node (node (lf 48932092846089) (lf 9150548910053085855760) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564859) (lf 8043744299713359953998) (lf 1564859) (lf 1564859)) (node (lf 7315742795) (lf 1099000919389798492) (lf 7315742795) (lf 7315742795)) (node (lf 3359023) (lf 8117459203021131530290) (lf 3359023) (lf 3359023))) (node (node (lf 1319063) (lf 819740897712603164) (lf 1319063) (lf 1319063)) (node (lf 6241689613) (lf 1004423672310235144) (lf 6241689613) (lf 6241689613)) (node (lf 68727329300533) (lf 8560172030501967134728) (lf 68727329300533) (lf 68727329300533)) (node (lf 3318163) (lf 107759388000324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 1335336) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745419407) (lf 14362001448) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029609626) (lf 990896932522786854) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719069) (lf 120952453791756) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12013707411) (lf 9150269686876188377104) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023607) (lf 1080987063388209204) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047258181) (lf 122608700719172) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 828753596807315494) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635278472) (lf 10200875032) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 614467) (lf 131956428636256) (lf 614467) (lf 614467)) (node (lf 7449731119) (lf 74772696367112) (lf 7449731119) (lf 7449731119)) (node (lf 3440955) (lf 990889781804892210) (lf 3440955) (lf 3440955))) (node (node (lf 2214830097) (lf 1134992876326256668) (lf 2214830097) (lf 2214830097)) (node (lf 16040714383) (lf 105015306240012) (lf 16040714383) (lf 16040714383)) (node (lf 7986667575) (lf 8560280116893024223240) (lf 7986667575) (lf 7986667575)) (node (lf 3309929) (lf 1044943972449714246) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1044956067077619804) (lf 1138823)) (node (lf 6778429481) (lf 131951865233436) (lf 6778429481) (lf 6778429481)) (node (lf 133605092909203) (lf 127550328922124) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950943288) (lf 1044926379994693644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1140957195) (lf 12886237248) (lf 1140957195) (lf 1140957195)) (node (lf 11289920813158069854226) (lf 9298023799943902789678) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1135030266232520860) (lf 891817741525762098) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105567) (lf 1098959680723828756) (lf 2105567) (lf 2105567))) (node (node (lf 702645114753925252) (lf 927820693310439440) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1116998273120780440) (lf 8043708263219759530048) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15638257831) (lf 1044946177043005514) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 9003001991155533185062) (lf 3424537) (lf 3424537))) (node (node (lf 51129237069845) (lf 9150404799263056248856) (lf 51129237069845) (lf 51129237069845)) (node (lf 1630405) (lf 74773166129160) (lf 1630405) (lf 1630405)) (node (lf 16175194345) (lf 747672310840082440) (lf 16175194345) (lf 16175194345)) (node (lf 3342663) (lf 8560199078488010473528) (lf 3342663) (lf 3342663)))) (node (node (node (lf 565253) (lf 734172510832263184) (lf 565253) (lf 565253)) (node (lf 819750800901554310) (lf 113254932578344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 999917328870719638) (lf 882786897200971796) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 945857082320945164) (lf 2056315) (lf 2056315))) (node (node (lf 11745222791) (lf 14362632278) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 1116992771199516724) (lf 1499191) (lf 1499191)) (node (lf 12987084341976450695200) (lf 1004411580903374904) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067521) (lf 8117450179329202356244) (lf 8658067521) (lf 8658067521))) (node (node (lf 14429642899) (lf 9298023783451228373008) (lf 14429642899) (lf 14429642899)) (node (lf 1532061) (lf 9298140903429819285568) (lf 1532061) (lf 1532061)) (node (lf 13282196226605860044840) (lf 127556167467096) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3260709) (lf 8560118010396182773810) (lf 3260709) (lf 3260709))) (node (node (lf 990879889489084564) (lf 131951596797976) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1053962173398212802) (lf 891817738707189768) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 9002812823478508863496) (lf 16443662547) (lf 16443662547)) (node (lf 3473751) (lf 7453376426261984362564) (lf 3473751) (lf 3473751)))) (node (node (node (lf 11208302727) (lf 1008895936929988632) (lf 11208302727) (lf 11208302727)) (node (lf 32438747488267) (lf 927847081589604392) (lf 32438747488267) (lf 32438747488267)) (node (lf 104576584825608357357895706) (lf 860285396503117862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 990900775847247884) (lf 2072701) (lf 2072701))) (node (node (lf 1319057) (lf 1080987066810892384) (lf 1319057) (lf 1319057)) (node (lf 7010591510958326464662) (lf 981897974504865844) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876131) (lf 945863680263340100) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 1044916484659019796) (lf 3162371) (lf 3162371))) (node (node (lf 84628054252200188107210760) (lf 9298167898639304491024) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1441187619047669792) (lf 9298140911126400680014) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 16846250187) (lf 1099005865245966440) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 8560199075189475590194) (lf 3162419) (lf 3162419))) (node (node (lf 1269911) (lf 981870486713860124) (lf 1269911) (lf 1269911)) (node (lf 1495245658788495372) (lf 74774039224328) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 13724936103172250566708) (lf 8117459179931387346952) (lf 13724936103172250566708) (lf 13724936103172250566708)) (node (lf 3473761) (lf 1044942872938086468) (lf 3473761) (lf 3473761)))) (node (node (node (lf 10268778631) (lf 11678277678) (lf 10268778631) (lf 10268778631)) (node (lf 1581231) (lf 16912449576) (lf 1581231) (lf 1581231)) (node (lf 68725987057755) (lf 122606687453222) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 1044956066809085964) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12013756563) (lf 8264843985735028801552) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542185) (lf 9150449851752004452406) (lf 35737953542185) (lf 35737953542185)) (node (lf 893029) (lf 909835982755938374) (lf 893029) (lf 893029)) (node (lf 3178765) (lf 9002839861568947552294) (lf 3178765) (lf 3178765))) (node (node (lf 3959660571) (lf 1134990677302902808) (lf 3959660571) (lf 3959660571)) (node (lf 1663171) (lf 138554572243056) (lf 1663171) (lf 1663171)) (node (lf 16175194287) (lf 1098953083653816328) (lf 16175194287) (lf 16175194287)) (node (lf 3375425) (lf 1098976173398786098) (lf 3375425) (lf 3375425))) (node (node (lf 4362346521) (lf 102265050841116) (lf 4362346521) (lf 4362346521)) (node (lf 1974479) (lf 107764957872140) (lf 1974479) (lf 1974479)) (node (lf 16712130743) (lf 9003056017858387312648) (lf 16712130743) (lf 16712130743)) (node (lf 3375473) (lf 945866979670638666) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 90117) (lf 3506545) (lf 990902975944425546) (lf 90117)) (node (lf 10805813401) (lf 8855301932278463594524) (lf 10805813401) (lf 10805813401)) (node (lf 131956429406352) (lf 122609103093772) (lf 131956429406352) (lf 131956429406352)) (node (lf 16577650871) (lf 882786895388639244) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812045835) (lf 117658683621428) (lf 1812045835) (lf 1812045835)) (node (lf 1581201) (lf 1117015860944044072) (lf 1581201) (lf 1581201)) (node (lf 8389402717) (lf 122608700391466) (lf 8389402717) (lf 8389402717)) (node (lf 1056831) (lf 134148204101644) (lf 1056831) (lf 1056831))) (node (node (lf 15944596496403) (lf 864770297587630096) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524279119897) (lf 138550679928886) (lf 66524279119897) (lf 66524279119897)) (node (lf 15638241477) (lf 122608834773062) (lf 15638241477) (lf 15638241477)) (node (lf 3440913) (lf 9002893904764476096550) (lf 3440913) (lf 3440913))) (node (node (lf 10537361555) (lf 9150368770466037219352) (lf 10537361555) (lf 10537361555)) (node (lf 125357547602052) (lf 9150666042126304673878) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040714415) (lf 666607517547266056) (lf 16040714415) (lf 16040714415)) (node (lf 3522881) (lf 8117450199120411656248) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 8855446047466539712540) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970752647314) (lf 134153237331980) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775456441) (lf 828760191729549324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1171471) (lf 1080969474624847936) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 119858445107246) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 794719) (lf 122607492595762) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 7748434233061047418900) (lf 2056383) (lf 2056383))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 11584834533905444192282) (lf 117660629778496) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15503777959) (lf 1099000918181838922) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 97862440861738) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875818004) (lf 8265006119719660945432) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1908933) (lf 1004393985495842824) (lf 1908933) (lf 1908933)) (node (lf 2105585) (lf 828737101985300488) (lf 2105585) (lf 2105585)) (node (lf 3408207) (lf 9002956965054864048184) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1105927) (lf 10939924496) (lf 1105927) (lf 1105927)) (node (lf 3825541159) (lf 138546787024936) (lf 3825541159) (lf 3825541159)) (node (lf 53332287348761) (lf 945837291984273428) (lf 53332287348761) (lf 53332287348761)) (node (lf 8255135803) (lf 1098979471933243404) (lf 8255135803) (lf 8255135803))) (node (node (lf 9346855575561) (lf 15033172035) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 981886979388424244) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843877) (lf 122607895248952) (lf 843877) (lf 843877)) (node (lf 8657969217) (lf 8560181044298291658772) (lf 8657969217) (lf 8657969217))) (node (node (lf 1253401) (lf 117657408552976) (lf 1253401) (lf 1253401)) (node (lf 138551351525532) (lf 9298276011418640646208) (lf 138551351525532) (lf 138551351525532)) (node (lf 136905372803301) (lf 14966161496) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326247) (lf 882803389405626418) (lf 3326247) (lf 3326247))) (node (node (lf 221207) (lf 8855446045267516456984) (lf 221207) (lf 221207)) (node (lf 6241738821) (lf 945830694914506760) (lf 6241738821) (lf 6241738821)) (node (lf 16846315699) (lf 828737104132898824) (lf 16846315699) (lf 16846315699)) (node (lf 3293529) (lf 8117477227315245695044) (lf 3293529) (lf 3293529)))) (node (node (node (lf 13355901063) (lf 10940022812) (lf 13355901063) (lf 13355901063)) (node (lf 1342130966965346314) (lf 1080969471201902632) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 121510733373595) (lf 882796792805621798) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020102025499227619420) (lf 111056580591628) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5570207763) (lf 684626310882066448) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 14630469684) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 990899676537126980) (lf 1925283) (lf 1925283)) (node (lf 3293443) (lf 7231925408891845099558) (lf 3293443) (lf 3293443))) (node (node (lf 101715631349909) (lf 7895909108658213191704) (lf 101715631349909) (lf 101715631349909)) (node (lf 17248559289) (lf 131955757547606) (lf 17248559289) (lf 17248559289)) (node (lf 8389533805) (lf 747672307484426248) (lf 8389533805) (lf 8389533805)) (node (lf 3408183) (lf 8560235103986494619698) (lf 3408183) (lf 3408183))) (node (node (lf 1564823) (lf 819740897712701468) (lf 1564823) (lf 1564823)) (node (lf 12322920488879339945998) (lf 105013292728332) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 138555110105330) (lf 909801898767892488) (lf 138555110105330) (lf 138555110105330)) (node (lf 3195235) (lf 909835983628353606) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 155659) (lf 3195253) (lf 1098993765584830546) (lf 155659)) (node (lf 10805780625) (lf 7896134290838605381660) (lf 10805780625) (lf 10805780625)) (node (lf 12470512453668972421186) (lf 6376062988) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 66528440295513) (lf 1044916484389896204) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5033287691) (lf 12215148598) (lf 5033287691) (lf 5033287691)) (node (lf 131954281660560) (lf 864786790262145070) (lf 131954281660560) (lf 131954281660560)) (node (lf 12839492374438441861148) (lf 122610311200810) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007679) (lf 747678907909849108) (lf 1007679) (lf 1007679))) (node (node (lf 83417800140907063963435012) (lf 1008885487810969616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 66524279021593) (lf 123157785346106) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449944167) (lf 108858899685446) (lf 7449944167) (lf 7449944167)) (node (lf 3391763) (lf 8560199068592405823526) (lf 3391763) (lf 3391763))) (node (node (lf 12550627475) (lf 963853888912785432) (lf 12550627475) (lf 12550627475)) (node (lf 12027664488512300269574) (lf 9150666047623862812768) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 70926084186217) (lf 9002677715489687502856) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260741) (lf 891813887195267128) (lf 3260741) (lf 3260741)))) (node (node (node (lf 73733) (lf 3506557) (lf 73733) (lf 73733)) (node (lf 56628540203047) (lf 927837185984806952) (lf 56628540203047) (lf 56628540203047)) (node (lf 48934106488855) (lf 1004393986301149204) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185273) (lf 97862440861708) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5301739535) (lf 13825761358) (lf 5301739535) (lf 5301739535)) (node (lf 3557187605) (lf 138550143057966) (lf 3557187605) (lf 3557187605)) (node (lf 1843423) (lf 105015306715186) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 7231952420594004721684) (lf 1958111) (lf 1958111))) (node (node (lf 5838659603) (lf 7600923328666862616592) (lf 5838659603) (lf 5838659603)) (node (lf 12550824091) (lf 136352327729216) (lf 12550824091) (lf 12550824091)) (node (lf 62129454243881) (lf 1044950569250971730) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440927) (lf 101162317971498) (lf 3440927) (lf 3440927))) (node (node (lf 10537361557) (lf 113259898847256) (lf 10537361557) (lf 10537361557)) (node (lf 127556637982856) (lf 1004400582565707784) (lf 127556637982856) (lf 127556637982856)) (node (lf 7852679219) (lf 7305712368694143107080) (lf 7852679219) (lf 7852679219)) (node (lf 3539279) (lf 1098979471933505592) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4764803079) (lf 1008895936393117712) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999399) (lf 1008906378532012072) (lf 57728185999399) (lf 57728185999399)) (node (lf 1549291054346977304) (lf 122605479329812) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16980598971) (lf 107758045659148) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224988445433233416) (lf 16644333688) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 12885426228) (lf 101717107957911) (lf 101717107957911)) (node (lf 843843) (lf 1099000916973879352) (lf 843843) (lf 843843)) (node (lf 17249050849) (lf 909808495837659156) (lf 17249050849) (lf 17249050849))) (node (node (lf 48929945329673) (lf 136349106503696) (lf 48929945329673) (lf 48929945329673)) (node (lf 516151) (lf 131955220676686) (lf 516151) (lf 516151)) (node (lf 1117024664621465828) (lf 120959097733212) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 9002893911361545863218) (lf 3244331) (lf 3244331))) (node (node (lf 778263) (lf 9298239960631389061144) (lf 778263) (lf 778263)) (node (lf 6241738765) (lf 122604674023432) (lf 6241738765) (lf 6241738765)) (node (lf 68727329415221) (lf 9002839845076273135624) (lf 68727329415221) (lf 68727329415221)) (node (lf 3473755) (lf 945863681135755332) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541666230281) (lf 1080953531236483100) (lf 22541666230281) (lf 22541666230281)) (node (lf 61026049810471) (lf 981897974504865832) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029675210) (lf 945860936248999974) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067245789) (lf 1098989367538040844) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 82814444134824463330082835) (lf 7895891089861657165840) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 66524279136309) (lf 16912449588) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876069) (lf 1044957722250641476) (lf 1876069) (lf 1876069)) (node (lf 3457287) (lf 801732000385220646) (lf 3457287) (lf 3457287))) (node (node (lf 720660063086346376) (lf 819738698689347608) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 17248559289) (lf 131956025983066) (lf 17248559289) (lf 17248559289)) (node (lf 7584211047) (lf 891787497707765768) (lf 7584211047) (lf 7584211047)) (node (lf 3522871) (lf 97863783350322) (lf 3522871) (lf 3522871))) (node (node (lf 8191210140627507527822) (lf 963856087936040988) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893197967) (lf 91265840758796) (lf 13893197967) (lf 13893197967)) (node (lf 2023543) (lf 1044909887320686600) (lf 2023543) (lf 2023543)) (node (lf 3342691) (lf 108858899628102) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 127550597431384) (lf 1138821)) (node (lf 8265006124671490523280) (lf 117658213859356) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 102158438020456222074355730) (lf 122610311200780) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 70926621024345) (lf 828753594659684364) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 13624369291) (lf 12483584058) (lf 13624369291) (lf 13624369291)) (node (lf 63225878454323) (lf 102266258800686) (lf 63225878454323) (lf 63225878454323)) (node (lf 139103322218653) (lf 882810542271004722) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 9002758786880050085908) (lf 2105595) (lf 2105595))) (node (node (lf 10182836931263069331460) (lf 95667175669776) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 136902151184537) (lf 8855419042361449857082) (lf 136902151184537) (lf 136902151184537)) (node (lf 6912794663) (lf 1004418179181199434) (lf 6912794663) (lf 6912794663)) (node (lf 3277077) (lf 1044926379995103270) (lf 3277077) (lf 3277077))) (node (node (lf 14698373275) (lf 1134990677303001112) (lf 14698373275) (lf 14698373275)) (node (lf 14430101703) (lf 107764958093380) (lf 14430101703) (lf 14430101703)) (node (lf 1657395039200723052) (lf 7305658325498614562824) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3211591) (lf 9002902921859335503928) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 100059182432296) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 135804116164759) (lf 1004400583371014164) (lf 135804116164759) (lf 135804116164759)) (node (lf 1121531563521933496) (lf 882806686598234124) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892722831) (lf 1080977171206242382) (lf 13892722831) (lf 13892722831)) (node (lf 7852204085) (lf 9150593962542034059310) (lf 7852204085) (lf 7852204085)) (node (lf 1843297) (lf 882810542673657912) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 828743702544842772) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282175639) (lf 8265006115321614434320) (lf 12282175639) (lf 12282175639)) (node (lf 1126004372998078618) (lf 9298122889031309770816) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 108807751488355205487820840) (lf 120959097602136) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3178789) (lf 7231952437086679138354) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682645) (lf 117657945423896) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314800843) (lf 882810539452432392) (lf 129207314800843) (lf 129207314800843)) (node (lf 111830139851395719213236274) (lf 8117369107938839773192) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3293523) (lf 1044936275868319800) (lf 3293523) (lf 3293523)))) (node (node (node (lf 79187223900077411688054791) (lf 89620398637080) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 7046766601) (lf 12482723880) (lf 7046766601) (lf 7046766601)) (node (lf 51133398278219) (lf 122605479493652) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 1098986069003108364) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956873) (lf 1080981569252753494) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 1116998268757737524) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 1098959680724205588) (lf 17248952545) (lf 17248952545))) (node (node (lf 84626873552489231146975240) (lf 9150566924451595370512) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564855) (lf 8265105228598277226574) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 127556167499880) (lf 7315742763) (lf 7315742763)) (node (lf 3440943) (lf 8560181060790966075442) (lf 3440943) (lf 3440943))) (node (node (lf 1319055) (lf 864776894657396764) (lf 1319055) (lf 1319055)) (node (lf 7315431437) (lf 1044940126038065160) (lf 7315431437) (lf 7315431437)) (node (lf 13724936103172250681444) (lf 882780301003620360) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3375457) (lf 1098986069003272260) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061028098481635332) (lf 123156241842216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 16040452263) (lf 15033172008) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 1004423674323501094) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050869) (lf 127550328864780) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161191059) (lf 702640709391581200) (lf 14161191059) (lf 14161191059)) (node (lf 31339772715033) (lf 1135039055815114804) (lf 31339772715033) (lf 31339772715033)) (node (lf 860261) (lf 1098986074036666436) (lf 860261) (lf 860261)) (node (lf 3260681) (lf 8117396146029278461990) (lf 3260681) (lf 3260681))) (node (node (lf 828750302635262088) (lf 1008889885857480728) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 680003) (lf 136354475212896) (lf 680003) (lf 680003)) (node (lf 16175194347) (lf 990866690986311688) (lf 16175194347) (lf 16175194347)) (node (lf 3506491) (lf 9003001997752602951730) (lf 3506491) (lf 3506491))) (node (node (lf 4362346525) (lf 7084369465202851627036) (lf 4362346525) (lf 4362346525)) (node (lf 131405532717255) (lf 122607492284428) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130803) (lf 990866692060708872) (lf 16712130803) (lf 16712130803)) (node (lf 3342697) (lf 9003056051943247773766) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 9003056064037875679324) (lf 1204359)) (node (lf 160535408869380) (lf 136349911810076) (lf 160535408869380) (lf 160535408869380)) (node (lf 133605361344659) (lf 127558314950668) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955258445950812216) (lf 91266713174028) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944059559941) (lf 963875884313002048) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 113261375242286) (lf 133603213631667) (lf 133603213631667)) (node (lf 1135030266232520860) (lf 1004411580500721714) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105535) (lf 6789203541226405904404) (lf 2105535) (lf 2105535))) (node (node (lf 85772108734610) (lf 9664102416) (lf 85772108734610) (lf 85772108734610)) (node (lf 136351858475160) (lf 8265069192104676802624) (lf 136351858475160) (lf 136351858475160)) (node (lf 16040911047) (lf 1044946171204460618) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 1044926380263669798) (lf 3490073) (lf 3490073))) (node (node (lf 18143888187405) (lf 102264782405656) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277897) (lf 122604673400840) (lf 13356277897) (lf 13356277897)) (node (lf 16175194345) (lf 8117315064743311228936) (lf 16175194345) (lf 16175194345)) (node (lf 3162443) (lf 909828287046959160) (lf 3162443) (lf 3162443)))) (node (node (node (lf 10000343173) (lf 89619861766160) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652258) (lf 426024) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1108007568553951382) (lf 1004410478975811604) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 101160975794188) (lf 8389615707) (lf 8389615707))) (node (node (lf 13892706439) (lf 14362894422) (lf 13892706439) (lf 13892706439)) (node (lf 31339772796951) (lf 1135007169977434164) (lf 31339772796951) (lf 31339772796951)) (node (lf 12987084341976450662432) (lf 1004413779926663224) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658034801) (lf 8560172037099036901396) (lf 8658034801) (lf 8658034801))) (node (node (lf 12282159239) (lf 113259361976336) (lf 12282159239) (lf 12282159239)) (node (lf 2072763) (lf 8855446067257749012544) (lf 2072763) (lf 2072763)) (node (lf 13282196226605860028456) (lf 127550328922200) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309861) (lf 828760195219259442) (lf 3309861) (lf 3309861))) (node (node (lf 270363) (lf 136349643374616) (lf 270363) (lf 270363)) (node (lf 981897982089117834) (lf 891787499385962504) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 7231952413996934955016) (lf 16443662515) (lf 16443662515)) (node (lf 3490135) (lf 891820485607211076) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13355786375) (lf 1080953530968047640) (lf 13355786375) (lf 13355786375)) (node (lf 58827831894059) (lf 12885426216) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510733439179) (lf 1004400584578973734) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732084845) (lf 1044943972181000204) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1204243) (lf 1117015863829921888) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 1008919572671742004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925351) (lf 1004418178778546244) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 9003056024455457079316) (lf 3187075) (lf 3187075))) (node (node (lf 84122774184073) (lf 702645107438092312) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441222253865320504) (lf 8855446074954330406990) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 137454927306954) (lf 1099005860212703327) (lf 137454927306954) (lf 137454927306954)) (node (lf 3309875) (lf 909824988512075826) (lf 3309875) (lf 3309875))) (node (node (lf 1269903) (lf 1008892084880736284) (lf 1269903) (lf 1269903)) (node (lf 1495254456089477132) (lf 122604674187272) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 139104933028083) (lf 7748542312855034740744) (lf 139104933028083) (lf 139104933028083)) (node (lf 3490145) (lf 9003056050843736145988) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10268778629) (lf 100060054863924) (lf 10268778629) (lf 10268778629)) (node (lf 1433745) (lf 1008923970718318632) (lf 1433745) (lf 1433745)) (node (lf 53332555816989) (lf 1098983323579875366) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056891) (lf 120953527566348) (lf 1056891) (lf 1056891))) (node (node (lf 14161240211) (lf 8855139796094808195088) (lf 14161240211) (lf 14161240211)) (node (lf 35737953542169) (lf 117659958689846) (lf 35737953542169) (lf 35737953542169)) (node (lf 7852564549) (lf 1004413780866187334) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 7453367402570055188518) (lf 3244301) (lf 3244301))) (node (node (lf 6107144219) (lf 7084333434206809341976) (lf 6107144219) (lf 6107144219)) (node (lf 1728707) (lf 138555109113976) (lf 1728707) (lf 1728707)) (node (lf 16040943823) (lf 6124985639985762959368) (lf 16040943823) (lf 16040943823)) (node (lf 3408193) (lf 7305793459875714990136) (lf 3408193) (lf 3408193))) (node (node (lf 6509830169) (lf 7600923335263932383260) (lf 6509830169) (lf 6509830169)) (node (lf 1695889) (lf 107758515421196) (lf 1695889) (lf 1695889)) (node (lf 16577880279) (lf 1098953083654602760) (lf 16577880279) (lf 16577880279)) (node (lf 3408241) (lf 1044946171204403274) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90119) (lf 3539313) (lf 1044946171472969802) (lf 90119)) (node (lf 10805813393) (lf 9150449837458353291292) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 115461539381260) (lf 1728595) (lf 1728595)) (node (lf 9150697582724241866934) (lf 909808493555515404) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 2885787659) (lf 123156241842228) (lf 2885787659) (lf 2885787659)) (node (lf 1974465) (lf 1135030259721961512) (lf 1974465) (lf 1974465)) (node (lf 6510321693) (lf 122608834625578) (lf 6510321693) (lf 6510321693)) (node (lf 1007735) (lf 747678904822841364) (lf 1007735) (lf 1007735))) (node (node (lf 29139004465171) (lf 927820693310341136) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737953443865) (lf 105565599039546) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443547845) (lf 990900776048754758) (lf 16443547845) (lf 16443547845)) (node (lf 3457297) (lf 891803991590617126) (lf 3457297) (lf 3457297))) (node (node (lf 10537361547) (lf 819738698689445912) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 9298239994716249522262) (lf 1630279) (lf 1630279)) (node (lf 8855513644349823500462) (lf 8117233999950018412552) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3547567) (lf 8560172056890246201400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841275035655) (lf 9298167905236374257692) (lf 25841275035655) (lf 25841275035655)) (node (lf 8929206034056095482002) (lf 134148203995148) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283625) (lf 882803388063301644) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1140973579) (lf 1080969471201927232) (lf 1140973579) (lf 1140973579)) (node (lf 8929061901273685835922) (lf 123156980039726) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 778331) (lf 1004423675128807474) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 801722103438393364) (lf 2023663) (lf 2023663))) (node (node (lf 3691192343) (lf 7896026197850478526480) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957909034) (lf 119859653066816) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9076870068535266164902) (lf 115455096979538) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 1098976173398310954) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875817996) (lf 8855301930079440338968) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1613961) (lf 105012487602184) (lf 1613961) (lf 1613961)) (node (lf 1990771) (lf 1044909887320309768) (lf 1990771) (lf 1990771)) (node (lf 3440975) (lf 990893079266000952) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1006706695) (lf 13087408144) (lf 1006706695) (lf 1006706695)) (node (lf 2751782921) (lf 864791188308672552) (lf 2751782921) (lf 2751782921)) (node (lf 66526426882073) (lf 1004418175557320724) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980599027) (lf 891820483057057804) (lf 16980599027) (lf 16980599027))) (node (node (lf 18143082815497) (lf 15033983072) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 1080966172666970164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 1044940129259290680) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 9002902902068126203924) (lf 8657838145) (lf 8657838145))) (node (node (lf 48929945346069) (lf 119856431841296) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 117661569302606) (lf 1564735) (lf 1564735)) (node (lf 16175145189) (lf 134153237332056) (lf 16175145189) (lf 16175145189)) (node (lf 3424553) (lf 8117450195821876772914) (lf 3424553) (lf 3424553))) (node (node (lf 221199) (lf 9150593950447406153752) (lf 221199) (lf 221199)) (node (lf 7315480645) (lf 1004418174752014344) (lf 7315480645) (lf 7315480645)) (node (lf 16309182643) (lf 8117396129536604045320) (lf 16309182643) (lf 16309182643)) (node (lf 3342681) (lf 8560199085085080240196) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13356032135) (lf 13087506460) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380318601226) (lf 1116998268757737512) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 138003407855819) (lf 1004410480183771174) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227553884) (lf 990902974870536204) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5570224147) (lf 684626311687372816) (lf 5570224147) (lf 5570224147)) (node (lf 35737953558581) (lf 15033172020) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 1004423676336767044) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 801731999043043366) (lf 3318163) (lf 3318163))) (node (node (lf 101715094446217) (lf 8264843990133075312664) (lf 101715094446217) (lf 101715094446217)) (node (lf 1581217) (lf 136353804124246) (lf 1581217) (lf 1581217)) (node (lf 13429788193594314408036) (lf 801715503818178568) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424567) (lf 9002956961756329164850) (lf 3424567) (lf 3424567))) (node (node (lf 1826967) (lf 864776894657495068) (lf 1826967) (lf 1826967)) (node (lf 12322920488879339913230) (lf 81370235961356) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 136355885498596) (lf 9002920909869565952008) (lf 136355885498596) (lf 136355885498596)) (node (lf 3228003) (lf 9002920943954426413126) (lf 3228003) (lf 3228003))))) (node (node (node (node (lf 548883) (lf 3277173) (lf 1044956066809086040) (lf 548883)) (node (lf 12953329817) (lf 8043708243428550230044) (lf 12953329817) (lf 12953329817)) (node (lf 12470404365078690807826) (lf 14965997580) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 66528306077785) (lf 81371108376588) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 2885902347) (lf 13087719478) (lf 2885902347) (lf 2885902347)) (node (lf 1466419) (lf 11677368366) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 14966161450) (lf 139103322218715) (lf 139103322218715)) (node (lf 974959) (lf 8117315071340380995604) (lf 974959) (lf 974959))) (node (node (lf 10182728842672787832836) (lf 1080943082922639376) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115288719513) (lf 131953878499386) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047274567) (lf 122608834936902) (lf 7047274567) (lf 7047274567)) (node (lf 3424531) (lf 909818391442309158) (lf 3424531) (lf 3424531))) (node (node (lf 14698111123) (lf 1008889885857579032) (lf 14698111123) (lf 14698111123)) (node (lf 12027736546106338197510) (lf 9298240000213807661152) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323242088) (lf 747672307753074696) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3293509) (lf 8117459206319666413624) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912193109426215) (lf 11677319208) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 103367511432038939215151126) (lf 122605478952980) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153058410315284712) (lf 990889780730806284) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5301985295) (lf 13826023502) (lf 5301985295) (lf 5301985295)) (node (lf 7852171315) (lf 8265105211006091182126) (lf 7852171315) (lf 7852171315)) (node (lf 1827035) (lf 97863783407666) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 7305739396888977145876) (lf 1958079) (lf 1958079))) (node (node (lf 5838921751) (lf 105562780467216) (lf 5838921751) (lf 5838921751)) (node (lf 16845856947) (lf 138551351017536) (lf 16845856947) (lf 16845856947)) (node (lf 66528037642341) (lf 115455969452114) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473695) (lf 107759387836458) (lf 3473695) (lf 3473695))) (node (node (lf 121506572230805) (lf 7896134288639582126104) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 860288693024784392) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 7453286321284087955464) (lf 7986896947) (lf 7986896947)) (node (lf 3162451) (lf 8560280143281303289912) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764852231) (lf 1080953530431176720) (lf 4764852231) (lf 4764852231)) (node (lf 57727112241161) (lf 1116992771199516712) (lf 57727112241161) (lf 57727112241161)) (node (lf 1549304248486510616) (lf 1004423673115541524) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16846315739) (lf 990899676335603724) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224996691971784716) (lf 16644595832) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669491) (lf 981890277923356724) (lf 135802102669491) (lf 135802102669491)) (node (lf 942187) (lf 891820491177246788) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 990873288056700948) (lf 17249018097) (lf 17249018097))) (node (node (lf 48932092846101) (lf 138548129792016) (lf 48932092846101) (lf 48932092846101)) (node (lf 516143) (lf 136353267253326) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 120953527591004) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 7453376416366379712562) (lf 3309867) (lf 3309867))) (node (node (lf 86441664369572614215221262) (lf 9298275989428408090648) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315480589) (lf 990896930509520904) (lf 7315480589) (lf 7315480589)) (node (lf 68727597867109) (lf 7453367386077380771848) (lf 68727597867109) (lf 68727597867109)) (node (lf 3490139) (lf 990899676335767620) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79790579942186610048679940) (lf 1134996726765027356) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11142328850567594852366) (lf 1008919572671741992) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8191345281055680184474) (lf 1004418176765280294) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599029) (lf 1044950569250865164) (lf 16980599029) (lf 16980599029))) (node (node (lf 10134659219) (lf 8043465042451602014224) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558569) (lf 1008923970718318644) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315726437) (lf 107764958199876) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 9002812839971183280166) (lf 3178761) (lf 3178761))) (node (node (lf 828750302635278484) (lf 837753097467265048) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 565315) (lf 136354072559706) (lf 565315) (lf 565315)) (node (lf 7584211023) (lf 909801896485683208) (lf 7584211023) (lf 7584211023)) (node (lf 3359035) (lf 1098976173398622258) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 1008892084880834588) (lf 1318945) (lf 1318945)) (node (lf 16040714439) (lf 122606686879756) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 74774039166984) (lf 8121147479) (lf 8121147479)) (node (lf 3178857) (lf 1098987168514900038) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1099005860212703320) (lf 1204357)) (node (lf 1368227) (lf 119857237147676) (lf 1368227) (lf 1368227)) (node (lf 133605361377491) (lf 127550328659980) (lf 133605361377491) (lf 133605361377491)) (node (lf 70926621024313) (lf 882796790993436684) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 111061010333835) (lf 1080966176089964602) (lf 111061010333835) (lf 111061010333835)) (node (lf 32439284424723) (lf 105564793733166) (lf 32439284424723) (lf 32439284424723)) (node (lf 138553499295962) (lf 882803389875388466) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105591) (lf 801722100888190996) (lf 2105591) (lf 2105591))) (node (node (lf 86321931657363) (lf 819734300642934800) (lf 86321931657363) (lf 86321931657363)) (node (lf 105565532897432) (lf 113262583201856) (lf 105565532897432) (lf 105565532897432)) (node (lf 16040927463) (lf 122609103208522) (lf 16040927463) (lf 16040927463)) (node (lf 3293461) (lf 1098969576328855590) (lf 3293461) (lf 3293461))) (node (node (lf 8043618171440365453450) (lf 7084369463003828371480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15503909063) (lf 122609640030271) (lf 15503909063) (lf 15503909063)) (node (lf 1657395039200723048) (lf 7453232278088559411208) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3260743) (lf 909828285704781880) (lf 3260743) (lf 3260743)))) (node (node (node (lf 172037) (lf 3539327) (lf 172037) (lf 172037)) (node (lf 100617059360903) (lf 102258474123304) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804116066455) (lf 1004403881905946644) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315186360) (lf 891813885987192844) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745222795) (lf 1117005968225271886) (lf 11745222795) (lf 11745222795)) (node (lf 7852171285) (lf 864791188308672564) (lf 7852171285) (lf 7852171285)) (node (lf 12987084341976450695256) (lf 882806688410271800) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658067569) (lf 9002839851673342902292) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429659287) (lf 8855301925681393827856) (lf 14429659287) (lf 14429659287)) (node (lf 1581243) (lf 8855419045659984740416) (lf 1581243) (lf 1581243)) (node (lf 13282160193960349040680) (lf 120952655151192) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3195173) (lf 828760193877082162) (lf 3195173) (lf 3195173))) (node (node (lf 14832378013) (lf 119856968712216) (lf 14832378013) (lf 14832378013)) (node (lf 120410416439435) (lf 882780300131205128) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577896691) (lf 8560090965708674318344) (lf 16577896691) (lf 16577896691)) (node (lf 3342675) (lf 9003056044246666379320) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9597689991) (lf 864780748853870616) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 963872580610506792) (lf 57728185999369) (lf 57728185999369)) (node (lf 104575551798932480008470554) (lf 1099000914557960212) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16846119099) (lf 909835981346619404) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187983) (lf 1135024764781297750) (lf 1187983) (lf 1187983)) (node (lf 135801968418983) (lf 1135012667535654964) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 17248821441) (lf 8560280123490093989908) (lf 17248821441) (lf 17248821441))) (node (node (lf 84628054144109948558278664) (lf 8855446040869469945872) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1564847) (lf 9150548944137946316878) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 127550597431391) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 9002902918560800620594) (lf 3457327) (lf 3457327))) (node (node (lf 1564833) (lf 927827290380107804) (lf 1564833) (lf 1564833)) (node (lf 7315628045) (lf 1044909887320743944) (lf 7315628045) (lf 7315628045)) (node (lf 13724918087124272316468) (lf 9002893888271801679880) (lf 13724918087124272316468) (lf 13724918087124272316468)) (node (lf 3408225) (lf 8560280149878373056580) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061028098951421956) (lf 131952334995496) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16040452239) (lf 16107044904) (lf 16040452239) (lf 16040452239)) (node (lf 1810525) (lf 1044940128051331110) (lf 1810525) (lf 1810525)) (node (lf 17249050845) (lf 7248478220) (lf 17249050845) (lf 17249050845))) (node (node (lf 12013723795) (lf 7084252365015470014480) (lf 12013723795) (lf 12013723795)) (node (lf 66524279136297) (lf 102266795671606) (lf 66524279136297) (lf 66524279136297)) (node (lf 7852630117) (lf 1098986069003329604) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 8560118003799113007142) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1080947480969150488) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 138553498501216) (lf 1614019) (lf 1614019)) (node (lf 16175194343) (lf 1044909887320064008) (lf 16175194343) (lf 16175194343)) (node (lf 3522875) (lf 1044932977333436466) (lf 3522875) (lf 3522875))) (node (node (lf 6509830173) (lf 100066027552796) (lf 6509830173) (lf 6509830173)) (node (lf 8781650092016033906830) (lf 105015708942348) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 9003001974662858768392) (lf 16712130791) (lf 16712130791)) (node (lf 3244397) (lf 1098987168515063878) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 1099005860212736104) (lf 1335431)) (node (lf 1315106070263562244) (lf 138548935098396) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 1089990970954113218) (lf 12818677772) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 113643749955258445145505848) (lf 1098969576328445964) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1140957189) (lf 981890282822516800) (lf 1140957189) (lf 1140957189)) (node (lf 837769598262853778) (lf 8265069182209072152622) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138553297944732) (lf 1004418177570586674) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056439) (lf 7231925398996240449556) (lf 2056439) (lf 2056439))) (node (node (lf 83572884127876) (lf 963849490866274320) (lf 83572884127876) (lf 83572884127876)) (node (lf 1116998273120780440) (lf 8855365002464456196160) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16040911015) (lf 1044957722653294666) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 9003056034351061729318) (lf 3375389) (lf 3375389))) (node (node (lf 51129237020685) (lf 7600923333064909127704) (lf 51129237020685) (lf 51129237020685)) (node (lf 1908935) (lf 666607518017028104) (lf 1908935) (lf 1908935)) (node (lf 1974511) (lf 8560036922513145774088) (lf 1974511) (lf 1974511)) (node (lf 3457357) (lf 945857082723811384) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 837759150552727568) (lf 13221568645) (lf 13221568645)) (node (lf 1035923583015338118) (lf 117653515960360) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1108007568553853078) (lf 891794096455729172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 990893079265738764) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892968591) (lf 14631067738) (lf 13892968591) (lf 13892968591)) (node (lf 65424767508531) (lf 864793387331960884) (lf 65424767508531) (lf 65424767508531)) (node (lf 17248821469) (lf 1004418177973239864) (lf 17248821469) (lf 17248821469)) (node (lf 8658034785) (lf 882786898073387028) (lf 8658034785) (lf 8658034785))) (node (node (lf 14429642887) (lf 7896134284241535614992) (lf 14429642887) (lf 14429642887)) (node (lf 1581213) (lf 9298167925027583557696) (lf 1581213) (lf 1581213)) (node (lf 136905372803303) (lf 7248478271) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326245) (lf 7305793456577180106802) (lf 3326245) (lf 3326245))) (node (node (lf 270359) (lf 138548666662936) (lf 270359) (lf 270359)) (node (lf 1053955576127045770) (lf 1004411577682149384) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 7305739390291907379208) (lf 16577880275) (lf 16577880275)) (node (lf 3178841) (lf 9002902928456405270596) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208351879) (lf 89620667072540) (lf 11208351879) (lf 11208351879)) (node (lf 1342104577880973322) (lf 963875879145439272) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 138003542139091) (lf 860288695038050342) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366109) (lf 108858899480588) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1543675923) (lf 1117024659922944112) (lf 1543675923) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 1080977167783411764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990887) (lf 107758515585092) (lf 1990887) (lf 1990887)) (node (lf 3195139) (lf 1098959680724369428) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 702645108243398680) (lf 101715094462613) (lf 101715094462613)) (node (lf 11806492703664705568800) (lf 9150593980134220103758) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68727060930667) (lf 134148204101727) (lf 68727060930667) (lf 68727060930667)) (node (lf 3375413) (lf 9002920932959310135346) (lf 3375413) (lf 3375413))) (node (node (lf 1564827) (lf 1116978477548240924) (lf 1564827) (lf 1564827)) (node (lf 1695823) (lf 1098983321566609416) (lf 1695823) (lf 1695823)) (node (lf 139104933028069) (lf 909801897425715208) (lf 139104933028069) (lf 139104933028069)) (node (lf 3514795) (lf 1098986069003436100) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10268844169) (lf 105564055535668) (lf 10268844169) (lf 10268844169)) (node (lf 1974447) (lf 1135024762163740712) (lf 1974447) (lf 1974447)) (node (lf 8389369947) (lf 1099000915765919782) (lf 8389369947) (lf 8389369947)) (node (lf 1056887) (lf 1098999263142838284) (lf 1056887) (lf 1056887))) (node (node (lf 14161436819) (lf 79168327188496) (lf 14161436819) (lf 14161436819)) (node (lf 66524816023605) (lf 123157516910646) (lf 66524816023605) (lf 66524816023605)) (node (lf 958565) (lf 945864779774967878) (lf 958565) (lf 958565)) (node (lf 3293453) (lf 882796792335859750) (lf 3293453) (lf 3293453))) (node (node (lf 3959644179) (lf 95667712540696) (lf 3959644179) (lf 3959644179)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 16040943791) (lf 6567707497755597504520) (lf 16040943791) (lf 16040943791)) (node (lf 3440961) (lf 7453367412465659838520) (lf 3440961) (lf 3440961))) (node (node (lf 4362346513) (lf 105563585773596) (lf 4362346513) (lf 4362346513)) (node (lf 1974497) (lf 122608700391436) (lf 1974497) (lf 1974497)) (node (lf 16577880247) (lf 747678904554258444) (lf 16577880247) (lf 16577880247)) (node (lf 3441009) (lf 111057922883658) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 9003056054142271029322) (lf 155655)) (node (lf 12953329821) (lf 9298023790048298139676) (lf 12953329821) (lf 12953329821)) (node (lf 50033618214931) (lf 122609640030220) (lf 50033618214931) (lf 50033618214931)) (node (lf 2039929) (lf 81369766199308) (lf 2039929) (lf 2039929))) (node (node (lf 5033271307) (lf 131952334995508) (lf 5033271307) (lf 5033271307)) (node (lf 1974417) (lf 1117024657037197352) (lf 1974417) (lf 1974417)) (node (lf 68725987057693) (lf 12818513962) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 6567788569145960087572) (lf 1007727) (lf 1007727))) (node (node (lf 15944596496389) (lf 9664004112) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023593) (lf 9298023806540972556346) (lf 66524816023593) (lf 66524816023593)) (node (lf 134155989721284) (lf 1004423676470984774) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490065) (lf 9002902911963730853926) (lf 3490065) (lf 3490065))) (node (node (lf 12550643867) (lf 864774695634239512) (lf 12550643867) (lf 12550643867)) (node (lf 56630687948871) (lf 9298276023513268551766) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974385) (lf 8559955857719852957704) (lf 1974385) (lf 1974385)) (node (lf 3178821) (lf 882806689282687032) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 56628003282983) (lf 95661001654312) (lf 56628003282983) (lf 56628003282983)) (node (lf 1761367) (lf 134155384815628) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 909824986230177804) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1140973575) (lf 1116998271643877440) (lf 1140973575) (lf 1140973575)) (node (lf 3825639475) (lf 131953073193006) (lf 3825639475) (lf 3825639475)) (node (lf 778327) (lf 1044932977064665138) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 8560090972305744085012) (lf 2023647) (lf 2023647))) (node (node (lf 5838675991) (lf 9150404794865009737744) (lf 5838675991) (lf 5838675991)) (node (lf 11585104751532957909018) (lf 123158187999296) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1908841) (lf 122609640079442) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 882806686598234154) (lf 3359007) (lf 3359007))) (node (node (lf 10478164980977407000588) (lf 9150449835259330035736) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15637979273) (lf 860285394489851912) (lf 15637979273) (lf 15637979273)) (node (lf 8255348851) (lf 6789203534629336137736) (lf 8255348851) (lf 8255348851)) (node (lf 3457359) (lf 1044936275599753272) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543577607) (lf 963859940119330832) (lf 1543577607) (lf 1543577607)) (node (lf 7046766631) (lf 12214255656) (lf 7046766631) (lf 7046766631)) (node (lf 66526963769369) (lf 105013293285396) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 909834881834975244) (lf 16980599019) (lf 16980599019))) (node (node (lf 10035172900632860393480) (lf 16107462768) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 1135009369000722484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 876647) (lf 122607895412792) (lf 876647) (lf 876647)) (node (lf 17249050873) (lf 909808494495481876) (lf 17249050873) (lf 17249050873))) (node (node (lf 48930482233365) (lf 123154966773776) (lf 48930482233365) (lf 48930482233365)) (node (lf 532543) (lf 119860592590926) (lf 532543) (lf 532543)) (node (lf 16712016101) (lf 134155384815704) (lf 16712016101) (lf 16712016101)) (node (lf 3162411) (lf 8560172053591711318066) (lf 3162411) (lf 3162411))) (node (node (lf 778267) (lf 9298167903037351002136) (lf 778267) (lf 778267)) (node (lf 5033730061) (lf 105012487979016) (lf 5033730061) (lf 5033730061)) (node (lf 9224480056519836713138) (lf 8560117987306438590472) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3359067) (lf 909834884116725828) (lf 3359067) (lf 3359067)))) (node (node (node (lf 7305658333200028598407) (lf 981874339434151964) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1135012667535654952) (lf 1433647) (lf 1433647)) (node (lf 120410684874907) (lf 1004411579695415334) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020088513050675347548) (lf 1044946171204288524) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5570256915) (lf 7084234350616960499728) (lf 5570256915) (lf 5570256915)) (node (lf 31339772813353) (lf 16107044916) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 1044942878508122180) (lf 1990819) (lf 1990819)) (node (lf 3326211) (lf 8117369124431514189862) (lf 3326211) (lf 3326211))) (node (node (lf 101715631349897) (lf 9150287705672744402968) (lf 101715631349897) (lf 101715631349897)) (node (lf 2105537) (lf 138552827412566) (lf 2105537) (lf 2105537)) (node (lf 1957999) (lf 828737101985054728) (lf 1957999) (lf 1957999)) (node (lf 3473719) (lf 990889780731117618) (lf 3473719) (lf 3473719))) (node (node (lf 1564815) (lf 927827290380206108) (lf 1564815) (lf 1564815)) (node (lf 13893198023) (lf 122605478772748) (lf 13893198023) (lf 13893198023)) (node (lf 138554908754148) (lf 8117513223126915891208) (lf 138554908754148) (lf 138554908754148)) (node (lf 3260771) (lf 990900775847395398) (lf 3260771) (lf 3260771))))) (node (node (node (node (lf 9518817189505810874372) (lf 3309941) (lf 120953527566424) (lf 9518817189505810874372)) (node (lf 15100813465) (lf 8855364982673246896156) (lf 15100813465) (lf 15100813465)) (node (lf 12470512451469747699730) (lf 120959097602060) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 66528306077753) (lf 1098959680723648524) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5033517067) (lf 1008906383028650038) (lf 5033517067) (lf 5033517067)) (node (lf 32439284441139) (lf 1135002771930906670) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709890977949) (lf 1004403883919212594) (lf 123709890977949) (lf 123709890977949)) (node (lf 909407) (lf 8560036929110215540756) (lf 909407) (lf 909407))) (node (node (lf 10182836929063844724740) (lf 1116971880478474256) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136902151184567) (lf 136351925076026) (lf 136902151184567) (lf 136902151184567)) (node (lf 7047274535) (lf 1098987168514957382) (lf 7047274535) (lf 7047274535)) (node (lf 3178773) (lf 9002920926362240368678) (lf 3178773) (lf 3178773))) (node (node (lf 12550627467) (lf 1080947480969248792) (lf 12550627467) (lf 12550627467)) (node (lf 12027736550504384708614) (lf 9298276029010826690656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13577380161132323242088) (lf 6789149491433807593480) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342661) (lf 8560181064089500958776) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 10847144907794660253702) (lf 1008901980485435432) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 103367511432038389123694614) (lf 801722101760671764) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812360888) (lf 1044932977064558604) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 9731956875) (lf 981897979403911246) (lf 9731956875) (lf 9731956875)) (node (lf 64324987412501) (lf 9150548926545760272430) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827031) (lf 122607492759602) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 828743701202665492) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10268893331) (lf 7896071233846752313360) (lf 10268893331) (lf 10268893331)) (node (lf 16845856923) (lf 8265105220901695832128) (lf 16845856923) (lf 16845856923)) (node (lf 66528037642281) (lf 122609640243282) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 1044946171204288554) (lf 3490079) (lf 3490079))) (node (node (lf 14832345243) (lf 8265069170114444247064) (lf 14832345243) (lf 14832345243)) (node (lf 6107553867) (lf 828737104602660872) (lf 6107553867) (lf 6107553867)) (node (lf 8255332403) (lf 7748434226463977652232) (lf 8255332403) (lf 8255332403)) (node (lf 3195219) (lf 990893080339775544) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4764917767) (lf 1116982327450206224) (lf 4764917767) (lf 4764917767)) (node (lf 3825541129) (lf 1135007169977434152) (lf 3825541129) (lf 3825541129)) (node (lf 1549304248956297240) (lf 1044916484390510612) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16846315707) (lf 1044942872669356044) (lf 16846315707) (lf 16846315707))) (node (node (lf 1224996691971784712) (lf 16912769148) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107859607) (lf 1008911876090232884) (lf 101717107859607) (lf 101717107859607)) (node (lf 13060808272824844976194) (lf 891820484734795844) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 17249018081) (lf 1044916484390453268) (lf 17249018081) (lf 17249018081))) (node (node (lf 48930482233353) (lf 8265105194513416765456) (lf 48930482233353) (lf 48930482233353)) (node (lf 1581247) (lf 138552290541646) (lf 1581247) (lf 1581247)) (node (lf 8255283307) (lf 122610311331932) (lf 8255283307) (lf 8255283307)) (node (lf 3326251) (lf 891810588660383794) (lf 3326251) (lf 3326251))) (node (node (lf 1319067) (lf 85765396955164) (lf 1319067) (lf 1319067)) (node (lf 7315628101) (lf 990866691188293640) (lf 7315628101) (lf 7315628101)) (node (lf 68727597867061) (lf 8117450172732132589576) (lf 68727597867061) (lf 68727597867061)) (node (lf 3277149) (lf 1044942872669519940) (lf 3277149) (lf 3277149)))) (node (node (node (lf 9739988966106397196292) (lf 4496719912) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11142328850567594819598) (lf 1135020364117164072) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956933029675162) (lf 122606687289382) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599005) (lf 115455969345548) (lf 16980599005) (lf 16980599005))) (node (node (lf 10403094675) (lf 8264825971336519286800) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558553) (lf 1135026961187029044) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852597349) (lf 107759388057668) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 7231952430489609371686) (lf 3211529) (lf 3211529))) (node (node (lf 828746454143238280) (lf 864774695634141208) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 581699) (lf 138553095848026) (lf 581699) (lf 581699)) (node (lf 7584210991) (lf 945830694041518088) (lf 7584210991) (lf 7584210991)) (node (lf 3391803) (lf 8560280139982768406578) (lf 3391803) (lf 3391803))) (node (node (lf 2214830105) (lf 1080949679992504348) (lf 2214830105) (lf 2214830105)) (node (lf 13893165199) (lf 12818137100) (lf 13893165199) (lf 13893165199)) (node (lf 8121147447) (lf 1098953083654438920) (lf 8121147447) (lf 8121147447)) (node (lf 3211625) (lf 9003002008747719229510) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 134148204101720) (lf 1335429)) (node (lf 1466531) (lf 123155772080156) (lf 1466531) (lf 1466531)) (node (lf 120410953375891) (lf 127556167467020) (lf 120410953375891) (lf 120410953375891)) (node (lf 66527500640313) (lf 909818389160312844) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944059559947) (lf 927847087293972544) (lf 15944059559947) (lf 15944059559947)) (node (lf 63225878437907) (lf 8265006131814288850990) (lf 63225878437907) (lf 63225878437907)) (node (lf 123160135155868) (lf 1004410480989077554) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105583) (lf 1044916484390076436) (lf 2105583) (lf 2105583))) (node (node (lf 86321931657349) (lf 864770297587728400) (lf 86321931657349) (lf 86321931657349)) (node (lf 136352328261814) (lf 7896134310629814681664) (lf 136352328261814) (lf 136352328261814)) (node (lf 16577798375) (lf 1004423676739420234) (lf 16577798375) (lf 16577798375)) (node (lf 3326229) (lf 8560280133385698639910) (lf 3326229) (lf 3326229))) (node (node (lf 1286173) (lf 100065759117336) (lf 1286173) (lf 1286173)) (node (lf 8486466157489704943750) (lf 105012487356424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657395039200706664) (lf 7748380183268449107976) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3293511) (lf 8117477220718175928376) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630683653) (lf 734170311808974864) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 105557411659816) (lf 127005875364007) (lf 127005875364007)) (node (lf 1108007568553951430) (lf 882810540257738772) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410180968632) (lf 909828284765110284) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706443) (lf 1135020366734786638) (lf 13892706443) (lf 13892706443)) (node (lf 11363716797751741530132) (lf 12214255668) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12986944728738600517664) (lf 1004410481391730744) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658067553) (lf 7453367392674450538516) (lf 8658067553) (lf 8658067553))) (node (node (lf 12282159251) (lf 9150449830861283524624) (lf 12282159251) (lf 12282159251)) (node (lf 12953542813) (lf 9150566950839874437184) (lf 12953542813) (lf 12953542813)) (node (lf 13282196222757368004648) (lf 122610311200856) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227941) (lf 8117396152626348228658) (lf 3227941) (lf 3227941))) (node (node (lf 14832345237) (lf 123155503644696) (lf 14832345237) (lf 14832345237)) (node (lf 129207314768011) (lf 1004410478170505224) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846332147) (lf 801715507710803976) (lf 16846332147) (lf 16846332147)) (node (lf 3424599) (lf 1098979471933669432) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10134560903) (lf 13087473688) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440712) (lf 1008908577555300392) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 104576584825608357357961242) (lf 122606686912550) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 108857557303308) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187977) (lf 1080983768276009050) (lf 1187977) (lf 1187977)) (node (lf 135801968320663) (lf 13825065012) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876163) (lf 945863686705791044) (lf 1876163) (lf 1876163)) (node (lf 9482761497348356702400) (lf 990873289130475540) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 84628054252200188107210772) (lf 9150593946049359642640) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1581121) (lf 8855419053356566134862) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 127558314983528) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 909824987169898546) (lf 3506479) (lf 3506479))) (node (node (lf 1826977) (lf 10469310492) (lf 1826977) (lf 1826977)) (node (lf 1495254456089526340) (lf 105012488142856) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 13724936101522781798452) (lf 7453376393276635529224) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3440993) (lf 990899677409542212) (lf 3440993) (lf 3440993)))) (node (node (node (lf 84122371432583) (lf 138546787147816) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664227982) (lf 16643981352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510321755) (lf 105014501408806) (lf 6510321755) (lf 6510321755)) (node (lf 16980549853) (lf 134148203937804) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161207443) (lf 85771570872336) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 105565330604086) (lf 66524279136281) (lf 66524279136281)) (node (lf 7315693637) (lf 1099000917779185732) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 828753598149492774) (lf 3326217) (lf 3326217))) (node (node (lf 1946378259) (lf 1116976278524985368) (lf 1946378259) (lf 1946378259)) (node (lf 1630403) (lf 136355548954736) (lf 1630403) (lf 1630403)) (node (lf 16175194319) (lf 74774038544392) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 9003056040948131495986) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 9150404801462079504412) (lf 2214797329) (lf 2214797329)) (node (lf 1843407) (lf 122607894986764) (lf 1843407) (lf 1843407)) (node (lf 16712130775) (lf 1044909887589253128) (lf 16712130775) (lf 16712130775)) (node (lf 3285391) (lf 8560235117180634153034) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 160535408967684) (lf 8043744272225569259548) (lf 160535408967684) (lf 160535408967684)) (node (lf 981902380672499858) (lf 7248535564) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554793) (lf 101158828195852) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1946296333) (lf 1008911880586788928) (lf 1946296333) (lf 1946296333)) (node (lf 1089973376620322978) (lf 9298086850338686091310) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138553499295900) (lf 105015306551346) (lf 138553499295900) (lf 138553499295900)) (node (lf 2056431) (lf 7305712375291212873748) (lf 2056431) (lf 2056431))) (node (node (lf 85771907383428) (lf 1008885487811067920) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261784) (lf 9150512907644345892928) (lf 136352328261784) (lf 136352328261784)) (node (lf 16577781959) (lf 111057922941002) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 1098969576329019430) (lf 3391773) (lf 3391773))) (node (node (lf 10477894764999764770828) (lf 105563317338136) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630345) (lf 1004384089891045384) (lf 1630345) (lf 1630345)) (node (lf 17248952553) (lf 747672312182259720) (lf 17248952553) (lf 17248952553)) (node (lf 3490125) (lf 8117513249515194957880) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221666949) (lf 864780748316999696) (lf 13221666949) (lf 13221666949)) (node (lf 1035927981061849222) (lf 119852807651368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9076798001593970114710) (lf 1004411578487455764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255332411) (lf 1044936275599491084) (lf 8255332411) (lf 8255332411))) (node (node (lf 7600842263877932630150) (lf 14631329882) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 65424767508503) (lf 927843783054671924) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101304993) (lf 101160975851576) (lf 15101304993) (lf 15101304993)) (node (lf 8658034753) (lf 9002893894868871446548) (lf 8658034753) (lf 8658034753))) (node (node (lf 14429905047) (lf 8855364976076177129488) (lf 14429905047) (lf 14429905047)) (node (lf 2072769) (lf 9150666030031676768320) (lf 2072769) (lf 2072769)) (node (lf 16175145191) (lf 12818677848) (lf 16175145191) (lf 16175145191)) (node (lf 3162407) (lf 7453367409167124955186) (lf 3162407) (lf 3162407))) (node (node (lf 270351) (lf 8855401009271242670104) (lf 270351) (lf 270351)) (node (lf 1053962173196812426) (lf 909832137216704520) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 7453313342881852227592) (lf 16577880243) (lf 16577880243)) (node (lf 3211609) (lf 7748542345840383574084) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355835527) (lf 864780749122306076) (lf 13355835527) (lf 13355835527)) (node (lf 1342130966965370923) (lf 981890277923356712) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 121510733439131) (lf 1004403883113906214) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 1098987168514752524) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1812111379) (lf 1135039058432458864) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 1135020364117164084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892515) (lf 122608700555332) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 882796790993469478) (lf 3219847) (lf 3219847))) (node (node (lf 101715094462601) (lf 7084252369413516525592) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441222253865320480) (lf 119861129461846) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7584194667) (lf 134155384815724) (lf 7584194667) (lf 7584194667)) (node (lf 3424565) (lf 945853784188928050) (lf 3424565) (lf 3424565))) (node (node (lf 1826971) (lf 1134992876326158364) (lf 1826971) (lf 1826971)) (node (lf 43435743043599) (lf 1098953083654496264) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982863588) (lf 8117477194329896861704) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3539297) (lf 909835982286176326) (lf 3539297) (lf 3539297)))) (node (node (node (lf 684626317392527492) (lf 113260637044788) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12953444497) (lf 1008926169741606952) (lf 12953444497) (lf 12953444497)) (node (lf 6241869853) (lf 107764957872170) (lf 6241869853) (lf 6241869853)) (node (lf 1056879) (lf 127550597431308) (lf 1056879) (lf 1056879))) (node (node (lf 7748434236364146507923) (lf 819734300642836496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638497305) (lf 131953610063926) (lf 31339638497305) (lf 31339638497305)) (node (lf 827461) (lf 1004418178912763974) (lf 827461) (lf 827461)) (node (lf 3375377) (lf 8560172046994641551398) (lf 3375377) (lf 3375377))) (node (node (lf 3959644171) (lf 7895990173451506008088) (lf 3959644171) (lf 3959644171)) (node (lf 1459221259480481796) (lf 8855446079352376918102) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911055) (lf 6789068426640514777096) (lf 16040911055) (lf 16040911055)) (node (lf 3473729) (lf 7748515317645549535288) (lf 3473729) (lf 3473729))) (node (node (lf 6509830161) (lf 8043645193033766928412) (lf 6509830161) (lf 6509830161)) (node (lf 1843345) (lf 108858027065356) (lf 1843345) (lf 1843345)) (node (lf 16577781975) (lf 801722100888010764) (lf 16577781975) (lf 16577781975)) (node (lf 3457393) (lf 1098989367538155594) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p30668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1740f5480f8baa0dfc3c6880ea2630384888512f80ba449411e512d8a421464317512b841e05c2894c19102411b9602c86e4a24f01942918396a24b02e405a802486ff0db41bf512386a617e409982dc88430dec210510f826a443a890c1f3223f05e40d1511d83ea1f7c0d187258f0a1c9225dc4a3097515ce2ba857309d1446e1a9813305b144663eb88179032205a88bc5190a95445602c803b00fd39ae1e283d31cd5444e34a869d0cf144461b68037021e43541bf44218b8a1082887c4af0bfe0e5421e510d841e05b2210c0fd0841442e1d583e7072d4426255820f0d961302883c20f098144162a98085099e09843f5874f8eee1d3a881c0f30845440600d807ea1ff016411f50fd895a12bc20e50fb8a42147435750f9840605a287bc37b01e6108283cc6c920f143d61bd8420a1e71434025853721e301cc877c7f10deb1f4437a50ed841605c282cc2150a3208ea3a8d0590ea139ee054826e9cd313c429b4e658b0215f42744e4d8852113255cc08504c50fb61d583ed072d26564ca8ab91c9a0f1473d4ab9932a2ae41e18e5095a713c41bf4ab9879226567348e65079e391a4c8c99513222b4c55a830915712b4e17782f715a526464ca8991130a0bc44c350eb8d3a1a4c31a50e98d6a198a873c135087543961a885b70b760cca7ebc3cb078e3f5a871c1cf03b205aa3c6c7d10f1943860e781d902e1437e0718035056a419c86ed063021d1c563e88714a1b7167c2cd86aea1b3085c09880f5047e137415050d78cee178a86ac78f0e2f1ddc38b50d3879e0f446bb50d189b6137432b502f8a4640ba867c56f069a02a413650cd8d6a18ec2b1847d0cca432e2c990c9904a209c3fd435f8d6e0d1c100835ea18f1ae41ae50c589461b0425c50c389f2154c0428ef104c2414439950c18b56038408782990eb21c3a85fd0970d8e1aba85ec377096212bc1cb50bb8c4618ac35750b98296043a85bc08f04c11d6640f8758a16b093c1228eee82e713f427c8fdc82df05bc0e88172a16703f421242c586960b12858c6ef0f11407e1a3901ea15f0ddc02f80bd072d42b6164902ea157110c4de50a9831206141dd50a78ef242964188750a147128c25c81a121431f5484fc8270e3d427609a8170a137165484cd0590f41425e323864509d142562ab8584847b085411e502f842a40ba849c559077a0ee4010864d09d1424628086290a95423e0e280cca11b05ec22c508b8ade1652844c56f044609ba843c4a30402407c25c90858f021f6e3ee87daa1070d2c176901ea10304cc106830d02e141fe3218181064d41f61a8865320f315cc3575077895a0d4432a86aea0eb171407e82a0a0e713cc10e50718a2601441c7506d848a3e9610d8f9d80e23e5639a86ef90421bba36dc6db1f4e140c7c0cf8120ea3ea236dd0771b8600ac7d486db1f2a0f3471d4f298a4e0eaa372c065075518de32586ae8c6718dc34a86328db71b9426b84d30db60dbc7c583e707791e4636486788db71b9483b8dc309d6135c26983bd04a6086c39986db0f2241ca372d0771b8613ac71d80271f3a3e041b6837f0dca3ea23a3c25304351b963c386db0fc21e443a390771b863e747c0836d1e52020400f86e51f56154c83c8f3520e641c27ced0771b8638ec0138f29003e1b947d584eb1f52094c2a9821b0e661b6c3f083d51f4a41b47ce83730b52133c28683991f1541b626b84d520d941ee82b8786a0f3136426a826306420a8a83bc6e50a4e0e942834ef18062087a3fac8130fe91b9637285051f0200e41b68fa909d61364268821b048e094c7788dc300b208f479482670aa60dfc3c386db1c761d1c0428260a0eb0f4c71d507387ba0f9c7c5850d00960e32372c73b0dca1e342828f8100720db4275837ea0e30a3427584d909ae134466085ab099e14342878f8b1de201941cb823f20df180c09f82dca0db116c211506b82c2056c0f550698b861954151411181c60442833c4fd056a087a832c603027e10ea831c7390e271fdc38950618c3e1894357505f824e17b40ac861d20bb1c6c3ee881a82431924237411b8242005408d505b8a320b3c030823ea0a7414c0b18118a0a703b40f5815d023103b607780ed03d51cfe29b90530e7d40ae258858307e91d0e10b902a8dd31ba43a147978fa21e5a82cc8310ff11e6e40f879a87070dd41c150578db61e4282ac79120a7207c3f6479d90021e72822c3752089414640f8746a09f007c08f504d86c20c7a825c55304c11ec609a81ea8dc31b843d847ef8a1a0e3236fc6df0fdd412629b84c90ba51e4e36f8792a08f1ad42ca474190421d02822c5050705410e078811ea0831d044108748a07f1aec30d503d903e1cfa3a5c8130e9540ee2878536a07303cc08f503781a240d63ec870590021c1209bc13b026e0092819c131025e0092818c0a9019d40be032823e95f30d1c1af45e981e20a822f1c5e909aa178a4ccc99905fa0b9417c8a4c9333266457c82e714c926661758301148926564cc902f06060bac4ca502f93322be417489a693330bf417282fb133140b64a589470882250a815c0f10b760a82814d0291f060f1c7cb502987960f447be5027840604cc0b85025a04a3e6c1e98f7ca04b0f341e38f86a047017403081eaa04300ac01a80311ac1403e8108e7507a2403a810c3d3079e39c280fc20106b9) (ReplayFast.packedGroup 6 0x479e099816ca3cb134c27085e4a29f453c1f151e38a0217928f0c7c90fa9477e0fb806b019d477657c81a523b71c8c3c051d9815603328ebc587051547568d1837ea373158c8dc41838306061401251d38b7243da8e8c7050e4d473e84c83e28f471f243d1470380d6049c0ac8703019d473628285e4a3970ebc3d083e2a39317ec35751c7875e47162b883e28b7f16fc35751c38a6e470636f8734a37f1e043ed84baa37b1b648ddc733043d46e6054856f2125453e8a780cca36f1a9413b51b5890e1adc25c51b38fb21fac38287d3214a02a42b7908b101a093406751b182f218f419447b1895e1ec28d7c6b9235b2be433291ab8fd21dea8d4c117022a00928d3c2012171455e8ab8592a27b12ec89e8158a31b1b0c8c647038e321c0a8d2c1c52321468e39e878ea343429437f519f8c860ebc22c519d815a0f928cdc1f3090e42e28ccc65508e5465e0bc848703ea1f5484f809f0349465609982dca2bf15b48af51938152464657c91670199463e2b7918da2de462e4028592a313158c35a848902f618ec1d7866522e61162392c6650e4a20b2390c1a50e4203328c3c18108b146160db816f22c345840b5518383a607840b5518182660b7a8bfc0590479442e88584b8a2fb146411e517b8d722be28bcc18908e145de2b683e2a2eb18ec22c51738eee20aa8b8c0ab0ada033c12985948b2f064c32a84708b23165c33f8590a2df07cc8b6c6c315f145ae33286870b2545a606791678e0e1e028b2c6c515f142e636290b8a2c705bc8b0c133062d457e05583e2a2bb1fac2ca515b82f206928acc1a5214212e2402c7831009455e8a884ba8e371c6c3c051558ada16528a9c4b922a31f6c401514f8f421bfa8a6c57104dd452e28c90fea293033c84385948e431c14390513b8dc21e2a897c1e102e1442e33287e90fa943668a290c7a06a033a85ccaf9216f1e043ed84b880af015402b81eaa11f423c0d25037a06e4512851c1cd0fc9424e066908d8b26421e3848804a107006403f480f89f6203a83cc393087941b631d87f6a0cf02ac067505f8eea1f7a824c0fd0b8a0a8a818c0110036047a7ebc66309ea199273dc37922152b4e2779048906b085489d483383ea428a418c02b20d920be222905e904f08548974825805242e2410c347210d207e1e68fd6903300b456948138c8e41e2406c34d1cf5201e09990d890030d1c86347ff8aaa42da3fbc4a521191fbe1b787ee8fbb00d483347d18d8a420a3e6c379212509b61a6826c87630dc41d8478583fa40c225cc4a309710e261b78388871f0dbc1c742c786960b1a137c34d04dd0b0e1a582c285830d2c160432586920c921aec34706b90d6e1a3835a86b30d1c1ac440f86e6103a1c5c36f07150e361b7838c87230dbc1c8440b86e6102a209c373082510361b9840c88ab129422a4459894a11621f1c4a907c51c363c2870c8f071e143c147758f0a1dd23b5c7850ed51c263c28708839b1f740e647238fba1c8a3cfc7dd0f3d1ea63ee87a88eef1f743e647078fba1c1a38dc7dd0e35003e3bb800e8e7b1ddc39e46f78eee1bda371c7d10dc51f0e3e887c28dfb1f4437e47b38fa21eca029c80100a51fae40087fe8f4f20043d3475590021d52075c81901d51d7e40c875e8f6f20643db46e7904e1b9a3f4c82710491f2641387c88edf209c3b747e390621f8a375c8310dd51f1e41887c68f4320c43d0476d90621db23b0c8310ec11f9e3fb880c8f9f1fdc3e747c18fee1f0237dc8130df51efe41087be8e5f207c39746d9903e1b623d6c81f0f591a4641a86908fcb20cc34847e3905e1a422d9c8070b65133e3f384ce8fc31f9426747318fc6133a397c7e1099d1cb63f584ce8e571fa426741cd8e5e0732393c72d03991c3639881cc8e171cac0e646eb8e4e0732075c70d01d51b9e38580ea80a71bac029400f8dce003a371c6e3001d1b7636e800e8db31b64007471f83ea128c25c87d5104e1c7c0bc81a3104a18f433187d310621db41578326a28f00fc1c1432386920c8a193c349064d0ca61a4832888af129422b442d894e10b2217c4a7085d0f8625483e087cb12a41f2441186e6104225ac4a3096912de25184b6a25312b48944121895a0482883c4ab220d43fe10a90fea1cf12bc873510386f6440a856c523215945160ff90c4a03f1b1480f50a986f242a2859c5c52165450e27c8ef0a0d3085c834507f869241fa838c36f20e109de1aa827687eb12c41fa446b895a11aa1e0c37907810eee1bc83ba87730de41dc45e9842e17a216dc35305b50b7e1a982de85c30d4c170441d86f61072199c351066508fe10a823e8477085411d4241842a090214ec21705390a8610b82a0884b0dec212441f86f6107a11cc215047110fe257843e887b12bc21e443b895e10ea16cc35305b10b761a982dc854b085c152429f842e0a7a151c21705450e5e1bb8396877b0de41de43bf86f20efa211c37b084510de2578436887312bc21c44c189561302239c4ad08e511be256846e88db12b42364471895a11c2893c377224d448e1889122a1fb0dec87e5065895e419283ac21720e941be1a9906ea0b7085482d5141807e411289fc1b7023544f63eb871990321c6289dd02f047e14641d547298e52073289cc03706fd44de280854b226b13742f0474590321d123ddc7dd0f751d9640c8764a267)) (q (ReplayFast.packedGroup 6 0xd3c5d28ccd19ce14349358bb30096094c015821d0e761cd437a86df00e2475c29a4ba58b5a32645e68ba5178200e412991a306fd2e965e685ab1956094c9358bb90aa62e9264ccc99247632a264cd23b193132ae01c91d5043916b61a8835306aa16b46a98c991956006c15284dd047532ae1a983550471326694b835306aa324c2d7cc99195608e401c8059174e094c2d7821aa4770d441a98355053e0a7426e801b048135661a8835319e631dc6494d5386a20d4c6ac8c77195116b62d68ce7179b354c1e98c16977f0d042f345ad8b5a2efc9358bb2977f2efc5e0d26b17ad2efe5df855324752efe1e28bbf177216c45e04bbfa4d62efa5e0c35306aa08e411d926b0032136c5e083bf08b60f3c5e64bb9878a0db495b87310f264a5c1a98355047208ec93580430032136c5dc8bbf077a0f743f752b7a52e0d4c1aa85090a1a090402c8bb8a47749ac5d245ad84a64a5c2d68ccd229f00e45c9d1d5043516be01683d3078a16ba2d6c36f068a00ac8a78b9319da16b463f51a38056468a8a7c02b06de468c40c45af8a1a012c399873b0e6a415c37a86df0fde01cc038853503ee02ac2c4914e8b5b1434025855304361ccc39d873520ae1cbc37a86df0fde0e3c2d885af0b5a01cc29a85370ada48ec35d87bb0fc94a665d0835306aa4a64268823aa56b470429a52b38aa61cba958c2ab20e54abe1a9834f13214ab636c873304394aae120801107054a6694c8ba0a553103c953c6e10f294a9627991c320e5255e2228447129d25464a888f10886255a951cf9504354a86277860d21e54a7e25480ad03994a763c986dc98e303841558c70a53710a41c4529986a60d541c1801104714a5e1a983550a460194120529586a60d5482c52938a9218b2948c15100e54a3e2819146a51b10a45b2528b8a1a0e22940c1b9033a285a93cc36f0a1a1cba93bc45b092949d630685d4a4df16e42ef526d86a20d4c860c0fd0b8a0a9263dc7550e4d31de2dd829e98eb18345744c71821e418c8394c6b8c0e0c6262ec50d18b3012c1c74c298b6203a42074be981e604725d0c35106a60d3c63a8ba118b20a7c83a920724da16ec6358c29156a28cc63d90df02860c1493a4ba198ea1a6c1a986a9069e2fa463d82ad156a28cc5d08c5d060e18c45744ba186a631d41a78be918f60ab42d5926f062a0c5c0a18ba102ca30a401a90c09743181c5d0802b250531863f3873897d31a6c3548be918ee0f4c1ea8c6118e2450433b83a50bc60e8c93b8634a4eb0c5462e5271a4e60c5a937c4f918ed31d693a927918ea13cc27e927098eb0d4c1a79279062a31d40b28c29250200d40a1926f2513043c3898739043d4a1e2d585d4a5030d441a980db01c20a7462c4c7586a60d3c93c831524ea181c93781e306a207545d0816b0056481c62c928118ea18a463d928589fa16ac941c5d510221cf410f528180560d4c1a79279062a050c93a860724de0d54279825320e61cec39a86f50dbe01d429d91d78182475a93fca3b05da2b2a93ec355069e035c93dc5a1051549e662e926f069e49e493a81e30d3607543548635075205c293cd27905da0bcc4c3527992d20bbc51b527783c607541a9834f02d60c5293ad26f06a60d3c574831718ba0bc417a8a36a4e71a6c354862ca4df49bc9368c5906a20d4c1a782a7055631746148315062e05945d0927314a549b61a8835324d949ce12982ad24e331d43148c7aa4df0d441a9828f18b249b614f92070b7630a415a8c7aa4d70d4c1aa926980b208e2933c56f0b2548ee222923aa4cb0d2431e87e2a4c71b0c8c8c1fd2321468e8d1821a8b7f170c2df46658c7a1992930c09f03e2069292fc20f026a130492ec6950879471605691c4a4b704d40b55259838a033a92bc02b049e13f4159925580e63e5410e525383f6055c38c87d7097549460c9865508dd493e3678630816302bc0588024a49b1b3c9215167a2ce0d72925c179249318f419352478c020b82922c6b708f212e2921c209098149060ff91d8a47f07fc25d523d8be204b4163523b824e17b421652398eca1dc2392c4890e4948de2438a78a46b13fc1bf4b87888e110c5c352338ada164a918c5ef058d48be9178fb30c224072917c60d0c2e3eda916c44516c145562979154887f04fc21f513d83f644f2915c1fb02b1400e2f6861a9f87265440f8fc307a6400a807c0fb01ee07aa7fecffd1cea0f1c7e84fcda01e3f32914c483090a2872589c63d0c762c4a8d6c6b90c7611f48d6522786a2061c0f551fd825a47f2912c1b101d9488e01f811ca2cb08048b252218c86461a493c2e5124d487e2dd85e4a43b07f486786c3214a1de41ae51b983e21ad404f91b8a11f07c43838723211d46d604f81f1236a486e81a80cca3a34744066520fa41e063414e5219809208c2907d075241e0a7a90bc10903de068a90ac1f52369484e31d8664a4230a8c83485c508dd483e2e1846ea41b0b642fe82a2a4170a3c83f5209851e0c9a900c12d2401481e078829ca40b04fc21e5203826a10f2900c4a7069217c414782c523ff1dac348510b8d6e442a8fec5f1058947ee00d8118a3f31c343d551f7825a17c485151f5831a07aa392c1790c7a1c940d2471f890e1c7a83cc13520f147ce0be8326a3e31b8c3a651ef8dbe1e228f6c03b00ae00928f5c05700fd47a638c877d06b9) (ReplayFast.packedGroup 6 0x34746af4479880e306c6468479006213cc25684b107760ee400c84db173e161c13e823d1856091c95a4b9f895612c420180c101ae09ec11e8b9f185620c60248830991b30b42038c1b095a12c498c83bb0772006426d84d3217a0f4c8a3803109e6334499e8cdb06de3234399821b0e8e0944123933a991b154c828872f257e16c42d48321192e347467b4c8b86c20a2a616cc2d191a4d1425584ad07aa125c6455345836e0f54645534380b24baa95ad2b5043547be0788118988347bc1bf4407880e4ce462053418076440408e533b976e32dc9768c64a67312ac256930aa66706dc0b2811a845f143c024824d045d1d1e2798746a65b06dc08f531b82ca0472946c4af0962012c0248d239a1a449c63c4d1385662ba2620cc41079a314a229c6770bcd101e0eb81df265a101c0dc845288f312bc258850f0a1a30ac8938c3e88a731546268c1b0d3212ac3538c4b0c5a183499d8b7308f6286a203d32d080e114c34c86a70c5a1a8434c84ab095a2db45b984790cf22dea229c407265a4ce468992e9095612bc25684532666351a229cc1b0d421a64256860d1a4e114c33c931b1a85344e60d8d23251a344c3068d14a51b1a64353862c9a2734549748d13095e0e649468cfaa3f347e41f1533f8f520f8a99ec4af0962143c2868c65224e334299cc407265a306c34c86a70c5a4ce466a8cf719be183499d845325d2336a99dc4ad16d94ce61e8840698df12bc2588c6f224e340a99bc0d722294cce698845316d211045af5331895e12c463e91271a21101e99684070066009c672932f874a2f42203cd5125d234a42d48c1b266213bc68b808706e21a6425786a7095a353c2a8862d1a6e18345b28b6d080e10a4396932f001d4cc625784b10a1e1434639cc73224e341a997d3331a0d4cb69969141265e4cc499ac3c719c94cce25784b1224e31cc1cf804917a14cc61e5932f9a2e0f4466a532d989a0f2c6204ef189e63bc2995c0f105452fbe27f8beea653415c3d6840f081a13241d78388a64f12ac257922ca64b12ac25693238cee1252990ca5b05de291a98fc0510a260e325aac44716a94c765a684451689446688c861ca45b111c916482f861620ba02dc05b21794c6e32e8b6ea63312bc25684b107760ee400f92fb89c210926abc321068534760788ceb8b760a8a60dcd5725f633ac98b8d1d079a306a98bc4ad09620eec1dc8013262b134c1c151aba35619824dac4ab095a26d2989c4af095a42ca988c0f1023926d64da89b708f62582987c5bb0bcd4c3625584ad036e19dc24c530b836e125a984c1f5260f4bcc25c53059646469c5b05303895e12b423c8b5ea60312bc5b350d5a1aa043297fc44b25fb1efc3c452fb98360f4c6ab52f98d8615b40fe92f7a2ba0d7297ac6c1228a4bce8a88594a5e31b0c1ad515da2ba1dfa977d1ab0cc501d69518074a5db016401d816525d7035c03f4aed888a2bb2974c4af095a4b9a87ec5b921f94b9e079841ea1670dec85951dd856a0872600cc01224e2fb2249c6cb0926490a8d2c489013e07c435a91a523b94b9650e847914294b8e261837ea5c31b3431a46378d9218da4abc617049614da4a8c95712a149d62779274a5bf1c543d9810f088a103a96ec051045d4b6e28c92bca5b31dbc19352d7855a0ad46be52d587fa127a969c5d325a3158c29852cf8c1a14c2966d1c10435020e1b980e701061b62965c4950312127a964c495093e4b1e0c48472a58b1434961c04b07194b063d9874ca57f154c55c52bd859208fa90cc50f24314aee2868536a1bb0b241504bf5a1ba450a21fc603087d2fc600c83bc97df00e410f4bd3806200ac6b44b978b5a0d4c1a78247048a0c5418b81650c522f4a12cc4ff00722fc412c82a717ea2e4c2d68353069e091418a8165172d09665f7835106a62adc560829504b149b61a8834f036e49b295cc5b9256f116c8814be397c62fe2956c4fd0b56087494cc2990eb21cca5f1cbe301162fc45f780e1055609662d6835106a60d5455b8ac104b22a3294bc1f323b9096612c84ff00720db41118229255949560749254a4db19dc1a152558b621042611c14b00e520763c1881c980b116c1dd4bb989a62ee25c8c6e90f1d022e146808b09fe13f46ac434586fe44ec207408ba52a2f8c0458bf90b5a00e412182b1043a1cec38a926d180a038c087814d1811022e5fc929524aa2f8c01c926d172230141a28c23056a022c3ee434586a20d4c63b41118c520c5a045c5a901c60dcc2d683450e661cec39c87ad0e2a1f9c20784110222043c2ea85d7088a17b4093863b090205ec0f786b30c3a20bc40d80490eee073436c808b08b14a561a88353240d49ae2b19092a4ab0d441a9920717c62fe492a80390b5a091c8ea9072a4ab0d441a982b5053e16ec611523b86aa0d3c14551d78a1a14d25d0c5b921e916b65d092950b59468e858837ea0bb021463f4ce7805a0dfc85880708f731bd464c45ada53216b427984ff19cd16b694c85ad17411c2e3b2870a8f4f1e9c3dc4d53824e400c82e8156999b161c29a4ca988b6107264cc04b00e531ae3078ae8978300d40a4824f24a90c663038991063232ca5dcc4e10bc12ece0a18c6a974b004400d811c8b5f0d4c1a792708b5b16b45d2923b176616bc1568ca88b5f48ec94b835306aa0ab42d74bb3855a324a5d2d29706aa))) (q (q (ReplayFast.packedGroup 6 0x66625584af095a287c23b8a20822711d402790fd03ae077c2938c07080e04040dc83a5020207940eb816b178a052c4da404f8a4e013c2038c0d0226149c0278be725d2101c13284f1099a2fcc60385b101d210a401c8344828f10a461441138a4e013c5f3840704ca2fb43a182c9181a13c42658bf70072094430b8c411cd1013e027814704ca13c408983df1945044e0a38bed18d2016413284f1006e0dfc3c39051095a12c498985bb1a4e038c88882b119860b2495e82390542136c133801f078232243ff8d14809f051c5f68c6900b201a413284cd09e200dc1bf878b0f821e3c38b878720ae040406b804f0852044c22786070c2e066460090fd193a0f7e07082ab222106660f281d702da32f403f801516bd044e5f68265006e1334278837f0f1e1c5c0a38429022610ac22081988227044c08680db01c22d7c64e85bb05420ac41648cbc8333099426684f1006e0dfc3c486df099614c4360814718d21e1c82b8101095a07d40cc81c5009a1fbc1ef80ab08aa11ec4a244558972184c3e987c708a906660fa8069020212840cc84b90fa61f643e38705019e184c0bd84570d161baa309c1e503ae12b4476895302da0c4c17188211261066623d84a1095a43f44a28b950331013e08084cd09960e3c226844b000e013c02686130c16185c08681f5090a079425781d7104212e43eb87d90eca1c1416380cf11d624944978c6f861a05b2636ca71088229ca5afc4af095a16e4212414797da31a425784ad0286051c2dc8425002a4d0a0a3c26509e200dc1bf87890dbe051c5af8143099614c429a8607061641346614b5f8b0e2d7c634414798d20994278803706fe1e2436f84cb028e1114298858716bf12ac25880d70805051e6368265099a13c401b837f0f121b7c0a3878720ae132c1c4838f009a13c426584ab095e12b49938b5f16c214c4360856d0972472c3e94c6d84ca13c401b837f0f161f0408084af03ae077c2568475264e31b42248b5f08f606e45094c6d88ea040426684ab03ae077c22184292502301a634c4cd070a3ca2132c4cd070a149c1d5826521fa336a132cc6919be1334257842904ca2b82635c5bb0bc131a6293840717f9319e9728a1698cb0ac410e4c5b8c1e29da62bd27f156d2fb65f68c7918ae0f346344c57a62e31e45f683d318c93006164827e84cb1a643538527056a0ac4155826518fa332c65882c90c5a09fe1b0831684cb0aac15884cd095a12c460083a518ca32dc64b805905924af498985bb05420a7c11c84db19b6005400f832104ce0f0413f8c8319aa050c047855506c2099418b874d0c0e1f0c726427f80b20b2403f823904fe0c52600c3a519bd2e8e3cb873a899b149c65c84cd18dd1d1e015874697270b2418b44cd899a2e8c0a582530202075c0f2816b12e106660f8819d03324742266c4ad0962133426d84dd073e319c02c84f3074a334401c91e906fe1e1c3c790510e7a2e4c1288c5f043e0aac62d82c904720a84133801f190a0f043ff8cfa97270e7c1d28cd1007213cc5c94bbd859217a2266c05b18ce149c2668bbd197113362668c5b18ae317c02d86990d4e149c6008cd118da4cc43178c6a98db1a6435385050c6a487a600c05b18020f4c686475b999a100a266c05b18ce01640f286a7051a133416e823e899b016c63390ff22fe47a401a82ab09e6099c6338c01190a021410f873320a21d6413084cd2229132e29385090a1e14342658ba300b61d6c65c4c5780b64cea3adc50f0a1a132c5d1875b0a12319c5dec2ab0562316c9968c5e8997094c287850d0996316c3ad8527055632e2265d34700d2143428781e50d32075c35385270996317c0b8863502a233fa265d34700d2143428781e50d32075c3538527256604040a5816b09964cc4316860d12ed132e2dd850f0a1a4c4c63692b301c64d1c0a580290996142425784b12696449c85e8bbd00861bb460086d9010a315a9a5cc6726930b24150801b2579316e25784b118b54d1e286850f18dd4d16129821ca22b0ae41648c9b01c20a623adc50d0a1e31bc286850f0eb64454998533b98ce4cb602c92bc8eb71434287875b21fa31b23adc4ab095e1d6c572844315c11d6e99d875b0a1e14345d184c30a4e00ac129821d0e761c5437a8073000e4d123add32d0a1a143c26485090a4e0e6c63390ff00b24af415c8c9b01d20a643ad8715268b32e499ec035021d4cee99e850d0a1e149c65c84c3099212ac071803722220dfc3c387ad081e110c572532d8a1e143462f852704a231bc30b86a70d3218d453b4c5b9936449c62d4cff8c2e26ea636c4af096231b48938cfea567143c28691e98a4e32e25ded0bd008601ca5d1c4af09622ef48938ba2a22b1724286850f0d321a9c29391149973101c6004c5f895e12c465c912718bd44563168c7518dd300625784b1180140de123825317452bb637b87989317262c576898c93171104223898a97cf101c5f34d2381e24cb2629c1ff206d30b627692b2973f0a8419946f985f6055e8f4815688f315742984407880e306c616847918a62e7c37c92e91a5d2e7e25784b10a1e143469146f98df213cc25684b1173e15341dc46f9810a00c427984ad09621be4399821b0e8e09441238bdb198e31e401d8165222a030405081970776323600f8118973f0dcc828872f157216c42d48321195e) (ReplayFast.packedGroup 6 0x4ede12293b680db012403653078d824c1a770c253048a3b829dcc0491f394ede02493b589f23e760158f9d04390fce1f99094919740cc0b848b99196230422088b88d5b085c35649218b8a24829bbc4f9043913de27b817292cb25949bb515d8d8645748b753b382f24a5a9c8c1f906122e0a9bbd39126ed4ec610081f910b106660bd847b03314ebe3618592a70345442c851578d82455a842cb2b2702267a5b2c2010d8a12ec842916493772d9422189baa70720148b6522da45a4e0c4db51b186ee0dd41d54965a72207e40f989648ccb11f433244578c7605ec2408456a0bf485482f91b0a75b1d7c47653ab890612e29d4c1d903c2025481951738aae0fa41dc47638ec62fda8acc3490bde0bac14786910ed61dd47ffcbf71f87070c1934cd583fe45624cace77079a3ffa40fc9951f86207c1ea83d11f8d1f263e48cd48ccb1ae466a91730cc94cfe99f8780a2b3027c2429158a74f412421f423180a208c296cc3e3075a4e8a0abc44502ad1d8e96c8762a74b158c33253a3891e45e29d0c7170fe506a608481a8a663122423f8b6e91eb07e40f788f48d5b1ab401250bd8d8a4cc2064c0c90971249e35e85ed088242f2490c0fd0845245e246867891cb239448b89370606239a48bc2fb05fa23c2472cae9122e0c244724915922a248449b4915924e0bf41788914924f249c57452dd80a24b729afc5cf12994a8e9518072955f110c5574aad888e1114556495182862542981c4a926bd1ab635686ab01ea4c0a76aced505563dba9cfcfb31c7e0f4c7c24b838d860d724dfcb83273e26fc4e1539f888e11145bf49bf888226fa9cec51b072d4e6e1e38ebca217158c8855357894e4d5a9ccc5bb05414e5e35e86bf16754e561568ea8903b1afc40e539380360e5a7d2c02b1f494e4610081f503f6257a9a5d34b13754dde4d181ef1401055e0938156a3b713e403a43ed87da146c1d541a9a6ee476c0d4538f83e64ddc8ed819ea71b0ccc1a1538b8aae0ef29c4c011002602fa9c3c0f906560a729c2c28f23f94e0e22089b2a703111c593537f821227d29bec2ab1ee920ce2428832a6f7088c91e53798f521e029bbc1f306b94dd626e84e10b0904ee16e82db027608f23b9c773064d4dce10a821705b54dc628a854a8aff00ac7ce87468af715fc2bd536f85f6055a0d3c09f034d055e0fc810902ad4db61bd8377086d4dae099831121d94da62dc85e4a16f08043628483216e4d9e17c8800a6cb06240dc536383ea23d2998c20126614d862e78a78a6bf0ebc8fc535d87aa392a9a2c43d268a10da67dccd50f4633ea9adc5cf14754d663b282c4a6af18f42f85355803e006c05f5353827e0b829a8ca1902122b9a9a7c6970d4a18b28ffc2ad1bfd447688e84b88be30d2c2f891ff24794d361568db4a697042450d5347980e0c729a2c13908454d0e0928bf6a6771bbc36e446b88e211ac0c690f4a663121485b901ea65f1b0425d532d891a11c2993c44316c501d60158074a60703e40f55301a0a22ae2812d0251c8238cc1e28e368cb7196c3f152e59bee37841e68d748b4f169c39752dd8a260e4296bc1930316108a959c02b0e8e012c7ce52ad827e0b7a064d03501914a7e28992dc9d27401473f83c71fb13a1e74382ad1d253b9674582ab1dc94a0676782ab1ed1463e07c918ea4ff404c73983d31f9d1f263e4877aa43f36241558db6a43304240a94b8ba5ae362c1558db8834f069c0dd81a88e3f1adc38f4b83971627242218b82924324841758916a40b0c2c4d251f580c208fa8f4d04905c1471e0c98332a37f019411e517b80c245ea40ec35d103a18728cfcb2922322dc28c9c5cf16f1463e19582a28c371acc2e7861a97232e4468a517b859e08fa89cc3cd07c544661009118a2671e1c82b838ea2331b148df901ea22b183c80b50bda23212ea3fec8170ff942e67ee9009078e3a0a853c0f50541422600d82a480db00ac0364bf580622fd26a9c4451aa52bb60fe8aec84b3022c12c4fbd855a4ab2638c03518e12f061588bc09e531b0c8c74e6983fa464a410c1ff1041393627993449a4f00c410d4c65806a319268ac4f1227118de1a886369a1b4c0c9804cff869a4a7a67dc0ad238d33560c0919e999b07fc85c4cb9869a4222644c24d24312f4e01c8bd2990b07cc8bd4c83841e427240cc36d103131f6042904a98f313ec1bf4c6988b60efa620c0ed023d301e30192048a2f145428b86ae97ef17bc1624b95831211ba5afc1d903a206e202fc05f03d52bb61ac90a71019288651082ad05563b12510ce9f056a3d5250fca1f1eee0ad47534a1f855a0aac76d49c59f7a0ab479e406d848a4a8c036425984b22fe24dad0fb047e04c489949638b7e0a8a4a9c1f303fa07e4470492f840207e44e2492593fa2b2c084899e91db0a3c15b457b8af613a2410c0a924364512375c6c510410f96055856d07c91a2e10886d50981184e0498463077d128634b869f0cf11156363862c868b12b48fa42658ada4bd20ccc1f50345044e0fa81a4809f013c60693251a6e0f546a1404fa1fa044c02793251a51013e08984cd009e132c293842903ca12bc0eb81df264a45045f381b903320e940b58bd10296258a0cccc13005e027c997804b02960e3c576806e8227133402784ab095e075c0ef84ad08ea044c214914103720664242847f16f9)) (q (ReplayFast.packedGroup 6 0xa5c5448c7f17f233b412d84f922861ccc39782271465022e1a88353069e324c6ac90c10116481c14f8cd7006230dc2d290df056a050c18c9282839707e40fe88ee838f021436c4087810e2f440e383a519c9071e1618c12810f304c01885711aa213f40e380871a2e072c10d873b0f1a16cc1bf8ce48b6700c410d8733095a12c41dc93190a9a34a41b9872f0746132c60d41cb8062072c16183a319c90b0e1e98d4e8377168420140878ae2354427e8c130062021c0e583a32669021e04383710b6600c410d83c70e66339436c81bb058515c62b885b3895e12c4024804b18e515c660980310ae2345c1b88087078e33948a08c4d037634dc1d183990dba052c0e58d070dde32622b8cd4f07a64c5c672450b88523172161c3a3080d0a261d18c1a8377038c07081ba8397306c12393e91aa2071c0e582b52506183469b41cb880e304a0e3c5ab0b5206ee65293131a5105fe828826082fb13cc129874723824aea029c2eb051e17bc31e86b30b9e3f0c3b081bb0eba2054411880111da186c30c86630cc200d4276847503961dc4925907f064e0c940e281c3038e05f40bf855317ee45643b3876b0b12142c1448253048e15c4086870f0e221efc241844b05861cbc36c85b30852014a2b8c447088a0b0c2b887950f261b84452873085870b0c434833d11410b0e34582c28ae315c43da872d114b10342d945718e9e003c13080530ae20e22161c3fd11490a2601a92b48397173c31e86b3051e0bac3b088230cc2198c23a85ef102a1864276875d11da00d40808fc30376200437f82b90c0e1d94161934317ee091c28781c90246072c09491590b123ffc144868b062e44344b74fff890e04349d08534851325cc5408a61041a05ac1448069019e242a0ddc2eb051e06ea3b0c7610eda3ffa9d6d3ad0ee151662fb84368b030d542c086ae885f11242278127085d515e6b282ad1af151260c89448a8ab02441de5453826a5146101816a905b20b4330544f8d9a1b242ef544d82122b92416c82d0f062be20d4c2fb0351512e189828aa89306340124a9d84f62a729f7d3ef0d5d46660c99198a88f193432884e8a54f4a9c1c54c8d80263232a22c56319dd50e625484a316911556a1c943c811f12a4252808f0aaa0ec2a21c6cd288317dc316543f88b6007c211543d894a129ca1dc5a9081550c625384a30296112ca1894398f5a1ef2a1bc7c10f2950d60a5844aa51712a4253928aa8671f042254c6584a23192a18c4a5094e038c206542f81e60092901d05718b943b6025838a811b4144046826302fa1b6214cc5b10531117e22f8423083e17ec901407780ee43b2a16c7330e8d50ae3cc94298e7a1d1aa13c6cf220d4fae05693eaa84b176c2ee857a905f0d4c2fc86ae8a8707dc035882e8a7b150c29e84e8a047408c1205423856a0ab474e5421855a38b2a0fc5ff087950762df829ea50713f4941541b82f64982a0cc5c10b7a1abaa0bc519047d16d62db85b50d5d505631490d6a29b192c1994cc3815a4532660ccc3198207aaa09c5f50be613a2a08c48f220d50260fe9408a81f04cc10785f922460c440b68d1d249d50361889180a81707f40359409a2ce033a322c54128110e5632486450d3a11542ee9345072a425a91fc6c1247d50262a39096a80f1b1c33c4c838bee0c4c901839f190550162ed8454a80716b41238d38a80317dc21e441b883611ca9ffc2e524014fd605693f4a6c34d8453b53fda1c606e20c2c117022a0d5489281eb030a46a29fdc21504ed4fe60fe8804a36f46dc17053f783fa2be29fac56f0b261d4413753eb8ae247149f5826ea7e7459c066421d806a0874831d06302154fc62dc841c8ffb15b440247638ffa16520dec559077106ee0de81bb0ec53f0e3be87790eca1db47e182c4a3d304fc6039065237e47a29f7c5430a7a425a9f6c133063d4fae3d48756a7d3013c60d518b8d86462c1ad53e795ce2b2c48d92f915ad4c2636093088b1b0ebc2b686b50ac611f431d858d10061ddc3d4845927cb07141f153e380520dfa47ac1f711e94e5e35d9396a65b1924996534385ee4d0a8cec57123394f860168c789c9b00ac72652df89f2349a956c603255946fe29191bea3f312a48fc51b181c64b7a1f6d1b107d910c62188424937748b44dd8b728b0b155c1dc45158a2a16129efc393180d4c9e9938b70a7bb2c9c4fe847b16494f6e2978b7282b3056438dc71b06b14ef602c93bca7b311fc2428b68a7af27d411189e0a53b014494e53d59d12091c75d53d39c3a091c740423380a208ca9e2ce15048e393a78bd3c504a6091478b4b3188862cc2993d3271371454e36091530b254f464b88a77088e29ca7cec4f300963e729e7cd750496358a9e6d3cd049e090c6cf53cd9b92091477b53cb9bd6091c6cc4df7a7963c6c1228df6a797094c1238d9e900b20148b653c9900a0d629e3ca6114960bc454153af840207d44e94805900a4eba9e2cd9b048e37c29e1c2451c313be612782451df14f066b182471ae947565f784ff00724752469c85b11a6110c46c511181c6444277ac02b00de3e5410f4d9d89e640726c7cef51b1e09441218d9c9b1f363c6e34ef5849e094c1228ef4a77f13cc27c84ff1fb14ef628e823ca7771474139823c9b1f091c6c753b98a1e091c9524da5848a4ee22ebc5ab0bad36366d282471b19) (ReplayFast.packedGroup 6 0xde40068c97167e3c843a680850f2e1b8c962838b01b63d1c01283b51e8610a47a0842509aa50642de91170c560b72623c12b07a60f3479f80d907aa3d1425f840307ce3cf41ee842720de0e2c1b4879905161d3c59f4c31804e01a41e9812b001a325c1ea8f45079a3cfc2c385a10b3a0fe42d18f4709da304c79e8f43185e3b8c89388350c064194357845b037930be2878049049a14d43f687f1207a1bd464480730572050c0a88f3306d20c52609c12b0b4201a41c283aa981350aca1692c520a22f1a5fcd0ef0a6d2fde2138424978f0f341e9812b27d62f1a59fc12b07a62cfa5e3cc7d1e412e5e1e9812b003208f459fcf2104ce31f2569c55908c20efa373d4330f29174e04883eb0775144609583d3007636a412292de882311840de412b95a610441e683a3074a04ac7508f591b5a3d5c8a08f5d029f18340be412b874a0e8c5698411029e3a9c6be8ea50256174c751412b95a6012c0138411186230bc1b784051d2a02142a98533285a50ac36c80c50186023462e812b0dce1ca20a7c3a507462b4c1c283cd07aa450401f814f1ee636cc7b78f6709ea11e47b080f3070613545cb414fa2820e8c5698385228e134427584d309aa4adc5fb8b3f194e2f1c7b48f770062012c21485a9029e09141278ee91e7245ec21c85110dda06dc89f8a1302863022288d0570f5a0e2c20583dd08a20ee20a7c429009600c41e692df0e661cec82b87ad01061bd41c7838b081e3264038851101ca053c06191f897ef0e94569836f0a1a2fe45fb8f6d1b6216a4a168c2d1e452fde23c8db90ba750ac2854479885214341b7860d0b522fdc003838f0f2a415c3c987e70fda1cc423c85d297f336bc0be8f650c1a3d7a569c41117f213b41d283991b563a7c7a791411eaa183412987470e721cd43f386df0a76158c5694bf987460e647a94bf78b52143427a84290c1a103c3d787ad0dbe20249694bc7874a36d259fc3a31ec517660a580e306e600bc02584290bb213241c787990e2e1bdc007810d012e01ba2ecc14b01c600bc0258429081e304c3da4411879a0f542ec8411002a036c00f838309a614142818b3f178e052c5fb82b517e92fde7ae8c691ee52cfe20880150706140c269801f0bb20f3459f8bc7978e3da259fc411002a17641c185030732141406d814b02022cfc50f8bf488232fe45fb84110bb204041d18399167e3da47b1814b01c62fd450f8c378cee2f4628285e6967f00bc59f8f5f17a23d3a609c7170dee0434604c09f00dd2fe65fb84110bb20f3487a8a43084e2fe25fbc4110bb20f547b38c091ec243d42138bf698132fdc21483991ea12f463a3837301c6012c299873301321b625cbd0f5084e2e5c5218bd097f30e8c1cc8f59172f2e5c7a64bf787460e647b78bd19ea22e5ea158c5c8f731ee439d44118bb2138426a8383002610441e68b97178f0e647a78f57077a50ac1ee92c4972f0e8c7b4441189aa0e0c00984e10b4a17641e683d5172e0e8c1cc8f6f1eb23d4c63483bd077e012c7b183dd08a2038c21492a708212e5e2ec8b3f829613b4017874704a61cec03a87150dea027c03980070219176608083cd07aa0e946d98dad07460e646da8dab1b6214342ec8505208a004c00a8a891b5e038c2148b3f0b4a138420783bd0f5e0f743c98388967f0f542298db28bb313e45c58db92286183439c87350fce1b7c96885d8951316e4521c45b0845272628085031e9522862fc940c8e17049438593428feb173c3344737a74e41ba2ccc6c70b324fba2b2c4d309c2179a299c2532565044660488a11a7e321c04289c90062044439d86fd07aa34cc05080c10e6a1b7c39b87f509f2290c2d681e306a2079c0ea81dd06a60d541a7828b0b0e16842b28d390cb2143c29983430c0e06dc18b8cc102da2642450cc87010a272401881110e761bf405080c106aa0d3c93d9402822334fc2d681e303ce07540ee8353069e228496f8d450486500c0888cc0939334fc60489c907aa34ca450c8a12285290e2a98c8693930d3c1a88197068619dc6a28d3f09ea2284604809f139200342d683a5148522861a883531141290e6d28bc6939334fc1e98c08914b138421148a1856a0ab46239207193d21ee25791c890df1ad4935432382f20c8a434c519086b09c411e41bf886a0e5a068c03b285d032e06581bf01a11c361a581250e1917360ea81e302d515862e685610cbd120635c817b09024a5a411c0ab24c5116625c91e108b1205640a8823050623a419e8961067e46e44de46858d0a0c9a411c27912f9205614289b88f7f1ad49d2476b89a213742f34767a70245123b0c307203d1d7611180a90ade20348d080ce8e230c3c377c5f90c691b762b786c125e648fa330d35b1485186e2978256853303a414c45b3a8463d2c1558ebe8ae313fc2798f8486330c1c90242c393920c1459f429589b6134c2a5425b89be13642a54227a0ca40ba112cc07237e4ab2045c5f905b90036006808b18fe2fe467692bf20a21ccc8a192df05560ab41538c3719e62e5c659400d81160d441a78bf90062003415582ad186e33cc6768227068619dc112422799da06dc112c3d519c1003600685ad18fe2fe4676905d2286430c39982250452088c43786d8844b2fe467691430e6631fc861905d0b5a0d4c43d86d9044a28ca006c35506a616b4045800d052a)))) (q (q (q (ReplayFast.packedGroup 6 0x31f4133917f1dc6255c08c40e587a604ac032800d192e0f547a283cd1e7e116c2e9900f01ca229430940e582560f4c1e68f3f07aa3d1464b800d00ca116c2e9900f00e236a40f5805701ca0efc1dc801307f601fc09a841e81cb0f4c095800d00ca01c46d48c97079a3cfc1ea8f4508b6174c0f5900f22e60e7c26d84e10ab21094603843321fe1abc13b80d70b460d9c1454071814201941e9812b001a325c1ea8f45079a3cfc03480711e82116c2e9900f07560f9c1dd83b90126138421881ea80e30f4c09580a11e8e039479e8c0902560f4c79083d3025602847a380e51e7a009c6488c95010a01c4a16804b06e6415c36c840918b9039609583d306e6101401380a11e8e32441e68f3f07ce3c8407580850aa63b8c1268049285a414404686d918fa0394135826914d215fc06291f880e30124126850f0aa602141b9802709da30b488287310e561bb43f682690e821b8c03880730a6e322407380c50e1503ae1139126814304ac1e9839d1e7a0dbc1d48da90096009c7a18065001a325c1ea8f45079a3cfc79085530b42028406080eb1dc6144c0cd845b22e6174c13b900f05162a247a584f506c23ccc63f86ed20ae1cbc83885a517ed066e09583d3073a3cf479080eb1dc6144c05080c10b420ea46d4804b004e3d0c7a08429071e1e643a786f718fa31fc133811999163cca075c3d302561684042839d1e7a0dbc1d48da90096009c7a18065001a325c1ea8f45079a3cfc075874d0f2e1ecc37a86e301b60464139819b08a2116c2308f41139210a4a1d419b8a3216841ce8f3d075236a40258f43033620d48fa801907760efc1ee84e1052a0e2ca008429084a3d020cdcc97001a168408c827304e20e7479e83a91b52012c7a1819b20b63ccc0a8824f00e5066e0f580930c262b4c14a90bb0115046628c9059047a0064030805d15a607ac231861322e60a54417862b011503ae28c80a101820f4c09585a100ca003464b83d51e8a0f3479f92bf167e2e5c190828b047a006c030805d03d6118c19e81948143154c042812b07a60e7479e836f075236a402580271e8632441ea8f45079a3cfc08c86ed0de2414482b808d0db21bec63e92bf01b602841338321032e03ac7718bc70a324164109838b180e04ec21485fd180a3d02075d31f20e209a413591c5085610a48fc87a5033603aa109c06507a604ac0068c9707aa3d141e68f3f0a32416c5cb8213047904661e9812b0b420e7479e83a91b52012c0138f4300ca003464b83d51e8a0f3479f807100de054479982451dc6416c08c82950c2607ac02e8868823304ac1e983a91b523d0c1ce8f3d0096009c03781511e6601c40a58e9d048a3b8c28c8143010a0dbc64b83d51e8a0f3479f862b0a221d3437e86e30142036c0cb811906c200440098315047a2b4c139882e8a2314641e9812b0b42325c1ea8f45079a3cfc59f8b9720b22b4c41783e92129084e02e81eb08c60652032c3d302563d0c1e9812b0a2214c4771806500b20eac109851102560f4c2988ee300b201941d580d907aa3d1425f8f3d1b52304c20183dd0036010c0e883cd1e7e414482b8b3f07160a2c82c842708520da416e8f410b7a301622d842484270f4c09583cd1e7e0f547a2851100322b4c2988ee300ca3cf402c8da91826036425f840307d2272439985c90a6204ac1e985111dc601646d4801b0086004406c83d51e8a12fc0e981cf001a325c0da83650426050c8a192570b66414c79949c9801a325c7a589c920c2445a298c3d3025603641ea8f45097e0f3479f85311e7a0e7c1ce83e71b523d0c7a38403004e13b42c38c2e8a630884288801907a604ac06c83d51e8a12fc0e981d1079a3cfc1c2851300ce0ea403c8f431e8e13b429890570fda255c7998369036a084a374c4030776161c22d8c311e8114c6838931f08520f746028f408a2304ac1e985111b520e7c79e85311dc601441d48f470a1a13b47a180d9188e0f741fc838d0f32415c37487ed12ae3ccc1b4828b04ce091c94f4c4782560f4c2988ee30a2236a41d48f47073e3cf47a180d907aa3d1425f800d192e0f3479f84030b0e16742d18c311e82116ca0c943f077530c6276842920e2415c3f6824723ad14c609583d301b2003464b83d51e8a0f3479f8531189a08f41fc85a309b643ec23083b88a6304ac1e985111b520e7c79e83a91e8e1434276836f1e8603641ea8f45097e0f3479f8267167e3c843a68749220a1e5c36f85a518620f742018587050214c430386171e66059c18f4c318a1a0e24213842919523d02288c3d3025603641ea8f45097e0f3479f8c3108060f741f38f3d0096311c00980150a223b8c6268b3f0e9a1e5c1c584271e8610a47a0845b25f631a2626cc730471144609583d3079a3cfc06c83d51e8a12fc20183e71e7a0f74034931f0f321cf42888040988f04ac1e983cd1e7e03641ea8f45097e30c420183e71e7a012c1f483dd004e074c623931f0f321bdc62680d91e8631fc7998369051531fe1249290989b088413b4c4782560f4c1e68f3f01b20f547a284bf1862100c1f38f3d00960f747718c47047208fc59f85090e9a1e5c1c64c4782560f4c1e68f3f01b20f547a284bf1862100c1f38f3d1dc6012c0e88c47189a31ce0e8823d051614841b482dc989b085409583d3079a3cfc1f38f3d00960dbc1f483dd004e) (ReplayFast.packedGroup 6 0x20f64488841109220e441f883d08fe353c3e4916c9123219c04f81f1113a22bc44b889108fe1b0c9d9489d8ada02ac41180cd113a472c37f486790c2219c42f856d01560ebc0fe933f22d93a7626c8017091a0e0c40f4e99860a502a74ac0bd0b064fea3d1c3af0f45354624291a682a707dc03581528d0b16842a542c58d0a0b120c9c1931aa139f626c84e70bcd39ae2be82769cc31afca044669980a18cc2fc83148ccf19a433d86668b330dd42cc4e558b064e2a729c2010ada34e2725c50f09e6091c29b4daf806e36ba292c5f50a4936d601b80e31b5f43541bf4dad8d724bbc1ad43ef83c20fbca004dab8d8a50226d2c4870dd514f61ba864f0ca614f26bec2ad250535661898342926707d40f981f11265354610b86550665353e0f981f1107d03260fa8485013e03226a2c47308da192424f4d3f86ea078405b80bb02e203440b64d398d864bda672c56323150dd61ba8ce49827035c6c74c058d9a4a4a5fbc7050efe0d6225ac6bd096923468148e3c919b42e47358fc9079a394a464d33b00e523160fc8b82917f415495d41998212066245dce95055a3a62456c2ff06162ba2446c7a90eee0ebc9f2917490cb1b3c260485785ce4dea3b8d3590ee1139617c86ea89af07640b6437ba36648521bcc6b928110dd61ba84d686ef1b0c2ca437586ea0ddc1bd885709ca0de41e688651c91215e1bb837b10ae34fc1e38e6f08523972432c4291c890de61ba837706f20dec69c44e587a60f14272485786ea0ddc1bd8fcb08523eea422c3c71f7513961bb837906f639542148e6089af22ec4628d451176211442b8c05119a0ddc9b686a506f20dec21c81e107ea076434e8473180a139426b88bf115a232446885df075e16342b1860d2011215e2498864908b22ec9b6837706f610e46a286a506f207841fa81d90d3a11cc446834b0246215c0f788bf115a23240bd83af17ee47e41ff80ab1089215e60988569a8b22ec1fe88c59826215c6a284471189351660288cc8ebb07dc035875c9a7f0ddc1bc837b1ff210a47f14d399f7e10a47dc4d37813e2082699c3af20d922361bb837b087e2232694c1f302f6068a68bc5f9249d341e0ef86ae99e717e416d4ced894e12942094ce586ea0de46594ce18686466424e4cb39ffa32cc7e083cd1c95335e79a82ad1f5532ce1e283d31cc532ae83d837e99531a743498630994f04cc188912a8463144c1184ca588ee33ea64fc0a9192707fc0664c9183fe486c25c4c878d7602ac2b6852f229131fe168823e98e707fc8a94c4d888644f2623c253278530c6a108e7c985f465c90a47a3a2ee1e8c3fb4c1386ee0dec604c135087130162fb936c97ef0ddc1bc85670ada0fd44564bc7817a40aa5cbcceb209203e40904b3f8622479a59dc56322a52cc61019226956b080c9b24459830211624e4cf8905623afa4cfd06b0371255e0c78094914b11dc2428a1490d3120c53c47b385f60ba452247a789fe453a3d2c5b90bcd1e5e76982ad1d491cae34985c68e231b1c31a470b934a2cc459d42278272089a37ec5b908451bee048855a8de31a9434b86348dd3176c2ee84e88b1f4454809457f8da21c421aac355016a024c0f545318a3e17dc1cb451180764c6a219c5f905c102ce3068f02815f02cc05783bc8863143c779440992060bc447f4145902a267a06ec14501ba4cf2202c4ff195509ae824906e84d304d4113c5f70875084e28c80e683370bd455a412ba2a2422a08cc5ed088a049c2b680ab07c61e9c21640eb8cbe43242c740e7826647d2072c60326a5028622d892080e30a3c905923923f901961e9812b079a3cfc0508f4700e236a41cf8f431e7a14340728f410852039c032838f0712001c1ee83b908a203ac3da840c81d704ac1e980711b520e7c79e80a11e8e14347a180e51e8210a4032838902321d3c5e3406582560f4c08c8ee301d601940068c97079a3cfc0cd809103d6004c0388da900ae1e643a780d7167e01fc0998238823303ac03283d30256003464b83cd1e7e066c04881eb002601c46d4839f1e7a3d0c0728f41085204620cdc0e702560f4c0388da9073e3cf47a180e51e8210a40508f470a1a0f3479f83bd07ba0e243cc873d03363b8c12392de833704ac1e980711b520e7c79e80a11e8e14347a180e51e8210a41e68f3f01ce0ef41ee83890f321d3c0068c9707f60fe41ea8f4515a62cfc145917f06ce43ea073c12b07a601c46d48f4301423d1c1cf8f3d01ca3d04214850d09b63c84073845103363b8c8bf826718fa1d343cb87b3071e001c206419b879a0f4c0958f3f01ce0edc1d985590aae138426980711b523d0c0508f4709da0e7c79e80e51e8211e47a584290a1a003464b83d51e8a41c482b80d70fda1ba44ab84bd091a3ccc35786210bbd039e1e683d302563cfc26d800d00ca01c46d48c9701d6015c1cf8f3d1e8603947a084290ba607ac07383bb0026066c7718119a0e2415408c419ba1fe04cc975411987a604ac006806500e236a464b80eb00ae02847a3839f1e7a14347a184ed12ae3ccc06b815f00fd039e09583d31e42136c0388da9073e3cf47a180e51e8210a40508f470a1a13b407340eb82560f4c0388da91e8602847a384ed073e3cf40728f41085214341ea8f45079a3cfc23180930c260eec26d8f2101cf0f741fc83fb07121e6482b874f0fda)) (q (ReplayFast.packedGroup 6 0x138c74882ab1106214c14c867e88f716ac6be4193842a00740118017032611ec08e8dfc88f7007410a82171c2200840958c650866048c0728101055611ec441829910a5064e010812b003a319427384d90326207431384e3177e139c26c85e7086607440ec8215042e039427380230cda19dc87a846f0982217c77382ab1d19207600e8023002e1d6408e87508ec70ab47734759842e085415a82ab1dd91d4610b82151d0d138e01180170239064e010812b18ca10cc0918215042e0394441885303260a6641c801d02560d8443e82e303f20d643bc90a5198621fc10a8629053205641298f128533110c1fb8884832700740958021042a085c63280e50c0e00c48a187330eb20f340c98299250a139c01182151e223c3c212845b050f0f5478c4193842e0192010c021050e064c00e8215042e384427384d915d20ab42f28e1c850f008400e8215042e139c26c8eeb15d20ab42f28f1e832704ac171802106c2229c0c992f106b223740fe8287109d064e0958361114e0b8c00e883904ce1e043bc87a9214a330c45a83fb07ee138c14540218326008223dc217042a38446fe847b1c3919fe10b82151dd63a4478f847b81c21f742d59298804311ec01044e387f222c223dc12b06c220e4133927a804304ac1b0831f003a085c10a84e300423bac6fb8165074a3a4423d8f0089c704ac00e8217042a38444248165074a37f49e2847b85564752010c12b06c220e4171801d0042138c10a847b077a0f349f58f0b112e2104129867f0f091c0e1e683d31df511ee09583611072099c1fc828a83270854143825b01ae21246fb83ff07f60a1c095836105c64e5c0c988430f021ea4458419382560d8400e88391146225c661875122a904ae0958193003a0854127847b1b1e4f341d183d31b2111ee1288193003a08541d48f1b074a0f4c77f4193803a085412782511ac60ea470c412b803a08547098ef702560e9403f412b803a085477b8e131b1e0e8c03fc3d31ddd007600e807f06c204ac41c826707fa0a2a095c3ff003b085410b889d01ca01fc1b082e31072007444d889f03260a1c45186c108f621544398875024e44f425d824d025511ee03f8361003a227c0c9828711461b0441c856f042a085c44e80e511360b8c09988a105c2229c2f584410a5e1d8c30e419380fe0d8400e889f042a085c44e80e511360b8c41c883f015207fc0c988a1114e1af42208927097609348634193913e20fc0ff88390152226c171885510ea1c0a00ec07f06c220e400e8215042e227407282e30326228440e847b015236ac73088da903b227410a821700fe0d8400e819302660b842f588a101ca0b8c126881d08f711ec425481d83fa11ec46d88b9103911ee45c8b648327085410b80e505c620e443983590f021c1c0c98837048a1e120c9c839032601ac3c241939096211c2218b64803b227403f836105c620e4143801d063e21cc219835902461dfc3f5819316ca216446c8159049a0dda0c9c215042e22740728287003a234c03f82e306c221cc1ac877f0fd620e41bb852700fe0b8c1b0801d10e60d643c087a9113a0c7c21981e103ca07440ec8215042e03941a98d331182139c01191a708ea218487a847b0326353e09083429a6708544248df707f622c641c83d5079a1bac8e288b0803b0a1c10a8217113a039400e84d909be005c450825b00fa0fec1cb83830755304e24392f480ff01fc44ec8390446222a03fc217042a33cc03f828704b6304a03fc217042a446c00b801d00fe363c26c8cf31139341e7708d8c82b307e40ac4c6586c20c5246fc5490bee4b8246bce13048e38fa0eec1dd1a0d10ce10b82150865233e0fe835c918f11f469943778ade0dda0abc6bf02ad06fe28f81be917b13cc6324077826201da0e5c2010395106e0c6841a916717cca0248af86ea099c41c9124915707d488e41578612055a0d4c1f9035117c625385f09153094c7ce488f9e920194712467f83fa1bfc38290a50efe203433f835c90f315bc4024873a762227c0fd88549087085c10a8af906b645940fc82e310e6223c42c4839907221e442188a904f2227a447c2ed2236223a454c83910f23a5442188b104f6212c0fe827d11b21b0c8b687810efe1c1c3f5917110e5210e43c827b1085227626f8684912b14bc2ca4891826a5002421c843113209e443c48439122231c42191650efe1fac3c087070d8a0804438917110f23a54455489184fa21e2443c6b927ed21d644f88550886226a436c0ab281121ae77b82471f65218601180170372267c08e485f918211ee431847b1179216e0fc83051a7121460fe8b82907321e41fe88389093085441ecc47278120e613c83ff09c63a5401083bd10720ce41a0883d109222f445588cf109b15b48664849a746123c3499242907b213445988a310ea225446f8887015607f435c82f926ce502c3c0885b0eee20f446b93a30d26504241ec63d08fa0ebc8c3483989c600841de8839109a22cc451886b015607f404f80cd23221bfc33f86b90f42237c1f18e9d075e235a41cc4e300420ef441e8e9d109221044288839107e15b42b1918c90932124430886d10be219e2b187fd83fa1ff2424c09f03e221242b680ab104621bc4544849916e469444b483d907a0cec4248867013e07c444e88b7115e120444b48499082214442491891071) (ReplayFast.packedGroup 6 0x21fc4518be70742311461f8c2b00a2144c44f8c3b007244cc91a489f87462f9a43fc8f10d424ccc04344cd91e21a8404393330736312c02d88a717ce10a41d08c3e87370ea4203805b0d321a9c316839b11a9101e02d82b51a8d0e6e34c805b0d4e18b444f88f1135a30045f6405b8736016c61993e91836091c27986a1010e19dc98684070a0a179c2dd8ca3099a2eaa1cdc05b18664fa460d887f080e091c279839b11d62e6c606814b27c62cee8588c2291d7091c27983d316762f6c6a1928d0296339c04f8db487372edc5fe8cdf19e2052c96f8f951845016e61993e91836091c87e8c5507362ff466d8cdf11d6134402d8cf119a24b7c5d18b5491d73154203839b11d6325a1cdc6a1010e30cc60d93e9048e13cc2658677261a43f420390d70a0a0e6c30385e70a6e16ec3f68c9d19462ecc82b8b5498ab30cc9f48c1b189b091c3d34c338d42021ca0a88f090ff1a840438677261a23c42038be710fe30ca5fcc6a1264a021a266cc1b099a132c0f284ab095e075c5f3816b103a48b45fc4c4580b24b6a611c02b0092091403948f1984223c466582b5186a1a8404386a70d32101c64781e50c6206dc07881df03d2075c6118cc091e330842038c8f0d42021c0f286a7095a12c42dd88f127d2088416f82a1003e19dc98784d30a0a0f0465b8cc7078a32ea478cc21080e323c28088eb8b761a842298086880f0aac20348b591de23ac22088f0880f0a3461086a1010e101c61a8be7282a228a203c8b5080d309e00891fa916b0ab43508087261a309c3508087261a357c94783d319ed101e20386a1010e4c3414688b49847079425584af03ae3112610c6a1010e3084611867705620a9c5f38c330a024c3a611c2b105663152610c2e30d4e308c34c8c210c62308c1538c4c98db00ec08f4c4d85c61a8404381e5095612bc0eb82b3196203c40db8c459376047c01d817098471a84986808698430acc6a34c038dca08fa5f9c2af226123760f481e503ae077c46e4bbf89964b3a5d9cc3f0556326a5aac42920e1229e25684af114642cc4538c448baf13f415685d6967712bc2568caf216634ba212c01f084926b61238c1a931709dc14548dd99822f2c0a48c4a91b7168488b414d829605345d848d98092207246ac4ab095e234e6368a769197285c5098441143523061109036917301e401248b78c6226ea45acc27055a2fca458c12724a5229e15a8d309147227c62a82ad1865227e15a82ab19611336024804b09991a8625884ad0d420ee444f489d9a060e6466f46ab8b5216ac66d9313192d1a8635586a1113a156a44fc89f18420f2c690489f87aa0f24601489da62e227467883d517f922761e783d11841226e18885f9114218d428c917f047a05bc813903091330a8c170489784a2093c9724893856a4e52446c2b51c19222e24186ea911325f42238aa8910b46fc6034883910626c422089ac9107110c5aa483b907604e421c487f8a0218a4635487da0ea466243ad3ed05c121ce24191a690e3390c1568e2290c70ad474d48618d6a158c93348578e8e00ac399873b0e6a40f437a86df19120ae442b485f8d82165242ec0a9107d1eae2b193c88e1307fc05486c10f561e8438487d30ff2033425c83d524cd21662428d3690af14dc5d98072803b00744384855813e30c2429c2c102d5213e28085e680bf018c02f484b8a8e150414c4849813e423a423c4e70371210e0c181b88cd315243344841a75a482a05dc0bb004920fe0ff90d8907710dc60385fb054100060008007021d20de1978342905711f42b6888c904f1ad42b192128a77120c59d4539807e2fa2261c53b098614e240ec02918451ba617c90bc86eb0dd437440d186ea03423b1c375288d1d661ba944883070dd40c1464586ea19121cac37507291d461ba9412830b0dd40c246ad86ea509233fc3751195197e1ba86ac8cbb0dd49d4457b86ea15ea058c375016115ce1ba91a889d30dd473244e786ea47b226cc375104d10ce1ba857287df0dd485f42c586ea425a09bc375026d0b061ba9032804b0dd4012429986ea13a20c9c47d0ada158c35a863b111a20ac32f412b8efa1de43b2876d0589008e4c58ae88043049c3628c4c803b0074095836100420ae40118317032639f419d8892832708545f686270c420b8c0c98e7d0682218a0c9c3210b5a065c1a1866d0d5e159c44c883903e60d64576877d0ef21d948528cc304de0724160828f10760fec43f402380420ae40958361062e008415c812b06c20b8c00e88390326008c3ac8c6510fa21740f983590efa1de43b290a5247a330c441887f050f17dc83c4023832604ac1b082e3003a0a1c0118215002e047c43e885d1d2237f474281f322860d64399878120a21c8c95f83d522410a1e0118017023e1d420c9c021025600741a082870eb2064a143c2b918ca080c1b082e30b5a20e4273802310fa222435c835b0efa1de43b290a5247a330c441887f04d2108c0c483ef0f61064e0958021057231941b0801d042e08543a881b7284e230444c81931dd60ab478f4193803a1d440db81ab0256008415c8c6502ba080c1a085ad1072085c10a87d10efa1de43b290a510ae330c0c987630cba343446a88b707de07aa0c9c01d042a0a1c70e4021804204ac0c983111115064e010812b003a085c10a8c6501ca10cc09181931dd6))) (q (q (ReplayFast.packedGroup 6 0x66a178c9dd13a20bc44e94d7d80c604d41cb4d6389a244d26afc2c1004a03b40b64d479bda404c4548fea8337017c57483070335350e2fb81409a6f07dc47c4d3392a24652698c1e103a605b2455c179115534be82d816a9a43111c5724ab392a20b8252ec55b0531194e4b7844314b9193e329864f109526064c08aad1565344652b863d1509343635d861c98bf0ccc3278c5e9a071a9434b863099ef193c1994ce78d3a339a678c7510c59339e2ad895099bf19548e34cdb8da220ba668c04f072d332e35590f4998f4d444dc426b84d64192660cc41024132f600f80be9977230411c4cb78cde19240de881e99631a7419682e0988319bc6204c2b98563aca657c6c70d41328e3f48666993b12ac11f4c9785a2079241dd075107521ee64b8b3c8bff21ec2ff8298819307140644c9b8556381264bc9a908862cca647c1451646110c5934c7f87f2449a62fc6530531163e917858e98ab390471b83c91c79312e3558c45896243d2620c67503c930fe9cd8eca9877380c70683c51c0930d610181b892a318042fe8298916b254445a4c338ab20792615c2ab1e75308e310862703c91c4e101871297fb1d6c07f44cb899606c40d58bfc9843148463f4c1b9a8a125a606c69d0d2618ba602ca6508822972273c4e720ee1252600c14b27c636bc3c780070dee20725fec14103ad2fe610187b0933f03c45a24789a7c218344cf878897e71d441f74bed87ea100a5f3c16702be075a5f0c18303ad2f6e07880248f4b14143d24bcb91d2246c08488f6978b13cc27c8e7e840b08140c381b8977f076c0f080fe976f1b1c162c2c50cf12ece04981d697631d642374bab89fa00d48ee4b9ba86e11225c8c7c1089118de04980910c6d22364468e82968b13341504b3b8ab20f02598c76308e126d632481948a7b0d4429e81e48f2f1e5c15a82ab1ed9062e0c7818b004926b631885f30541267e36f84c292c742bc8df48f186a604cc0eb4375862217e436387110c6215042a3837507de15f444d48eb8d96123426048dd841e04d40b648d5915e09da460c06100ba075a07ec0fd0b8a437245bc4ef20750f7e27f83de914f007c08e489d83e60bec90c4847856a475241fc3bd07761564237482f8bee18d2409c39f0879017e4cc8a3315d20bc451b404f809e017a408c04f23d5202e02788468b33013c2cc475b809e50721aac04f06a91c4e027899e8de7013c5984581809e1602357c04f12c5061602781848d57013ca0c45b5809e16d2353c04f20451a86027882e8d33013c6204637809e41aa2dfc04f1369145e027851689f7013c86d44e7809e18da266c04f0b7d132e02792248963013c80744af809e139a02bc04f00ad12b602788128957013c87d4479809e42ea1f7c04f07dd0876027906083d7013c83e41e9809e414a076c04f01d9079602786ae83af013c0f541bb84062d7c0b6416992e229cc2218a70829b1b3ca20404f83d2013a02dc22327d5013e027805a810f13bc23c404f874a013a02dccdf17f233dc355804f00d2016c3508699095612bc35384b1010e306c31684ef0c1a26ec2ea8b73169a202c03e86df205a2efc055883e810f0ea4027c087009e2f2c17181e503ae05c40b440878d4e013c171869917f218c40f281d702e2093c02d86a1010e12ac25784ad1376125c6a3819709fa053446a8c4b24ae001c10e414d8d4206dc043404f809e2f2c25584b1029a133426581bb1835132e27f805b095612c426582531c9a1cd436f875a899b016c25584b119be22741d18c1b0806094c72684f30b0e101e39a86df23ad05365e5805b0182053466f889d074622a460d414d979600ac0a6873b0f1a48d20a6c05b17dd013e0a6804f080e2f8437986070c52306c9f48e4b0e261fca203c1e50d3212ac25781d70d4e172427d816b137648b431684cd0b5616a420344cd8b920e8c26644fb89fa016c9748bc50b5213ec2ea88110e271cf402d8b9b22862f6a266cbb700721332027c14d009e1bce02d8ae909f7016c25584af05132b942208ae083bf13542a5404f8c0e016c027862900560e8c0ef81e90d564a0a0f4c05b23a9077e02d91d519ed05a602d84ab095e2b945708443114d013e303805b0d321a9c60d862d0996013c460802b254905360eb81e511ba04040b48bb103d2077c144814d19810a26015805b03d207940eb81df09f632dc14486f30e26330445b8cbd01c6043a45bc699095612bc35390fd116d0a260158c2318be3264129828889f7016c27f9111197a43f49898ccb09f6323a46ec1e903ca075c0ef8c3519821a8404381e50d3212ac25781d70d4e05c44dd930d0c6113ee27d8bf291ab054446e48a780b62622451c5a91859227e8be827d222d203e26e85e4899b016c5db880f17c1101e25784ad175642cc5e2439b972208c202dc4cd0736101c1ce805b187e0ad46884407913e228c20344cd913e13321cdc89f00b61a84043839b227e229a1cdc407113e0e6c451c05b0d3212ac25786a70c5a26ea1cdc89f0d42021c89f84070736227c45183a300b633dc15a8c3a914710a41c2805b18421a8425584af0d4e12c41be89bb07562d145b08c050a4e4c9c2b692f50dd6250c1418b22913f1a8404381e503ae0e6c99c816a880f1a8404384ab095a101c9858c4a90ff00ac59d9234899b1a8489f8086873713341cd805b11e2) (ReplayFast.packedGroup 6 0x46fc11d813d283d0e362b79156844f29045b28a36836b352c1514159854241d4113402180420d4c18a404d91760aac15a8f2480430c7c1cf8021180e0c52010c0d7073e00741d4802111660c542fc84550bba01346d7828a809b17e4292402181ae0e947a18f21075201345d0802102b23e5c40f80d707fa0a2c1338f2107523e5c2b2831505723d0c2888607074a30ec7a58ce1067226f467582731e8206d41558f571c96143c12387ed207a08b20dad1d527723b7a0acc5c901ae0e7c1718069191e05a40da888b0d7226dc4a38e9910da02a45a48aa507f22f1c1f493271846158c31c900e8043035c1d28f21075200847cb8cb28043013406b83a51e420e3401083f90ca2207a010c06905c6159406b8f430a220e7c790828b080600845e383e9077e308c8348f6b02b2158c8cf438d81ae0e7c1d28f21071a0fe43288cb295a73d9c1558ecc937b123c19c86698c4e16d4815438d8516100c5e383e915a6308a12bc34319be1262026c3150bf2035c7a18511073e0e941d482e300d24d3c7b086690c5a0a2c3588021137a4c9c647816903962e0c3be874508060f7405e827704420b2412b8a210b6614ac0df878720ae0e340269409129a42dc4a349bd80d20b8c06b802105163d0c28883150f2e0b2413b80bd080505664de8b2d02b22d9a292c4e90a493f9e5af82e09dd7091c74882ab1dd53dae76882ab1ed528fe7f38a3ea0a7250c4748445129540ee9ec8a1696132c249108b46a06f1d6474d495792ae0092819cb23165611140a245258a4a0fba815c657184540a60f08276a0470b2c19581d69dbf3c0476f90c31c293f9e00f8fe703ad403e64781cb1d9606d65ba90ab16cd06be0da81af03ad339e3ac84728a871aec2a14a338c6617dca2c87110f4900865708ae5159600844c449698d4a339a17acae905ea2ba451982f712d1403615193750d5d352e07a8d4a8d371aa434d86349e733ed41568f389fff1b3c36585e28ddf1b3c3774ffd863e0c543678f5d8bf218b271bc44315412346468897292db25ac172896e91a325b44ad43c3a05223447ae83c31c6d0bd618582f49d6f3ac41558f3892db25a44b6871f12f11ece17f87b2987f073c9964c3b987630fc1e683d31d6d149611b85249ff313cc8e1821a9e833d047fc83c5078e39fa7fccf411fb20f347274fe785c2063c6754fcb8aae0ee27e4c56316e93f0e51b911914813f0633685e6948731a42708a4293334e642dd80f981f203d44cc829e905f20bc0b44fbb8aae0efa526c8ad05d229327ced067210e48ca7cbc31506a60fdc3288f609f2b1b1c3174f77959626241828a3a87832a2422d801f0aca0f027b9c5e718674dd42da45578aae30ca7a6d38b1e99107e22d841e959b392c27992cc930f261c5664f6d995e0c527b2c66d1e913d8e3508c9c962f26742218b169ec34d3c36786331e923d7e3508314930b0be417f814485eb0bd44c24c75856a31d27aed0291c653d2e01c8f4a9eaf38440328eea9eab3c043818e149ea71a1c8d74f4f8d9e18b27a6c7cd03c92c063638cf08ca34e2c1de83bb0ca2308a543c6cf08050bce18582f3160125d6300917e863341bc050843e85870b0c4ba8a8714c50b0e18c82c29e9700c401a8e029e931a74349862c83bf13740ef4c1d94b644645394b9f983a2e7c57b82f302893d1650b8a130886258277dc5df24de3bea543c309150d3d0e00a91008e1f4ca43874f419f8a475474ecf5905563b221bac35306e922c622188b0913304cc44c4d3f83a634fa0c2c2030309258e2918962904f11f441343958c8a0e522e1c5c31d3906fe01c923480c7018c0df441b8c9a106a211c45b09a60efc00f84d5084512ae11084aa9e7f129c8fb46f983f21be279ec6bb22a9158635d85608feb1214984445f8d661fd207dc0fb08bd3cd630191e89e47080c9fe4ee7a4523b9c50b4f218026420a78cce8905563b8a52ec01d14b9268e0bc9216931b26344d18acf05fe29824c6c98d05f60be44b9498d931a0c145204e619cc227941808a049e230ee41dd84db1e1f006411e4acd94ee296c184897093630c1c18289b09593171496b9048932b265480b4a8b95162af45668acf194a2b2277dc5fb086d352e07c81d6983b4c844b84c0f981e0f3c1e88c1c981f352c1e98c0e973f0c14176899694cb007c0c78b9e93e7281417a89f2948b3b8488c8a65148a29445338053146d3bce6dd83d31b913bb61e68f969dcf12245ba4ee194962a145208a8300a6295a765c6b9235620026f4d00d1fce14cc6f44a5d88662972752cea31ada0f146bb4ea387a60f1c6f14ea189062cb274fc891026a0e840b845ff8bfe079274ec32d053d3a6e04983ba9d2b230411e4e8d8a8a0a62743c32d0d5d39f622e84949ccb16d48f14e6185f20c1c5744e25a796094c1228f1286b71afc1ad4e0da16a36ea702cfa704a6370a6dac221047612ae2d684aa9b5f0d4c2fc859908aa22cc33685dd086632ba29ec6cd0b36188c29e4885910a03926d5c75908d9363691b89d697c7076404a813684b309645f14a3f86a604dc01281d701f20b8251acdc504a63eb2329c65314c1289e53e897908862a124eec48513ad269e51a8a391482289c6528a3e930f22b44c382f90602269a4c3c98715d1274677782471f09261e1858307130d0566093815893330d440eb419b9332)) (q (ReplayFast.packedGroup 6 0x2b9c7258ad6a2cf0db41b78fb892a7254c4af491d923a2ba2715cdf5055a36ca6d8cdef055a36c2633ce77055a38aa120d2ab04812d4e25184a709522d4a064c0c919a9260603c8852923f14fc29183aa9053260463340c783fa459c063479d8f3a20a248ec91f088224724f2c9e515d1467e572848315d5465e36786349be3093c1288df0977f09dc5df88d4a3130ea40b7485789e6215a23bc47709062dba4c0c48513013a1e3498e86a30f11d440f4bdb842e2f6a42bc24d10ad1c860f887209e7f0d2c79f4e878d3e3a1a2c7c2e30b1d45d62b4856b0e5d45c605591d096632cc426a90f6a2cb0bcc25d51598b9a33428abc8e105b9334687183ab24b63342179c1fb05e51bce99585e902661bca526ca4d131106160c2828a917301ec45c4b73873a0fd250dca1b165635445b951558b06100a8a9c1ff26c509063728240a2a30eac1fb83969cb3396473c817d1ae5453e0559092a29322bc145507fa0fe05c2830c3a520c127964f2830912b944f66a5829ca26b01ac89e51278eca47f24c0c4891301424e0f8809f21254496857912704ed2ce659c9125140d44ce13882e0a26321243c04c058dd63012897cd61056a35e259cc47f09122ce2892c47d13fd4476107816aa22b0e646034b31a5ce06245984bed87322fb24a8c951062d44361958342a20b0d4c9385101a1ba137495e50fd836206ac02b5035859a0cb40f24b8986a20a7241bc34306a220da557cebb05563d1a1b1c3630dad20de0eb883703c92ab66ea82ad1b51258681a8960930311fc5c4497f93022ab44bf8982955b26045568aae90fb21f414f50fb8b9e064a878c4dd072d25fe220844712fd436e34a90e6997b40c434c8cbd023d43663678cf092a3254443a4b31a1ee4b9c26e8b30968f189c6194945968e251459287fd16d5435604f89de86630b2c166833103ba075a6c8c253048e3642869cdf9048a3c72630c253048e36824bbc3f712ed02ee1238d7a816f02dc05d45d797a613f410f8c610bad28ae141831e90eb21d418b49cd8ade15b4515441b8c2627320d6c1ad02d506ce20d829c835b06cc0d681d6914f004c4534ee39b52091477140b381663bfa198c1d7066206d2864ca1913fa23dc3fe8a08a0d304dc17043f1853a1d6c14f8d4b07e24dd281dd069172936366c68a72914b229481d50c784d2419418b443b826a10ec2ffc6950bfd42fe56586eb15c92c6e2978590952f2a5c9fa8b1aa177062423645ff8d3a1a942ff50b38bd20a84097816aa12f027c065486f8ada21ba81ad097143503e607c82a0936b0f1c1e99004936326c458f830b2165192e11d84ab0c9626d27cbc4d109b613749958d32936b08842d6823b047232ec2558019003626d2779d0d31ba60f546b449f794960b9453046618ec611ca178d3610cc22ba2176c2ed05e10926024850f049127ce4e9809f12050bb64f9830705da27da71ec1d71996024441f4dcf81e21aba5f8c1fd23592f8e26d8bf0939b0fac0eb482d8d7220b24e0c3d31b9d23be7798d6691c307845f148cfa17620be41783d107a63eba417ce41079e38f229ac1f111dd0bce0ff81f511c10bae17982ea896f27044e384411399019e0ed806688133e141298dba80bf017c2d083ab04fa46fa124d0f10a69017e02f82490b421b340b790e10c6a17dc2fa869b08110926124805f0d9a168437890eb0d420a145cf424980be1b342d086350bee17d434d828504fa3e046c7824921c205bc204c3ab1f2e013c101903084930ff436685a10c6a17dc200865307560fe44178385144e222c35c890b145e29b446793792339017e1fe90bf0b42432402f8249050a42c4836906b02de438413e840107f2435420491810c0240c47cb4409a78e0bc420489dd275e027c25b9035218d43563d892ad03da4f1c17889dd096e1f643828409013e431a02fc2851b1e234c956805ea19342fc1428986a18f324c92080a9145542fe14285a11f0242fc870906b20da363c4698bf92183275c52d90bd14e542fe2d08d8f27a142ee7c38f8307aa38ca85cccf3173d42d66e582b51afd1aae5388971088a29da20ec6ab083942ce4d8899c9b730acc1538db885eb3ccc1568f8885d70bac17a4a839506298417e8a40a163409c0cd4d138c22344a855c4ab1d29425e2228a12a12b352c150508f807e1a62841ca4714b60b9451d507f9afa0eaa81cc03f207141f633b849ea0db07540f18170a0d7074c89744098812243a51eca3d15d211045204f139e26359a830d14702dd3c4e1298e3e85130a245744d998a06445a124c2491e26366282ec58320b9092612582491bd53c4e12a82491e2538167028d2184a2348282ec0bd04ed40ae95681e1215e180416f4ecd9d9a4f3c12a82491c3131fe63f83aaa01f40bc1d542f393220bcc40a4f9787560fe41cb4f4192a20b6a792c02d00dd3b7e280854a9d9b38fc6b3824d1c250a966a582a49c9701ac0fb8c8697231e2c3068b90971f2e3c2228b809a43093c6f54a4d9a422ba24bbd127075525ae1818a7685d729344bb82eb12d529361818a4c9b5f3edc15a82ad1d6617a479d496d91be05a2417c6c7105d1ece3d9896c99c325c417d8a5a991f15bc3fa45118a8e14424dec5f9173d22ee33b87a48a23189430f85108a4b41948178437087214848fa451187de16d4427435f8f060d7a112c2250472) (q (ReplayFast.packedGroup 6 0x2c49b5825b1e4606ac90380d503ae05741958c57119d0cae0a183810656233a1c0d19f14810cae0b980751b71096e9b581dd06720cf41058143018211d40db816f23060b8c89e81731f8a42fa058c1dd067a016c105840104b646147918117022a06ac05888f104fe066c467405b81ae016a03bc15d1839016e03b820b07f6016c1c08633228241fc1d584d109ba147c1954381991e016e3539021073201dc105816b03ba3c8c23a812f02de0c4c17190e307f64dac1ff8401067209ec1a0829d197625d41c08a81168e20f46fb8ba715e20f342b18a8f15be016c55d4b478626181c0a191e914812a065a385e692eb01dc1ff816f05c60c4c0ee820b02d61a9c1cc936b025e0ce414e8f2308ea181c82291c9174e42fa353c077041605ac0ee8f2308ea04c40b7831305c6514c1fd936b07fe065c0a180c10756456441a83ed0a62137462090b30ed64efc85f879717162e9c2d98c011d4a374a03bc1dd188a0ffc1058a81213a01dc8a3902721c2134413d82830d4e066c6c788d30db501de0ee83ff04162a0484e902700ee20d41418d8f033625d2622c16f150307746228a80991f0774622c15d0416035460ec1ab03ad2a06105828322c125d64698c1c85b30b644ba919494c7141c67849a7851238920eec0d703b911ee006803908f616b20eec401041607740f189a70746298c0b8880f8c52203c8484a638b9a082c0f18171001a00e494a85ad028603040b98a630c0e11ee752847a94c70d4c1a78316934f035c4d3820b03ba078c0b885cd073200342d7926d181d269e10581dd03c605c42e6834f0756450488241dd81ae0772195c6330e22179a0eec1dd07fe0fec4d383a3041605c4099906b213a43840b784010d32004c1418c450a82151c200820b20d6438484e8171026601dc097816f0d32004c1418c4504f6505c2938a630c3e18941958f4d103d298e105840102e209ec1418a63279a04cc060817318ae323a531ca6313ba2a02622c1df052a066c62283bd1a8a125c1e149a787f60ffc0ee906b041605c4099909d21c205bc847869920fe0eac009828309b6137428f83bd188a351424b83c3033618cc388876a83bb07741d180d70506077410589a703b6423c8714ba79716094c50f49a7841603540eb813104f623c411c8317025e0774171840107fe0fec1cc89a7216641d489e91f91166468c4528f172181269e10581d7026209ec4788239062e04bc3d88401174e33442828ba10c4e30cc2f3832b0676353c4528f17134d33461718f490666472c660c475217d2e9e105908f018233041a18cf717a22e9a660c20b11e20c5c30381d7026209ec11c812f0f62050c20080c111661b1c6228ba7065618846a78fcb114a3c5c72c8a631dae0f342768ddf00da3c225d3cb8b143e14cc5104ac9a4be03ec604489981ca491c1cb432b8cee30cc706849c83bb0fec1ff807d04160a0c06a832b26d607741ce820b00fa09ec141832b26d610040ee862b1dc618a40b986230a82151c56486990026005c7a6920b20b2149c20080c10cb21914a0384751132298a564c14301823f1456589e91aa22b920eec1dd24b609a42fb87b10d322b2400984671fb2115433b881e83bb0eac5d3815d20621a640eb8531072e4e74009938709b60ef47ec8f650d8e07725d3c3ab02d6438c668812f00c6136c26e84df0a36311484a83b919823832195c07d041609ec2008317026623c40b580ef20621a64009920506560eac0ef829522fa478c1de8317240a463c8fd8ba72417127c40f4ba78182196444cc173174e175c466432b826646fc1cb84dd0a3e491c1958898a40b41945648884a3f7234c659509582ba4252752c049005935a67528d68a3f3127c33a833b20193746128824f1ba111a61f4809308d2077262bcc5705f20b9c57b51f796ca296a449c8931ef20aac76e417389fe05ca7e2c5b317163f1451051ed83be478a8f5c2531b1147a650f8b8b144213cc8794df181260ef251acdf1146911a623483be901f134440751e18c9211aa8d1c49f24a14256020865c992f09cc64b4ee39a963b8a7e2c04b00593c9615580649dff449c3eb402d9e4a00b48d14ee3a12a4dd45a24e0d86860a8466f4c8f9c1a0f4c6b388311c25298e54091a713a628a46478a629a2732cc8128d13119937361218efe97bb118c74d49b5936a0f347e245d7855a175a5d3cf571dc620c46e6447b974e11ec5ee4fd984ae207a7eacfd51c9e39fc1e78e789fab3f547ec83d120313f561ea83d31fa9353e9288d4ea3bb13f47d251cb86263d24a038342a03736dc1568dfa9f8728f47e14af195a21bac5785009a03a0ab47ba4f5ba0120ab47ad4f718fd63cf26fcd34d1bf13da680a82ad1ed13dbe80d82ad1edd2a064ed8a2f14c23dc45404f519ea20ab47f74f679ece0ab480851c994822e2c50f817d1441471e6fc82b51b0d47162b18a66a38704cc0b54f718ade457251fc353147d3b5e76b82ab1ee1196e2c4865aa3832a042b18a84a35f24342b18910816f078407f80b68a6b07bc29a406788e6019c6734a41946e469c520446788ce0eea8d6cf171d4720f41ea8df69d433b641e98e0a9ba73a441e98dfc935f01ac9f589ae9b9b3a8c6b24d699ba637341e68d689077301c41d4b899d422c9a212c425077d2d165c48b44a3572dd423e8b68a35339e41298d72a343) (ReplayFast.packedGroup 6 0x513c31386d68003305460c82b50fba1754399873b1cda1e6c38a87c301ba0e946ba814b104a000400580df01c238bc2108921084e11441d8844b1dea07fc8b843af805e0f241e68e78821f415c3d6838b075e102a014c0e30052052c214870f021d00be0178e67136a13e47cc8ffb074a37841cc873f00963f82017ce6707aa40042ec913f1ff6399c4da84f91d921fdc7fb83a51bc2052c01783991a863f84785836f0096267a3fbc3a51bc20e643fb45d99cce26d41d281431cce0f5480089b51a3237842ec914702c6057426884eb1a863c2c0d6c05d035a423a2ecce67136a378427c8ffb1d92009c0a183991a863f84785836f009617647fb899f9e5e021407e8ec91eb23a7407091bc8fef3fec2ec8fe08bab1ce43f3873b006a0ad42d491b10ba9079e94a899e80db079c03645358d961fda21ac6a51ef1017602e843488cf07d429a40938126119a351c6a31d0d245e1b8916691cf0804259896500b6454a44ed37322ad137e26f8f968fef192448b47c7838a335238ec0ab02f60ebc0d0871d0f421f1c1f186870fed21f67708441149229f40298a54908707bc0f881f311cd1c6e0fc871b11391fc61018842883f0ad47ed415194560e8c43e8edd1db61fc475a80691da605441cc841e9587095430b815121e51fc656184ed0fe12b0e1cc8ec494573afc76e83d31c1d262e02d8a2a90fb0e946c547f185c61f26129804b005613bc10d8fa502fa101c0fb87330d76354c901473f82a2093c27746d3854e38c20d9d07510fa46640d94647879a3b1a2bec57d0c8d195e88b82951e81190e369924280071fb43f890510dea098c00180728c7f093439f8c888c530cfc57542978c7e0a5c8f945bf9076108220fcd8b1dc63b1205bc5cd06260b8c20f8203167e0ce402d85c90c4e0d042df80b728a2514c79184750cae40a486585670806123c3e48629165a2de45818b1116ce2dbc361864327fd18a6314898b219a2c9232bc5cd0b8f016ca2540b780b648ec02d801d00f601e40c18203108617341a08339167e31dc3138313157e02dc6118275051502de02d801d0b6e159432b86a708ba02dc20145bf8b8e08842d6902f0406438c1d585bf0b6e2f423e4c7c9146e2b4456a85631bed2afe101801d00f601e40af81af1085262e6d6868719ca2c4a3e4c98b15e62b1c5778adf0f924bc24c5cdad0c7a2afc5628193158518a65b58aff16c601c458645cd840605b40b7841f0c6607843788b3f06820cf44c585c78ed643fa20fc41f0c52462220fd0b928a205bc82d831300b60a2c1018bfd167e0ce42e6913d0c46514c2a3801d16be40a434f84e90b8e0e8c097801d083e4252865c583205142e65fe8203167e452c85c8d03067a262e02d898aa173016c00e807b00f2060c101815f2476075a5fec05b1a620c4c5fe80bd05152ff610181db03ce460c02b805b003a01ec19c8b3f1a620c4c85c802503c20e84a00862b0a82151c05f827508f21d8c5fe50b9816a0a2a33fc947234e24b2257c01d095e19fa4d6c743135942ce3b5912ca13309444e8508b80b60c7a5d9cdcb055a369a32fc33105962ecc32f4331899a0cc2841c03120ff091c5664957842a352c83f8957036941fe10a8d4b05a62ecc01242a5847e1374152502793ae042451d4fd18ed633ac09d4fcd800a010c130826704793f16171888a9f2b1a9434e86950022005460e447b8d3a1a54255847a9ef31a541668b44921f0ebc8af90991e79243648888fd121a243c48290fb121117562d485d49e1343ac3788f628bff17fc21b47bb803e004c46a442d89f2350a08cd2bb23ae4b1462e81191931020e3dd81cd010610b2203c4f304a6101c3a34ee389e6094c02584ee9d4b17e47ca4e319c6201947bc4e75a3ae43bc64c4e63862e10fc706d04901c91cde95691bf0e6d36de1f383aa8c8f191c2ad41cb83960d7262bcc572105351613e917c9a87012412284ee858b136c26991e505892ff620e8bfc861315b41844cd1807605b2664c05b06290cc619880f8994b13542689348994741d4928920e91470dcc4514c8f9c962c62622c1b50546007c02a4c1d8d42350a333d0cb0ccd303e1d7915e9803328c3fd4b478d6a158c91947ab8ada1eaa184c0ab03ee0c249c88af1a7921e0438387a92272033245fc8bf18b9124e249811a951f0c3c01040ad8ade422c05691ce95034dcc16d85bb053129fe1b08020945f154c1314a15a172261a4bacd0326e11cae17f922a86ef4e0c1bb470b9f9a1c2c9ae8fd08e170f441e78e74896312c454446a7891e490a28fc1e5059a1d6a28dc34319be127207bd0f521ee03dc0b644ef80564a8a02ac055017d11ee168823a834307c404f81a087e70f1c780435186a20e0652b8a6d145e33ec53f4351a23229445148a59194a297a1a7c2531ad10cae34a872a84b711f49988a148417146c1f941dd8792398a057c05b08021c2a03ecd6500ca36da036c557015d016e02d81dd041606dc0369141181e0032036c07d00b641b402d85ad04420d3c10586a906a20d4c90388750c0e01b40a180c1074605cc23d406d80b60d4c1a785af24e6066c6628cc909de016c2d68bad02860304036420b80b6078c10580d702d502c6573856315d5016e1fd80b10802016c0ee827b068244dc4278625186502c603e81dd00b60e741d183ff0416030419e83410672)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x342444c06b14590e4e068839307fa2a921c9c39311161bac555848509770d044f04393955228b41808a8c81a303441f0828a81a32a9c55480d112fa12ec4be8393154a0f844898889247e1f643f587d7102e2aa4516852f01ba1a3468644bb861628b21c9c39307eb0fdc54d439387c2244c5548e4b1459034655480d10daa0fdc8838a9b08ea0f844898aa7145a3cf419e880310922782068caa506c22aa45538a2d0a5e0f8448981ff041a20e45468301124e2a8409a909d02da01a403c8c87153641e41c986a518120fd431b80d087eb04d421c8d3f07e90f8613d8c23189a016c4be830507fe2a9488c827b07c20ffc5528c2306ae016c18a80d7189a25f41828401154e110c550822507f62a6c72985271b1d0f8613d83e1237e308c2008c4d00b625f41828aa7118a1e043ed86c303f20ffc6038aa51c6e12ea1f0cc23080209ec626805b12fa0c1455388c50f021ea43ed86c303f20ffc55284bb0dd6110c23a8aa127be03946038f3520ca2a6c1c289210ada0f8463dc3ad0b2d31664db944d142d313613d8a2c989708040fc89b6988f311c4cb82e51311311e17d82ef156d31160f28649133d308e1418c228e4b1ad43924c4190162252619cae723262dda611c27b152929a61fb8a68982f47b4364842a982b19b40f2486390c605445fec2ab1c61218e15688628f73393401587b897f30b242e14bf392362b9c565882315ad2f9e5348a7514b6208c48349d193a242646e64be18486094478d48d797c221ac1e988d697c3090c1288e1907a63c6a06fcdfd048e382a006c00d01bd08c6006823097af00345f342a5801a0a92257c00d095d2afe0068abe8cbf003432f4957801a255a31bc00d0c6d2f3600690fc8bff00342ff4bc1801a3c225dec00d1889147e006851e866300341984bad801a408a258c00d096101de006807696df00348474b13801a325a578c00d22792bbe006903495ab003474a443b801a10ea568c00d19790fc600683f08837003420d4ac7801a373a20ec00d08392b160068e3c94fb00348554669801a19a2288c00d0a2129560068cca836b00340da4a49801a3eea521c00d1a9506be00681ae9457003480649b5801a3d322abc00d0aad267e0068fca92a700346194651801a194247ac00d1ec523060068d5e916f003462044cb801a132a44ac00d1939210e0068c229063003465d4825801a2fe2408c00d17e5202e00688c0809f003402747f7801a20423d8c00d1015166600685988eb700343ad4713801a1c4a357c00d0d5d16d600685b4868b00341a24699801a1a623d1c00d0f61145e006851689f7003427d44cd801a133202bc00d00ad12b600684ac88f3003423c43ef801a0fba10ec00d043907a600681e881db003407641e5801a07920ebc00d03ad1cfe13993bc8e1f003462546f3890e07d490a90a122b51aae15382b11d4d1aa615981508d372ba451d91a1123518fe009904e8bb300ec82145d5a2460c442fc86cf281e18c4377829b109d16be0fe856d01562bc4428436986d2058c18f45ad801a080c5f04551824e1b14221936e898f00347b9445386422ae2222c00d0cd2178a215c00d1cc9108e62e8c99088a4aea209c27322f90ec601f91ee875f2cb42b18b28871f11fc3d1436b8a1e18fa1a9c57922a9078e1018207062907563078150822310a41b5400d801a0e8c1d281e303aa0444836816b228216ba088c6a9001a0e640f1843d02220e8c1d285ad06a61a6c9578cc5175a09343554259908623d44a9400d801a0e3c12c8bcc871f003462685ac870f016c93d4259870e09641e9800c870f00342d084ff24fa16b491d80c110622f5a1b8c05b18c90d4e1a98c6486d74aa462c42318a2e18d20d6c5c51779047612688b682170d3463d8cb881bf0b3c65d40dd8d762252046c5bb08a5020627a85d50fb900be2118383002600545214029800200bc70580810732450474082ad1c5e20ec078803f228e00a4821811d0842135481d85d30de502061cc8e5b09f20e94040804b1ae902061cc8e5b1ce602341d683a5228e35d4269802b043e1ccc8289057071641c41c783dd098e0ef4710808127d60982046c427085239b487b84d5228d00be73983991cb60e946ba804b006a13e45e08e3f005e1e6437b873d103a037441e402f89f200041cc8e5b074a35d4025814b006a00bc046838b084e10a473684211c5e0aac0709288811b0e6472d85131c320e946ba804b178238fc01a83ad07ba0e1c9f5808d0e6603763ee821f1d020aac2828e2f070616ec00a90dc811b38841cc8e5b0a2638642648509098e41443d68261001602041de83bb09a6138422883830826004400a8e6d047e445487a402f8296012c01a836f09f2305460c92c3071e109c214842b1cda388421085531c5e0aac070821f1dea1ccc39d80ab011a1c548e881f10215000601783c5079a393c1d784f90aa20dc40008e0b007e45048a383a5073239cc74084d109aa35d472d802b00961cfc71f80dd0e6640f406f8e2f0b561cbc2898e191aea13e4739873f1c7e305c89f816302ba06b206fc0f10bd2437415c883d0462386206ec4f9043e00a615681b7208638ba000cc171ce600047409045074a004400a83991aea396c0a5804b09de2f046238e3f01ba39b401482ab220238ba06ec5050b722e8437e911508ba32741b584bd0ce2) (ReplayFast.packedGroup 6 0x415c3c381be843f107407e8be5043e0d1c5f59337173110766058143094e128c22587c10f1606fa20cc5b101d233b2108c4f106fd03f61088bfb01fa2e641cf8bff075230641fac3f51a290f3e20884bd03c903f61088bfb094e128c07e8bff1816052c22587c10f1620641ce8c1884230e941cc8b9917fe03f61c88c0a806f03f401b8211173100de1d28036842303f401b83a31832094c07e8037074630641088c1f09ea302c1cc860d17fe4aec82a83468723129c251814b0dce0d1a01bc0fd17f600dc07e8c1f079e304201cc3a9176900de07e821117f600e45f2803718160e4460c841907522e6220cc4a709464f840a592fe807303f460580fd0422129c251803917324f843c587c10cca112a01cc0fd042200e41c883a91831087e25484a725b903f607e821f19de00cc25d8d0b1a8208441c88c791aaa1e1c1d490570bf5087e108839907460e946858d551a82053c5ec40fd8422129c25180fd07320e8c1d2841d0876087c30684490f7a415c94583cd07aa106210fc4a9094e34245ea804b07161e6439e83cd07aa087a21dc4a9094e1c4c3ca8555087634222aac4a70946183494584490aaa33f2389c4a709461b843e0943d08921834695441d9a0234ec5e4942b2515106667c802f1a09087e10f87471a91087e01787471a3503f610884f50952129c20c83a9073a0f4c66e8bb5199e012c1c587990f2a1cf437087c1004e129c2518449287a184466c8cb5043e349c12282ad18c603f464a441988320f4c674441987a6084425384a308322ed41cf8ccf083a337220cc2110e8e129c251873b0f86106466e46f787320e746744665828644fa2fdc34717b112ee1ce84bb07a6355225dc21100660e44257c3d31a8111f61e98d2c887b34ac1d48bc288770e2c0258bd4883b18345cd928a8723129c25183908833183422443f5a0f64a2a1c8cb9118f108466ae821119ea0f4c61243478952129c876421184220e8c6ad4211842212a43a3873320ae4b141cc8d0e84232f7c61283a507a633d20c2c50d0952129c123805104362e8c1c84181972609cc23c40f7982e178a037c203067a0ce403786a7091e062434a86930d9e0fdc9d1846f209203dc04883bd09b6060408a8117095e136443a418180de06242478c3481ef01bc0c4848f0d4e1a4c23786cf067a0ff410181d711e22094098831701ee137426a81df16be1c4c8a3915080df080c0378135030206bc0eb84c10356438c34a881283030604037801d09aa0614270843a830b080c0ed806f026a17ec21e804f067a016c1fe801d030a01bc20c833d07fa016ca29807b229106060378203030206dc88190db09810606037813506720cf4a2988dd00f2204c1cf8c210bee398a038c3a502dd01be10881b706720cf402d83fd068211f436785d518ae01c4145818100de1e041ac92f103fa25220c0d18304e209d403d841d0eb62efa037c777067a0ff402d828b04ce08440db847d0b9a0d0419c85d518ae01c41a383f70c0e0fd425d84750966080c0a181af15e22afc09188c50f2e01345108b8b2042113c02587bd0f8a414437b87ff00de2c240fe84a9015616bc0e68b0d03022daa23ec05b068208441fe833d07ea06dc25d83390406244c23e82e3157e0fd4145827120ba02d44be83bb074a233223ec16d03c204cc578819b10c5084619e83fd0682016ca1383f70fe20fd4332821108fa2dac2b189448ccb2cb45bd894d05fa21ca108c05b06820ff419e83f507ee509c19c821116562c3c5b6866516ed08461a094270bc60cf42e790111f620bf4108497d986625f45958b0f16da2dec332cb4d0ac619923f8c3fd284e1fc24bec5cf26be21cc59647f1867a00743f889278406016c08a8117229201da3f8c91300f201ec3f84913a2c65142476c0110032260246bc2772895231609883f7097a018c9ce8d7d21a20792444cdf51dc63fba439cb790b5e2d3a3e8c85126f20f92321c03520c6087a2a8c1fd27e512ee05b85e2888b159422243f595962bac571891b01622fc2038cacb16462c94582807115ed0e4e46b89d084230d042f1864316562cb41d78acb0422173c1d490b11f6d0bfe09a88132139084659583af245d06661fb839d073e4562068c0d1072625f454682ff145903460cc89e101a20cf454a419987c2244c1088aa501a22a541c9897d0332222484b4199872625f41f08913090a07dc38287d9218a0662108c0d1152a0e4c4be83e1122608441fa84bb15560d0454689e102121a2c47584750e3a2a8a25dc3f507c2244c055839312fa0ff455386b50ac648cc401870723be28b20ccc285154d034606883f707fa2a6c25d8aa681a32a341c9897d07c2244c55281f706b21e043d487230efa1d7c3e880d110e60d0455540d195260d5c1c9897d01a20f84489883913c21544084819913462a8455184750bee0d0c32486c7280e07942e485db0bba1ab4476843315362a4455383e5070a301a3e8caa50672278419d8da5155512ee1f085af12250fc609a82030b5a334484e439387c203441c9944b154e28b414586d1041a0cfc19a8aab151a226c54983f115220a3c17385631e750e4e068854907fa2a941c98aab07c2244c0ff86b7090612e43ef878301a21b341428a951f8a18d42fc8a2d0fa22a421c9c3fd154a034441c8285152a0dd462b90bd097503461c98a95050a)) (q (ReplayFast.packedGroup 6 0x3aac70083d31d6517fe07e8d6289d3188407e85db0bba13a22fdc61f0aae00da2f8c43d216915567528b9e8a2719ac33881e489eb0b9c2f844f18622329c1d486ee89af08341898e9f19b513260e784d6898b08340998c6e8223143408844bb8c1a00d415a8bab254a1ce426487e724e908ce28982328963100c1de924d052912bea2c85b9268912ae8138970895318bc60684a78bf236d2252c6bf0aa1128e07e85e2892316740f2448b844a363a220c3eb00a910f615886a885bf083c47842c595d227b422089ea842f229478b81691bd103d675c8ebd07aa380a05fc43d0b760cec15180f50036007c14f904920ca0cfc8c786730cda085c16286a527760b7c05f83ed23c6166440740bf81ae29fc05f8bd6858b16ec19d82a3003e0a7c33b8b970ce619b410b86a1058a0efc40f447d81b20354521444987960f546f1443f92ce257c17e895c887b16ec19d82a3002a411221dc4ab047902fe28f8275051615dc05f4433803a10ca21cd045002a2e8220ec04f0a611066133883909d1042e0708642806700cc08540838066020a1fac0330cb50f0601990a2872300cc386434780664992149c0330e51087e0198726839b00cc0e6421180661a42104c0330fc906c601987e281fb19cc60a403d807a4112075d14b1a5d023e405823e811b04cc2d64039859236d201bc5010b6a0a62019c037043e03ac07e8039006612a425284a7011a10342058007098a32ac1c5408d8072087c07580fd006612a425387af0dc21e4c3c592e3071100de10f80eb006e06c4104808f097e08440468039188634941c883f50879087e01b81b10412023c25f8211007203f423e803901fa12bc046803901fa087c1e98c50843f0e7c01c80fd28620f4c5ec421188b6174c25840eb807203f41e98d0a811f0824047907d006d023e1048037264606c4248943907f211d407e803907ce0f4c0468039006e172434786890d02128c6288d0b07ea2dc40758b74811b00e407e808d011d081e0db849e836300e407e808f878e0f4c68f408d841202341fb84a709462d8404683e7006e4ae4103408d811a00dc95c81b1011e081ea2c90d6836300e407e839d07a603f401c80331a5a32b46aa841922760842047c0fd095212942538b5116a6123c103408d806e129c2518743011e4ae46918013011a0f9c1fb843f16c102361de84d30119023e01b87431a3a087c00985bb036243dc3018293011e50e4149c0370e8616ec68e81b127be43da104c03901fa0f4c1e88d4c8363129425384a324a206c41f383f70411087e68e83392085082621f8b7c836312a425284a720ca2d420c2c1b103ad023e1de8fff0aad00e60478cef01fa023c01c8209043e0a4c1fc8185094a128c5b48b7109223f220c2c08f030a03f2149d439043f03f401c808f041212a425283f707fa0d0467781c116ae158c5ac4209987208241fb83ff07fa12a4252821f141a283c67783d50ac6338c2468a10843f00dc254819d013e338c49f8677288a2502104d43907f200dc2518209144633bc1ea856319c619dc512420987f20fec01b84a3033a027c67189550cee51144ac42078952129c1ff83f71416027c49e41c1891e062410481b8811f00e40e0808f08ea0a4c23a8b5f006e0e641038505043d0a4e0e08b5f095212942538209037206241cc83f7248649745a8421f887250049b4420788ea03f434784a5094e128c5be8b5303120f541fc83fb03722dfc4a7820727f22cba047c039038200dc282821f208a0e6400980170526023c1d6834707ae0f041fb848f07750f0601b85c90d121a0425384a31702198c3ce83c087af17fca2c8bb88783129c2518b5307ae0fe42b18b7e868f19dc01b408f806e19dc01b84a9094a129c1a385df177216dc2ff92c9258e023a1a3c4a9094a129ca2c8347011e12521a3c03703121dac3304293806e411400a86fd09221e9210fc3a5179e0e6468283470f321cf43a383a31a91070614983a3073200dc1d285c92042087c07e81c10732129c25183c10f321f141a394351a010f061d18399285234241c88d3a83830e8c1cc8037074a172434484a50382128c5ea8bbb25161e643ca873d0f9e22f45d7836107822f3c24589fd07aa3b2a1e0c5050cee02341b0851a852703f41d18399006e14141d283c120420a4c20e8bd517764a2c046879917521cf4155914317b1107601b8505083a34ec680928b04a602343cc8ca10e7a4ac220ec03728620e4445d8cfc87830e8c1cc83a501fa4084149819d1a6a2f3c1c88d04852700dc2e4821f973a312461e8c4f09e62b0c3e4408f87ee2d4201cc0fd0072023c1cc839f176a1d1c37b408f87321ccc3cd808f19a60f9c10f87ad20a2320420e8293257e33ba149c0370642347464a8293052233b433b83c119b110761cc8184843f12a425284a315b62b641ff8919013e279c247818599de0f546714039806e00e48a08cce8073087c0c280390f321cf420e8cee80730d1c01c441d843e00e410f80370b4213e4693824f048a32d463185192121061610f8ce925161e6439e8cef030a1d1c5da418599d24a2c3cc873d09da00c40c28d2718c609449768cb4811f023c640421fa28200da07ec03701fa2f9410f914117f5087e10f8bff083a302c07e8be5006e129c251839d073e30645cc88190f161f0422486070bc60d0408d421f843e) (ReplayFast.packedGroup 6 0x10b623682df0cc601bc216847514b6241c926898707fa29d42d78a6888db0cf416f44458b5e29ba216c3ff0cc50b7e4ee8a7313ae11d41ff868b07fa0fdc483809f17cd0b064c3819b21c241ac16f41bb8d6e1f1c8da405580b60074160807900aa16b20d5ce11048e38ba0b8c04f040606e479181bb03b62afa08acef30229056e0358a72822f4f7c20141159ae627046f940e78a1e2062072c2531bc901de00e88ec809f0cf41018117022a0ce4027807701ca06140ad81310266039c41a84d1228d03960ed88af09b2137c4184077924e05940278115022e01dc26c84d1228e247a027c8c5036e080c00e81ab068205c40728549085a09a43d188912886013c3d285730122207a216c5490d9a0454101801d08da10b45ca91d3269e2952216c54907f21b3434f90eb02ba2b12072c1ab067206dc08a817124222314037801d085a0394469844508da13ec5ca869d0ab2193443a853f1b1d13ee87a85c109c213542de895109f6363a236cb312175111608b801d179a11145988daa81cb06ac19c81b7022a05c4908820301ca1e8c18b906b088a45e434e82fe885b06ac19c81b7022a05c49088117118a21ac101846d085a039418b909c885b045c08a88c510d606ac19c81b702e24844236842d068201bc00e8b3121ea119427084d50b7a25447a084fb0336363c522446d82ca0b6445d442d835606dc0b888c5068200740a1846d172a1564326853f085911160d581150406007431b87b082e323142d083f911a206ac0b883b9037a0eec26d84d30df6006431b9147104a39ea0b8c8d1118a168c19c8ac7022e007432e8341036e01bc101814311ba05c4222881f073221cc751866290e73c5c5208f671ea219947158873186123761d2881e91a31674462c05b022a045c037828b115e0d4c13b48bb83360312216c5e31c4a0bc46f79017085a3c5244fd20d230122261d59315077921ce01392a1111121c65b88b4925f22c9a2c7d22f0b1e0312435c57911a921a60178d96854306d415044418c5e335a069c0d3088100360ec800c846317d411848578a0a4da240dc95701f1206602488569027057c84a458b983a07921fac58b07e91c7623f871c901718bc17a480797c221aa38dc2fb0e351fc61718a1488d3155c23442d982660b6203bc16300ed1f9e5a282d506591f965e68c268fc7053c12882431d1d0aa60a88e310552218a3e7c48922611f3610a84dd047e13842dd8d32863b016c18e47c38c5e21c23d7c01d08260cca3cece7f00523f523cdcf5310091e56276836a8907120c885475b8d6e4eaa39cc33d11a1096e12d8a1c8523464406581c5014e029401583292492098414891f08e533e3c3068f92874f05bc1d386328e4f0c7c18b820f23851c962b187248e27259c17d8a048e1b19b43398895162610ea37ec11b206203c42ec8807220205c237bd38915a114fe29f8e8c806f166c01b46e78d9a2a1a207c5a90852103a36dc15d02c6075a01ac035029d15de7a583a5204115d62bc85750aee3c3c9c546d39afe1aa615585431b4d1a469e880c48d1f18f4904465789ba135411e8ab28bdb05e490442a5859201e40b3823904e22f5c20982a48b4f16d45e8454f86222a3a2a1c5bb017e179a299c147227606fa271c133214d12c610684c51a622662209c07900f6062a1e7c591210e425a1e1c11b124a053a195c8e712662802109ca330755048e073912a818b020c6e183a51f01020e0418fa707463e02041ccbf1f52048c2c585891f020e647c58e3b004e1434025836f09da1d1c299817d1dc61ccc06180c520ae31742f681270106206c10490030a9e169a091cf810732101c7c5406180c2048ca0b420791d226e40a292f91355048e09f82130246081c1e180610a4e45f413383e115ce262448d8a3b15c2150c574420780c23512091c0611a8a081c030905b0a3208fc16b924f0a32018411f813f22fa099c10983c302460f845708ae513122b9c51d891b0d82110c89a420787460184a0b80610826140403082070c4a227a103c2d70a32085401b855711c2081c1d48040840f1464030823f22fa09cc82d821504fa081c76f86250bf6238401f9024840f018428c917d04fa416c109823f05a60b5c1e781df0c620cac29c905b0a32018411f82d722fa09f41e781df249e135410a827307de081c46743cfa0b64a3c812928f0962416c03082130a3208fc09f86db22fa0b5c13988cf0a8e26ec1fb83ce8963018428c917d04f609f4947823f05a60b5c139905b042a195c14c83ef249e100c1d98495119d0f0e28c8061047e0b4c8be905b04e603dc1e1886281ef146410a851101ed0f0e28c80e7174a45f413e851904f6505c08d805d030a44fc27188a7026e00fc82d813f04f21a3c92683f70962261c1e1468f807e1a3c0b48985119d1a3e7c0898d130a47da0c2c1ab03091a263e68e9b0776161437d81d68d03027c9314671856a10f4285466b96b6330c55845558aaa261a0dacbad036919960009018865b079419686ae8cc721a453946619e2e45ec51a465b9af2094c74046439eda0c7a317c2b30da50f7e1ef8150886f0e7421b45bf8c1a0004917450b8a160e946e5450b829e0e8c1cc8fb51f263eac025814b04a631c440e8e310dda415c28585bf1f45053e75986431afe13e431783a307323ac47568eaf029e1f22321c3a50c5f))) (q (q (ReplayFast.packedGroup 6 0x53c4c28a72820f46cc51d4103852607bc1ab8033028a0cf4179833500a6046c08189f9067e287431e848282070b9c0298357028a040c3148107067e2c0a083c357028a04241748c65029d040e3608607090e48543eb87d30faa1f7c38c876d213e1fa4173830502f218f438f911f20be1bcc9258fd721d2220455b810702064a1c1c88809014e071a182cac115ea0424174812502a6294a173c30f04d50a4e19e803312360a4c187886b130a241a149c91b06ae051449182e918ca21aa0f7c33d03dd088e4158803246507be19f83570066051402981ef1796088c35a829307ee28242b680ab0ac6275c84691de8527014c1ab8033028a0cfc0f782230d6a2f2c084805307ee2b5c058856d229d088e50e810915d507be019811b067e0d840a781ef15d6261453c41ef86c200cc08d814f03de27a44c289d683df014c019833f06ae05140f7822312360cd4236422386ae00cc0a283610236053c4c282e906ae00cc0a28053120e291c0f7833504f2294c39b80d1069205e4538856f0152049c10f82930eaa1dbc40688dd249100ce02980330da20cd419f8279067a275c4fc80d1143a27a431e856f0d6a135c509889b27ae13d44fa403380a6088c19a833f04f22c444a6817901a202a40f88a790da2135c44d8b67160604b4019422380a61ad419a827901a2088c1738b0b1252294c0ff837a85cf088c1738a730e3e28ea173c27901a2014c11182e7015207c431e81790ade1ad436883050e3e135c5b0889b1e7e2bf2182c1f100a61ad41bd8ae485cf251c38f891a8447014c13c80d10ade0cd435a86590baa320c1828923120e246c494894304460b9c9ab430580a609e48dc80d080a70c144a4835d143229d4573828f00a60d7c2728b79097217546418aff16c60b9c1978769270a19ea25cc4e516f219f4147435f851e29d4573835d06bd014e1478053067e12e2029cb7709ca2de461985e306ba2864573828f14ea0c04182894900a60c3404f8e4280a72b9c1478aff00a619ea272c33f051d0d7e663811b130a14fa147c30512920d7450c81f116522b9c53a82f906b21e04391828f13721adc5bc84e5041e0d7a272c35d14322dc42428b2916e229d42728ae68d6f0c1453a8b290d6e25241ae8a1903e22b9c17c8761a2620d6235bc35d0912286233ecb71060a25241ae8a19185e19ee19a8b0c89730d7461985e30236331c0a8435f86ba28641828949221223ac23a941b16d50d7633d8761060a252433e89b900de2dc40ff835f08ea1adc25c87df0f06013c101835706ba2ddc59f8c5710010d7618289490cfa26e40378b7103fe0d7c23a86b709721f7c3c1835c8cfb0cf459483050cf90d7e1af8761867a2ca21afc34100de2dc4027835f156a2daa1afcb79060a25240ff924506be1f7a33ec28f14e90d763b08a74860b0a0c594835d060a0ffc33e435d91c22b9c02d835c91c323841418b2891c328641ff90bd16e11dc608d8cc7029d0d764c28a74860b2ca402d89b905f62b9a147c305051e28641ae867d96e2222c33dc34116f10d761478a1912920c140fe834116f21ae41ae87810e0e19ec1fb8b4a851f252404f828e8cf701ac0fe9066851f0c144a481fd17ee252403580ca825705e417d81f3024a0a3c095835d0cf619f43b885ec91bb08841468cf28feb013c87c43e38b42149c59483e3125a0f842b7805b028a0ffc59381fb260e1fd45c488c5868227f21f1c5a107c616842938b27118a2ca41a088d193fa121404f91450faa1f6484f87051926071493043e39652149c1fb8b150ada02ac468834113fa027c0f880cd0dfe1e841f18c0f075a2c9461f88ea91a302ac594856d165a0ebc35a858d208e424c592880313fa1a9c3d4869325b123165938b29075e2e243b348bb8cf61a1c2ca487d81fa0d0a0f3caef03cd0de6054837890e7013c82145398a72013c81c44df85e2137c0a8459f91e6242c243891088cf44a41de40378b3e00da179c46705e634da435c11b1796053a431c27901a121560278ab49067013c7914825809e514a40cc20f24b5205637589da8b3709c4478808e825f04bc07f442b8b3610aa27dc6d109f51fde0ed81d31a621fda3f2c04f18d9173602785cc8f8f013ca2840b7809e02da3d8c2d924d11c9601d87e525d50f060bc863d07811bee53b887d1479197673b83d31fa50f7e287850d1e0d0e6e30b8f88854b0a941d4901c854b0a947db852704a21972152c3a9203a0a9478f83a5073e3fd453f8fdd202e091c0a1816507be054471881bf07361e1c15c905720ea2d5480542a5803a4bb41d28fdd14fe050c15283df1c6119762c785c18c6629da2dec4f91b39096e998825a8b5b0614613424f84a2093c6ba4029805239fa2b9c0f12446013c08f453f86c2053a197c489109106561398a7c82431284457910902660ea4a2890e30242099c1f0827705921c2c45288cb205a2154144418184fa0e746038d9904e60ea418f82d104f6146402e905b11e205ac0c080ef068622dc08f910901de04040ba82e3002606543248b130d621c2c465902d013e20cc9c78b26830309f413981810676337c0c7832f08f20c5c6cc8b130dae0fdc25e83bb103d060616485c303024162159c2c90b860602154c86305660aa227dc7510c69137e813881488db27a45608aeb013e1c92216c2df068210b2222c3f70889) (ReplayFast.packedGroup 6 0x4ee0b0803b02ca007431b83eb118103de08d84de8117279421f83030e2500de2d0803723d9010600c801325d500de2d0803700670a0c019403780821894280828b006e0d0409d403781ee159c020828b07fe00dc4b2808b0302149c5cf87711a720f0a09dc3fb098d03de30f86250b6a03f4427408b8302187c02085410a02150c09d4083817a2dca020c0830a8203dc0c0827b0c3e189401b83a90746061c16d889d01160174139804103a22dcc89f84c10805061e280854281ef099c41c861f0c4a060428085fb0aae09cc540408384ce20e401b850104f603dc327821d0832160c8728187023609e401b8b9f0752020a07bc3a9034a09cc07b41a584f2140430f8267107215040d2827b006e41742a181c304ee10642dc83430fe2020c5d284370995070e13388390a8209d428840838302149c0a780c500c2052c1034037806e19cc3368517010610ac76f40378106007401b40838386013c00e81810c3e0ea483581c9043a020c68e91950396046413b41cb80b615240e541c98a92016c0e481cb8516016c01941c9830215042a4861f075243840e1804f00b6140413c84190b76071e34f801d051606949c641c3830246220d2c5db08320fba0c0c5a1101d056e2d0829482ab220c5ae4153a68e26ea01bc5011ac62ee401b854a824b254c2ef412183fa07cc47d4117815615b484d9176819736041558da8812b116c544801f077501861d188ee8047008c19f80610a8e0c7a030c061067e0e1a030c023194a0cfc28184d509a6146410a834110961514845831f062e0b4413988b722120174030863f003e004c88483a921c6100c08b8095076a109409040618a32416c10a884b063e09cc02e8317046a0b44030816303010186425908b08060ea4020802501b6212c18f908b05c6149c5b99079077e0d140f6805314360f8c385835b218234e481688cb05121e042b4809f0dd2013438388c30195008e19d84d500464cac0308659024a140c8ea8f331f120ea42eb412586761354011932b00c2140c1a082f50f86046483790f707a60e747c88fa11e7614cc0624119a062505a011c0610a06146408c8125047e09cc01181530551008e08c827304f61464092823f00c20cfc281802302a70b540a940238a8a085426a84d3109641bc1d48527018a05bc01183f727cd049608c80610a0609cc0928153916e233a092c119042a1354269884b046a006403085192226181428184d30a4a31a4812411980c2151410a84d509a6212c19f833b22fa416439b801b05460aa4145805b07fe040e01180c480c30cfc19d83410b420ea426a84d3042a212c4c3819b058205bc080932b00c2444c23a810315d229049cb83071cc22af44558ace820711d40818a7705f22caa081c301272e0bf45418a511156274a030c4d509a6085416e919500c2212c4c3409d80c20b72001c0030682040a001c033164e251c0018b0b16ea221c3bd87e90ef21db43c08707020607f40298ae5013a080c027811915fa1a3c0ba81b908ea1efa08cd12302660c4414687f5249201a492c409d936e2b940198b27128e000c5858b751186181c02988870efe1fac3bd87e90ef21db43c087070efa1edc31e86c303fa209c2b188610f7e164441688050ba2172c34685690ad645d414884cf0e621cb437687bd0fda02741e580990dc21e4c3a7826106520c940e281c3055e495406791df0df20464217410380a6251c01980031616285c04f8ae5164e45bc3bc876d0f021c8c3be876502f2251c0fe801d104606940cf8b4908ea04244db810316ea054c0928afc82a745bc3bc876d15ca1e04391817903fa067c08489b7020a1c1c4619123051a0c9c19186410195049636382e50bda4e1431c8b610cf217dc35680fc820705e4925868f051a040a065c6c324c639a406580a5014e098401591f08207448c57e4003800600cc5938ae505f6040c092812700a61b0c4a3814303961df438c8a7302a6042419c8a16824b000c5b093df00a600cc59386c3128e050c0e587810f52181c4388b490ffa02ac43683e509da3a6445f410380062bf40928033164e251c5728339142e056c38d40838c9e43aa001c0530066251c19c8a17164e07f48b687810e0e425c4db8947003a00cc029800301a2040c0558b49050e2d8459381fd0672285c572916d0efa1d943af808315fa0b9491e822120b9040e593805306721a0450b40c3813e4642041c06915ca26dc461860706ea448c1888b75051a05bc539810105f2020c15b821904a6113c2e5915d22ea1ef2001c339142e0c84593894703fa181c2b78ae51e5245b41bb87810ef213b438390a500061e141b5880c800707f41bb84ed015215bc36182e5243a50245768553049a08ac11480030a6d00ce14981ef06ae00cc0a2833d00a6040c0e380c313d2284c7a28127247e1f5c38c89d700d61caa061c03303de0cf41ab814505e60a4c08181c700a6046c061810915c2110c91f86c1204e46cc43140c380a61b041ab814501860b8c18788b115f629c43ae886281870d5c0a2814f0186110c0b4898515c1030e0a78357028a181c91f87d70fa61f543ec8719214a427c38280c323be28ec53882e9024e055413c80d10ade0e3436e87951019030e0e281c902aa030c0cf41c782360d5c0e3814482070cf4019811b03de0d5c0a28103038f285c572810906c2)) (q (ReplayFast.packedGroup 6 0xa0c02d80af130e0d0414183ff00b606241e186eb08ea0502057c06d00b60d0414183ff01ae036413d80370e22046c36385f90bee2e7c32580c5029e06241e181690dd63d140ce8ecc80db016c0368283130e01b417186c7015e17e431840af80b601b41418b9e8127444c318406d87f6024c06a828300b60d0419d80af0dd6080409c86c7024a33242fc8c450aae01b49c580130032323414180d71992100406c827b0cbe14545d38aca8273035405782832116049602d86eb050605f2057c0930506001c02d84750942444c62286930c86233a049c283027a332484585f906761b1c06a8007103e0494375827b05060ffc06b805b068222dc049820112ca159c1a793070272221405742018506016c1ff8965080229d416f90c50dd61f545288a3713a625bc84f89a281ab0d041ff828300b6062484586c718b2046c141908b199217e40a8800701aa036461d855703ba075c1658201112616cc1e991fe84030ffc57241dd88d237c20c4c11b18b2053a0bec3410785055617d90bc8283001c467413d800e409209cc0071965049600391868183158c5a140ad8d1a0372049c0d901aa100423e8bad1455005e1298e7e802b47ac76c4007802e00541d1805b0c660a0c05683a3002a001c04980c10c660a0c17183fb01ae04e46fb822101b2035431982e307fe016c13d800d08f6075c31686b1027a02bc43d81250b26200c3fc87db214a2a5c3ad81fb162e330c4bd4125815e016c2b68b17024904f609e83ff00b605040aa93c903f208044e341558ada15bc54f414180b610044e58b8508862e3209ec17507fe016c200888b027a2dfc558866b16b6270c093875703f233fa09ec3ff024a462a09cc3fb07fe016c2008a750ca6289c21686eb12e60ba453640c1802a0e8c00b8633269e3d246578370802f005c53b80c102a9024e00383ff00b6024c9e88093000e00541d183ff00b61004319934f1e9229d409c85630282289a09cc015074618cc7a4934f0732016c88a9401027a04e42c586d1062905561ff805b1376001a0a9c4b7170e2e3a0a0c05b0506190a056d1150629024e13d83a3002a05047a4934f0c66036406a8283015a001c1cc83fb07fe035c02d8643048e094c0a980931bea368432d800d079a075c5ee8de48127024c0eb800d107a366c6c983cd010e21a46ca4093812605541e6817d010e376c5ee8de682fb37645ee8dd682ab35ac0438d6e8127024c96591a9079a377a0a9c25307920f546bc93c11ada35ac043800d1ade024c0eb4141850602b41238251000e0fec1ff805b080203044df90850a5e24bc5c1877904f642944bf8cc302a9030614183a301ae445418e827b091502b600b80c1015a100402940ad874600547a4934f0c660a0c1fd83ff00b6158c01483d5079a05040a986c100b609ec3218a99015a2c820a9c64316790506171828307f60ffc02d86eb024a216c32189c6824b15b42b78a9c81830a0c00383fb0746422c14183ff01ae016c2008d8f034a09ec110822512fe26fc842856f079a24bc42d82871a71005e00383a307fe035c02d8607002e09ec092401787fe0a0c30380070732005a003c3a301ae0504303800713163812003c0150746035c1cc80c1000e37ac80a8fe900964772003c01501ae050430380071bde183c4c580c4800f0e8c1cc80150282054c30380c1005605f49db88a9276a3fb478280070c1e0314141831d1cae0ae41648fbd00c905f61cc80150282181c4c580c50c1e0c0c7718fec82a7181c4c5858e82830e641d180d70282404c6f6817d1fd505061d1801502a63d249a78283028203141ff80d700b610040c48e2514ea190c8e09119238906260a980150746050400a83a304f6031423d845501b20034141839907f60ffc06b805b0182332416481890236095c3cb919f1bd1062606a80d903ae06bc854818503b9054e14180150746050484580c48283035c1718d210b8104964dd848b27a1005600a834104f60a0c282839907f60e8c1ff80d700b610040608677017e19cc3368953208a1794008801308761fc4092865118ca301c2358216824b03145198d8f02d1005e02d8152802b09ec141805b07fe00544b2850507320fec1d180d70802030400b8ee7093e37a40a082130249050631384c6824b0a0c1d183ff01ae016c2008a3514ea289c1738652802f09ec141850507f60ffc20086d702490056141850507f60ffc20080150dae09ec09240158f4a411400b80150022036406a850507320fec1ff805b07ae062496581d71f2a0504200827b0672131c3138fd08313411400a80d922820e641fd83a307fe035c06081b9040a42a40c48ceb04820c8c6f48477060a2b92191cf6b1a8d09068a09045002a08146758505002e0e641eb801107462d7c1fd83ff01ae016c200827b02d2131c2f385650ed6189c32b82411b1d0c161ea83c91936389a0eec3ff01ae03046f4919f1ed60f540ee43018dde17e401b924e85eb0d3c179c0011d250ba60fc87aa85cf158c3cd417f8aa605fa172c76317610b6e4399310858300fc69142af807e21ca14ac69327190a4e0278d588523188c1b0853d0b320d0a143c98327d626c2127c011208908568208c7c813b027416d41cb818a49fc2c7860f0cb907267938e1f07a63caa03fce1300fe3bda0e1c2b1054e3aa20d2c24f1e25061e7bb898519c1) (q (ReplayFast.packedGroup 6 0x7ba27dc01d09f5000e00380028b3f001c6454599800e167a2c9c00710d5163e00e8b008b17001c37b457b803a298a2b9c01d0cad15ae00386e68657001c1954569800e4d52209c01d0825081e00382068a97001c5f9408d803a02322a2c0070d350966003825886a7001c1a9418b803a062a2a1c007121914fe003867e8a7b00748344517803a204a28ac01d176d1446003891c8a07007451f4501800e46ba27ec00722c913d60038bec89d3001c86444e5803a254226fc00715a1133e00389f28997001c48a44c7803a317a25cc00720a512de00e9036894f001c7a14481803a25a223ec01d118111de00388b488db00746784469803a204222ec0071795116600e884a88ab00744294443800e24ca21fc01d0ec510de00e8758885f00743224395803a0e52215c01d0ea1109600388e48807001c9c44401803a15ea1f7c01d07dd04de00e813687ff001c47443fb800e246a012c01d00490fc600388fe87d7001c47943e1800e240a1ebc00712010a6600e82988793001c48243b5800e24aa1d3c00712750e4600388f6871b001c4834387800e248a1bdc00712950de6003892c86ef001c4944375800e40b21b8c00712850dae003893486bf001c485435d800e238a1abc00712210d4600388f8869f001c49b4345800e100a19bc00712710cbe003893086530f5478b432794d62754537848114b10c9615a8f88804700dc01140d99b1e00dc77c80d91b950c8e06289bb000e09ec1fb905306460a3e819828f0b5e4c744d54323818a26ec86b868a863b31541ea8eec8387070c615430588ee46aa181d14102dd0bf6421851308ba127201ccbf900710bb604f82ec85d303cc01d87e517d10b7e2e292b685171b3497090eb04fa129a143d08904710a0e7db82ad1e750a0636483f9188909ee1fe89ba838f0e04602835083070be417e8a7681f304cc03f87f4802f005c6bb407f867203e403f8079003a01ec0c18203009e34c4478827d24d103e603f801d038e031413d803501f20ff41d283a906820e4c37d403580fe01e40e3804f0c0e1b342a48bc1074a00d20e3c07f0406013c0e38b3f050a315a0e3c1c704f60cdc0cd41c780fe080c2008283038e1ec48bf84dd07f22ef20e3c28300b201fc00e8281033601ec0e34283850601fc101804f0502479c0cd428380fe080c20082830266446c44f8a4307f24d52141c285033509ee03f8203009e479a03fc07f0752090406283a5073e0fe41a0828507fa10040348f2104fa085c41d9025077a2ee45269341055101fe1d48241074a181c13e92e10bea45fc3928035806a4e7c1c98acd00fd0906142859d0b4608fe4c38b9f21d61a8207cc04f00f203e210bc0c5116a42140a9837912fd084e05f85e28417298422c8a5e840b149c171861725c229da0e3c271011906ae48191a7121505f601f85728283027c8ec412581e21f9a07ccd3107e101c68a0805b02c60e8c319405b807a03e4038831300b60e8c0928f49280e013c01f8699027b076c9c64125a282016e038831301f200f41d183a521c6016c7a4940710664e3202dc0710c4e188405b8505074a438c18980f900b6171c092876b0bce071c2da4125803a13a2038c071024a00fc2e68698824b0e9483540f9855e0a3401e942700b600740be8b3f024a0e9c171831301f22bc4651907509ba135419c8269176e014c0018829234e239c86293051dfe2bda092cb3f1331047e338814e807b00f4157817d023e049401e83a30622007409e80f91332138426a88b321b2127a09ec13d023e083c19d849e827b047c092803d07460c44189829f11660d0a08fc125007a0abc1888203067205f45784067a34e0d644ed8a850f9e242a01ec3a3024a007401e81ab027a1b341d28141007e013c0ae91470a72047c8188f4907fa125c1cc83f909a6007c47a83bd00cd0506092803d003a06ac1d183a50286181c2bb8205143e13cc1cc8140840b0074092803d035604f418982e308ea0ff485f41ab8c42189c28285130b6a15943b58298827b0e9409e4141943e28845c5825321e504f6092831306220e8c7a4813d00b6181c1cc814108060f740d582e31981080627e85bc8357287c5108b8b09e64b1482b87ed174e4aea0bec3a523050506092831307463d24188813d007a016c10786cf074a438c8c18c4111ad04f6171847500b60074080803f009e05940b1815d228e14e408f90310d320e6426884d3003e03bc11f813d07ee1bdc444826719ce05040d58a75147205f42d788fc835720f46fb90c31a0d05060a0883d1bee00041e68065055a03920a0ca75028205f652c89d312061c7452f4141a5e21e0439187a9028234a44248908828327644798c0f13a904f6201841b183500f61d1934f0a0a04942ce869f228e00f482280b721c6004c33b87a5093e127423983f70ca104e606f82ab035504961d186330a0a4182081c007051503661218da081af188431391730aae19a206ac1d7030a443417040af836e095a036c9870205001e14183ff00b6100402983e1030e15bc0368c4b1a72001c036c40100a60f842b7806d05060ffc02d8b27028a2cb40fd853a800f149c200805307c215bc02d8283030e01b400380d723164bc43c087a907f60eac1c28563233a2d3a036c0af131609ec03680070cee207c03680af0c4203f40c0800701ae100410583aa815f) (ReplayFast.packedGroup 6 0x401382e30202050c1c792a10f910e3e1298000810f00fc079806f069605941078143251e451c26884eb010e0f0c1cc8ff100960e3c27743c3841e0ff402d803f02ca01bc3068a77071f0e3c6fb4087a2820b8c080901d07321f247fa40178696021c1e1928f22823a0c10783fd00b60594014860d002e29da1e1c0871ca203cc1a583fd0966050c1e1839d0302397446693e10f161f04227844b0c0e109c21481df21ee39ba1e1c0871ca203cc1a584b302860bcc08788cd05c318349f092fd089d043e170881e810f021c40f834b01e6043c17088cc821f043c0d6c2f30966050c306844f28521f12087c16507fa083c03784b302860e740c088cd02e6014c2b185d71a860f0c087888f035a38521e1c3c51c2e1bf4713410f9c8e3914724804b085216a4225810f0f79021e9478399000203cc1a5820f07fa016c8a080871cbe0e56306825314ed021e27682e302021f2430680870a720abc57482ad1c5103ce1a581651ad245040798d791aee0e641d18d6b25ca021c29c8d6e81e7083c0b28d69007e4504037834b01e60a94947914725ca1344306803120fe367c1c7c05d0d3103ce0b284491ad200fc8a083cd1bbe3794947914707324b9426884d51bae183404390831bb6365407990f701f613643d1434b82ca32cc1d1839906960dde6ee8d71079a37b21a5c217196645040a1834b1cae172c1578c668697085c1a58ee31fd50d2e1e68ee31fbd0b9600080290cca0f2c80242e180de435c33b849d09e20a4c0d98cde852f184c20d945503ad08760748632833f41740814105820a067a094c1291191068e2a98085004e01cc46486ed20a21cbc14b8a2e8313501c2178f6482f722441cf881882eb02ac1c7412d815621ba049c0e90d8e024a095d07326ee3b62088c43308e103a633b866d0d8e04ac01986a118ae00cc336812b0d8e0d0409685dd03ca17dc2fa88430d42152c2ed85c9018a05d40bd810121ee40c40d180e9164a2bdc420833b160903a62ee866d0256210c36381e50bea0d04019854b0d4217dc09680bf018a05d40bd85db21ee40c40d1842b0a9a08740c48fad1e6e3ebc7cf84ed01d216c41708dc502223e3429883f90dd6000a170c0c502c200ec34c82e1208a3e0a170c5b106e606fc29987871f1a1cbc4b18430834711bc172803b21c106261a0812d114905ee1a0854b0cda04ac421812d017e053c0bd82ab114a3cda0bdc3410066152c33686c702561a8442181e50bee04b40628175099211bc21c88ce82eb046c1e181891e8a053c80f81090b161df44d98765270a0cec2c1412d806619b409586c703ca17dc42186a10a960d040968677284e130405f8c47039e509c08d88cf208a10e41fb81c30026353c1dd831c825b19b4363812b03ca17dc42186a100660d041bc89fd15ee2c8c0f8834b025a05d4a13848d164a05ec1fb83fd162a014c055856d260505d65cf83c28257176c2ee843300a600cc095837908022c5420c834113fa05d423a81a30dfe1e848af83ad09220e14336839508d611fc59241a3806605041bc412b80660d040ba84750346509c12c85dd0bb6100436380bf083210cc02980d10d4a152c3618af90ef242941f28391074e0ffc66182210982073c0e8914d05c20ddc095838687cb17742ed843300a6106406880a90d0217742ed840102ea10cc02980330682282427483d51045068e2ee85db02ea00cc20c843300a603441a0832b0006068c2428879072202a41ea92628347176c2ee843300a6000c0ba847500661064068840106820de49ee8b150e12457c1f283ad070a0e548f041758066176c2ee84190866014c06885ed02ea000c42c853e82eb17b401985db0bba1064219805301a210040ba8379162a07c405481a3019a1c8437f817902f61e845828b2522be123463d41a3806605d41bc809f0bd905d62f685db0bba10cc029834103e645bc3c087230bf6181422e81a3224202fc0ba914d06ed181633b94268bf717b42ed85dd0866014c898916e8bdb00cc2ed85dd0866014c2008341072227f450484e903fa1b0c57c88230f021ea41e6915e8a97152c572803315960d046a889e88a970d044f4803307fa0fec04f83f70a95162e9bf899680670a140194583933604244fc405580f601520e9c1d30b1505060f8814083bb155c0ee41e783ce2b1a08ec60d0239020e2c180828bcb060403040d38122034a006c1d100190a961528dfa870310b41c045df81e226b22dfc5c90b7d17560b28abe8ba313543e6457389c215ca2e6cdb91765172e12987b88a930ea42a445c78e1e15a452a4549809e244c075c06f0406013c18885490b8e03ac1d487c721960d122c9c04f12251246068919d1629110e2d1849086a3013c0b7432b8886239c1a8832a884b10942c945b784e61f9a047d0ff21c2023a11bc237020500d62e6804f006a05ba257c5b71f8111c620c8102872b17dca00839503b2501c23884ae8b8b4b941d282f283ab07540a7439b9db2091c74840ef809e2f6c01280ef2719072e0e5860d073503d676b85c500ca0f4c15580f48b8b38b41558e088b8309cc081435183fa0d4225ccd850f923b02147c28f097116f610d87350dbe178c30384c2842f0004809401d803a22e2003c007042d019e00380668357001c0d54121800e0482172c01d05c90a4600e82908b73001c3fb41ef800e))))) (q (q (q (ReplayFast.packedGroup 6 0xd8419d86c90b3a147c2d0808d07fa04cc2e3813b0f2211d45ee829703ae0edc0e9812e8277435c8f2846681d70d84030827f0686337c32a82cd088501861b0808d062203ac09d80610686337c96a8ca280c304ec1b080eb05220234188833b01d21924a03853508ea00f45ee845b0a0e163c45983b7053e0184097c2e3025e430485f801d174d04ee1b080eb0522023418886cd077206f41dd85851d36267c26d84d309c200640488a65108617dc5eb83430a2a00f473d40eb811a03ac1a090a900de013c10181b9007a104493b8269092a080c02780770d9a04ec316857b0bea0edc02a8e7a82771884221408d86c20c7c18a86cd0bf2155c1de88a70119043e3298a27085a36b2046c361063e1b3418a85f90aae0ef400f899f001a16743508c4520ee0cb42088fe706850036142827d1e2211ec00680fb0592337c04684db0aae12b402e86cd06860c7c0d78854811b09f478880fb0592337c23d82850aea0ef400980190122043c04682810685043e13e83bd003208f4268917d001a03ec164857308f615d482686cd188a179c366846c810f021c7ea410d93aa027c1e440fb84762f8c11c40f3a24a0eaa076c3e10dd60d7a071c513093d038605380ce81b7383483240a19c0e191c768409588ea0c7462a83cb1f350206074818880c3074c36d40519c220aac6fe403184ce09e46ab825e80170e8c46784751c663904812839d1c6a00c4017804b018a00dc721884727c2053c3c391d520a21eb43e182df1c72387c214840f0b52154c005840b04c6412c82b8cfb071500c603480308083154c12f8a2f27d603b2018c3a9005d003e01783a900c200bc7c385711f0a01047198031012a053c0ce8f27010a154c007808118fa099c0508f3301c20aac8a187330e7640947bf8f83073e116c7bd836f0a1a1b8c39780510b563bbc7c4926906324fc2050c0611f0e0104719800f1efe02540a78f270aa606740408ab906424122040cf7f1f064144399914305563ccc05080f2801f01840178041012a053c0718f87032e38cc7938085033a3e0c01880db094e03141cf80811ef63e24214867701f63bbc39f800f0f6a051c2068f3308a21f9c25e849a801f038c1b98553010a00c43a7873d001e2ae48a18fcd06420aac26e82a31e6503ee1b9929d16a9036e0a780e31f0e15c40cb8e331e4e154c0ce8f830286437c7c4867717ea036c15589d11e66349c25887330686414422940db832e38cc0a7819d1f0601ec02c814f0286437c7c485d10cee038c7198f27010a0e7c7bd80c50b7210a45fa82ab1e66206c258820f0686126c1908451145e4b04206409580c200bc0208197119e0254719404180c238cc030802f119e01040db8095807600c47c29025073e3dec28680951ff2274402c933702c218dc09d847d04e2137a04ac60721ae072a020cf8701b61ed43cc80c5029e00c41cf8f7b021e0f740868f27010a154c81283cd012a3dfc0718b5508524fac206826108a21d341dd871501f60102086c0c5029e04347c2410f9f0a1434062814f07120f3421384291efa3dfc22d93f1021b3e243198c7481b7053c01887170e9e1cf48a1832505563ccc79392bf064233ac06d84a701f7050c08640f3879a3df2076c0050fdd02b615a814e80c30e94017cdc9015a36ec03085051ace368c017826721861b4c05691411b7500be6d18061015a36ec0179141029d00be03085e51b8e03cc2e480d9237e36f42868221015a36ec6b380fb1b7e043c63e93eb01da3bc4399905707aa371401780c525363702087c0610bca371c286836f0aa6359c27c80ad1b761d2c3f083d50b4a30dc6e240fb879a359a076c0ad1b76141435440619ace03cc0568dbb1b9603b40a785f10fba1ccc82880611b8e363c6d190c3257e099c19091bf1b7a0dbc28688a3185a37042d285ab1b4e0a1c88a842081db02b46dd803f1b96359c07984f9074603b46e38d8f1de21ccc16d8da71b4616ac2a990c304ce46fc93c8dbc81e7359c0308dc709f202b46dd92df0e6a1b7c07990451b96031430692bb073236f2079c0f307aa3712079c0611b8e02b46dd803f029e4b7c39a86df09f203cc0568dbb0a0a19dc1cc90611b7a4aec3038efb064503ce6e584bb018903b616d85cc815b0df447740998e7e1f9a043c11504aa233a023c0ad0c3900b683392f91dc61f42013c047009248c200bc16502860d2c0798017010e207c25e80fb021e05341ce891702e606b4025802d004e350c780402782860d2c0798017010e207c25e80fb021e05940a6839d122e06b4025802d07fa083c28c805d01da3f1c0b988cd004e167c79682670b6e1ffc4479051055a46ea016c173119a009c1e393e1005a21fc3c3878f01323c3436c873d17de036c7ad85b7007106b64228fe2829b233425982f305c2183417a81ad1e0225dc0a68a76835b1834841410f810e043a07dc087002e03cc1a583cd07a603ec7dc81ad021e23320d6c39d035903ee043881f097a005c079816502ba0ff4107806f02860e141d5818109ee350c381851900ba03ec18986230b8222dc41b40fb810e03cc0b283850756060427b8143002e350c381851900ba1b6c1a583fd222e0e141e983cd103e0ff456480fb1f7e014c21480230ac62d9a043c0f3002e0ff4107805b010e0f348a0834b251e451c00084eb071e0e541cc8fe4871f) (ReplayFast.packedGroup 6 0x207c0b48e7d20c900a602f8001062a0c7c2fc86cd00520ff42ce84e7000e207c02f8001062a0c7c2fc86cd005207ac02a85a11eba03a401080070f4a46641fe80e9092a1e9483281690ed60c1433080388053017c000831f0d9a01542d083151eba03a479a85c90bf20084171800707fa00a4221863905ea043a014c05f00020c7c36685a1062a3d7407483fd000e14143d28029095e4b22014c05f00020c7c36685a1062a3d740748343005245045af85650073141414c85bb070600442b9402980be000418f86cd0b420c547ae80e909ba2f42000c05f000200a42828007007203a4336827f0902110a01cc05f000200a403f817107fa0d8400383430b2e20a401c83a50656168402f82e31e2e06ac033809114c100e602f8361000200a48a0850504fa01fc0b8834300720c4436684af1b6900e65dc8d630bc231ac2728cf722fe438a014c27d000e017c01485a105ea059461d83fd07f20bcc123859d0b46207c9df800106c2050c33b80390ad2127c0cb833919d601747ab82ab02150176934805d0a9e358a01cc1670baa0cc412b40298b424efc000805f000e207c179802902ca3d2c33b85870b7900a600385a105e64efc2c38bd30052181c04a4029800e35a42c385a105e64efc0a18bd30492000402f836105c609fc2c983fd011a0184003859d103e017c16880e2800301542d080070142034c00082f505e601b4466400180be0d84050805501a6164c13f83fd0b42001c00085a30b3a4b9401480e5007203241e682a48073001c2d092e5048e015402f860d18ea2ba4156827d00fa00e40f38d7a81cb4f046bc82c90c1a515c57440298b42001c972805500be0b8c53b808d0c1a35e2000c3990052017c069827f07fa028402a85a1000e301c0728001203a37dc1648f75055a0a22072c2530053017c1b080a100aa034c2c983fd02861684171858714ee02340148bc50c1a00ac1cc8e751cbd034e05080d3073202841fe80d30b4200f4419860700be0d8417180e5085a023472c40e58d9a1684316805f235a09f423d40d380aa1684a218143000e161c17a8bd3277e0bcc4668d690f12092463f8f548193039480340a180be0d840b283fd074a017c1718007230e233461d82b5217d01560038cb30b42001c10b805f074a0ddc129842d01a60d8406485930142265407590d70e4e0152050c00700be168410b836101920ddc12980eb01421c9c15a822681d7001c069834b00bd034e02f836101920c7a02ac0551ce103262d08007042e32cc27986070b0e0e941bb802b04a6025696684c280ff00f486b406d8c1a29da02fc3fd000e017c03f80c9093e0324036800700be409403f83a3043a02540b790e10a72306a064c00700be01fc812806d06a203b404ac27d00be03140039025074601b49e8848b04f501fe04a831d1f5d017e036805f01a6149c003807f0d9a18d4378863321d617d42da850514b901fe03f80d304aa10b429383fd00da001c53b86150c2e03248a0816f014205244b9835d096a1f7c3c1828527ee25ba069c00701a60e8c17280eb01db0e8c1fe800711be18cc10e90eb08724b22075c00701a60a141d1802900da03ac88a89910996209417640eb800e034c1d1821707fa01b444b88d281a7168417940c9932a18cc62d407f800e01b46b483a300fe4b942c38377050a185c44b8a77098618cc2fc87f30606450439e87b30aee22f4095407f800e01b46b483a3112e001c0368d6907464b94102837680db01fc1fe83a9074a01a400390250b8a32cc40f861700da094453b406d843a127a030ce171c360f1470a4055899e10b40d58b65013e276a003c3f9000d003603d8079096e034c5eb400780c209f402a806d00d20034003800f074a16841c987a680db14848bf400780c20e9403483fd0b42001c006827d050a01542d1859d047e1a7403d8079096e10ec03688a10be608741a1938d14ca41d441f8475072629040d589f70123469c4e981bb14cd01b61c98a77085a2a0c0d591a70d7a03244e940618b42001c006806d00c209f414280550b46167411f816f228218cc0cd8091055e446a048c69d206210ea036c5a100aa1a7434a800d005e0ff4003827d050a01841cc806d011a363c21d801100322222046c42d01da133c04f881480db161c71a84071c7d0186006805e80ab001c14285a30886267c0ee841108ca353a003c5a1001a001c03f83fd06a20904062807f1b1e25b49e84007801a001c13e80fb01f20ff402a828b0d210156006859d04fa03ec07c85a306820a144c380fb0d4215648598f0f0779001e00683ad07fa01fc110828b1c0a0a1413e83410b2608944c3800700da054c4bf8477210a42dc4d7400d84fa003200fcf5f063d0036046806104fe04cc00690a9009e080c0eb80910806015422a400d86c20234030827f0266003417180eb077206f41dd85851d36136c2698013003e024434481e917ae07b4107812f027611d424d8677116e0cec16685a1038e2e9c7128a8b0a221d84162413b84fe0b8c22185a1059a0ccc8d68fc3085a0e046028ad2825f018413f80eb037a180c22140eb86c2023403080eb06760ff432486c904fe0034171859d0886168428f86030c0204bc0e7836902ce04ec86b814d1f86234c3cb414d974e269a09dc6c92226353c21c8e7b00362952097c06104fe03ac32484430c06)) (q (ReplayFast.packedGroup 6 0x21602f803115d5017e1fd805f00ce18a402f80d1067a022c05480530ade2b9436089cf010a1d5c401880d197203742ca824d0496278c574830f001d022e57281ff00a61b040839214810b2b943ed921513d102061a6923f0dba1f5c3e983f5102e40fa02fc05f010227a41a0919e81031214572405f95ca09e402f4063a1d600dc654405f999a2b2a02ec63d02f20d2402e82bf057a07343b9405d8c7a0d24108805d0eea0aec925400f801e00ba02ec1f10781010682e805c80630204018913f01020104018848d07ee005c2e98bdd0db501060408031091a01041d4821d074a19dc1fb83410c7e017a020c0810cee00c402083f7091a12fc1a0906b067e18fc5b7808f00bf0eec6894041892600c60428361010a00c4031808100820c7c1d18623116e017c61d40858082018c0a7833f130e2e7c0748d168083018c042808b067e0fdc1a0845d124a024c02089bd249d024e22e8925130e0102045c037006102161fb834100c600c429382e3011611740b48153006604fc0428e4b095502160428ad681170b8c1fb834100c611740b489250b5e2b5c4d5808582122822020c169001e031401785af029626aa018c081010a08741fb806308ea0d0433b8031067e109419d804115d22b2c0de86bf02d24fdc3c08849011616bc4f340418cee087423a82a920921554062814f008212ac2928d8e810b0214031904c810b03a47a785f918ca018e040848d097e1b2c3378677010a22dc03183a507520fdc03b8031184203f4049855b0af5024e040848d00c60fdc1d48677006212fc03b8085116e308407e83a5012503f62e983b91cd60032031c08100c600f40b783610e4d018e04084bf02d6021445b83f700c604cc0b783ab0c4609fa042c08100be12fc04280fd02de145c0b540fd810a020402f86a50cee0ea47a78093987632cc4668c7505e5021604083a5007a05bc19f872681030214365910714fe02043458341010a1b2c883811b0e4d02168848093010a00cc0c34085810a024e04983410236053c00788cf0746363c255409381261b2c88380fd028e19b41758895049e233a0a3c6cb220e0d0408d809307ee03f48898535133e0bac007814f119e12ac09f83a30a1616fc702413fa6962ba207ec147026604fc04981570d96051c0e882d703b219b40ca80fc828f051c16e80bf0a6a2484884924f20ca055e1fb84a10d9619e465b83a3067e08fc0cb80c4828f1b2c88985fd0bf2473488388cf010b0cfc4c34041930e096402090330ec22582020c3fb06f60e441bc83ff02ae0dc201dc56f182500c60078031074a10f401d86110c2e47547ed403b887a00ec128860f080a3f4a01dc43d23aa3f3a018c00f087a18cc574400f806200ec1d48e41029e01a400781bf0f1e1cf43c390510f4e1f748ea8f2b100e0a940e1808500820c8419a81af04b9010605f8c7719d60b4c25381ab098a0d0a018c069001e00c41d483d31c7d00c6029839f00d2003c0df878706da13fc2af803b0f4e14ac39785a5029e475415582470f1e1cf43ee83c507a6415c828837d1c6a390c71181c9008200c419084a7054500c605f85bb00d2003c0df878720a200ec25884e300ce06ac018403b8e4a071c034800f02c20ba47d081bf0f0e1eb43d3804f007603142ec86991e76051c6148f91084e0e844b18806838f01a400781bf0f161f04027803b05b6071c0e590d70286031430380e90066113c2598256839701a4417800e838f00ec16d8069001e47541e987c2837b053c0a881d50c223b3a0ddc37b014e2caa070c41f1d75029e0fe916906b10296139827121fe17d441b4027804e0382015c09f212e154405280a7005623220d7c26700cd06ae101804f02d9030e0b88035035e030c19581bb0d8206f407480810cde19d410e8d0308ea08c4293854708d206ac666826525ea2964343856f145215f419d83ad0766082c52841bd806a030c6c681af14ce00d406191a70375030e0d7803507ee023c1ab8a6f0156277c0b88a670d86030c1ab408f89e2509c367820f01d219bc10e8d0304620ea4047906b04ee019a0ddc17106560d7c53089db150a020423a913122d906be01a81af037a274a0d7c1af233606ec1f041af835e29840dec035035e0cac0dcc171085a0b9a0d7c03502e20fdc0d789d50792469452c41af806a05c42b681b90ac606ba0dcc1710ada1ad41f089d3015607c404f926a835f05c49fc918d07d506b610785f705fd04360868326833f4f6c02940018002067a0cec0010b81066e0008236832f00041474071800201c202dc00100b504860008120831300040f740538002014a001c001000505c60008a7482d3000466341538002081a0a6c001075d05260008544816f000405b413b8002150a058c001016104be0008974825700048e0410f80021402085c00109e9040e000836281f700040ef40f980021b5a076c00113dd03ae0008adc81cb000458e40e380020daa069c00114050326000898e8143000459a409580022bca048c001134901b60008b4080cf0004081405f80020fa48b9848d06890176000859e80ab00041a2403980020b0a014c9db0dd6274a00fcc6121a5001e38183f31e19000602f836100be000418a831f0d9a16847ae80e9000e00a42bc85a6800f168401483fd00be000418f86cd0af2007c02a83151eba03a4010800705ea) (ReplayFast.packedGroup 6 0xd5c2cc83f10bde02743e9834701570cd41eb405d81a20174050c30d00c501761af8171067a276c054856f066a017c5258171150a1ad41af81f114ae3444770805d2402135c53d409da18a05c204ac33f00de0cd439c406f80de0ffc01880d102e225e48dc833d12b501be36a818900620344037910707ee11d40b88a77139a017c04a89df10c2158c2e78c00812b05c40c48a770d76017c018809506ae043c2e78666812b05c401891b914f1020e0c986090c1a34f4104402b90a21e0438386c3005605dc42887810e0e1c8c361809f020a00aa03bce8f048a361a031c133041a05b484082d9067a1762010c00b0746013c0db833d004100d682e8054801700cc033807707460ea413c8037001601540188301249e17cc02f87c3101600d45cf8094806b018c01a90e12719002e03b8279017a41741fb83a30752002c00680371a06018c2a0854700be1f0c4058083282e47d40c285ad21c2030c9c682f907de17cc04ac3d31b5d020e00685f9232a02744c683d1234d01de13c800d006e340c031800b01e201dc04180bd20ba0fdc2db86c7012a0b4c0c28343053611641d98305234e000a04ac00b01e20a74a0b83392061020e02a856b0602177a03bc08300ee15ac266400b80be00dc1d180dd087a053c00583d30649024e46d815b09c902463dd8066810b080410d406da2660612035c3070c35015e13c8a30808f0a9415a8d88807310f408f40239ba21022010c31f130e233a00ed05d11310036029801d165a00341bc81ff012500761bc8341001a2344029400d803a0034001401d801a2c9c029800d14b61b0400e814303f6421499787d70fb2205c3f58b2b0a5e0c2c023401d96560de4006801d17121214462401d83fe014c52d852f218a1d9c3ea909f003a027c462814c803b014c0a286c11922314c0e280690b26044c4fe40198046236a00ac215046500361fb801900de005452d800d01c6024401c806b063e003a006c01900de0054006803114b60074010805713510086018800d002a007452d85631636200c01083b510560cba010c031001a005400e801900de296c0108c8f13410086018800d002a007452d890f162900765a180c1166e2c7c35a822280330054006803114b62ce41fb801d003200845a18b37069e03b458f40218a5e041c2b18b1b10061fec39187070eee1e7c3f4845f0042027c04281f1079e03341ed8b1900d6071431d8457034215848884021876a231c197401d81c6034c03680e50142231c3e58705028100660698a0713f621344ff40158062003400c849d284e0fdc1bc89fd013e005200cc031001a0fdc00c85c900a62cb458a81931649006603783e31ec100560298379165a2c5404a8144801b006401880fd07ee003400e85f714b602ac8cb802102360052055c01901fa0fdc006801d0bee1b3c2a38541087e07941ce9459082a044203bc54708b210642ad405780da0cdc7258b20803b00745954015924a053400a401d94b603dc1ff809112be02144ce400d8062053400c910f041e296c006909d075201ec03c8807086e166c033400d8032296c00e800d02ca431c22d925f073a0e64012cfd504a60452006c135221e083c1fb881900ee003403d8355077a0094269841707060664604401d80320074595813514b603bc03483a90b8a14bc029401d84d2509c0d6817b08b6005a00cc379006205340558109165613c4107805b0d9e296c0338019003a02e408b83a900ae049c00b8bd700be06cc17982711dd5049e5e08806822f007403384f1041e016c36780ef03c204c4387883508e639ac326845905e900760ec818d03220074077d11d002e44aa05cc10900ce09d435280ab1656083c02d81d7026203ba00cc0310212019c0558b2b0d9e0fdca1384f1041e016c07e846308c2310405c86a504ea39540eb801901df03bc1f183ec81df0ea40af91968173016c52d81e50f7609dc20e80b9022e0ea403d839301de210c02f888d013e27f208bc3ab0c4641aa084c05301fa00c41fb8a5b0a5e27f40838563091216443fd87e908be017a083c337010a2c82055c05301fa09640188a5b020e042419b8a07166601ac09390970dfe1c1438387a110060534018833707ee2c84055923322be1a0c1d6821f02f22c1c66f84212331042608380fd04b2296c1bc85630d6a01ac0848f9d07ee27ea084c5630d6a122484b87010e0e1fa4401916a820f03f412c803107fe26a44af809f025a0fdc4ce40fd891e01bc52d924d0d4e2cac358869307ee45e41d680f707fe02444ce852f022d03de02983791c962c52076c63b02e903ae317828281bb10f40568fb68193134426d85190a3a148427d85fe8163017c456896a812b07dc09640938a761a1c241408f8e3e017a045c1890062178c07b40858282421c79e405f80a6017c1fb808b1596062457480850d660fec01880b115ae02ac2b68149212627a403789888117022c04986c30129022e3c0870707f6022c02f8031011e27c40a083f715bd023e02f877f0fd6024c04580c9168e023a064c093234a0fea04ad3f707f5024e02f808b07f600c404a80ed07ee321407587810e0e0502047c3f713cd022e02f83f700be01bc018808b1326023c56f408b95ae0fec433808a811f017c018809507f60c242d78ae905c60bbc1808aba81171ae41fd80ab00be01bc0648e9902e1))) (q (q (ReplayFast.packedGroup 6 0x8600080410042046c835803a8083000402083aa8087000401780290f4e050c6a18eee808300046c7902b005200ee13b86a52301008e000826b06860fb473d88b7103d006e01d80bf0bc6008c01d8361000206041d590ad0082019c2dd86270c42010c9cc85c302b2006c2c08396808700ec011862706c200040c083ab215a010400682e3017e0c44014883d1bee0f4c9ea876b00860ce4577825902d2159c6c88d38808733ac06d9392804700ec01b800102de16ec8c780bf0b92008c1b2802900de09e406c8d6315a9008e01d8037000205bc02f800d00520694021802280a336dc02a404380020be4017825307a63eca01dc0430076017c1b0805700ce01443d382450566016202bc03b0086017c00083ab215a01443d38253048a015a02ccdd3056a38741e98f1e80af000400f88471d1d0146000804707a644ba021c03b00be01440b9836100b20184014814309de350c02192db00ad018602f805100020eac07090ad01ce015a02cc36100be0144129824500ce038415980579e060ad474440518002360415a8dd4807700ec8ea843d01ba053c15a83d31c8500ee02f843d015a2722011c0010045005642b80e90f49003e15a8bfc80030e94000800f02e20b8c1b0800d25e21df440b86c300ce099c014816500be3d2c00a85c9006e01449df821b0e6640f401d8a77062e0ae410988750bd61864294822d0f4e3c6201dc00f06c2019c0008029002a0144020816500f6057c2a780e9016e189c310834308262f5c05a88af04ea210c83b85c3167603fc17e881e802b003c000802902ca3d2c0b9821b0e6640f402b801507521e9c01d401582e20b8c1b0800d25e21df43b2854f0029015e007800100520594029805e802b00a4146907504d2291c8fe8a70801f01a4007805f0002015c00080150286030c013c279004d015e00a814300ba060c13c800c80a71e9c2d9403b800229dc0b8805f01c216cc294836100ce0c5c5c98267057208b40598efc803b1aac75b4007800e018200ac0290003015c000800d00d2003c17c805e8003000402b803b003a0c5c16682b9172601e403d805f00ce099c0af816502ce0b8c006905d00b217545218bad04ee140c15083430066036c2b3939d01f600c4250878100a6462c00a832b08ea1f6c862819e80b3019c00e8b9320ba028c171800d00d2014c97880a703761dfc7b883a6803b0a34171800d00d2153c83a90c7270e2f5c051805325e2029c3be8387224e0dc2000c05f007605941d28001003a00dc02c813900d601ca02cc03b02ce05940008b3f00be007402c870d0bc501ce1cd8eeb26f901ae1e9806505564f52028c0790e1a09c45eb85d508260d0a00ec03b02ce059459f821900ae019c13383a51e96057c171800d028601a42d9889306fe01343c3878b0aa6414481e87c118fa0984044807900e60d6c3be8745003a08840358052803b0ae41338051003a08cc51040738f2e113c36280c706f5000602f821900ae019c13383a5007605947a582e3001a0c5c00085b311261e5c02685530c0e050c034837f0f0e1e2c82887c118fa097c130844f089a0224362901f018e1df43b29385070d000602b803b062e02dc03d80e90c4e019c0af816502ce0d0c05280010f5e337c34f8bbf00e64fc40bd849880e7059c432805480af017c01d806906c2003c12882a70562015c21e803709623a9a02bc03b074a017c1b08069001e094412182a700f6015c16d82a70c5e00dc774405786ce1cfc1d481251e8e38bc1e98f74802b015c15a80df1d2e3b0c00a8e8e80af3c7479893d3002a3fca01dc72500be01a401d82b114fe003a01dc05f094e01a453f800f04a20be4153843d001a00dc1b387e301323a9a019c35925e20482014c073067a00ec4b88073005200cc02b8a77088e05c435a84fd0fb21fac13c817110c2034202bc6d1061e17e400586348067015c019807280af00ec4b88a77088e02c418d80c4807700ec0458073067a276a014c0290076277c19e8072807700a401d808b06ae05c4542807310b2015a01dc08b00e600ec04a835e807725c4045807314e605c40478863242a1f643f587050fa6429424386b50ade00ec42e8c9f0152433c933826f09da143c95f87490e821b7c644853705ee17bc2238080810705c435d89df13b227542b1863b0ada20ac041858c811701cc19e808a812b023c055407392e200340fc81b900e60e34006802912e202542228170812b0bec02f4073801a00a40398663234d01ce4b8800d03f200a40b8812b00e62a12014c9710062017c19f8341001a0bec0b886c3085a00a40d48155013e0d7a039c42d0f3501be037833f0da218cc37885b517a20e4c3688059178101be36882791b1e12a42bf80c9047501760338027804e025419e817100de0cfc02e83eb03fe03442b7853b13bd009e0378095067e028402e80d1006607d40b886c10ade0cf453b809d067a009c0b8856f0152025c2439215011e31cc410885d0fa6157404d804900e64294376930104d9025e0b880a903ea1b042b7834d10ee293c2f7822b0452025c3e987d9214a1db40d887050fd609b445d8c9f019e499c29681a2812f05c46c69144804f07d40b8856f017202a440687530eae42943b287db0e0e1fe491f9215193e033c42f86170c1621dc527809701360b1c0138128817305c4360856f013b) (ReplayFast.packedGroup 6 0x67400c82d100c1001600380050016003c89f8010801f003c005800706c2019c00280030002058c0ae801501d2189c310829305ea337c1aa8a48802b435c008400f8016001c1b080050006003c8268ffd1e924d3c32180af0021003e003804f000a002c021836100ce000417a8011001e09c436d846300ad003e0008df707a620f2005c00706c2019c01f800b00c64132005c007000a450401e853902020d84033800d05c6000c0278071218e00cc18b87810e46003c00584751196069c1ba400b8006002c12980411ede0f543ce400f809e00fc018834319be015c0188343220e008400d82350315001e0038181001d001e002800100b6001c00a904d003e0ce417a805101d2070406b401f80b64134074836100060d0c66f825b00ae03d200ac007000a016c00180012306438c00a80e9224602dc1b08067000600049c6869f201e09da00ac001000a016c8c1836100ce000c18b8133236e067416884a2802300040124007800a016c1b0806700060004003904d062a189c00a8df7107a3c9400840158a0a12bc589400780b6005428285c906c2019c10c82e30006000403f918321c620cc0108d4f000e0c5c07483431052131c78b8ed50a46094c25c82ab1b65001e1b08133236e06740cd82d1098e21f2002c05f000a0e8c3d3804a800b017c0008029000a007c0b1804f00060d8403383ab0046448c817905d00aa001c074851b10c900b666f8056800f0d842b58001075600a40019123205e181c0338bd30a0e011c9a7907f1ff2142413b8091000e076c20e89b48047007c0008029000a0d841d58385001a4efc027817105c6000c011803107ee0d0c66f810d0fa204ea011ca77001a00a40a1805500a601d4277808d008a129200fc00505c605c4014814300e20df402e8279001a4bc43c0870714ee013c0018399003e00c41fb834319be0434041813b03e600b200fc171001a4bc43c0879f00aa01345e34005800a060402f800f8006003c4498151055a0122002c00500be007c014800106c2008c05b859280470d8400080230052019440c897680cb0d84001800100aa0eac37283e70e1a3f62002c05f0052050c0138005000200a4871918300ce00341be817100520b8c001800100fe4bc4419878100421e7c1a9810b009b10b404683ad07b10016014814302e20b8c00180011126287c1008b8b06c216248ed874709de039c026800d15da1ccc002817e8027004c0334063800601c4632811b114e17e409b806c80c3040c41b40438006000455682530085016e0018001174d012e0148143000600040c08173155a13bc025839d1389004e00090e1041a004a02cc00104a2094c017403d800600046d882530079015e24e8031092d014e00083e71ad101260328dfe808f05cc0008bd304361cec3c680031bf2010402193e107a63a02021c0031e8e0ab47ed40418006402201ec0031ed1007600182a9006e007201dc0030f8603ac1e9880a8073000c3178f388047017c0018001004600e401e83d3007500f600180010195008e011805f00022f4c9df800304361cec37a803d0092039c40e8ea1155d00f60008bd304361cec3c680031e324f8c6e9403b9ac20aac6b240398006000490f402380be000c94080e71dc900860188295220d007e001805280371a5434b87bb0a79002e0018001203638ac1ea94568007006c001805f00160d8401c833d04f20cd41d88063240d000e001801b8b76002c5e880e92399000e00d800b0746019c00182cd05960b2400f803f01e20b0445788d5094203549a78368803f006c033800305920ae4133805f00160e8c00090210042007c042873b0dea008c01d40218002006c033800305920b2c15c8267001a0b8c02f800b07460ad4008802902e2460c0b5827703da159c0108d3880070034171800b20ea0c5c18a93870b86016c01e846f03c6083ca0388290dd6000a011c00120420e8c10080850e661cec39a9057207a1bd436f8043073201041ef822d1b41008615a80012042002c1d180850e661cd4828903d0dbe00840118c7d008e183483f8e84808f360c1178e8a80873c541178dee8083039c2118f06807705440009015238e236478e4023856a00040238e91023a3b42010c001225e32246fe401b80be002c0be8038802742044184011800201dc12980ba8017006c0788001001610d4351836100ce00442f49075270e319418b84dd21ce1b6c857827508f20eaa008c00b06c2019c00d80f10d46000416582c920ba00440278339030a0c7c99580db04ea137423c80f28023006c16d801300160d8403382c920ba046c0b18311002203ec0ad932b036a0cec13a81e702060ef400b40118036002c1b080670592417416d801100020eac010833b2656036c878402185c6017c080828d06c20034019877d0ebe0adc08d831102c60b24165806701e210d400082f101aa20f46fb827503ce040c25e83288017006c078800100160d9c19a8279067a347499592070d5e018c26e84d5025e00a4613823d1b1d002e00d805f001a00843a185e909ba1354011800b0d09008e0b980010c66300c0c18d8f00850086033800d00360004078802104e216dc0cd82d305aa1ac40c2811b0dfa048c0f68af90efa1d7c011800b003203e2011c01b02360b6c008805f02020a3401d80f90676008a01dc00d0c66030c2e482f9056d)) (q (ReplayFast.packedGroup 3 0x7f4018821d13b62a0c015400f800a000400580290286017c0018039007618bc2e6863308823b8c53b83990e51002e002800100be016401c801d2282002c89f808680170014000805f00b200e400e91411b1e004c13c800d05f24e7a003c1710d8600a40a184ef00ea01140fe81b921aa4642002c05f00060d840338007000a002c82683150c4618ac00781b700da490c1678034801f0014003811b00170d8403380030a92058c0059123023200d40188865005a0a4a005c15d02c60d842a4806700060c5c0ad809309a2002c018834319be003c2cd818f077e005a007c343236e32c409e400b86c20c5c033803504e2) (q (ReplayFast.packedGroup 1 0x14000816f001e45049df8003004e001a001c05f000a000c000802f054e01f2003c00d085a0014000802906a2050c0b8805f09de01d40038009199a) (ReplayFast.packedGroup 0 0x5f000a00041d180370075000600580290286)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30668 : (runProg 6 (evenMask 217) (s30668,get4 s30668 0) p30668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h38 h42 h84 h86 h88 h90 h94 h100 h104 h106 h108
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u22 := (R u86 Z1076 86)
  have u85 := (R u94 (R u88 (R u86 Z1104 86) 88) 94)
  have u70 := (R u94 (R u88 (R u86 Z1116 86) 88) 94)
  have u118 := (R u94 (R u88 (R u86 Z1117 86) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u102 := (R u38 Z1924 38)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s30668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3830,Z7812,(R u1 Z3 1)⟩,⟨(R u15 Z768 15),Z5144,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6068 u70 70),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z3062 127),(R Z6889 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z194,(R (R (R Z4395 u42 42) u90 90) u106 106),Z194,Z194⟩,⟨(R u88 Z1217 88),(R Z5307 u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2358,(R Z6311 u85 85),Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R Z7035 u70 70),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z459,(R Z4772 u84 84),Z459,Z459⟩,⟨Z1409,(R (R Z5636 u42 42) u106 106),Z1409,Z1409⟩,⟨(R u113 Z2569 113),(R Z6583 u108 108),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3393,(R Z7360 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z634 15),Z4962,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1754 100),Z5859,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u127 Z2850 127),Z6738,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3618,(R Z7647 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5179,Z917,Z917⟩,⟨(R Z2133 u106 106),(R (R Z6096 u70 70) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3101,(R (R Z6943 u70 70) u85 85),Z3101,Z3101⟩⟩,⟨⟨(R Z268 u22 22),Z4539,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1285 u90 90),(R (R Z5488 u42 42) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2401,(R Z6431 u108 108),Z2401,Z2401⟩,⟨(R u127 Z3255 127),Z7099,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4827,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1447,Z5731,Z1447,Z1447⟩,⟨(R u113 Z2635 113),(R Z6624 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,(R Z7413 u85 85),Z3455,Z3455⟩⟩,⟨⟨Z693,Z5007,Z693,Z693⟩,⟨(R u100 Z1854 100),Z5966,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6778,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3680,(R Z7676 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z4018,(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z969,(R (R Z5231 u84 84) u90 90),Z969,Z969⟩,⟨Z2248,Z6140,Z2248,Z2248⟩,⟨(R u63 Z3139 63),(R (R Z6980 u70 70) u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z353,(R (R Z4658 u42 42) u106 106),Z353,Z353⟩,⟨Z1362,(R (R (R Z5525 u42 42) u90 90) u106 106),Z1362,Z1362⟩,⟨(R Z2503 u108 108),(R Z6474 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),Z7141,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z562,Z4882,Z562,Z562⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5751,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u100 Z2681 100),(R (R Z6683 u108 108) u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3500,Z7591,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z730 15),Z5046,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1923,Z6006,Z1923,Z1923⟩,⟨(R u113 Z2955 113),Z6823,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3729,(R Z7743 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4158,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5264 u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2329,Z6254,Z2329,Z2329⟩,⟨(R Z3199 u30 30),(R Z7010 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u1 Z414 1),Z4733,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1393,(R (R (R Z5566 u42 42) u90 90) u106 106),Z1393,Z1393⟩,⟨(R u113 Z2534 113),Z6554,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3324,(R Z7304 u85 85),Z3324,Z3324⟩⟩,⟨⟨Z602,(R (R Z4914 u42 42) u106 106),Z602,Z602⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5839 u42 42) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨Z2764,(R Z6713 u70 70),Z2764,Z2764⟩,⟨Z3572,Z7619,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5095 u42 42) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1998 u40 40),Z6028,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z3013 u90 90),Z6860,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3765,Z7773,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3842,(R Z7817 u118 118),(R u1 Z11 1)⟩,⟨(R u79 Z788 79),(R (R Z5165 u42 42) u106 106),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2099,(R (R Z6082 u70 70) u108 108),Z2099,Z2099⟩,⟨Z3073,(R Z6897 u70 70),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z206 1),(R Z4418 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1228 88),(R Z5418 u90 90),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u38 Z2368 38),(R (R Z6332 u85 85) u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3239 63),Z7058,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z471,(R Z4779 u84 84),Z471,Z471⟩,⟨Z1413,(R (R Z5680 u42 42) u106 106),Z1413,Z1413⟩,⟨Z2594,Z6591,Z2594,Z2594⟩,⟨Z3399,Z7373,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4972 u42 42) u90 90) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1786 u36 36),Z5865,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2860,(R Z6746 u118 118),Z2860,Z2860⟩,⟨Z3633,Z7651,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z934,(R Z5211 u84 84),Z934,Z934⟩,⟨Z2191,Z6106,Z2191,Z2191⟩,⟨Z3112,(R Z6965 u70 70),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z308 15),Z4550,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1291,(R (R Z5492 u42 42) u106 106),Z1291,Z1291⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6438,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7105 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4842 u42 42) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1471 u30 30),(R (R Z5735 u42 42) u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2652,Z6660,Z2652,Z2652⟩,⟨Z3462,(R (R Z7429 u85 85) u108 108),Z3462,Z3462⟩⟩,⟨⟨(R Z697 u30 30),Z5011,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z5979,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u49 Z2920 49),Z6808,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3686,(R (R Z7680 u108 108) u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4030,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z978,(R Z5241 u84 84),Z978,Z978⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6151 u108 108),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3153 127),(R Z6995 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4664 u42 42) u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1369,(R Z5534 u90 90),Z1369,Z1369⟩,⟨(R u49 Z2515 49),Z6490,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3292 127),Z7149,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z579,(R (R Z4886 u42 42) u106 106),Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5819 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u100 Z2690 100),Z6691,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3519,(R Z7595 u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z735 15),Z5054,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1932 38),(R Z6011 u108 108),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2965,(R Z6827 u118 118),Z2965,Z2965⟩,⟨Z3735,Z7747,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4175,Z141,Z141⟩,⟨Z1141,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1141,Z1141⟩,⟨Z2341,Z6264,Z2341,Z2341⟩,⟨(R Z3203 u30 30),(R (R Z7014 u70 70) u118 118),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4744 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,(R (R (R Z5570 u42 42) u90 90) u106 106),Z1397,Z1397⟩,⟨(R u113 Z2540 113),Z6559,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3328,Z7329,Z3328,Z3328⟩⟩,⟨⟨Z612,(R (R Z4923 u84 84) u90 90),Z612,Z612⟩,⟨(R u88 Z1649 88),(R (R Z5843 u42 42) u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u63 Z2808 63),(R Z6721 u70 70),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3578,(R Z7624 u108 108),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5108 u42 42) u90 90) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 Z2006 104),(R Z6038 u70 70),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6874 u108 108),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3773,(R Z7788 u108 108),Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3849,(R Z7845 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),Z5171,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z2108 u42 42),(R Z6087 u70 70),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3087,(R Z6919 u70 70),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z233 65),Z4482,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1241,(R (R Z5436 u42 42) u106 106),Z1241,Z1241⟩,⟨Z2384,Z6409,Z2384,Z2384⟩,⟨(R u63 Z3247 63),(R Z7066 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4783 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1430,(R (R Z5692 u42 42) u106 106),Z1430,Z1430⟩,⟨(R u49 Z2606 49),Z6600,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3413,Z7387,Z3413,Z3413⟩⟩,⟨⟨(R u79 Z659 79),(R Z4977 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1791,(R Z5879 u70 70),Z1791,Z1791⟩,⟨(R (R Z2882 u24 24) u40 40),Z6769,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3642,(R Z7658 u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3881,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z941 u17 17),(R Z5221 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z2230,Z6119,Z2230,Z2230⟩,⟨(R Z3120 u108 108),(R Z6970 u70 70),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z331 79),Z4634,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u18 Z1302 18),Z5503,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6448,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,Z7115,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z543 79),Z4854,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1492,Z5740,Z1492,Z1492⟩,⟨(R Z2668 u36 36),Z6672,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3467,(R Z7487 u85 85),Z3467,Z3467⟩⟩,⟨⟨(R u94 Z709 94),Z5034,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨(R u49 Z2932 49),(R Z6813 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3703,Z7684,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4046,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u18 Z985 18),(R Z5247 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z2295,(R Z6163 u118 118),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4672 u42 42) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1376,(R Z5539 u90 90),Z1376,Z1376⟩,⟨(R u113 Z2525 113),Z6536,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3297 127),(R (R Z7165 u108 108) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z585,Z4892,Z585,Z585⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5823,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2706 49),Z6700,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3536,Z7601,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z743 79),(R Z5060 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1942 38),Z6016,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2983,Z6845,Z2983,Z2983⟩,⟨Z3756,(R (R Z7761 u108 108) u118 118),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4226 u42 42) u84 84) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1161 88),(R (R (R Z5292 u42 42) u84 84) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2345,Z6278,Z2345,Z2345⟩,⟨Z3215,(R (R Z7027 u70 70) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z440 65),Z4749,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1401,(R Z5581 u90 90),Z1401,Z1401⟩,⟨(R u49 Z2544 49),(R Z6564 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,(R Z7338 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z616 u108 108),(R (R (R Z4930 u42 42) u84 84) u106 106),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5847 u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 Z2826 63),(R (R Z6726 u70 70) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3593,(R Z7628 u118 118),Z3593,Z3593⟩⟩,⟨⟨(R u15 Z760 15),(R Z5114 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u104 Z2013 104),(R Z6050 u70 70),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3037 63),Z6878,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3799,(R Z7794 u118 118),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R Z7849 u118 118),(R u65 Z24 65)⟩,⟨(R u18 Z879 18),(R (R Z5175 u42 42) u106 106),(R u18 Z879 18),(R u18 Z879 18)⟩,⟨Z2125,(R Z6091 u70 70),Z2125,Z2125⟩,⟨Z3093,(R Z6929 u70 70),Z3093,Z3093⟩⟩,⟨⟨(R u38 Z251 38),(R (R Z4526 u42 42) u106 106),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R Z1259 u17 17),Z5463,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2397 u106 106),Z6414,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3251 127),(R Z7081 u85 85),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4818 u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1443 u90 90),Z5727,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2624 113),Z6618,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,Z7394,Z3434,Z3434⟩⟩,⟨⟨Z678,Z4989,Z678,Z678⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5955 u70 70),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u104 Z2891 104),(R Z6774 u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3651,Z7664,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3978,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z964 u84 84),(R (R Z5227 u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2237 u108 108),Z6131,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3124,(R Z6976 u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4650 u42 42) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1341,(R Z5519 u90 90),Z1341,Z1341⟩,⟨(R Z2478 u40 40),Z6460,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3268 63),Z7133,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4858,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5746,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R Z2672 u36 36),(R Z6678 u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3493,Z7575,Z3493,Z3493⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z5039 u42 42) u106 106),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1918 u102 102),Z5994,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),Z6817,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3721,Z7733,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4106,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1037,(R Z5260 u84 84),Z1037,Z1037⟩,⟨Z2319,Z6242,Z2319,Z2319⟩,⟨Z3177,(R Z7005 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4710,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1388,(R Z5561 u90 90),Z1388,Z1388⟩,⟨(R u113 Z2529 113),Z6547,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3317,(R Z7170 u118 118),Z3317,Z3317⟩⟩,⟨⟨Z590,Z4900,Z590,Z590⟩,⟨(R (R Z1627 u24 24) u30 30),Z5831,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u113 Z2743 113),Z6706,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,Z7609,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z747 79),(R Z5068 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z6023 u118 118),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R Z2991 u42 42),Z6852,(R Z2991 u42 42),(R Z2991 u42 42)⟩,⟨Z3761,(R Z7766 u118 118),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u100 Z176 100),(R (R Z4342 u42 42) u106 106),(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5297 u42 42) u84 84) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2351,(R Z6288 u118 118),Z2351,Z2351⟩,⟨(R Z3224 u118 118),(R Z7031 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4764,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1405,Z5606,Z1405,Z1405⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6571,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3372,Z7342,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z621 15),(R Z4936 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5851 u42 42) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2841 127),(R Z6730 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3614,(R Z7632 u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5131 u42 42) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6062 u70 70),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z3051 127),Z6882,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z3826,(R Z7806 u118 118),Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3831,(R Z7813 u118 118),(R u1 Z4 1)⟩,⟨(R u79 Z785 79),Z5145,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z6072 u70 70),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3063 127),(R Z6891 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4398 u90 90),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5308 u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u38 Z2362 38),(R Z6312 u85 85),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3236 63),(R (R Z7036 u70 70) u118 118),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z460,(R Z4773 u84 84),Z460,Z460⟩,⟨Z1410,(R (R Z5637 u42 42) u106 106),Z1410,Z1410⟩,⟨(R u113 Z2570 113),(R Z6584 u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3394,Z7361,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z645 79),Z4964,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5860,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u127 Z2852 127),(R Z6743 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3619,Z7648,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z922,Z5187,Z922,Z922⟩,⟨(R Z2134 u106 106),(R Z6098 u70 70),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3106,(R Z6959 u70 70),Z3106,Z3106⟩⟩,⟨⟨Z300,Z4542,Z300,Z300⟩,⟨(R Z1286 u90 90),(R (R Z5489 u42 42) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6432 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),Z7101,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z512,(R (R Z4831 u42 42) u106 106),Z512,Z512⟩,⟨(R Z1468 u30 30),(R (R Z5732 u42 42) u106 106),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2636 113),Z6628,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R (R Z7418 u85 85) u108 108),Z3456,Z3456⟩⟩,⟨⟨(R Z694 u30 30),Z5008,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z5968,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6781 u85 85),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,⟨Z3682,Z7677,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4022 u42 42) u106 106),Z88,Z88⟩,⟨(R u18 Z972 18),(R (R Z5234 u84 84) u90 90),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z2249,Z6147,Z2249,Z2249⟩,⟨(R u63 Z3140 63),(R Z6981 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z354,(R (R Z4659 u42 42) u106 106),Z354,Z354⟩,⟨Z1363,(R Z5527 u90 90),Z1363,Z1363⟩,⟨(R u49 Z2509 49),(R Z6476 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3273 63),Z7142,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z565,(R (R Z4883 u42 42) u106 106),Z565,Z565⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5752,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨Z2684,(R (R Z6684 u108 108) u118 118),Z2684,Z2684⟩,⟨Z3506,(R Z7592 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z731 15),Z5051,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1929 38),Z6007,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2956 113),(R Z6824 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3730,Z7744,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4162 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5265 u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2330,Z6255,Z2330,Z2330⟩,⟨(R Z3200 u30 30),(R (R Z7011 u70 70) u108 108),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4734 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R (R (R Z5567 u42 42) u90 90) u106 106),Z1394,Z1394⟩,⟨(R u113 Z2536 113),Z6555,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3325,Z7322,Z3325,Z3325⟩⟩,⟨⟨Z603,Z4915,Z603,Z603⟩,⟨(R u94 Z1645 94),(R (R Z5840 u42 42) u106 106),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u38 Z2767 38),(R Z6715 u70 70),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3574,Z7620,Z3574,Z3574⟩⟩,⟨⟨(R u79 Z752 79),(R Z5102 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2001 u40 40),(R Z6030 u70 70),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6861 u118 118),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3767,(R Z7774 u118 118),Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3843,(R Z7842 u118 118),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),Z5166,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z2104 u42 42),(R (R Z6083 u70 70) u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3079,(R Z6898 u70 70),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4442 u42 42) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5420 u90 90),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2371 u42 42),(R Z6336 u85 85),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u63 Z3240 63),(R Z7063 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨Z480,(R Z4780 u84 84),Z480,Z480⟩,⟨Z1414,(R (R Z5689 u42 42) u106 106),Z1414,Z1414⟩,⟨(R u49 Z2595 49),(R Z6595 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3403,Z7374,Z3403,Z3403⟩⟩,⟨⟨(R u79 Z656 79),(R Z4973 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1787 u36 36),Z5869,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2870,Z6747,Z2870,Z2870⟩,⟨Z3637,(R Z7655 u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3878,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨Z935,(R Z5214 u84 84),Z935,Z935⟩,⟨Z2198,Z6108,Z2198,Z2198⟩,⟨Z3115,(R (R Z6966 u70 70) u108 108),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4622 u42 42) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1296 18),(R (R Z5493 u42 42) u106 106),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6442 u118 118),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),Z7108,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4851,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u94 Z1479 94),(R (R Z5736 u42 42) u106 106),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2654,Z6663,Z2654,Z2654⟩,⟨Z3463,(R (R Z7432 u85 85) u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z5029 u42 42) u106 106),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R u100 Z1868 100) u108 108),Z5980,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u49 Z2921 49),Z6809,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3688,(R Z7681 u108 108),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z979,(R Z5243 u84 84),Z979,Z979⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6152 u108 108),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z6996 u70 70) u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4666 u42 42) u106 106),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1370,(R (R (R Z5535 u42 42) u90 90) u106 106),Z1370,Z1370⟩,⟨(R u49 Z2516 49),Z6492,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3293 127),(R Z7150 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z580,(R (R Z4887 u42 42) u106 106),Z580,Z580⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5820 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2695 u84 84),(R Z6694 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3521,Z7596,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z737 15),Z5055,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1933 38),(R Z6012 u108 108),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2972,Z6828,Z2972,Z2972⟩,⟨Z3738,(R Z7757 u118 118),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z158,Z4178,Z158,Z158⟩,⟨Z1142,(R Z5287 u84 84),Z1142,Z1142⟩,⟨Z2342,Z6270,Z2342,Z2342⟩,⟨Z3209,(R Z7015 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z429,Z4745,Z429,Z429⟩,⟨Z1398,(R (R (R Z5571 u42 42) u90 90) u106 106),Z1398,Z1398⟩,⟨Z2541,Z6560,Z2541,Z2541⟩,⟨Z3345,(R Z7330 u118 118),Z3345,Z3345⟩⟩,⟨⟨(R Z613 u108 108),(R Z4924 u84 84),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u88 Z1650 88),(R (R Z5844 u42 42) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u63 Z2811 63),(R Z6722 u70 70),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3579,(R (R Z7625 u108 108) u118 118),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z757 79),(R Z5109 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z2007 104),(R Z6039 u70 70),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z3018,(R Z6875 u108 108),Z3018,Z3018⟩,⟨Z3774,(R (R Z7789 u108 108) u118 118),Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R (R Z7846 u108 108) u118 118),(R u65 Z20 65)⟩,⟨Z810,(R (R Z5172 u42 42) u106 106),Z810,Z810⟩,⟨Z2109,(R Z6088 u70 70),Z2109,Z2109⟩,⟨Z3088,(R Z6920 u70 70),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4486 u42 42) u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1242,(R (R Z5447 u42 42) u106 106),Z1242,Z1242⟩,⟨Z2390,Z6410,Z2390,Z2390⟩,⟨(R u127 Z3248 127),Z7067,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4806 u42 42) u106 106),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1439,Z5699,Z1439,Z1439⟩,⟨(R u49 Z2610 49),Z6608,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3417,(R Z7389 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z660 79),(R Z4978 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 Z1796 100),Z5915,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6770,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3644,Z7659,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z943 u17 17),(R (R Z5222 u84 84) u90 90),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2231,Z6120,Z2231,Z2231⟩,⟨(R Z3121 u108 108),(R Z6972 u70 70),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z335 79),Z4638,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u18 Z1303 18),Z5504,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2454,Z6454,Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R Z7116 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z544 79),Z4855,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1499 u85 85),Z5742,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2669,(R Z6674 u108 108),Z2669,Z2669⟩,⟨Z3488,Z7568,Z3488,Z3488⟩⟩,⟨⟨Z710,(R (R Z5036 u42 42) u106 106),Z710,Z710⟩,⟨Z1911,Z5990,Z1911,Z1911⟩,⟨Z2935,Z6814,Z2935,Z2935⟩,⟨Z3704,(R Z7685 u118 118),Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z113,(R Z4066 u90 90),Z113,Z113⟩,⟨(R u18 Z986 18),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨Z2300,(R Z6164 u118 118),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R Z7000 u70 70),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4682,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1381,(R Z5540 u90 90),Z1381,Z1381⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),(R Z7166 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z586,Z4896,Z586,Z586⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5824,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6702 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3539,Z7602,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z744 79),(R Z5062 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1943 38),Z6018,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2986 u42 42),(R Z6846 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩,⟨Z3758,(R Z7762 u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4238 u84 84),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u88 Z1162 88),(R (R (R Z5294 u42 42) u84 84) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2347,Z6280,Z2347,Z2347⟩,⟨(R u94 Z3216 94),(R (R Z7028 u70 70) u108 108),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4751 u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1402,(R Z5585 u90 90),Z1402,Z1402⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6566,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3355,Z7339,Z3355,Z3355⟩⟩,⟨⟨(R Z617 u108 108),(R Z4933 u84 84),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5848 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6727 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3595,Z7629,Z3595,Z3595⟩⟩,⟨⟨(R u15 Z761 15),Z5116,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2015,(R Z6052 u70 70),Z2015,Z2015⟩,⟨(R u127 Z3045 127),(R Z6879 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3800,Z7795,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,Z7850,(R u65 Z25 65)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R Z5176 u42 42) u106 106),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z2128,(R Z6092 u70 70),Z2128,Z2128⟩,⟨Z3094,(R (R Z6930 u70 70) u118 118),Z3094,Z3094⟩⟩,⟨⟨Z258,Z4530,Z258,Z258⟩,⟨Z1274,(R (R Z5481 u42 42) u106 106),Z1274,Z1274⟩,⟨(R Z2398 u102 102),Z6416,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3252 127),Z7095,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R (R Z4819 u42 42) u90 90) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5728,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2632 113),Z6619,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,(R Z7395 u118 118),Z3437,Z3437⟩⟩,⟨⟨Z682,(R (R Z4995 u42 42) u106 106),Z682,Z682⟩,⟨(R u100 Z1848 100),(R Z5956 u70 70),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u88 Z2892 88),Z6775,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3661,(R Z7665 u118 118),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3994 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z965 u84 84),(R (R (R (R Z5228 u42 42) u84 84) u90 90) u106 106),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2238 u108 108),Z6132,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),(R (R Z6977 u70 70) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4652 u42 42) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1344,(R Z5520 u90 90),Z1344,Z1344⟩,⟨(R Z2479 u40 40),Z6464,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3269 63),Z7134,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4876 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5747,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨(R Z2673 u36 36),(R Z6679 u108 108),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3495,(R Z7576 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5040 u42 42) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1919 u102 102),Z5995,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),Z6819,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3722,(R Z7739 u118 118),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4110,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1038,(R (R (R Z5261 u42 42) u84 84) u106 106),Z1038,Z1038⟩,⟨Z2326,Z6244,Z2326,Z2326⟩,⟨Z3182,(R Z7006 u70 70),Z3182,Z3182⟩⟩,⟨⟨Z406,Z4714,Z406,Z406⟩,⟨Z1389,(R Z5562 u90 90),Z1389,Z1389⟩,⟨(R u113 Z2530 113),Z6548,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3318,Z7171,Z3318,Z3318⟩⟩,⟨⟨Z593,(R Z4904 u84 84),Z593,Z593⟩,⟨(R (R Z1628 u24 24) u30 30),Z5832,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R (R Z2750 u85 85) u118 118),Z6707,(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3560,(R Z7610 u118 118),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z748 79),(R Z5069 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z6024 u118 118),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2992,Z6857,Z2992,Z2992⟩,⟨Z3762,Z7767,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R Z4371 u90 90),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5299 u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2352,Z6290,Z2352,Z2352⟩,⟨(R u63 Z3232 63),(R (R Z7032 u70 70) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4765,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1406,(R (R Z5632 u42 42) u106 106),Z1406,Z1406⟩,⟨(R u49 Z2549 49),Z6572,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3375,Z7354,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z622 15),Z4955,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5852 u42 42) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2846 127),Z6732,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3615,Z7643,Z3615,Z3615⟩⟩,⟨⟨(R u15 Z765 15),Z5140,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6063 u70 70),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z3056 127),(R Z6883 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z3827,(R Z7809 u108 108),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3832,(R Z7815 u118 118),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),Z5146,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,(R Z6078 u70 70),Z2083,Z2083⟩,⟨Z3068,(R Z6893 u70 70),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z200 1),(R Z4406 u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5309 u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u38 Z2363 38),(R Z6316 u85 85),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3237 63),(R Z7053 u85 85),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z465,(R Z4776 u84 84),Z465,Z465⟩,⟨Z1411,(R (R Z5656 u42 42) u106 106),Z1411,Z1411⟩,⟨(R u113 Z2575 113),Z6587,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3395,(R Z7365 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z646 79),(R Z4966 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,Z5861,Z1765,Z1765⟩,⟨Z2855,Z6744,Z2855,Z2855⟩,⟨Z3620,Z7649,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z923,Z5189,Z923,Z923⟩,⟨Z2135,(R Z6099 u70 70),Z2135,Z2135⟩,⟨Z3108,(R Z6961 u70 70),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z302 15),Z4543,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1287,(R (R Z5490 u42 42) u106 106),Z1287,Z1287⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6436,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R Z7102 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4832,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1469 u30 30),(R (R Z5733 u42 42) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2645,(R Z6655 u108 108),Z2645,Z2645⟩,⟨Z3458,(R Z7422 u85 85),Z3458,Z3458⟩⟩,⟨⟨(R Z695 u30 30),Z5009,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5970 u85 85),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2912,(R Z6790 u85 85),Z2912,Z2912⟩,⟨Z3683,(R Z7678 u108 108),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4024 u42 42) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u18 Z973 18),(R Z5236 u84 84),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z2252,Z6148,Z2252,Z2252⟩,⟨(R u127 Z3151 127),(R Z6992 u70 70),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z364,(R (R Z4660 u42 42) u106 106),Z364,Z364⟩,⟨Z1364,(R Z5529 u90 90),Z1364,Z1364⟩,⟨(R u49 Z2511 49),Z6482,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),Z7144,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z569,(R (R Z4884 u42 42) u106 106),Z569,Z569⟩,⟨Z1553,(R (R Z5817 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u100 Z2685 100),(R Z6686 u108 108),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3510,Z7593,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z732 15),Z5052,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1930 38),Z6008,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2958 113),Z6825,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3732,Z7745,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4164 u42 42) u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1049 u17 17),(R Z5266 u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2338,Z6256,Z2338,Z2338⟩,⟨(R Z3201 u30 30),(R Z7012 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4737 u90 90),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1395,(R (R (R Z5568 u42 42) u90 90) u106 106),Z1395,Z1395⟩,⟨(R u113 Z2537 113),Z6556,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3326,(R Z7327 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z605,Z4917,Z605,Z605⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5841 u42 42) u106 106),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R Z2775 u22 22),(R Z6718 u70 70),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3575,Z7622,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z753 79),(R Z5104 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2002 u40 40),(R Z6031 u70 70),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6862,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3769,Z7775,Z3769,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3847,(R Z7843 u108 108),(R u1 Z16 1)⟩,⟨(R u79 Z790 79),Z5167,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2105 u42 42),(R (R Z6084 u70 70) u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3085,(R (R Z6899 u70 70) u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4444 u42 42) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1235,(R (R (R Z5424 u42 42) u90 90) u106 106),Z1235,Z1235⟩,⟨Z2377,(R (R Z6344 u85 85) u118 118),Z2377,Z2377⟩,⟨(R u63 Z3241 63),Z7064,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z481 u42 42),(R Z4781 u84 84),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1426,(R (R Z5690 u42 42) u106 106),Z1426,Z1426⟩,⟨(R u49 Z2597 49),(R Z6596 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3405,(R Z7375 u118 118),Z3405,Z3405⟩⟩,⟨⟨(R u79 Z657 79),(R Z4975 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1788 u36 36),Z5870,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2880 u40 40),(R Z6764 u85 85),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3639,Z7656,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z939 u17 17),(R (R (R Z5215 u42 42) u84 84) u106 106),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z2212,(R Z6112 u85 85),Z2212,Z2212⟩,⟨(R Z3118 u108 108),(R Z6967 u70 70),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4624 u42 42) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u18 Z1297 18),Z5495,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6443 u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),Z7109,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4852 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 Z1480 94),(R (R Z5737 u42 42) u106 106),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2658,(R Z6667 u118 118),Z2658,Z2658⟩,⟨Z3464,(R (R Z7451 u85 85) u118 118),Z3464,Z3464⟩⟩,⟨⟨Z704,Z5030,Z704,Z704⟩,⟨Z1871,Z5982,Z1871,Z1871⟩,⟨(R u49 Z2927 49),Z6810,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3697,Z7682,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4038,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z980,(R Z5245 u84 84),Z980,Z980⟩,⟨(R (R Z2266 u36 36) u42 42),Z6156,(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3162 127),(R Z6997 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4668 u42 42) u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1371,(R Z5537 u90 90),Z1371,Z1371⟩,⟨(R u49 Z2518 49),Z6534,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),(R Z7163 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z581,(R (R Z4888 u42 42) u106 106),Z581,Z581⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5821 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,(R Z6695 u118 118),Z2700,Z2700⟩,⟨Z3524,Z7597,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z741 15),Z5056,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1934 38),Z6014,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2976,Z6840,Z2976,Z2976⟩,⟨Z3739,(R Z7759 u108 108),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z162,Z4186,Z162,Z162⟩,⟨(R Z1153 u24 24),(R Z5288 u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2343,Z6272,Z2343,Z2343⟩,⟨(R u94 Z3210 94),(R Z7024 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u65 Z434 65),Z4746,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1399,(R Z5573 u90 90),Z1399,Z1399⟩,⟨(R u49 Z2542 49),(R Z6562 u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,Z7331,Z3351,Z3351⟩⟩,⟨⟨(R Z614 u108 108),(R Z4925 u84 84),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5845 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2814 63),(R Z6723 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3589,(R Z7626 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z758,(R Z5111 u90 90),Z758,Z758⟩,⟨(R u104 Z2009 104),(R Z6040 u70 70),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3024 63),(R (R Z6876 u108 108) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3793,(R Z7790 u108 108),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R Z7847 u108 108),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5173 u42 42) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2121,(R Z6089 u70 70),Z2121,Z2121⟩,⟨Z3089,(R Z6922 u70 70),Z3089,Z3089⟩⟩,⟨⟨(R (R Z244 u70 70) u85 85),Z4502,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨Z1247,(R (R Z5457 u42 42) u106 106),Z1247,Z1247⟩,⟨(R (R Z2395 u102 102) u106 106),Z6411,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3249 127),(R Z7069 u85 85),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z486,(R Z4813 u90 90),Z486,Z486⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5725 u42 42) u106 106),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2621 113),(R Z6612 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3418,(R Z7391 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z669,Z4980,Z669,Z669⟩,⟨(R u100 Z1799 100),Z5930,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6771,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3647,(R Z7662 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3886,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨Z960,(R (R Z5223 u84 84) u90 90),Z960,Z960⟩,⟨Z2235,Z6124,Z2235,Z2235⟩,⟨(R Z3122 u108 108),(R Z6973 u70 70),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4642,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u18 Z1308 18),(R Z5510 u90 90),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨(R Z2475 u40 40),Z6455,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3266 63),Z7117,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4856,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5744,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R Z2670 u36 36),(R Z6675 u108 108),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3489,(R Z7573 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u94 Z713 94),(R (R Z5037 u42 42) u106 106),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1912,Z5991,Z1912,Z1912⟩,⟨(R u113 Z2940 113),Z6815,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3706,Z7686,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4078,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,(R Z5252 u84 84),Z990,Z990⟩,⟨Z2317,Z6168,Z2317,Z2317⟩,⟨(R u127 Z3166 127),(R Z7001 u70 70),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4690,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1382,(R Z5541 u90 90),Z1382,Z1382⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3300 127),Z7167,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z587,Z4898,Z587,Z587⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5826,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R Z6703 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,Z7604,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z745 79),(R Z5065 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1944 38),Z6019,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2989 u42 42),Z6847,(R Z2989 u42 42),(R Z2989 u42 42)⟩,⟨Z3759,Z7763,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4242 u84 84),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u88 Z1165 88),(R (R (R Z5295 u42 42) u84 84) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2348,Z6282,Z2348,Z2348⟩,⟨(R u94 Z3219 94),(R (R (R Z7029 u70 70) u108 108) u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u65 Z446 65),Z4757,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1403,(R (R Z5591 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u49 Z2546 49),Z6567,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,Z7340,Z3357,Z3357⟩⟩,⟨⟨Z618,(R Z4934 u84 84),Z618,Z618⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5849 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z2837 127),(R Z6728 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3596,(R Z7630 u118 118),Z3596,Z3596⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z5120 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2029,(R Z6054 u70 70),Z2029,Z2029⟩,⟨(R u127 Z3049 127),Z6880,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3813,(R Z7796 u118 118),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,(R Z7852 u118 118),(R u65 Z26 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R (R Z5177 u42 42) u106 106),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨(R Z2130 u106 106),(R (R Z6094 u70 70) u118 118),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3096,(R Z6931 u70 70),Z3096,Z3096⟩⟩,⟨⟨(R u38 Z260 38),Z4534,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R Z1282 u90 90),Z5484,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6428,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),Z7097,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4820 u90 90),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨(R Z1445 u84 84),Z5729,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2633 113),Z6620,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,Z7396,Z3451,Z3451⟩⟩,⟨⟨Z689,Z5004,Z689,Z689⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5959,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6776,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3675,(R Z7673 u108 108),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z966 u84 84),(R (R Z5229 u84 84) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2240 u108 108),Z6135,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),(R Z6978 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4654 u42 42) u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1345,(R Z5521 u90 90),Z1345,Z1345⟩,⟨(R u104 Z2494 104),Z6472,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3270 63),(R Z7135 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4877,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5749,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨Z2678,(R (R Z6681 u108 108) u118 118),Z2678,Z2678⟩,⟨Z3496,Z7588,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5041 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1920 u102 102),Z5996,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),Z6820,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3725,Z7740,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4134 u90 90),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z5262 u84 84),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨Z2327,Z6246,Z2327,Z2327⟩,⟨Z3194,(R (R Z7007 u70 70) u118 118),Z3194,Z3194⟩⟩,⟨⟨(R u1 Z408 1),Z4722,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,(R Z5563 u90 90),Z1390,Z1390⟩,⟨(R u113 Z2531 113),(R Z6551 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3319,(R Z7172 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z594,(R Z4907 u90 90),Z594,Z594⟩,⟨(R Z1629 u30 30),Z5833,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2755,(R Z6711 u118 118),Z2755,Z2755⟩,⟨Z3563,Z7611,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z749 79),(R Z5071 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1977,Z6026,Z1977,Z1977⟩,⟨Z3002,(R Z6858 u108 108),Z3002,Z3002⟩,⟨Z3763,(R Z7768 u118 118),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4378 u90 90),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5302 u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u38 Z2356 38),Z6292,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3233 63),(R Z7033 u70 70),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4770 u84 84) u90 90),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1407,(R (R Z5634 u42 42) u106 106),Z1407,Z1407⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6579,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3378,(R Z7357 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4959 u42 42) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨(R u127 Z2847 127),Z6735,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3616,Z7644,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5141 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6064 u70 70),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z3057 127),(R Z6885 u70 70),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z3828,(R (R Z7810 u108 108) u118 118),Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,Z7816,(R u1 Z9 1)⟩,⟨(R u79 Z787 79),Z5147,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2096,(R Z6080 u70 70),Z2096,Z2096⟩,⟨Z3071,(R (R Z6896 u70 70) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z201 1),(R Z4410 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5310 u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2364,(R (R Z6330 u85 85) u108 108),Z2364,Z2364⟩,⟨(R u63 Z3238 63),Z7055,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z470,(R (R (R Z4777 u42 42) u84 84) u106 106),Z470,Z470⟩,⟨Z1412,Z5662,Z1412,Z1412⟩,⟨(R (R Z2593 u82 82) u118 118),Z6588,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3397,Z7369,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z647 79),(R Z4968 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1782,Z5862,Z1782,Z1782⟩,⟨Z2859,Z6745,Z2859,Z2859⟩,⟨Z3632,(R Z7650 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,(R (R Z5208 u84 84) u90 90),Z924,Z924⟩,⟨Z2189,(R Z6100 u70 70),Z2189,Z2189⟩,⟨Z3110,(R Z6963 u70 70),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z305 15),Z4546,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u18 Z1290 18),(R (R Z5491 u42 42) u106 106),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6437,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),Z7104,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4836,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1470 u30 30),(R (R Z5734 u42 42) u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2647,(R Z6656 u108 108),Z2647,Z2647⟩,⟨Z3460,(R Z7424 u85 85),Z3460,Z3460⟩⟩,⟨⟨(R Z696 u30 30),Z5010,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u100 Z1860 100),Z5978,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2917 49),Z6806,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3684,(R Z7679 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4026,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u18 Z974 18),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2261,(R Z6150 u108 108),Z2261,Z2261⟩,⟨(R u127 Z3152 127),(R Z6993 u70 70),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4662 u42 42) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1366,(R Z5531 u90 90),Z1366,Z1366⟩,⟨(R u49 Z2514 49),(R Z6488 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3291 127),(R Z7147 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z578,(R (R Z4885 u42 42) u106 106),Z578,Z578⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5818 u42 42) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2687 100),(R Z6688 u108 108),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3517,Z7594,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z734 15),Z5053,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1931 38),(R Z6010 u108 108),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2961,Z6826,Z2961,Z2961⟩,⟨Z3733,(R Z7746 u118 118),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z139,Z4170,Z139,Z139⟩,⟨Z1129,(R Z5267 u84 84),Z1129,Z1129⟩,⟨Z2339,Z6260,Z2339,Z2339⟩,⟨(R Z3202 u30 30),(R Z7013 u70 70),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u1 Z424 1),Z4740,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1396,(R (R (R Z5569 u42 42) u90 90) u106 106),Z1396,Z1396⟩,⟨(R u113 Z2538 113),Z6558,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3327,Z7328,Z3327,Z3327⟩⟩,⟨⟨Z608,Z4919,Z608,Z608⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R Z5842 u42 42) u106 106),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2806,(R Z6719 u70 70),Z2806,Z2806⟩,⟨Z3577,(R Z7623 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u79 Z754 79),(R Z5107 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z2004 104),(R Z6032 u70 70),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6870,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3771,(R Z7787 u108 108),Z3771,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3848,(R (R Z7844 u108 108) u118 118),(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z791 79),Z5169,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2107 u42 42),(R Z6086 u70 70),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3086,(R Z6900 u70 70),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z213 1),Z4454,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1236,(R Z5430 u90 90),Z1236,Z1236⟩,⟨Z2378,Z6404,Z2378,Z2378⟩,⟨(R u63 Z3244 63),Z7065,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4782 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1427,(R (R Z5691 u42 42) u106 106),Z1427,Z1427⟩,⟨(R u49 Z2598 49),Z6599,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3412,Z7376,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z658 79),(R Z4976 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1789 u36 36),Z5871,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2881 u24 24),Z6767,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3641,Z7657,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z940 u17 17),(R Z5218 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2215,Z6117,Z2215,Z2215⟩,⟨Z3119,(R Z6968 u70 70),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z328 79),Z4630,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1298,Z5497,Z1298,Z1298⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6444 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R Z7113 u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4853,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1483 94),Z5739,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2665,(R Z6668 u118 118),Z2665,Z2665⟩,⟨Z3465,(R Z7465 u85 85),Z3465,Z3465⟩⟩,⟨⟨(R u94 Z707 94),Z5032,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u38 Z1873 38),Z5983,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2930 49),Z6812,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3699,(R Z7683 u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u18 Z984 18),(R Z5246 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R (R Z2268 u36 36) u42 42),Z6159,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6998 u70 70),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4670 u42 42) u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1375,(R Z5538 u90 90),Z1375,Z1375⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6535,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3296 127),(R Z7164 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z583,Z4890,Z583,Z583⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5822 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6696 u118 118),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3525,(R Z7600 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5059 u84 84) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1941 38),Z6015,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2978,Z6844,Z2978,Z2978⟩,⟨Z3746,(R Z7760 u108 108),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4199 u84 84) u90 90),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1154 u24 24),(R Z5291 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2344,(R Z6276 u108 108),Z2344,Z2344⟩,⟨(R u94 Z3213 94),(R (R Z7025 u70 70) u118 118),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u65 Z437 65),Z4747,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1400,(R Z5580 u90 90),Z1400,Z1400⟩,⟨(R u49 Z2543 49),(R Z6563 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,Z7333,Z3352,Z3352⟩⟩,⟨⟨(R Z615 u108 108),(R Z4926 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5846 u42 42) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z2815 63),(R Z6725 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3591,Z7627,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z759 15),(R Z5112 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u104 Z2010 104),(R (R Z6042 u70 70) u85 85),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3025 63),(R Z6877 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3794,Z7793,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R (R Z7848 u108 108) u118 118),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5174 u42 42) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2122,(R Z6090 u70 70),Z2122,Z2122⟩,⟨Z3091,(R Z6924 u70 70),Z3091,Z3091⟩⟩,⟨⟨Z249,Z4522,Z249,Z249⟩,⟨Z1254,Z5460,Z1254,Z1254⟩,⟨(R (R Z2396 u102 102) u106 106),Z6412,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3250 127),(R Z7079 u85 85),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z496,(R Z4815 u90 90),Z496,Z496⟩,⟨(R (R Z1442 u84 84) u90 90),Z5726,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2622 113),Z6616,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3420,Z7392,Z3420,Z3420⟩⟩,⟨⟨Z671,(R (R Z4984 u42 42) u106 106),Z671,Z671⟩,⟨Z1817,(R Z5954 u70 70),Z1817,Z1817⟩,⟨(R (R Z2885 u24 24) u40 40),Z6773,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3649,Z7663,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3974,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,(R (R Z5224 u84 84) u90 90),Z961,Z961⟩,⟨(R Z2236 u108 108),Z6130,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3123 u108 108),(R Z6974 u70 70),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4646,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1311 u30 30),(R (R (R Z5514 u42 42) u90 90) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2476 u40 40),Z6456,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3267 63),Z7129,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4857,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1529 94),Z5745,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2671 u36 36),(R Z6676 u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3491,Z7574,Z3491,Z3491⟩⟩,⟨⟨(R u94 Z716 94),(R (R Z5038 u42 42) u106 106),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1917,Z5992,Z1917,Z1917⟩,⟨(R u113 Z2943 113),(R Z6816 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3719,(R Z7687 u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4096 u42 42) u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z995 u24 24),(R Z5254 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2318,(R Z6236 u85 85),Z2318,Z2318⟩,⟨Z3175,(R (R Z7004 u70 70) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4698,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1387,(R (R (R Z5559 u42 42) u90 90) u106 106),Z1387,Z1387⟩,⟨(R u113 Z2528 113),Z6546,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3316,(R Z7168 u118 118),Z3316,Z3316⟩⟩,⟨⟨Z588,Z4899,Z588,Z588⟩,⟨Z1606,Z5829,Z1606,Z1606⟩,⟨(R u113 Z2738 113),(R Z6704 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,(R Z7607 u108 108),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z6022 u118 118),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R Z2990 u42 42),Z6848,(R Z2990 u42 42),(R Z2990 u42 42)⟩,⟨Z3760,(R Z7764 u118 118),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z172,(R Z4251 u84 84),Z172,Z172⟩,⟨(R Z1181 u85 85),(R (R (R Z5296 u42 42) u84 84) u106 106),(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨(R u38 Z2350 38),(R Z6286 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u94 Z3222 94),(R (R Z7030 u70 70) u108 108),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4761 u42 42) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,(R (R Z5601 u42 42) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2547 49),Z6568,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R Z7341 u118 118),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z619 15),(R Z4935 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5850 u42 42) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z2840 127),(R (R Z6729 u70 70) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,Z7631,Z3613,Z3613⟩⟩,⟨⟨(R u15 Z763 15),Z5125,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6056 u70 70),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u127 Z3050 127),(R Z6881 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z3823,Z7805,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),Z5178,(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨(R Z2131 u106 106),(R (R Z6095 u70 70) u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3099,(R (R Z6934 u70 70) u85 85),Z3099,Z3099⟩⟩,⟨⟨(R u38 Z262 38),Z4538,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1283 u90 90),Z5487,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z6430 u108 108),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3254 127),Z7098,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4822 u90 90),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5730,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u113 Z2634 113),(R Z6623 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R Z7397 u118 118),Z3452,Z3452⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5005 u42 42) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5960,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u88 Z2903 88),(R Z6777 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3677,Z7674,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4006,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z967 u84 84),(R (R Z5230 u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2241,Z6136,Z2241,Z2241⟩,⟨(R u63 Z3137 63),(R Z6979 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z349,(R (R Z4656 u42 42) u106 106),Z349,Z349⟩,⟨Z1351,(R Z5524 u90 90),Z1351,Z1351⟩,⟨(R u104 Z2495 104),(R Z6473 u108 108),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3271 63),Z7136,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4880,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5750,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u100 Z2679 100),(R (R Z6682 u108 108) u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3498,Z7589,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z728 15),Z5044,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1922 u102 102),Z5998,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),Z6821,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3726,Z7742,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4146,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z5263 u84 84),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2328,Z6248,Z2328,Z2328⟩,⟨Z3198,(R Z7008 u70 70),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z411 1),Z4726,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1392,(R Z5565 u90 90),Z1392,Z1392⟩,⟨(R u113 Z2533 113),(R Z6552 u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,(R Z7297 u85 85),Z3320,Z3320⟩⟩,⟨⟨Z599,Z4910,Z599,Z599⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5838 u42 42) u106 106),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u38 Z2756 38),(R Z6712 u118 118),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3566,(R Z7618 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z750 79),(R Z5072 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1990,Z6027,Z1990,Z1990⟩,⟨(R Z3012 u106 106),Z6859,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3764,(R Z7771 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4390 u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u88 Z1216 88),(R Z5303 u84 84),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u38 Z2357 38),(R Z6310 u85 85),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3234 63),(R (R Z7034 u70 70) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z455,(R Z4771 u84 84),Z455,Z455⟩,⟨Z1408,(R (R Z5635 u42 42) u106 106),Z1408,Z1408⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6580,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3392,Z7359,Z3392,Z3392⟩⟩,⟨⟨(R u15 Z632 15),Z4960,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R (R Z1736 u36 36) u42 42),Z5857,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2849 127),Z6736,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3617,Z7646,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z767 15),Z5143,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6067 u70 70),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z3061 127),(R Z6888 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨Z3829,(R Z7811 u108 108),Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30668 ok30668)
