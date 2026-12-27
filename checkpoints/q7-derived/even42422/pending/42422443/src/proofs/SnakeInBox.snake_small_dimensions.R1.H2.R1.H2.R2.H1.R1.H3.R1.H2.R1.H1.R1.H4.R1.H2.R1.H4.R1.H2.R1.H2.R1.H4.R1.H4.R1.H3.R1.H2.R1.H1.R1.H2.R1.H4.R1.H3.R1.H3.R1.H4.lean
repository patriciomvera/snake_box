import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s26252 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119859854393372) (lf 57349) (lf 57349)) (node (lf 1941675) (lf 123151745286172) (lf 1941675) (lf 1941675)) (node (lf 1794139) (lf 990873288258060308) (lf 1794139) (lf 1794139)) (node (lf 70926889558125) (lf 8117450174931155845132) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 79174032212100) (lf 131952334995532) (lf 79174032212100) (lf 79174032212100)) (node (lf 66524279136281) (lf 1080963973643763766) (lf 66524279136281) (lf 66524279136281)) (node (lf 942187) (lf 108858027065392) (lf 942187) (lf 942187)) (node (lf 3178773) (lf 91262686642212) (lf 3178773) (lf 3178773))) (node (node (lf 14161207443) (lf 8264925050528321617936) (lf 14161207443) (lf 14161207443)) (node (lf 58829979623499) (lf 981902372551442508) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181262891) (lf 1062972121162809418) (lf 7181262891) (lf 7181262891)) (node (lf 3391821) (lf 1098971775351783466) (lf 3391821) (lf 3391821))) (node (node (lf 2214830105) (lf 1116988373152940056) (lf 2214830105) (lf 2214830105)) (node (lf 8043744303020015894674) (lf 1004396184519131144) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846315699) (lf 7453286321284087955464) (lf 16846315699) (lf 16846315699)) (node (lf 3416479) (lf 8117450199120411656248) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335431) (lf 107214061273134) (lf 1335431) (lf 1335431)) (node (lf 4362477615) (lf 1117005965339246620) (lf 4362477615) (lf 4362477615)) (node (lf 9224371956933029675210) (lf 122608700391460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 747678904554389524) (lf 2105591) (lf 2105591))) (node (node (lf 1155085) (lf 1008922877850550356) (lf 1155085) (lf 1155085)) (node (lf 11806208975238511067168) (lf 1080987063388209210) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8929278100447367282850) (lf 1004418177570586674) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 129749620228132) (lf 3178789) (lf 3178789))) (node (node (lf 3691192343) (lf 1116971880478670864) (lf 3691192343) (lf 3691192343)) (node (lf 42336231399437) (lf 954876379022393422) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314408036) (lf 1099005860212703327) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277145) (lf 1098979471933243440) (lf 3277145) (lf 3277145))) (node (node (lf 417827) (lf 117653516058648) (lf 417827) (lf 417827)) (node (lf 6241820693) (lf 1004418174752014344) (lf 6241820693) (lf 6241820693)) (node (lf 136905641205973) (lf 8560172030501967134728) (lf 136905641205973) (lf 136905641205973)) (node (lf 878301992559493136) (lf 8707809066472044118084) (lf 878301992559493136) (lf 878301992559493136)))) (node (node (node (lf 2483200005) (lf 1080971125167358006) (lf 2483200005) (lf 2483200005)) (node (lf 16308953267) (lf 136347764326428) (lf 16308953267) (lf 16308953267)) (node (lf 53332555702301) (lf 1004400584578973734) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067569) (lf 990873288056373268) (lf 8658067569) (lf 8658067569))) (node (node (lf 5301723147) (lf 1117015865977405536) (lf 5301723147) (lf 5301723147)) (node (lf 11953868503918561476612) (lf 113258019799104) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15906676933) (lf 1098983324787834936) (lf 15906676933) (lf 15906676933)) (node (lf 3227955) (lf 1098979471933243428) (lf 3227955) (lf 3227955))) (node (node (lf 1269787) (lf 8265096187314162008080) (lf 1269787) (lf 1269787)) (node (lf 13893197967) (lf 8855446078252865290324) (lf 13893197967) (lf 13893197967)) (node (lf 16040911023) (lf 8559955857719852957704) (lf 16040911023) (lf 16040911023)) (node (lf 3473761) (lf 1098993765584617520) (lf 3473761) (lf 3473761))) (node (node (lf 8486322024707295297670) (lf 981897974504865816) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134705007206549) (lf 76972189679628) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577781975) (lf 7453151215494289850380) (lf 16577781975) (lf 16577781975)) (node (lf 89619862355984) (lf 9003074085033454960744) (lf 89619862355984) (lf 89619862355984)))) (node (node (node (lf 4765048839) (lf 119859854393408) (lf 4765048839) (lf 4765048839)) (node (lf 93696104730989123407757334) (lf 8265069182209072152622) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 1044940128051331110) (lf 778331) (lf 778331)) (node (lf 3260675) (lf 7748515297854340235284) (lf 3260675) (lf 3260675))) (node (node (lf 10035244966473436856328) (lf 1116971880478343184) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 14430036103) (lf 123153624596544) (lf 14430036103) (lf 14430036103)) (node (lf 15503777959) (lf 945864779774967878) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 1099005860212703268) (lf 3178821) (lf 3178821))) (node (node (lf 270351) (lf 3892543512) (lf 270351) (lf 270351)) (node (lf 63228026216531) (lf 1080983765658763354) (lf 63228026216531) (lf 63228026216531)) (node (lf 17248952557) (lf 7231871349203642138632) (lf 17248952557) (lf 17248952557)) (node (lf 3457393) (lf 7748524321546269409330) (lf 3457393) (lf 3457393))) (node (node (lf 7046733833) (lf 119855089664024) (lf 7046733833) (lf 7046733833)) (node (lf 9076798001593970114710) (lf 81370236092436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956283577) (lf 891789696731316236) (lf 141303956283577) (lf 141303956283577)) (lf 131954482479128)))) (node (node (node (node (lf 90119) (lf 131954482479132) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 113254932774940) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961290) (lf 1062930883168428052) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020102025499227553884) (lf 7453376395475658784780) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 2885787659) (lf 13087244364) (lf 2885787659) (lf 2885787659)) (node (lf 8120639513) (lf 8855446061760190873654) (lf 8120639513) (lf 8120639513)) (node (lf 1925349) (lf 122609640030256) (lf 1925349) (lf 1925349)) (node (lf 3424537) (lf 990883183660941348) (lf 3424537) (lf 3424537))) (node (node (lf 1220629) (lf 819734301314039824) (lf 1220629) (lf 1220629)) (node (lf 99740291179273090748661770) (lf 117656066375756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726059) (lf 1044950569250971730) (lf 15906726059) (lf 15906726059)) (node (lf 3457359) (lf 909824986230177840) (lf 3457359) (lf 3457359))) (node (node (lf 2214797329) (lf 954863182198259736) (lf 2214797329) (lf 2214797329)) (node (lf 1744981) (lf 122604673695752) (lf 1744981) (lf 1744981)) (node (lf 68727597867123) (lf 9002812823478508863496) (lf 68727597867123) (lf 68727597867123)) (node (lf 3383707) (lf 8117477220718175928376) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 963877534318641198) (lf 1597579) (lf 1597579)) (node (lf 62126769446959) (lf 1080980466318344220) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956382669815962) (lf 122609103093796) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 882786895388770324) (lf 2056439) (lf 2056439))) (node (node (lf 42332338626565) (lf 981902379597906006) (lf 42332338626565) (lf 42332338626565)) (node (lf 96718788228421268019740704) (lf 116553870311488) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7047258181) (lf 882806688410271800) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 891810587452260388) (lf 3309861) (lf 3309861))) (node (node (lf 14429642899) (lf 963849490866470928) (lf 14429642899) (lf 14429642899)) (node (lf 59929625468997) (lf 9150566958536455831630) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175177957) (lf 6789032397843495747592) (lf 16175177957) (lf 16175177957)) (node (lf 3391835) (lf 1062957271447273520) (lf 3391835) (lf 3391835))) (node (node (lf 1315106069256880132) (lf 136347495432216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 64327672045637) (lf 1044909887320743944) (lf 64327672045637) (lf 64327672045637)) (node (lf 1117027414004498644) (lf 8560199052099731406856) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 89619861962768) (lf 9003002007648207601732) (lf 89619861962768) (lf 89619861962768)))) (node (node (node (lf 10000343173) (lf 13086752826) (lf 10000343173) (lf 10000343173)) (node (lf 16443187379) (lf 954858784151830574) (lf 16443187379) (lf 16443187379)) (node (lf 68725718556701) (lf 1004410480183771174) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 6789203541226405904404) (lf 8658034785) (lf 8658034785))) (node (node (lf 9731956871) (lf 131952335093872) (lf 9731956871) (lf 9731956871)) (node (lf 15369674949) (lf 1117009263874179136) (lf 15369674949) (lf 15369674949)) (node (lf 7047274567) (lf 1004413780731969604) (lf 7047274567) (lf 7047274567)) (node (lf 3522871) (lf 1062957271447273508) (lf 3522871) (lf 3522871))) (node (node (lf 6107389979) (lf 8265105194513416765456) (lf 6107389979) (lf 6107389979)) (node (lf 1974479) (lf 1080980467123880020) (lf 1974479) (lf 1974479)) (node (lf 62129856913457) (lf 801715503818375176) (lf 62129856913457) (lf 62129856913457)) (node (lf 3162467) (lf 1062977062656868400) (lf 3162467) (lf 3162467))) (node (node (lf 7046750245) (lf 963886874261880856) (lf 7046750245) (lf 7046750245)) (node (lf 1098999269653364884) (lf 1004410478438940684) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2039929) (lf 801717702841630732) (lf 2039929) (lf 2039929)) (lf 107214061027352))) (node (node (node (lf 13355786375) (lf 131954482479168) (lf 13355786375) (lf 13355786375)) (node (lf 100617327796375) (lf 8043744282121173909550) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827035) (lf 1099000915765919782) (lf 1827035) (lf 1827035)) (node (lf 3211529) (lf 9002893894868871446548) (lf 3211529) (lf 3211529))) (node (node (lf 10805715085) (lf 79169937702928) (lf 10805715085) (lf 10805715085)) (node (lf 13356277897) (lf 954876376337989708) (lf 13356277897) (lf 13356277897)) (node (lf 66528037642341) (lf 1044943972181205062) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293509) (lf 945847186716229670) (lf 3293509) (lf 3293509))) (node (node (lf 778255) (lf 116553869918232) (lf 778255) (lf 778255)) (node (lf 102158438002440724053245970) (lf 1117015861212676192) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679251) (lf 828737101985349640) (lf 7852679251) (lf 7852679251)) (node (lf 3178869) (lf 7748542335944778924082) (lf 3178869) (lf 3178869))) (node (node (lf 7046897673) (lf 1117024657037197336) (lf 7046897673) (lf 7046897673)) (node (lf 8120967255) (lf 122605479002132) (lf 8120967255) (lf 8120967255)) (node (lf 1121531563521933496) (lf 1044912086343614476) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 107214597963804)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819750800632234030) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96218744414351) (lf 123151745384476) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 91265840758820) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056879) (lf 8560199054298754662412) (lf 1056879) (lf 1056879))) (node (node (lf 9597722763) (lf 1008919579315667022) (lf 9597722763) (lf 9597722763)) (node (lf 11585104751532957909018) (lf 123151745286202) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 129749620613168) (lf 1925351) (lf 1925351)) (node (lf 3490077) (lf 97859890708516) (lf 3490077) (lf 3490077))) (node (node (lf 10182981046451145187346) (lf 1116971880478621712) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 129207314768011) (lf 119855089664076) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846250155) (lf 1099000918718709842) (lf 16846250155) (lf 16846250155)) (node (lf 3195219) (lf 1062947375842476080) (lf 3195219) (lf 3195219))) (node (node (lf 6509830161) (lf 4295442456) (lf 6509830161) (lf 6509830161)) (node (lf 5704933397) (lf 828737104602660872) (lf 5704933397) (lf 5704933397)) (node (lf 112434676557187077582389332) (lf 7748461248061741924360) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 95668450910254) (lf 7453376426261984362564) (lf 95668450910254) (lf 95668450910254)))) (node (node (node (lf 1089541) (lf 1080959579020197934) (lf 1089541) (lf 1089541)) (node (lf 7583703057) (lf 1080981565829988380) (lf 7583703057) (lf 7583703057)) (node (lf 53332555816989) (lf 122610311200804) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023663) (lf 1062930883167944724) (lf 2023663) (lf 2023663))) (node (node (lf 9887797112474035109892) (lf 117660831416406) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 614467) (lf 131948912148544) (lf 614467) (lf 614467)) (node (lf 7315693605) (lf 909828286174543928) (lf 7315693605) (lf 7315693605)) (node (lf 3162411) (lf 1044932977064558628) (lf 3162411) (lf 3162411))) (node (node (lf 963870385950048390) (lf 1116971880478769168) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12249124504285601153092) (lf 1117005965608026190) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584210991) (lf 8559919828922833928200) (lf 7584210991) (lf 7584210991)) (node (lf 3539291) (lf 1062958370958917680) (lf 3539291) (lf 3539291))) (node (node (lf 6912663591) (lf 117653516156952) (lf 6912663591) (lf 6912663591)) (node (lf 121510330785989) (lf 1098953083654496264) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986798647) (lf 8560280116893024223240) (lf 7986798647) (lf 7986798647)) (node (lf 954870333050617872) (lf 8707773038774536716358) (lf 954870333050617872) (lf 954870333050617872)))) (node (node (node (lf 13221666949) (lf 123156241842234) (lf 13221666949) (lf 13221666949)) (node (lf 1515669) (lf 1080959575597252654) (lf 1515669) (lf 1515669)) (node (lf 123709890978005) (lf 909818390569893926) (lf 123709890978005) (lf 123709890978005)) (node (lf 8657838145) (lf 7231952420594004721684) (lf 8657838145) (lf 8657838145))) (node (node (lf 13892968591) (lf 79168729710608) (lf 13892968591) (lf 13892968591)) (node (lf 47834057990151) (lf 1080981565829988416) (lf 47834057990151) (lf 47834057990151)) (node (lf 6912794663) (lf 1004423676336767044) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 1044946171204288548) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 8855419019271705673744) (lf 15944730714125) (lf 15944730714125)) (node (lf 16174932113) (lf 8855446079352376918102) (lf 16174932113) (lf 16174932113)) (node (lf 111225898279995991999184944) (lf 909801896485879816) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3178857) (lf 7305739413381651562546) (lf 3178857) (lf 3178857))) (node (node (lf 3825524745) (lf 116556554731544) (lf 3825524745) (lf 3825524745)) (node (lf 5839151175) (lf 1004418175020449804) (lf 5839151175) (lf 5839151175)) (node (lf 8121131065) (lf 990868890009763852) (lf 8121131065) (lf 8121131065)) (lf 10939367448))) (node (node (node (lf 13356032135) (lf 13087244352) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651826838) (lf 963865986091106350) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 882798991828877354) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 8707773011286746021908) (lf 3244301) (lf 3244301))) (node (node (lf 1543675923) (lf 1116971880478375952) (lf 1543675923) (lf 1543675923)) (node (lf 1613961) (lf 1117005965339246668) (lf 1613961) (lf 1613961)) (node (lf 16175145191) (lf 945866978798223434) (lf 16175145191) (lf 16175145191)) (node (lf 3227975) (lf 1098969576328527910) (lf 3227975) (lf 3227975))) (node (node (lf 1319055) (lf 131948911755288) (lf 1319055) (lf 1319055)) (node (lf 133605092925651) (lf 122609103093823) (lf 133605092925651) (lf 133605092925651)) (node (lf 7718199347) (lf 945830694041813000) (lf 7718199347) (lf 7718199347)) (node (lf 3342709) (lf 8560235103986494619698) (lf 3342709) (lf 3342709))) (node (node (lf 10994736881380318601250) (lf 927837185984806940) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6510256153) (lf 828743701672427540) (lf 6510256153) (lf 6510256153)) (node (lf 8389615707) (lf 7231925394598193938444) (lf 8389615707) (lf 8389615707)) (lf 5100560412)))) (node (node (node (node (lf 1335429) (lf 95668450885678) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260774) (lf 954876376337989660) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510733373595) (lf 6375735332) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 8560280119092047478796) (lf 974959) (lf 974959))) (node (node (lf 13624270987) (lf 113260637421646) (lf 13624270987) (lf 13624270987)) (node (lf 516151) (lf 131948912148538) (lf 516151) (lf 516151)) (node (lf 1925315) (lf 882803389875388466) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 111055640854564) (lf 3440927) (lf 3440927))) (node (node (lf 14295408787) (lf 963849490866372624) (lf 14295408787) (lf 14295408787)) (node (lf 1053962173196812426) (lf 1117024657037197388) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 68727060930667) (lf 1062972122370768988) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342675) (lf 945857082320945200) (lf 3342675) (lf 3342675))) (node (node (lf 1335331) (lf 136347495383064) (lf 1335331) (lf 1335331)) (node (lf 46734814781461) (lf 1004411577682149384) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936103172250566740) (lf 9002839845076273135624) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 107212047613968) (lf 8560199085085080240196) (lf 107212047613968) (lf 107212047613968)))) (node (node (node (lf 4630585349) (lf 107214598045750) (lf 4630585349) (lf 4630585349)) (node (lf 63225878470707) (lf 1080987063388209180) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555767885) (lf 134155384815652) (lf 53332555767885) (lf 53332555767885)) (node (lf 1958079) (lf 828743699055116308) (lf 1958079) (lf 1958079))) (node (node (lf 1171471) (lf 119859854671962) (lf 1171471) (lf 1171471)) (node (lf 1663171) (lf 981897974504865856) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 990893079467360312) (lf 15906709733) (lf 15906709733)) (node (lf 3326251) (lf 909828284765110308) (lf 3326251) (lf 3326251))) (node (node (lf 1677893641) (lf 8265069165716397735952) (lf 1677893641) (lf 1677893641)) (node (lf 12322920488879339945998) (lf 9150548947436481200212) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 6567707497755597504520) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 1062960569982206000) (lf 3318163) (lf 3318163))) (node (node (lf 819750800901554310) (lf 136347495530520) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117112149942421) (lf 76972189581324) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712130775) (lf 666609713080860684) (lf 16712130775) (lf 16712130775)) (node (lf 1008913528579162128) (lf 8707908148962381332554) (lf 1008913528579162128) (lf 1008913528579162128)))) (node (node (node (lf 2617319431) (lf 13086851136) (lf 2617319431) (lf 2617319431)) (node (lf 134152768077972) (lf 963865983540887598) (lf 134152768077972) (lf 134152768077972)) (node (lf 14832845012) (lf 1004418176765280294) (lf 14832845012) (lf 14832845012)) (node (lf 141303889133792) (lf 8560117993903508357140) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 10035172900632860393480) (lf 954842291477086224) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12027736550504384708614) (lf 1117012562409111616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1062972120760156228) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 1044956066809085988) (lf 3473729) (lf 3473729))) (node (node (lf 85837127537679366701088780) (lf 9150666003643397701648) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16175079569) (lf 1080981566635507798) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132188991536) (lf 1062924286098178056) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3260781) (lf 7453367409167124955186) (lf 3260781) (lf 3260781))) (node (node (lf 3288637449) (lf 1117010363385823256) (lf 3288637449) (lf 3288637449)) (node (lf 1108007568553951430) (lf 1044957718492545036) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 8560036924712169029644) (lf 136905775554793) (lf 136905775554793)) (lf 117658683621400))) (node (node (node (lf 1677860873) (lf 117660831105100) (lf 1677860873) (lf 1677860873)) (node (lf 35737953558553) (lf 100059853570102) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 1004423674591936554) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 8707854076080038838292) (lf 3440913) (lf 3440913))) (node (node (lf 5570453523) (lf 7600842263873569800208) (lf 5570453523) (lf 5570453523)) (node (lf 1663051) (lf 1008922871206674508) (lf 1663051) (lf 1663051)) (node (lf 16712081641) (lf 1044946177043005514) (lf 16712081641) (lf 16712081641)) (node (lf 3195211) (lf 909820588183650346) (lf 3195211) (lf 3195211))) (node (node (lf 1564823) (lf 954858784151683096) (lf 1564823) (lf 1564823)) (node (lf 133604958691475) (lf 105012487553032) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662515) (lf 1098953083654111240) (lf 16443662515) (lf 16443662515)) (node (lf 3187075) (lf 8707908135768241799218) (lf 3187075) (lf 3187075))) (node (node (lf 15772016811) (lf 113254932676636) (lf 15772016811) (lf 15772016811)) (node (lf 1549291054145634328) (lf 909808494965243924) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16846315739) (lf 8707691942095406694412) (lf 16846315739) (lf 16846315739)) (lf 113260637044764))))) (node (node (node (node (node (lf 90117) (lf 123151745048604) (lf 90117) (lf 90117)) (node (lf 15906201741) (lf 131948912050204) (lf 15906201741) (lf 15906201741)) (node (lf 51133398278219) (lf 1004423673115541524) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 8560172032700990390284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1138699) (lf 131954482479180) (lf 1138699) (lf 1138699)) (node (lf 4362543129) (lf 1116992771199598646) (lf 4362543129) (lf 4362543129)) (node (lf 942115) (lf 122608834625584) (lf 942115) (lf 942115)) (node (lf 3277077) (lf 828753594659684388) (lf 3277077) (lf 3277077))) (node (node (lf 14161240211) (lf 8855220860888101011472) (lf 14161240211) (lf 14161240211)) (node (lf 58829979639883) (lf 1008923970718318668) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960235) (lf 1099000918181838922) (lf 16040960235) (lf 16040960235)) (node (lf 3490125) (lf 8560172049193664806954) (lf 3490125) (lf 3490125))) (node (node (lf 2214830097) (lf 95665833492504) (lf 2214830097) (lf 2214830097)) (node (lf 8929188018558074372242) (lf 74771018940424) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16309182643) (lf 7748434226463977652232) (lf 16309182643) (lf 16309182643)) (node (lf 3506557) (lf 8560172056890246201400) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597575) (lf 927848737299611694) (lf 1597575) (lf 1597575)) (node (lf 3288719377) (lf 113258019799068) (lf 3288719377) (lf 3288719377)) (node (lf 8191345281055680184474) (lf 108858027065380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 81367081975828) (lf 2105583) (lf 2105583))) (node (node (lf 15944059559947) (lf 1080980471888609364) (lf 15944059559947) (lf 15944059559947)) (node (lf 11806492703664705568816) (lf 1117015860944044090) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876069) (lf 1004423675128807474) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 134148203610148) (lf 3195173) (lf 3195173))) (node (node (lf 5838675991) (lf 79173159223312) (lf 5838675991) (lf 5838675991)) (node (lf 59929625469003) (lf 8265105228598277226574) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429734148749317144652) (lf 5460866824533992112136) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3293529) (lf 909834881834975280) (lf 3293529) (lf 3293529))) (node (node (lf 1368227) (lf 119852807749656) (lf 1368227) (lf 1368227)) (node (lf 7852433477) (lf 990866691188293640) (lf 7852433477) (lf 7852433477)) (node (lf 16712114405) (lf 8707745983091911983112) (lf 16712114405) (lf 16712114405)) (node (lf 89619861815312) (lf 9002956971651933814852) (lf 89619861815312) (lf 89619861815312)))) (node (node (node (lf 4630683653) (lf 1116999922186387510) (lf 4630683653) (lf 4630683653)) (node (lf 1089971177395601554) (lf 95661807058990) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 68725987057693) (lf 860288695038050342) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 1044916484390125588) (lf 8658067553) (lf 8658067553))) (node (node (lf 5301723143) (lf 123156242071648) (lf 5301723143) (lf 5301723143)) (node (lf 11953940561512599404548) (lf 963886874261880896) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 891820484734795844) (lf 16443547845) (lf 16443547845)) (node (lf 3309875) (lf 909834881834975268) (lf 3309875) (lf 3309875))) (node (node (lf 3959660571) (lf 8855391997673941401616) (lf 3959660571) (lf 3959660571)) (node (lf 16040714439) (lf 9150593983432754987092) (lf 16040714439) (lf 16040714439)) (node (lf 16040714415) (lf 9002677715489687502856) (lf 16040714415) (lf 16040714415)) (node (lf 3490145) (lf 1044956066809086000) (lf 3490145) (lf 3490145))) (node (node (lf 3288653861) (lf 1008919572671741976) (lf 3288653861) (lf 3288653861)) (node (lf 134704470204565) (lf 122604942131212) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781943) (lf 8707529812508821061644) (lf 16577781943) (lf 16577781943)) (lf 107212048400400))) (node (node (node (lf 9597689991) (lf 123156241842240) (lf 9597689991) (lf 9597689991)) (node (lf 101717107957927) (lf 8265096203806836424750) (lf 101717107957927) (lf 101717107957927)) (node (lf 778327) (lf 1062954526560845862) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 8117450179329202356244) (lf 3285391) (lf 3285391))) (node (node (lf 9731956877) (lf 79173158895632) (lf 9731956877) (lf 9731956877)) (node (lf 8486466157489704943750) (lf 1117024657037197376) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 1004418178912763974) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3195205) (lf 1099008059235991588) (lf 3195205) (lf 3195205))) (node (node (lf 778273) (lf 4295196696) (lf 778273) (lf 778273)) (node (lf 50033618214931) (lf 1117012562677792858) (lf 50033618214931) (lf 50033618214931)) (node (lf 17248952553) (lf 8117315064743311228936) (lf 17248952553) (lf 17248952553)) (node (lf 3482023) (lf 8117459203021131530290) (lf 3482023) (lf 3482023))) (node (node (lf 3825606665) (lf 1080987063388209176) (lf 3825606665) (lf 3825606665)) (node (lf 6510272597) (lf 122605478903828) (lf 6510272597) (lf 6510272597)) (node (lf 141303956185273) (lf 909804095509233676) (lf 141303956185273) (lf 141303956185273)) (lf 136352529055768)))) (node (node (node (node (lf 155655) (lf 136352529055772) (lf 155655) (lf 155655)) (node (lf 26941189349415) (lf 116553870311452) (lf 26941189349415) (lf 26941189349415)) (node (lf 104575551798932480008470554) (lf 1062972117538930708) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 14020088513050675347548) (lf 8707754992490189996044) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 5033271307) (lf 954876383787122766) (lf 5033271307) (lf 5033271307)) (node (lf 16711622839) (lf 9150666024534118629430) (lf 16711622839) (lf 16711622839)) (node (lf 1990885) (lf 120952655151152) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 1044926379994693668) (lf 3375389) (lf 3375389))) (node (node (lf 15944596496389) (lf 79169132642320) (lf 15944596496389) (lf 15944596496389)) (node (lf 99740291233316286277107722) (lf 1008926169741606988) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943819) (lf 1044957723190165586) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 945853783786012720) (lf 3490127) (lf 3490127))) (node (node (lf 4362346521) (lf 1080963973643681816) (lf 4362346521) (lf 4362346521)) (node (lf 6241820755) (lf 801715506838388744) (lf 6241820755) (lf 6241820755)) (node (lf 68727329415253) (lf 7231952413996934955016) (lf 68727329415253) (lf 68727329415253)) (node (lf 3408255) (lf 8707773031077955321912) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1335443) (lf 981891932828155950) (lf 1335443) (lf 1335443)) (node (lf 62125695688721) (lf 116556554731548) (lf 62125695688721) (lf 62125695688721)) (node (lf 1810525) (lf 115455096930340) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 909808493555646484) (lf 2056431) (lf 2056431))) (node (node (lf 42333143965709) (lf 1008923977362178134) (lf 42333143965709) (lf 42333143965709)) (node (lf 1597507) (lf 117653516156992) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 891817741928415288) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 909824986230177828) (lf 3326245) (lf 3326245))) (node (node (lf 12282159239) (lf 981863889644388368) (lf 12282159239) (lf 12282159239)) (node (lf 51132458639373) (lf 8855446074954330406990) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957302051044) (lf 7231754255613330292744) (lf 131957302051044) (lf 131957302051044)) (node (lf 3440987) (lf 1098986069003108400) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 8322023448) (lf 1368103) (lf 1368103)) (node (lf 51132995510293) (lf 1044957718224109576) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023543) (lf 8707773004689676255240) (lf 2023543) (lf 2023543)) (node (lf 107212048007184) (lf 8707908145663846449220) (lf 107212048007184) (lf 107212048007184)))) (node (node (node (lf 13221568645) (lf 10939367482) (lf 13221568645) (lf 13221568645)) (node (lf 1466517) (lf 963865983540789294) (lf 1466517) (lf 1466517)) (node (lf 68725718491165) (lf 891817740720455718) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034753) (lf 7231925398996240449556) (lf 8658034753) (lf 8658034753))) (node (node (lf 11745239183) (lf 136352529088632) (lf 11745239183) (lf 11745239183)) (node (lf 14295801989) (lf 116556554731584) (lf 14295801989) (lf 14295801989)) (node (lf 7047274535) (lf 945863680263340100) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 1098986069003108388) (lf 3359035) (lf 3359035))) (node (node (lf 14698111123) (lf 8855401004873196158992) (lf 14698111123) (lf 14698111123)) (node (lf 1695889) (lf 8265123247394833252438) (lf 1695889) (lf 1695889)) (node (lf 70926084186217) (lf 828737101985251336) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195235) (lf 1099005860212703280) (lf 3195235) (lf 3195235))) (node (node (lf 3825606695) (lf 1008922871206674456) (lf 3825606695) (lf 3825606695)) (node (lf 1098995421161226388) (lf 891789698409218060) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8121147509) (lf 828739301008506892) (lf 8121147509) (lf 8121147509)) (lf 107214597963800))) (node (node (node (lf 11208351879) (lf 136347495456832) (lf 11208351879) (lf 11208351879)) (node (lf 135801968418983) (lf 8265105211006091182126) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827031) (lf 93464864096298) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 7748542319452104507412) (lf 3293449) (lf 3293449))) (node (node (lf 10805715081) (lf 954842291477118992) (lf 10805715081) (lf 10805715081)) (node (lf 1908935) (lf 963883575726948428) (lf 1908935) (lf 1908935)) (node (lf 7584161893) (lf 1062958370959122502) (lf 7584161893) (lf 7584161893)) (node (lf 3342661) (lf 990883183661023270) (lf 3342661) (lf 3342661))) (node (node (lf 86441664369572614215221262) (lf 117653515763736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 102158438020455122562727954) (lf 1117024657305698416) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679219) (lf 882780298319101960) (lf 7852679219) (lf 7852679219)) (node (lf 3195253) (lf 8560199075189475590194) (lf 3195253) (lf 3195253))) (node (node (lf 10920940896786848202788) (lf 131949717749784) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 6510272537) (lf 801722103908155412) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315186360) (lf 1062926485121531916) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 10939219996)))) (node (node (node (node (lf 1106053) (lf 878301994572759086) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 131948912148508) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 122606686879780) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056863) (lf 8707773006888699510796) (lf 1056863) (lf 1056863))) (node (node (lf 10403029131) (lf 1080977171206242382) (lf 10403029131) (lf 10403029131)) (node (lf 11585104751532957843482) (lf 131948912050234) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 129757338239024) (lf 1990887) (lf 1990887)) (node (lf 3522845) (lf 101158828245028) (lf 3522845) (lf 3522845))) (node (node (lf 10182981044251920580612) (lf 79169937997840) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1053962173398212802) (lf 1080987063388209228) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 1044956066809110620) (lf 15772246187) (lf 15772246187)) (node (lf 3227987) (lf 1098976173398310960) (lf 3227987) (lf 3227987))) (node (node (lf 6510092321) (lf 5100748824) (lf 6510092321) (lf 6510092321)) (node (lf 51132995625029) (lf 882780300131205128) (lf 51132995625029) (lf 51132995625029)) (node (lf 13724936103172250681428) (lf 8117396129536604045320) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 10939293760) (lf 8707755023276515573828) (lf 10939293760) (lf 10939293760)))) (node (node (node (lf 872488965) (lf 1116988376039227438) (lf 872488965) (lf 872488965)) (node (lf 62126769446929) (lf 117656066375708) (lf 62126769446929) (lf 62126769446929)) (node (lf 68725718605901) (lf 127550328922148) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023647) (lf 1098959680723779604) (lf 2023647) (lf 2023647))) (node (node (lf 9731940491) (lf 1008926176385433690) (lf 9731940491) (lf 9731940491)) (node (lf 680003) (lf 136347495530560) (lf 680003) (lf 680003)) (node (lf 7852564549) (lf 945860937456959544) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 1062947375842476068) (lf 3244331) (lf 3244331))) (node (node (lf 1677910037) (lf 79173159321616) (lf 1677910037) (lf 1677910037)) (node (lf 12249124504285601103884) (lf 8043744303011894837332) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449927727) (lf 8707493781512778776584) (lf 7449927727) (lf 7449927727)) (node (lf 3178845) (lf 945866977925742640) (lf 3178845) (lf 3178845))) (node (node (lf 56628540137479) (lf 119852807847960) (lf 56628540137479) (lf 56628540137479)) (node (lf 134705007206611) (lf 1099000913752653832) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986667575) (lf 8707854069482969071624) (lf 7986667575) (lf 7986667575)) (node (lf 963877532305375248) (lf 8707809069770579001418) (lf 963877532305375248) (lf 963877532305375248)))) (node (node (node (lf 882786900221427845) (lf 123158389325882) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 2007225) (lf 1116988373153087534) (lf 2007225) (lf 2007225)) (node (lf 123160135155924) (lf 1004413778718703654) (lf 123160135155924) (lf 123160135155924)) (node (lf 17249018097) (lf 7453313349478921994260) (lf 17249018097) (lf 17249018097))) (node (node (lf 7600842263877932630150) (lf 79169132363792) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12027736550504854511682) (lf 1117010363385823296) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040927463) (lf 1044942872669577284) (lf 16040927463) (lf 16040927463)) (node (lf 3375425) (lf 1062960569982205988) (lf 3375425) (lf 3375425))) (node (node (lf 51129237069845) (lf 8855446040869469945872) (lf 51129237069845) (lf 51129237069845)) (node (lf 1974497) (lf 9150593984532266614870) (lf 1974497) (lf 1974497)) (node (lf 13577312605488510992432) (lf 945830694041714696) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3211625) (lf 7748461271151486107698) (lf 3211625) (lf 3211625))) (node (node (lf 7046897703) (lf 981902372551442456) (lf 7046897703) (lf 7046897703)) (node (lf 7986667603) (lf 990868890211549196) (lf 7986667603) (lf 7986667603)) (node (lf 8658034793) (lf 1044912086343516172) (lf 8658034793) (lf 8658034793)) (lf 13086851096))) (node (node (node (lf 1122313) (lf 113262784528460) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 8855446057362144362542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821469) (lf 1004410480452206634) (lf 17248821469) (lf 17248821469)) (node (lf 3326221) (lf 8117513229723985657876) (lf 3326221) (lf 3326221))) (node (node (lf 3422724115) (lf 783705503892357136) (lf 3422724115) (lf 3422724115)) (node (lf 15637979273) (lf 113258019799116) (lf 15637979273) (lf 15637979273)) (node (lf 16712016103) (lf 1004418179181199434) (lf 16712016103) (lf 16712016103)) (node (lf 3260743) (lf 8560118003799113007142) (lf 3260743) (lf 3260743))) (node (node (lf 1269911) (lf 136347495137304) (lf 1269911) (lf 1269911)) (node (lf 118211795902611) (lf 630578720997998600) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577896691) (lf 990866690986606600) (lf 16577896691) (lf 16577896691)) (node (lf 3252619) (lf 9002956961756329164850) (lf 3252619) (lf 3252619))) (node (node (lf 10994736874783047434250) (lf 1080959575597105180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8120868889) (lf 882786897200971796) (lf 8120868889) (lf 8120868889)) (node (lf 8389615675) (lf 7231952416195958210572) (lf 8389615675) (lf 8389615675)) (lf 10939367452)))) (node (node (node (node (lf 1597573) (lf 95662008434734) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260750) (lf 963883575726948380) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003542139035) (lf 122607492284452) (lf 138003542139035) (lf 138003542139035)) (node (lf 909407) (lf 8707854071681992327180) (lf 909407) (lf 909407))) (node (node (lf 13624369291) (lf 113262784905294) (lf 13624369291) (lf 13624369291)) (node (lf 516143) (lf 1117005965339246650) (lf 516143) (lf 516143)) (node (lf 1925283) (lf 1004410480989077554) (lf 1925283) (lf 1925283)) (node (lf 3473695) (lf 115454224236580) (lf 3473695) (lf 3473695))) (node (node (lf 14295408773) (lf 981863889644290064) (lf 14295408773) (lf 14295408773)) (node (lf 8634058124478159274122) (lf 131949717749836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129722712141) (lf 1099000919389798492) (lf 62129722712141) (lf 62129722712141)) (node (lf 3178841) (lf 990893079265738800) (lf 3178841) (lf 3178841))) (node (node (lf 303139) (lf 5100797976) (lf 303139) (lf 303139)) (node (lf 64327135158293) (lf 909801897895477256) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 7453367386077380771848) (lf 136905641320661) (lf 136905641320661)) (node (lf 783715955024183312) (lf 8707773037675025088580) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 1409392645) (lf 107214598144054) (lf 1409392645) (lf 1409392645)) (node (lf 11289920813158002606098) (lf 1117015860944044060) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057749) (lf 1004396186532397094) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445859000902036996286) (lf 882786895388868628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1140973575) (lf 1080987066810892384) (lf 1140973575) (lf 1140973575)) (node (lf 1728707) (lf 1008919572671742016) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1044940129259290680) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 990893079265738788) (lf 3359023) (lf 3359023))) (node (node (lf 3825410069) (lf 8855364976076177129488) (lf 3825410069) (lf 3825410069)) (node (lf 12322920488879339913230) (lf 963886876812034132) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194287) (lf 6789068426640514777096) (lf 16175194287) (lf 16175194287)) (node (lf 3375457) (lf 1098989367538040880) (lf 3375457) (lf 3375457))) (node (node (lf 1035927981531652258) (lf 8322121752) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 134704470319253) (lf 122604942032908) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130743) (lf 666609713886167052) (lf 16712130743) (lf 16712130743)) (node (lf 1080953530431176720) (lf 9003074068540780544074) (lf 1080953530431176720) (lf 1080953530431176720)))) (node (node (node (lf 4764803079) (lf 113260637044800) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 1008901980485681198) (lf 1499191) (lf 1499191)) (node (lf 15034196180) (lf 990896932522786854) (lf 15034196180) (lf 15034196180)) (node (lf 3162371) (lf 8707691946493453205524) (lf 3162371) (lf 3162371))) (node (node (lf 10035244958226898321416) (lf 963849490866044944) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 98531217821735768159698950) (lf 119855089664064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1099000917779185732) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 1062970465587003428) (lf 3506497) (lf 3506497))) (node (node (lf 10478164982626875818004) (lf 1080943083728535568) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 131956429406352) (lf 1117010363654537302) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 1098953083654012936) (lf 16175194349) (lf 16175194349)) (node (lf 3285391) (lf 7748515314347014651954) (lf 3285391) (lf 3285391))) (node (node (lf 7046832165) (lf 117656066375704) (lf 7046832165) (lf 7046832165)) (node (lf 999917328870719638) (lf 1062926485121916940) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775554745) (lf 801717702841729036) (lf 136905775554745) (lf 136905775554745)) (lf 117660831105048))) (node (node (node (lf 9739988966106397196292) (lf 119859854393420) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 66524816023607) (lf 100060658925622) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 122607894986800) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 9003001981259928535060) (lf 3457297) (lf 3457297))) (node (node (lf 10134659219) (lf 7822203192758487072784) (lf 10134659219) (lf 10134659219)) (node (lf 50033081294923) (lf 1080980466318344268) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465828) (lf 1044946171204460618) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244363) (lf 990885382684278826) (lf 3244363) (lf 3244363))) (node (node (lf 1564815) (lf 963865983540641816) (lf 1564815) (lf 1564815)) (node (lf 133605361377491) (lf 74773166325768) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 6789203534629336137736) (lf 16577880275) (lf 16577880275)) (node (lf 3219847) (lf 9003056040948131495986) (lf 3219847) (lf 3219847))) (node (node (lf 15771984011) (lf 116553870213148) (lf 15771984011) (lf 15771984011)) (node (lf 1549304248285167640) (lf 1004413777510744084) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16846250203) (lf 7305793435686459179020) (lf 16846250203) (lf 16846250203)) (lf 113262784528412))))) (node (node (node (node (node (lf 155653) (lf 123158389325852) (lf 155653) (lf 155653)) (node (lf 1941645) (lf 136347495432220) (lf 1941645) (lf 1941645)) (node (lf 67626206978123) (lf 1044916484390510612) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419804) (lf 8707745985290935238668) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1006739467) (lf 136352529055820) (lf 1006739467) (lf 1006739467)) (node (lf 8120705081) (lf 100063880151094) (lf 8120705081) (lf 8120705081)) (node (lf 106994141370981130044981282) (lf 111057050353712) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293461) (lf 882796790993436708) (lf 3293461) (lf 3293461))) (node (node (lf 14161436819) (lf 9150368766067990708240) (lf 14161436819) (lf 14161436819)) (node (lf 99740291233317385855918146) (lf 1080981565829988428) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846266603) (lf 990907373118521426) (lf 16846266603) (lf 16846266603)) (node (lf 3359055) (lf 828760191729549360) (lf 3359055) (lf 3359055))) (node (node (lf 4362346525) (lf 100059853537304) (lf 4362346525) (lf 4362346525)) (node (lf 8929206032956583854226) (lf 105012487651336) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9224480056519836713138) (lf 8117369107938839773192) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3539325) (lf 8707746009480191049784) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1204363) (lf 954870335063883822) (lf 1204363) (lf 1204363)) (node (lf 7583703087) (lf 981901273039798300) (lf 7583703087) (lf 7583703087)) (node (lf 9224371956933029675162) (lf 122608834625572) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 801722100888141844) (lf 2105567) (lf 2105567))) (node (node (lf 42332338626571) (lf 1117009268907638868) (lf 42332338626571) (lf 42332338626571)) (node (lf 11806492703664705568800) (lf 1117024657037197370) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315726437) (lf 1062972119552196658) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 828760191729549348) (lf 3227941) (lf 3227941))) (node (node (lf 5838921751) (lf 927820693310636048) (lf 5838921751) (lf 5838921751)) (node (lf 51132458688525) (lf 9150548944137946316878) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788191944845590604) (lf 630578717038575624) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3342681) (lf 990899676335603760) (lf 3342681) (lf 3342681))) (node (node (lf 1400995) (lf 123151745286168) (lf 1400995) (lf 1400995)) (node (lf 5704818709) (lf 1004423672310235144) (lf 5704818709) (lf 5704818709)) (node (lf 16712114389) (lf 9002893888271801679880) (lf 16712114389) (lf 16712114389)) (node (lf 89619861864464) (lf 8560280149878373056580) (lf 89619861864464) (lf 89619861864464)))) (node (node (node (lf 4630814725) (lf 107214598537270) (lf 4630814725) (lf 4630814725)) (node (lf 1515699) (lf 95662612414510) (lf 1515699) (lf 1515699)) (node (lf 68725718556749) (lf 1004403883113906214) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067521) (lf 1062930883168043028) (lf 8658067521) (lf 8658067521))) (node (node (lf 5301985295) (lf 123158389555296) (lf 5301985295) (lf 5301985295)) (node (lf 11953940565910645915652) (lf 1008922871206674496) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1099008067021611204) (lf 1004411581708681284) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3424567) (lf 990899676335603748) (lf 3424567) (lf 3424567))) (node (node (lf 6107144219) (lf 9150539902853831098384) (lf 6107144219) (lf 6107144219)) (node (lf 8781650092016033906830) (lf 1008922873085821012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 747672307484622856) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3514795) (lf 1062970465587003440) (lf 3514795) (lf 3514795))) (node (node (lf 3825524773) (lf 1117005965339246616) (lf 3825524773) (lf 3825524773)) (node (lf 1098999269653364932) (lf 1004400582834143244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577650871) (lf 747674506507878412) (lf 16577650871) (lf 16577650871)) (lf 13086457880))) (node (node (node (lf 10134560903) (lf 123158389325888) (lf 10134560903) (lf 10134560903)) (node (lf 101717107859607) (lf 8855392014166615818286) (lf 101717107859607) (lf 101717107859607)) (node (lf 778319) (lf 1062972118746890278) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 8560172037099036901396) (lf 3293443) (lf 3293443))) (node (node (lf 9731956873) (lf 783705503086903312) (lf 9731956873) (lf 9731956873)) (node (lf 1630405) (lf 131949717749824) (lf 1630405) (lf 1630405)) (node (lf 1908841) (lf 990900776048754758) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 828753594659766310) (lf 3227973) (lf 3227973))) (node (node (lf 221199) (lf 5100503064) (lf 221199) (lf 221199)) (node (lf 102158438020456222141603906) (lf 9150666047623862812768) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837160) (lf 8560036922513145774088) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3506545) (lf 8560181060790966075442) (lf 3506545) (lf 3506545))) (node (node (lf 7046897713) (lf 1117015860944044056) (lf 7046897713) (lf 7046897713)) (node (lf 8120885333) (lf 860278798225293332) (lf 8120885333) (lf 8120885333)) (node (lf 1153058410315284712) (lf 945832893065068556) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 13087244312)))) (node (node (node (node (lf 286727) (lf 10939760668) (lf 286727) (lf 286727)) (node (lf 61026184060967) (lf 117653516156956) (lf 61026184060967) (lf 61026184060967)) (node (lf 104576584825608357357961242) (lf 1099000914557960212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020102025498824900700) (lf 7748542315054057996300) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 2885902347) (lf 963883583041880142) (lf 2885902347) (lf 2885902347)) (node (lf 16644513974) (lf 5100798010) (lf 16644513974) (lf 16644513974)) (node (lf 1876163) (lf 122610311200816) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 93461709930532) (lf 3391773) (lf 3391773))) (node (node (lf 46731190542357) (lf 79169937948688) (lf 46731190542357) (lf 46731190542357)) (node (lf 99740291233317385788735498) (lf 1080983764853276748) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 1062964968028889170) (lf 16040943787) (lf 16040943787)) (node (lf 3539279) (lf 990889780730806320) (lf 3539279) (lf 3539279))) (node (node (lf 6509830169) (lf 1116992771199516696) (lf 6509830169) (lf 6509830169)) (node (lf 5704933445) (lf 1004400582565707784) (lf 5704933445) (lf 5704933445)) (node (lf 68727597867109) (lf 7305739390291907379208) (lf 68727597867109) (lf 68727597867109)) (node (lf 3506559) (lf 9002956965054864048184) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1597587) (lf 1008901984982138926) (lf 1597587) (lf 1597587)) (node (lf 4362477585) (lf 981902372551442460) (lf 4362477585) (lf 4362477585)) (node (lf 53332555817037) (lf 122609640030244) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056415) (lf 990873288056274964) (lf 2056415) (lf 2056415))) (node (node (lf 81000833945388945089052676) (lf 1080981571400237142) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 565315) (lf 119852807848000) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 891813887665029176) (lf 7852630117) (lf 7852630117)) (node (lf 3424553) (lf 945853783786012708) (lf 3424553) (lf 3424553))) (node (node (lf 14429642887) (lf 1008885487811264528) (lf 14429642887) (lf 14429642887)) (node (lf 59928551661581) (lf 9150593980134220103758) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 7453115184498247565320) (lf 1957999) (lf 1957999)) (node (lf 3473755) (lf 909835981346619440) (lf 3473755) (lf 3473755))) (node (node (lf 3691372583) (lf 113254932774936) (lf 3691372583) (lf 3691372583)) (node (lf 64327672045589) (lf 1062924286098661384) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147479) (lf 8560235080896750436360) (lf 8121147479) (lf 8121147479)) (node (lf 927831143100301328) (lf 9003056050843736145988) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 10000375941) (lf 116561319460922) (lf 10000375941) (lf 10000375941)) (node (lf 2007219) (lf 981880382318706734) (lf 2007219) (lf 2007219)) (node (lf 105181121531399715726983244) (lf 1004411579695415334) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8657969249) (lf 7748434233061047418900) (lf 8657969249) (lf 8657969249))) (node (node (lf 11745222795) (lf 79166716444688) (lf 11745222795) (lf 11745222795)) (node (lf 1026937276495052932) (lf 981902372551442496) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7449927751) (lf 1004418178778546244) (lf 7449927751) (lf 7449927751)) (node (lf 3391803) (lf 1044943972181000228) (lf 3391803) (lf 3391803))) (node (node (lf 14698111115) (lf 9150548910053085855760) (lf 14698111115) (lf 14698111115)) (node (lf 16175079631) (lf 9150566962934502342742) (lf 16175079631) (lf 16175079631)) (node (lf 62129722695729) (lf 882780298319003656) (lf 62129722695729) (lf 62129722695729)) (node (lf 3309923) (lf 1099008059235991600) (lf 3309923) (lf 3309923))) (node (node (lf 3288653833) (lf 1080980466318344216) (lf 3288653833) (lf 3288653833)) (node (lf 1098999269653250196) (lf 1004411577950584844) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8658034805) (lf 882782497342259212) (lf 8658034805) (lf 8658034805)) (lf 13086703640))) (node (node (node (lf 13355835527) (lf 136352529055808) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 8855401021365870575662) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 1004400584847409194) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 8117477200926966628372) (lf 3326217) (lf 3326217))) (node (node (lf 720655664502898824) (lf 1008885487810871312) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1630345) (lf 981897974504865868) (lf 1630345) (lf 1630345)) (node (lf 8121098345) (lf 1062972120894373958) (lf 8121098345) (lf 8121098345)) (node (lf 3162439) (lf 1044926379994775590) (lf 3162439) (lf 3162439))) (node (node (lf 1319067) (lf 119852807454744) (lf 1319067) (lf 1319067)) (node (lf 102158438020456222074355730) (lf 122606687084582) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986896979) (lf 891787497708060680) (lf 7986896979) (lf 7986896979)) (node (lf 3277173) (lf 9002920932959310135346) (lf 3277173) (lf 3277173))) (node (node (lf 1400875) (lf 136347764326424) (lf 1400875) (lf 1400875)) (node (lf 8120885273) (lf 1004400583371014164) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410180968632) (lf 1098955282677366796) (lf 1153058410180968632) (lf 1153058410180968632)) (lf 10939269148)))) (node (node (node (node (lf 1138821) (lf 95668450836526) (lf 1138821) (lf 1138821)) (node (lf 131403384938639) (lf 136347495530524) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733439131) (lf 4228251684) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 9002920912068589207564) (lf 1007727) (lf 1007727))) (node (node (lf 11476770955) (lf 1080977173353726030) (lf 11476770955) (lf 11476770955)) (node (lf 532543) (lf 136347495432250) (lf 532543) (lf 532543)) (node (lf 1892547) (lf 134148203995184) (lf 1892547) (lf 1892547)) (node (lf 3359007) (lf 107756703318052) (lf 3359007) (lf 3359007))) (node (node (lf 10182981046450943836164) (lf 927820693310537744) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 981897982089117834) (lf 1117015860944044108) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9224444023324234301610) (lf 1044957723861254236) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277139) (lf 882806686598234160) (lf 3277139) (lf 3277139))) (node (node (lf 15100813457) (lf 117653516009496) (lf 15100813457) (lf 15100813457)) (node (lf 51132995624981) (lf 1004410478170505224) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 8560117987306438590472) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 107212047581200) (lf 7748542345840383574084) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 1409359877) (lf 1116999921649516590) (lf 1409359877) (lf 1409359877)) (node (lf 1466419) (lf 1008926169741606940) (lf 1466419) (lf 1466419)) (node (lf 51133398229021) (lf 129749620613156) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023615) (lf 747678905225494548) (lf 2023615) (lf 2023615))) (node (node (lf 9731940485) (lf 1080983770423492698) (lf 9731940485) (lf 9731940485)) (node (lf 1614019) (lf 8322121792) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 945857083193573432) (lf 7852564517) (lf 7852564517)) (node (lf 3260715) (lf 1098976173398310948) (lf 3260715) (lf 3260715))) (node (node (lf 2214797333) (lf 7822347307946563190800) (lf 2214797333) (lf 2214797333)) (node (lf 1695823) (lf 8265105231896812109908) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 666607514057605128) (lf 7449731119) (lf 7449731119)) (node (lf 3244381) (lf 990902974870536240) (lf 3244381) (lf 3244381))) (node (node (lf 100617059360903) (lf 123151745384472) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510330785941) (lf 666609717040283660) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130803) (lf 8707908112678497615880) (lf 16712130803) (lf 16712130803)) (node (lf 981891930814890000) (lf 8560280153176907939914) (lf 981891930814890000) (lf 981891930814890000)))) (node (node (node (lf 1105927) (lf 131952334995514) (lf 1105927) (lf 1105927)) (node (lf 16443187349) (lf 95665833639982) (lf 16443187349) (lf 16443187349)) (node (lf 123160135155924) (lf 945860936248999974) (lf 123160135155924) (lf 123160135155924)) (node (lf 17249018081) (lf 7748461254658811691028) (lf 17249018081) (lf 17249018081))) (node (node (lf 1187857) (lf 79169937670160) (lf 1187857) (lf 1187857)) (node (lf 12027664488512300269574) (lf 117656066375744) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577798375) (lf 1044957722250641476) (lf 16577798375) (lf 16577798375)) (node (lf 3408193) (lf 1098989367538040868) (lf 3408193) (lf 3408193))) (node (node (lf 51129505521685) (lf 9150593946049359642640) (lf 51129505521685) (lf 51129505521685)) (node (lf 1843345) (lf 1008923972597448790) (lf 1843345) (lf 1843345)) (node (lf 13577380161132323242032) (lf 990866690986508296) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3178861) (lf 9002839868166017318962) (lf 3178861) (lf 3178861))) (node (node (lf 7046750217) (lf 1008923970718318616) (lf 7046750217) (lf 7046750217)) (node (lf 118211661586583) (lf 1004423672578670604) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121032761) (lf 1062926485121433612) (lf 8121032761) (lf 8121032761)) (lf 113262784528408))) (node (node (node (lf 13745036271623) (lf 116553870311459) (lf 13745036271623) (lf 13745036271623)) (node (lf 1515577) (lf 9150593962542034059310) (lf 1515577) (lf 1515577)) (node (lf 15101304993) (lf 1004413778987139114) (lf 15101304993) (lf 15101304993)) (node (lf 3375377) (lf 8707809040083765051412) (lf 3375377) (lf 3375377))) (node (node (lf 5570207763) (lf 783705504295010320) (lf 5570207763) (lf 5570207763)) (node (lf 1908873) (lf 963886874261880908) (lf 1908873) (lf 1908873)) (node (lf 16175145189) (lf 990902975072010314) (lf 16175145189) (lf 16175145189)) (node (lf 3342663) (lf 8560172046994641551398) (lf 3342663) (lf 3342663))) (node (node (lf 1269903) (lf 8321728536) (lf 1269903) (lf 1269903)) (node (lf 133605361361107) (lf 1004379691844468744) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846332147) (lf 1044909887320358920) (lf 16846332147) (lf 16846332147)) (node (lf 3449251) (lf 8560280139982768406578) (lf 3449251) (lf 3449251))) (node (node (lf 10994736881380117200906) (lf 100060658843676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8120967193) (lf 1004410478975811604) (lf 8120967193) (lf 8120967193)) (node (lf 8255332443) (lf 7453313345080875483148) (lf 8255332443) (lf 8255332443)) (lf 5100822556)))) (node (node (node (node (lf 1138823) (lf 107214061174830) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 1008919572671741980) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407855819) (lf 101161445556260) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 8707908114877520871436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 13624500363) (lf 963886881576763476) (lf 13624500363) (lf 13624500363)) (node (lf 1564855) (lf 1008922871206674490) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 1004411580500721714) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 120952453464100) (lf 3490079) (lf 3490079))) (node (node (lf 116558232961156) (lf 1008885487811166224) (lf 116558232961156) (lf 116558232961156)) (node (lf 51132458688581) (lf 136347764326476) (lf 51132458688581) (lf 51132458688581)) (node (lf 68727060930661) (lf 1062977062656868447) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211609) (lf 1044936275599491120) (lf 3211609) (lf 3211609))) (node (node (lf 319523) (lf 113254932676632) (lf 319523) (lf 319523)) (node (lf 6241820741) (lf 1004413776705437704) (lf 6241820741) (lf 6241820741)) (node (lf 16712114419) (lf 7748515291257270468616) (lf 16712114419) (lf 16712114419)) (node (lf 878297594512916496) (lf 9002920942854914785348) (lf 878297594512916496) (lf 878297594512916496)))) (node (node (node (lf 2483134469) (lf 1008913531129298998) (lf 2483134469) (lf 2483134469)) (node (lf 11289920815357025861650) (lf 123153624596508) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 53332555767837) (lf 105014500917286) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 909808493555744788) (lf 2105473) (lf 2105473))) (node (node (lf 3154255887) (lf 1080987063388209219) (lf 3154255887) (lf 3154255887)) (node (lf 1613893) (lf 1080977167783411776) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 1044936275599810616) (lf 15638241477) (lf 15638241477)) (node (lf 3506479) (lf 1044936275599491108) (lf 3506479) (lf 3506479))) (node (node (lf 3825410057) (lf 927820696397660176) (lf 3825410057) (lf 3825410057)) (node (lf 13893198023) (lf 8265123246295321624660) (lf 13893198023) (lf 13893198023)) (node (lf 16040943823) (lf 7231790284410349322248) (lf 16040943823) (lf 16040943823)) (node (lf 3408225) (lf 1044950569250865200) (lf 3408225) (lf 3408225))) (node (node (lf 1035923583015338118) (lf 954876376337989656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 134705007206597) (lf 860278797688422412) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577880279) (lf 6789068428839538032652) (lf 16577880279) (lf 16577880279)) (node (lf 1080971122617221136) (lf 9003002015344788996178) (lf 1080971122617221136) (lf 1080971122617221136)))) (node (node (node (lf 4764852231) (lf 113262784528448) (lf 4764852231) (lf 4764852231)) (node (lf 65424633159703) (lf 1080959575597350958) (lf 65424633159703) (lf 65424633159703)) (node (lf 1826911) (lf 990883183862710310) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 9002839851673342902292) (lf 3187075) (lf 3187075))) (node (node (lf 10035244966473436872716) (lf 1008885487810838544) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 14430101703) (lf 1080987063388209216) (lf 14430101703) (lf 14430101703)) (node (lf 16577781959) (lf 909835982755938374) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 1098999263142838308) (lf 3522881) (lf 3522881))) (node (node (lf 10478164982626875817996) (lf 1116971880747565072) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1728595) (lf 9150593986731289870426) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 747672308155727880) (lf 16175194345) (lf 16175194345)) (node (lf 3375473) (lf 8560172053591711318066) (lf 3375473) (lf 3375473))) (node (node (lf 3825508361) (lf 1008926169741606936) (lf 3825508361) (lf 3825508361)) (node (lf 1108007568553951382) (lf 1062972117002059788) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775456441) (lf 828739301008605196) (lf 136905775456441) (lf 136905775456441)) (lf 119859854393368))) (node (node (node (lf 9731907719) (lf 123156241842252) (lf 9731907719) (lf 9731907719)) (node (lf 3825655833) (lf 954863182198341686) (lf 3825655833) (lf 3825655833)) (node (lf 876647) (lf 107758515421232) (lf 876647) (lf 876647)) (node (lf 3490065) (lf 8707908119275567382548) (lf 3490065) (lf 3490065))) (node (node (lf 10403094675) (lf 7895990169053459496976) (lf 10403094675) (lf 10403094675)) (node (lf 58829174317131) (lf 1117009263874179148) (lf 58829174317131) (lf 58829174317131)) (node (lf 7315742795) (lf 1044957722653294666) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 1044928579018031146) (lf 3260747) (lf 3260747))) (node (node (lf 1826959) (lf 1008901980485435416) (lf 1826959) (lf 1826959)) (node (lf 120410953375891) (lf 860278797419986952) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 7231925392399170682888) (lf 16577880243) (lf 16577880243)) (node (lf 3375485) (lf 7453367412465659838520) (lf 3375485) (lf 3375485))) (node (node (lf 1053937981793255562) (lf 117653516058652) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1549304248956272664) (lf 945837291984273428) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 138004951548122) (lf 7453367388276404027404) (lf 138004951548122) (lf 138004951548122)) (lf 116561319460892))))) (node (node (node (node (node (lf 286725) (lf 131952334995484) (lf 286725) (lf 286725)) (node (lf 15839084684) (lf 8322023452) (lf 15839084684) (lf 15839084684)) (node (lf 50033349713947) (lf 1044957719029415956) (lf 50033349713947) (lf 50033349713947)) (node (lf 14020102025499227619420) (lf 9002893890470824935436) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1812045835) (lf 10939760716) (lf 1812045835) (lf 1812045835)) (node (lf 66524816023577) (lf 1116992771199696950) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 122609103093808) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 909818389160312868) (lf 3326229) (lf 3326229))) (node (node (lf 7748434236364146507923) (lf 783705508321542160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99739700883462732043010058) (lf 1117010363385823308) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726091) (lf 1004423677276291154) (lf 15906726091) (lf 15906726091)) (node (lf 3408207) (lf 882803388063301680) (lf 3408207) (lf 3408207))) (node (node (lf 6509830173) (lf 100060658843672) (lf 6509830173) (lf 6509830173)) (node (lf 8929206034056095482002) (lf 74773166424072) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 8560090965708674318344) (lf 2007157) (lf 2007157)) (node (lf 3359103) (lf 9002893914660080746552) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335435) (lf 963865988708352046) (lf 1335435) (lf 1335435)) (node (lf 35737416622097) (lf 1008922871206674460) (lf 35737416622097) (lf 35737416622097)) (node (lf 9224371956933029609626) (lf 111057050353700) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 828743699055018004) (lf 2105535) (lf 2105535))) (node (node (lf 15944059559941) (lf 116561319788628) (lf 15944059559941) (lf 15944059559941)) (node (lf 11806492703664705503264) (lf 113254932774976) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7852597349) (lf 1099000916571226162) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 882803388063301668) (lf 3260709) (lf 3260709))) (node (node (lf 12282159251) (lf 954842291477512208) (lf 12282159251) (lf 12282159251)) (node (lf 59928551710733) (lf 8265123242996786741326) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177963) (lf 630578717843881992) (lf 16175177963) (lf 16175177963)) (node (lf 3359067) (lf 1044942872669356080) (lf 3359067) (lf 3359067))) (node (node (lf 1466531) (lf 131948912050200) (lf 1466531) (lf 1466531)) (node (lf 7852433429) (lf 1044909887320481800) (lf 7852433429) (lf 7852433429)) (node (lf 16443547861) (lf 8560181037701221892104) (lf 16443547861) (lf 16443547861)) (node (lf 107212047908880) (lf 8707854102468317904964) (lf 107212047908880) (lf 107212047908880)))) (node (node (node (lf 9463472261) (lf 10939269178) (lf 9463472261) (lf 9463472261)) (node (lf 12416606357) (lf 927837185984954414) (lf 12416606357) (lf 12416606357)) (node (lf 51132995575837) (lf 882810541465698342) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034801) (lf 1098959680723877908) (lf 8658034801) (lf 8658034801))) (node (node (lf 9731956875) (lf 1117024662070427760) (lf 9731956875) (lf 9731956875)) (node (lf 97926681115943859833552900) (lf 1080980466318344256) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892455) (lf 909834883244310596) (lf 1892455) (lf 1892455)) (node (lf 3506487) (lf 1044942872669356068) (lf 3506487) (lf 3506487))) (node (node (lf 3959644179) (lf 954842294161932304) (lf 3959644179) (lf 3959644179)) (node (lf 1843407) (lf 9150666041026793046100) (lf 1843407) (lf 1843407)) (node (lf 1974385) (lf 74770012209160) (lf 1974385) (lf 1974385)) (node (lf 3539297) (lf 1098999263142838320) (lf 3539297) (lf 3539297))) (node (node (lf 2617548809) (lf 113258019799064) (lf 2617548809) (lf 2617548809)) (node (lf 990909030104334484) (lf 882782499154460684) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150697582724241866934) (lf 76969035464716) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 95668450738200))) (node (node (node (lf 11208302727) (lf 131952334995520) (lf 11208302727) (lf 11208302727)) (node (lf 135802102669479) (lf 954858786836348974) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843423) (lf 1098983323579875366) (lf 1843423) (lf 1843423)) (node (lf 3326211) (lf 8707745989688981749780) (lf 3326211) (lf 3326211))) (node (node (lf 9731940489) (lf 79169132396560) (lf 9731940489) (lf 9731940489)) (node (lf 15637995717) (lf 136347764326464) (lf 15637995717) (lf 15637995717)) (node (lf 66528037642343) (lf 1004423676470984774) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260741) (lf 882796790993518630) (lf 3260741) (lf 3260741))) (node (node (lf 188431) (lf 113254932381720) (lf 188431) (lf 188431)) (node (lf 102157552558725185994768402) (lf 1080987064193646688) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 801715503818473480) (lf 1990771) (lf 1990771)) (node (lf 3539313) (lf 9002902918560800620594) (lf 3539313) (lf 3539313))) (node (node (lf 7046832137) (lf 123153624596504) (lf 7046832137) (lf 7046832137)) (node (lf 5839167513) (lf 81370236190740) (lf 5839167513) (lf 5839167513)) (node (lf 1153058410315284664) (lf 990868890009862156) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 95668450738204)))) (node (node (node (node (lf 286739) (lf 13087244316) (lf 286739) (lf 286739)) (node (lf 91277957943850287122137102) (lf 119852807847964) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 104576584825608357357895706) (lf 105014500835364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 8117477196528920117260) (lf 1056891) (lf 1056891))) (node (node (lf 5033517067) (lf 1008919577168183374) (lf 5033517067) (lf 5033517067)) (node (lf 11585104751532957909034) (lf 119852807749690) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876131) (lf 127550328922160) (lf 1876131) (lf 1876131)) (node (lf 3473693) (lf 909820588183601188) (lf 3473693) (lf 3473693))) (node (node (lf 83418980732527781374738436) (lf 1080943082922786832) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129207314800843) (lf 1117012562409111628) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846250187) (lf 1062972121699680338) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 1044932977064558640) (lf 3162451) (lf 3162451))) (node (node (lf 4362346513) (lf 100063880069144) (lf 4362346513) (lf 4362346513)) (node (lf 7852433491) (lf 860288693024784392) (lf 7852433491) (lf 7852433491)) (node (lf 68727597867093) (lf 7453313342881852227592) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539327) (lf 8707854095871248138296) (lf 3539327) (lf 3539327)))) (node (node (node (lf 7158066364012550996100) (lf 1008913530592428078) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7583834161) (lf 1008923970718318620) (lf 7583834161) (lf 7583834161)) (node (lf 68725987057755) (lf 120952655151140) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056383) (lf 1044916484390027284) (lf 2056383) (lf 2056383))) (node (node (lf 9887797105876965343236) (lf 1117010368419266646) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 581699) (lf 123151745384512) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 1004411580903374904) (lf 7315693637) (lf 7315693637)) (node (lf 3506473) (lf 990889780730806308) (lf 3506473) (lf 3506473))) (node (node (lf 14429905047) (lf 1080943082922934288) (lf 14429905047) (lf 14429905047)) (node (lf 59929625468941) (lf 1008919574550937678) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211023) (lf 8117197971152999383048) (lf 7584211023) (lf 7584211023)) (node (lf 3490139) (lf 1044943972181000240) (lf 3490139) (lf 3490139))) (node (node (lf 6912598055) (lf 116553870311448) (lf 6912598055) (lf 6912598055)) (node (lf 64327135043605) (lf 1062972116733624328) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147447) (lf 9002956938666584981512) (lf 8121147447) (lf 8121147447)) (node (lf 927848735286345744) (lf 9003074065242245660740) (lf 927848735286345744) (lf 927848735286345744)))) (node (node (node (lf 13221601413) (lf 117660831105082) (lf 13221601413) (lf 13221601413)) (node (lf 16443138197) (lf 1008901980485582894) (lf 16443138197) (lf 16443138197)) (node (lf 105180088500219139439820828) (lf 909832139229970470) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8657969217) (lf 8560090972305744085012) (lf 8657969217) (lf 8657969217))) (node (node (lf 11745222791) (lf 783705503086870544) (lf 11745222791) (lf 11745222791)) (node (lf 1630279) (lf 1008923970718318656) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 990899676537126980) (lf 7986798663) (lf 7986798663)) (node (lf 3506491) (lf 990902974870536228) (lf 3506491) (lf 3506491))) (node (node (lf 119857170497674) (lf 8265123208911926280208) (lf 119857170497674) (lf 119857170497674)) (node (lf 15101190289) (lf 981902374833176662) (lf 15101190289) (lf 15101190289)) (node (lf 13577380161132323242088) (lf 891787497707962376) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342691) (lf 7231952437086679138354) (lf 3342691) (lf 3342691))) (node (node (lf 7046832167) (lf 1117009263874179096) (lf 7046832167) (lf 7046832167)) (node (lf 1761367) (lf 1004413776973873164) (lf 1761367) (lf 1761367)) (node (lf 8121131113) (lf 909804095509135372) (lf 8121131113) (lf 8121131113)) (lf 13086752792))) (node (node (node (lf 11208417415) (lf 10939760704) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 9150548926545760272430) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 860288695306485802) (lf 1843297) (lf 1843297)) (node (lf 3178765) (lf 8560199058696801173524) (lf 3178765) (lf 3178765))) (node (node (lf 1204243) (lf 1080943082922541072) (lf 1204243) (lf 1204243)) (node (lf 1908933) (lf 1008919572671742028) (lf 1908933) (lf 1908933)) (node (lf 13282196226605860044900) (lf 1099000917913403462) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211591) (lf 1062940778772693030) (lf 3211591) (lf 3211591))) (node (node (lf 1319063) (lf 123151744991256) (lf 1319063) (lf 1319063)) (node (lf 120410953392339) (lf 122606955520042) (lf 120410953392339) (lf 120410953392339)) (node (lf 8255332435) (lf 909801896485978120) (lf 8255332435) (lf 8255332435)) (node (lf 3309941) (lf 8117513246216660074546) (lf 3309941) (lf 3309941))) (node (node (lf 32438747488267) (lf 95661806960668) (lf 32438747488267) (lf 32438747488267)) (node (lf 8120967253) (lf 860288693830090772) (lf 8120967253) (lf 8120967253)) (node (lf 2056315) (lf 6789203536828359393292) (lf 2056315) (lf 2056315)) (lf 13086752796)))) (node (node (node (node (lf 1204357) (lf 95661806960675) (lf 1204357) (lf 1204357)) (node (lf 855780147877691534) (lf 8322121756) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139083) (lf 12818186276) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 8707809035685718540300) (lf 1007711) (lf 1007711))) (node (node (lf 13624254603) (lf 1117005970372755534) (lf 13624254603) (lf 13624254603)) (node (lf 516155) (lf 8322023482) (lf 516155) (lf 516155)) (node (lf 1990891) (lf 860288695843356722) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 108856349163556) (lf 3408159) (lf 3408159))) (node (node (lf 10182981046451145187332) (lf 954842291477413904) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1053955576127045770) (lf 123153624596556) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1941613) (lf 1062970465587028060) (lf 1941613) (lf 1941613)) (node (lf 3293523) (lf 909828284765110320) (lf 3293523) (lf 3293523))) (node (node (lf 15033704592) (lf 131948912001048) (lf 15033704592) (lf 15033704592)) (node (lf 64327135158341) (lf 891787499385962504) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 8707691939896383438856) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 89619861569552) (lf 8117477227315245695044) (lf 89619861569552) (lf 89619861569552)))) (node (node (node (lf 2483101701) (lf 95668451377198) (lf 2483101701) (lf 2483101701)) (node (lf 32439284424723) (lf 119855089664028) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725718605853) (lf 134148203995172) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 801722100888240148) (lf 1958111) (lf 1958111))) (node (node (lf 79174300680324) (lf 1117012567442522202) (lf 79174300680324) (lf 79174300680324)) (node (lf 1630403) (lf 954876376337989696) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 1004418177973239864) (lf 6778560549) (lf 6778560549)) (node (lf 3309867) (lf 882806686598234148) (lf 3309867) (lf 3309867))) (node (node (lf 31337759285257) (lf 7896134284241535614992) (lf 31337759285257) (lf 31337759285257)) (node (lf 61028197556295) (lf 8855401042256591503444) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 666607514862911496) (lf 16175194347) (lf 16175194347)) (node (lf 3277149) (lf 1044946171204288560) (lf 3277149) (lf 3277149))) (node (node (lf 127005875364007) (lf 131948912148504) (lf 127005875364007) (lf 127005875364007)) (node (lf 134704470319301) (lf 1004384090159480844) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130791) (lf 9003056017858387312648) (lf 16712130791) (lf 16712130791)) (node (lf 1008895936393117712) (lf 8707854105766852788298) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 1543577607) (lf 10939367488) (lf 1543577607) (lf 1543577607)) (node (lf 2007189) (lf 954858784151928878) (lf 2007189) (lf 2007189)) (node (lf 15034196186) (lf 945847187588923430) (lf 15034196186) (lf 15034196186)) (node (lf 17248952545) (lf 8117396136133673811988) (lf 17248952545) (lf 17248952545))) (node (node (lf 26939175837705) (lf 927820693310210064) (lf 26939175837705) (lf 26939175837705)) (node (lf 12027736546106338197510) (lf 1080983764853276736) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257831) (lf 1062957271447494724) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 1044950569250865188) (lf 3440961) (lf 3440961))) (node (node (lf 51129237020685) (lf 1008885489690476560) (lf 51129237020685) (lf 51129237020685)) (node (lf 1974417) (lf 9150666042126304673878) (lf 1974417) (lf 1974417)) (node (lf 13577380161132323209264) (lf 1044909887320260616) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3244397) (lf 7305793456577180106802) (lf 3244397) (lf 3244397))) (node (node (lf 3825606693) (lf 1080981565829988376) (lf 3825606693) (lf 3825606693)) (node (lf 135804116066455) (lf 1044912086343999500) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 1098955282677268492) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 116561319460888))) (node (node (node (lf 1140924423) (lf 116561319460940) (lf 1140924423) (lf 1140924423)) (node (lf 4362543159) (lf 9150666020136072118318) (lf 4362543159) (lf 4362543159)) (node (lf 1153045214564941984) (lf 1004418177033715754) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3408145) (lf 9002956945263654748180) (lf 3408145) (lf 3408145))) (node (node (lf 5570256915) (lf 783705505100316688) (lf 5570256915) (lf 5570256915)) (node (lf 127556637982856) (lf 981901273039798348) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016101) (lf 1004423676739420234) (lf 16712016101) (lf 16712016101)) (node (lf 3162443) (lf 8560199068592405823526) (lf 3162443) (lf 3162443))) (node (node (lf 1237135) (lf 95661806960664) (lf 1237135) (lf 1237135)) (node (lf 120410819158163) (lf 666607518017028104) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662547) (lf 1062924286098276360) (lf 16443662547) (lf 16443662547)) (node (lf 3539321) (lf 9003001997752602951730) (lf 3539321) (lf 3539321))) (node (node (lf 11745452171) (lf 5100797980) (lf 11745452171) (lf 11745452171)) (node (lf 1549304248956272724) (lf 891794096455729172) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8255135803) (lf 8117396131735627300876) (lf 8255135803) (lf 8255135803)) (lf 13086851100)))) (node (node (node (node (lf 1204359) (lf 95668450983982) (lf 1204359) (lf 1204359)) (node (lf 8781505959233624260750) (lf 1080977167783411740) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 120410684874907) (lf 107758515421220) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 9003074034455920082956) (lf 2105595) (lf 2105595))) (node (node (lf 7453250302387237781643) (lf 981901280086278228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1564847) (lf 1080980466318344250) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 1004413779524010034) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 127550328537124) (lf 3522847) (lf 3522847))) (node (node (lf 1237015) (lf 1080943082922835984) (lf 1237015) (lf 1237015)) (node (lf 59928551710789) (lf 8265096221399022469198) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 1062977070374420584) (lf 68727060930637) (lf 68727060930637)) (node (lf 3227993) (lf 1062950674377408560) (lf 3227993) (lf 3227993))) (node (node (lf 352291) (lf 116553870213144) (lf 352291) (lf 352291)) (node (lf 7852499029) (lf 945830694914506760) (lf 7852499029) (lf 7852499029)) (node (lf 16443662549) (lf 8117450172732132589576) (lf 16443662549) (lf 16443662549)) (node (lf 819744752043212816) (lf 8117513256112264724548) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 4630618117) (lf 1080963977066709046) (lf 4630618117) (lf 4630618117)) (node (lf 12282388627) (lf 1117024657037197340) (lf 12282388627) (lf 12282388627)) (node (lf 68725987057741) (lf 860285396503117862) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067577) (lf 945837291111579668) (lf 8658067577) (lf 8658067577))) (node (node (lf 5301739535) (lf 1080987068958376032) (lf 5301739535) (lf 5301739535)) (node (lf 11953940565911115702338) (lf 1117005965339246656) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16443613413) (lf 1044957721445335096) (lf 16443613413) (lf 16443613413)) (node (lf 3162419) (lf 1062950674377408548) (lf 3162419) (lf 3162419))) (node (node (lf 84626873552489231146975240) (lf 7896161305839299887120) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16040714443) (lf 9150566961834990714964) (lf 16040714443) (lf 16040714443)) (node (lf 16040943791) (lf 7748299118475156291592) (lf 16040943791) (lf 16040943791)) (node (lf 3440993) (lf 1062964968028782640) (lf 3440993) (lf 3440993))) (node (node (lf 1035927981061849222) (lf 963883575726948376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121510330671253) (lf 1004393985764278284) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577880247) (lf 7231790286609372577804) (lf 16577880247) (lf 16577880247)) (node (lf 1116999919636250640) (lf 8707908158857985982556) (lf 1116999919636250640) (lf 1116999919636250640)))) (node (node (node (lf 4764917767) (lf 117653516058659) (lf 4764917767) (lf 4764917767)) (node (lf 93696104730989123407855638) (lf 7822347324439237607470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 1004423674323501094) (lf 794719) (lf 794719)) (node (lf 3219847) (lf 7453367392674450538516) (lf 3219847) (lf 3219847))) (node (node (lf 10035244966473436872712) (lf 1080943082922508304) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 15503909063) (lf 1117015860944044096) (lf 15503909063) (lf 15503909063)) (node (lf 16577781927) (lf 1004413780866187334) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 1062977062656868388) (lf 3547567) (lf 3547567))) (node (node (lf 10478164982626875768844) (lf 95660598853656) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 50033618231379) (lf 1008926171620704346) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175177961) (lf 6789149491433807593480) (lf 16175177961) (lf 16175177961)) (node (lf 3408241) (lf 9002893911361545863218) (lf 3408241) (lf 3408241))) (node (node (lf 7046897701) (lf 1117012562409111576) (lf 7046897701) (lf 7046897701)) (node (lf 1108007568553853078) (lf 1099000914021089292) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956283625) (lf 882782497342357516) (lf 141303956283625) (lf 141303956283625)) (lf 123158389325848))) (node (node (node (lf 9731907717) (lf 123158389325900) (lf 9731907717) (lf 9731907717)) (node (lf 8120639543) (lf 981884780365217846) (lf 8120639543) (lf 8120639543)) (node (lf 942183) (lf 122608700391472) (lf 942183) (lf 942183)) (node (lf 3522833) (lf 9003056024455457079316) (lf 3522833) (lf 3522833))) (node (node (lf 14161191059) (lf 8043564121643404345360) (lf 14161191059) (lf 14161191059)) (node (lf 43435877294091) (lf 116556554731596) (lf 43435877294091) (lf 43435877294091)) (node (lf 7315742763) (lf 1062960569982378058) (lf 7315742763) (lf 7315742763)) (node (lf 3342667) (lf 1062942977795948586) (lf 3342667) (lf 3342667))) (node (node (lf 8191210140627507527822) (lf 1080959575597105176) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8929206034056162730178) (lf 1004393985495842824) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16846315731) (lf 7305712368694143107080) (lf 16846315731) (lf 16846315731)) (node (lf 3391869) (lf 7748515317645549535288) (lf 3391869) (lf 3391869))) (node (node (lf 1400973) (lf 119852807749660) (lf 1400973) (lf 1400973)) (node (lf 1549304248956256280) (lf 1004418175557320724) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 68727732084845) (lf 7748515293456293724172) (lf 68727732084845) (lf 68727732084845)) (lf 117660831105052))))))
set_option maxRecDepth 524288 in
private def p26252 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5aa34dc69b02d51a6634f816a8d2b1a640b546678d2a05aa008c6670021199633280108cc31984008465b8cb600420d4c19b095a06a2866c051077e0b32148c29705210a4e14b8292881b1184206433b88ca0cea183c2b1060d0c2e158830a860b0ac4182436b85660daa739c3a51ce542c615a90b0a107068c8414fc7856a3f1a848c1a52121423615d908ca197064482e50238ca2408a81cc2b9207140fe2c1903ea0530ae48145005855a4012864c4b1201940c615c9030a0370abc80d5003809e400a10cc29f0431087e14f821e868b11b41a2442188d21082166c2b505990c6e15c831a862b0ae418a431385720c4a136c29d04d909c614e827084e70a7413941bf834606fa0ddc1a3037507060d181c0870f0aec1c3438185760e020dcc1a303710f8623583e087bf11ac1ef43dd88d60f72137c29d04dd090e0d3824283fb06940fe42e3856e0b8a18bc2b9062d0c6615c8318870b0aec1c243d988d60f621edc46b07b511de2338476885311a4214442588d21092211c4690845109e2348426a15b0adc856437f85760dfa7ffc46b1ffd402614e90089fe7068c7f94fdf80a23f7a863ce230272351a3bac7690b291a263ba8688843706e40df84db0435431610b80cf0196020234bc69702d5430e02182c4a183419416246ad8eea1ab2362c7750d8942fe7f6823aa17342e42ca50bd8a76159285dc595058a42e6374876ea16f03cc54150b58d0a1dba859c06b215606f2858c4c1059942be033807105ed085631d821502fd42b603884e105c542ae06780cd005d0b1615682c4a1530e3c1d383a31cc10e0e15d83829feb0a7c0658ff4a14f0614852c14302b51a4e36f8692a1470fcc1f783e513a9428629c853709412616144827f050a261284fc4d709f5427603380490101385618f832d1c29426e73483911f452a0e15680430226419416243838b060e0a4c6ca831319426615d82b50795425e23585c105be0f7a84ac46b1fa6420c2e083de870704141c15093937202ac47050918572144c250508f89fe022424281f30e9e1ae636886b895070a0c13e8a82931b263413b89a8a11b03fc1c2508b8036008c0405089a102420a843c049023a421600f8080a107019c0df437f88d211ac1bf508189be136c31d423b834208ea83fc22b14a541f615d80ff070541ee15d83828cd71ce4335475d8346135c0dd46bb8eba1aea83bc0bd041d087614f821c9c370864707c5410a7e1282702c3d107f50b0615682c086870bdc1a182e29c03383c7028e01063e386a702ce0f20ee0c74702507989520b1283bc3231c1f384c70783291bf941d671c81391ad141ce314861f0bd541c632086069f4f0c941908fa6a0df00fc836c4af058d1ba639c86e8a0d703d4020839b20023fe67fc81128d0b1ce4342506985121652833c2ad0656055c802901f20cb1bac343c6d10d0d418e194832b1a653f4e2708fd28c5f18bc3158629036e09cc0bb821ea0c31dfc3c0875ea0bf1914152505d88be1934238505b895a416601b900aa0af3f9435050558ad60e9c079811304761afc3405053856e11b423582e2a0a3077474a504f8bba178c31d504d82720e9c089504b811e07ca35fc7790d7d412609c8e3aa08f089411788f4a08b411425a84b11f5d411676484ad1d95410e0ec81cd1d09410674a81c71dcd40fe082838684bf0a6412f46698cd21b8a81ec3e307d626ba811c295204540ee01c82c280db0adc03680d105c527461f183eb13a140e604b8314a06f1e2435d4e359c46071c71a50358e7a1a363c0868ca0671d7438241bd834606f2818c097062d3f4e0d18fd2a05f143c18b8313004e17e4250502d828a103a815c531044a155a814c0970631409e22f8193204611c4812c6db0e871d143a1502383260aa2810c4f30bc9407e1d780f302294076141827d14f5406e268806105b1406635186698ef619a280bc0e7016d17b61ae83c48bd317b431085e8a02b1d5c35250138c060cbc29250118cba1b82807c603075a165a806c19b007a06a2805c19b0351401e37287578ee61d5a358d0070d6140262e2812f04dd1bde37b90078ef21b82802c4b300860ebc1635003893a122c1665001896a06a27ffc5c5025e0f727fec0df0efe1e0433b4ffb822a3fe635386838eb61a0a337c6f70ef219ba7fbc5d90bbe18ea7fac53b04393f9e15c8fe69fe7135c132806f037d3fc627e83230a493f9e289809d062d001e00380051fcd3fbe07e80fb02fd3fb635f87790ed13fae14f821a9fd311b42a183449fcf15ac11d475d8f121d72376c7790ded197632e86ec9fbf0ad47ef4e8f89fe13f47474fe58ef21ac27f1c4ff1fc51c561918f248cc7198c38a475389920b5a32fc65f0ea51bbe32f86ee9fc71d542924fe18a4a1bdc3bc87549fbf130c1e182cc842f0a7c10b46b38ee61aca7eec18d08be01e423880e11fb71d0433dc7630cf53f66094812d005d3f5e0958127005d3f5605e822701bd3f4e03881be8efb1b2c3c4877c854f0a5415349d987e20fbc1f189d89fa33f447c083211f113f46192832b1ef93f3e4dc8b1507d62c1a7e6cfcd1f160cb47be4fcd864e0c847c24fcb80d601bc0bf4fc9845208cc4824fc7809e0b32739c38d073a39ca7e2c2ad074a0b02691cfc51a4600cc01b8db89a473f1469a803d1a453f1601a803b008234927e1c1930549) (q (ReplayFast.packedGroup 6 0x46ee2bb908ca3730a7414f91b780ce06e28bac53122e946d614b85f30e9546ce327818f046644528d8c6dd0c3946be0d281a3043115f62c0857ca35b17cc3045163805e42ac8b151ab8156060c0ae5143818a450a8d4c6210c6215928d3c6550bcd032606380c9005d43ce87982a8a34b050c2f98290a347190c2178470824b16cc0928260a343112c885469f8d561a7a8cfcf491b6a076476f519d83ba3a7a8cdc4b7058946668cc81e503ae3b7a8cccea103be3d228cbd19723323af40ec8f1ca333079c0f08e92a32f35a46ca81db1a9546561fa83eb16b508fe7eb802f047e09ba8c9cfd907bd46461f68b54a31f0a0409085af04c146361f683f31669438627690e09f6f04bc1f04975885e25d27cbce011f4e3e5c1968fb6a3170fd47e74101820604040bf518986ee115a8c3c3e912d528de21f8441085a28da8c2c36f07b1460e8c1843f088625928c1c9bb088225d2515c43f088210e45155181962a26d41f98af885270a4c366c6cd0da943be0c990eea21317dc884513d83061904055913ca2ff3f6c06e517d819e06d410e514fa29e03728bdc36f07b91a5634a8689027d45ae2a1916aa2f3061c89b51778be218228bac22b0aa9459e8b3815aa2e745cc51d844b162945ce221843f142945c63848740a2df04bc1ef516d8d921872881c6432205108e15d82b9084545ae068821c8e1b1a6438650dba1b6037a347c0df0d1e056a8b4c78502b9459e34886cea217050c2f9910b02b945963c28606a2c707dc7f5516186de3ffa86bc0d121ad457e02790b080c701240318080a1d7064c875515d821a05628adc7290e794566153815d22af1a4436d5155817e03728a9d129058944f628f913ca2a315dc83e514f8cf61a6a8a6c1ab04e11c1e3948706a297379c6ef831d1bc545261908f28a28f16f431d514585f6450e29a83388afb15f431d5141a2820cac1928f22a2833c941908f34a27f14440fe513d817a14c483b513b8286057289cc645054d14ce0c18533226f110c89ac64308e144ce0a185f3052544c632282a7225f1824896c76d0da9426e326909b219544ae0b29114a2531aac37551278bee0bec207512583f21452891cfd704e1448629484a0a23f02d4059802ea23b10a4213836f08b514ce2f98143052e110c321818708be1cec39e86cb0d1a1db4149829102b605743048607208e022427f856b01e602ac29187551fca1afc3a481f3047616c4299874aa23708cc87550e98a5e43a288cc227017a445288bc04d016d445615390f301b9444e298822921ee44463b38554a21f147c320844b028a17c417d860921f2103a886c68d0d2d442e30487858d261e12884c149081d441e0f68206a20b019c0de5103a13611c2880c4d7037943fe2978338a1fb051421b90fb8be2103a87cc6d10f051846086815a8ab318c41ef45538ab218442a950f7830a43d632782a6a1e719f436d50f181963faa877c651054d43b60ab8e42a1d719441539025a04a11c2874c0bf0671439e3b08556a1c7194487147678dba1d9a872c19508ed438e141872ea1c314bc2ab50df88e243763a18764a1b71c1433a50d98a763faa86bc5431fd5435629a820ea1a7037c33f85568d1f19ec34750d18cc61b9a867c5f1081942ce297854ea13718243b6873ca12b432c7ed80dea11f075474f46b98d721a7a031c06300ca05fa844c6650d3941e60b5874ca0ef03742aa867f8cfe1d9a837c01d010141b625990baa0d717c43bf5067817e037a82fce9509663a8a82ac0cd042d413602190baa09714ec10c50478c0e12b43044215853e0852821c19f211d086e0d1821a9c370a7c70d50418346422281dc1a120a940be0d190b2a05b068c84a5027a152426a810d0432081407e01a904ca01f12b48075013895a404a800c295204d3e9e1938fa69fab0cb48374fc5807241e24c6c29b20ed26164c2898c9f8708c4823478f852a417a3c6c19b20d51e2e156906c8f130ab481d47878086419a3c0c50120951dfe230902c8ea70abc3a9477b808240023bcc4b520151dce15c902e8ec7010c80f47458b6e4082154c295055107c60cf81f083eb067c0fa41f3833e07ca186c2b106191ce60c78fd488e3117c23842d3855e0b4a16cc2af05b1098614c8260841f0a6c107430985620c22147c297051d08f60d0823c8e5f0a547e142a5852a0a92151c29505450a8614a82a085870ab416146df80863f1215fc2ad057d0b1e15682c686d30acc1b442d5855e0b5216bc2af05ad0b6e15782da86cb0acc1b2436d85660db21b3c2b306cd102e230840a881f1184207433988ca0ce2204c46108111a6636f86988dbb1b7c36e46c98dbe1b2233fc6df0cfd05ae3a2816a8d231d1434847038e8a1c0a385c7450e151b463a2872e8cfb1d1433e40118da20042355c6d10d5519ce36886728cdb1b4433646658e721992391c7390e451c5e39c87168ec31d8c3b047098ec61c223b6c7810efd1ca63c087288e031e0438046cd8f021b323a5c7890e95199e3c486668e4f1e2439347058f121c12365c7890d951d6e3ad876c8e6f1d6c39b47218eb61c8239ac7730e691bee3b986fa8ce31dcc338471d8ef61c723a4c7790e91196e3bc865a8e1f1de4387461d8f1e18723a7c78b0c391d363c6861c8e971e1c30e44858e9612123a4c74909091a7e3a784848d3b1d34242416b8d3a) (ReplayFast.packedGroup 6 0x36ec71e83211c7525d64b6897512dd319e32985ea92ab319c4aa51cf8d0a1c5c8e7522f89ae483280ac08b064a40527fdcffb219148b638b86c2a4570da4914c00b05b1489e8de836488430d7421584209897312c38c522586a6116a8ecc5cf07ed10862108403064a2bda3c6c19b073615a407a878d23b21dea911c507062d476635086a70e1e1d6c8ec5221935e0fd457c521f8b22487628f84eea437066c3bd5219892206f290bc513063148560f38ea2a42707f4103521181160c9c057520f83b2390a07bc2b301ee021c32d520b811613f4905520d84c606fa905c3270611482632286cd05493fe67fc90c8a40f0cb41614fb78b8a3eda7f0c08b09fa0c9c7f08308a40b4344163508d88224232901c0452335480611d86bf0d4147fe0c29158a3fb05748ab878ea3ef03e48fb51fb896e47e6022900aa3ef15c41b551f598c21d32631c4b718c51dde36e87768eb31d6c3ac51f388f60b128f8c33d012e104418a51ef8912125c2d44cc18476330436151cfa39e044a8f2c39123c947b600b8025016d47ae16390070a45479e16290d106d141de28f9076a3c70e94162501588060c2a607d0150a4502c605884371fe107be2bb907a822b045414e829f0eba07ba334c66905891ac635882c283df04540f78c0ea3c3004c00f811c98c7011463151df897e16a424b852aa38b121c8e246bb845645d435d898ca3bb08cc1158a48a38b12442954c0f981e46e417b518b8a0e40c285bc6e70ad61d6c2ca5029875e42da660c6e9058932ee04480ae9967144c04e81fc83df045414e829f03de121c0dd4bef97de2c0c8c589b099570fd45814c978a020c22637c9b9171f2e3c5434c47802e0b325f7c3cf1f9e0fa41f689b4971f09e41408ab283df045460781790c4e0a7431a829f188e0bc417783df037206ec62d8055003a007c2488493098e17ac0fe8243130a31bc64b8cab19762e3c5f78cb3205215c40f74bef87720edc5f78cc1216b03cc6278995a16a407a0f7c2af07120b6437a86f30cc607bc5f783b9238a32ca0f7c19f053e00d40798139002226540f7897aa3ab0fd45a54c4f894e313a8e9c2d908fe0da28dfc2d906d246f633186f2a2a7277c21689e4a2a3277c5aec3eb16b940a665583d11965319e1f683f5129125564a688e107d6255262dc627053a18d462d4c6188ca03140b54c5b851a16942f24c4f8ad6474a623c29d053e0b3400981b8987b090c12c4c0f853a0a7c270807103812f9627c85e4977b141c81441378962402c80a8ff0822b045462382ef026e31825bec01d016d04de8df8c0e822b04dc62d811517ca319c195831d177a313c0268097016e303c09b8c5b18ce0cac5de8c3d01ce07645be4c67826e316c08a8be518ce0ea48de4c67981e315602284b7058e1bac625c6ab201504de08a8be5181e04dc6308c4b188e12dc022900b0d521ba48a98c0f008a12dc08a8be502f218d41ef82c507120e341d18c5522a2319a8dec25718cd454e09b82eb18c1312e25e90cc826f04dc62a84e5022a2f9460781790c4e18d41ee9153188e3f7c1df8c670bca0b942e7838f18960f4459c5153895601141c68c63a2a6402a09bcc0f0956139408a8be50c4e18d41da8137219a311c022900b0d521ba416283a318ce09542bb85eb0b51310e26482d2826f04545f283b5181e12ac245907d211a10446278137188e011480586a90dd2303c02284ab058a0b0c1d1831f18ce12fc631413782f218d417283de822b045409b91de987f104481442f3811e14041854137981e04541c486270c6a0e941c88c4718aa130c2bb8253188616a48f385ea822b47746078041237a1a8435486a70d7e1a143ad811502260bcc09b91e318cd04de09b818523aa165c2ca8645050e0a9462186d7048a1b1461f918f04750bce607804123ba46f43548685022612dc2558c4718c20bcc8f051bd981e010480584b70956311c63082f316fa46f460751e58276044a8efc3a718cd474e2e783a70b2904de6078137237e31828e8c4c323bd04de09b8c0f096e474a09bd1e5026e474463351e98aee16a28e8d1d1181e094c62183a5188e479e0ee82f316f9479609b8c67181e4744020900b0d521a148ee811323c7094c09d8c42a3bf0ef47e34137a3aa303c8e8804120161a9c3ad86a90d0a04dc1d391dea3ab15ac8ea8c3ea3bf47448ee829d23be29ea8eec0f501e631548ee8c3ea3bf165460780410226478c1408c42826f303c8e8804120161a9c3ad813723be30fc2b583a723c70a742ca85c90519478609c8b7ca3bf303c8e8804120161a9c3ad86a10e1e47548ee8c5507361e3407a91d98b2a473e1f68368826f161c60791d10212310c12c91dd18aa1e3409b8b7d23b2473c5de51dd853a04142c18242a3b3476463184b905e6311c1908c4f0abe476e283852aa3b30cb48e951cf981e474402091d92016310c353875b0b0e042412c91d5239d47661c483af188e475e25e8fc6a3ab0a742b385690486041462a51d385de311a8e8cbe5181e094462181d71879441e0509106a39f17442ca46718ce202ba834cae305022a0213fc56b01e609fc11d86c30d7e1a143b49069022509fe13e827f239b044c85a8594a397022405846718ce21a928e4c4c900b60b628e3c571238b03e41b451c3a01616543ad86a6a38315ac2ca51bf83b630f28dec1d91879))) (q (q (ReplayFast.packedGroup 6 0xb5c26584c915ed0b5e4f0803f09520e7493086e10dda340c43a865d055a18cc31285e50c6e11ac23485ed167a03fc512849317da0aec81f849f059e329c0d0874905ae31a485782f70092458c88242d788ce11a480d82d707d20fb418189dc97db278457b8cef05da07545d94b3d88ce11ac23483c51a22100c59e83e916652cfe01f84a908ce11a423f84cb09922bdc5f683a9078a498459f8b430dce10bc9344bed807e49041c490b924c12bde235846d18d242b467745ed865600fc25482ad08d611a42f68d03073a498437086ed10ea2bdc15d903f194e06843a48b0f164b119c235846d06062cb459283eb24cd2bde23483c51a22100c59f4a2588d611a4922487588d611a42408567202a491468845ed807e12a4233846907524984373875b06c60f1459f8b43085e16621b1c3a9095211ac23480ff070e159c2ca42d181622784235846919ee346c25382d107120d8c43a8cd10bda341c15d903f194615ac2e790ba8bdb33dc05882d10bda21d64f08d1b0c4a18cc93b8d070bca173c235846d08420f4467390ad05d2317c0ea8ba4884311ac234846d169a2c9417d8b0686c70e241848001000a00fc0198cd1174a49dc1748d0719ce15a41e891be85a30b4401f803319a20d861788ba485a3346c9208d070ad227842538cf7011610841b0862d19a20e5c190846b08d211b457a8af715d20b1c1b1830305a21b82316c051216110869208d071a320c9c68d89e10c4a18cc2f2838f0b9e2bf21b0c19b18610c26235846d0996132462f90ad19cd02c60588a251fbe2fd4210836119a10b4637682b105a20c221b0c321007e278425492431a0e022c158846b08d211b43168af515ee2ba443a82c706c20d8c18186e105a3196c3a4805505a231d2316d243071a341a210cbf508420e741928bec88430c94921862d08ce11a4666840308422c2c21d8b1097eb490c6798cf719920e4c1958bed88ce11a457b8af9085e2bfa512d24308d2300c5fd8bff08062fb41c58a2497db2fec601924317fe100c192862d0842119c234843d161502c64f080b118062fb45fd4be983b62fa25f6c325071231dc3878be3095600f463686a90dd20b1c5fa83b7049a2ffc37e8bec98ef1a845f18c6d8956403237ec40323ed02c64f0838907860eec0588c6d0112067c37e8d0719ee33441598501095200fc19082c70dc21bac387824f194603e42b8836900221d241e8805518eb131c8298ce68dfb27841c483c3077602c46368089033e1bf46798cc9095200fc19582c70dc21bac3878c75090231dc1278c9e98ef0eec67982b3071211ac23680f906d200441e88cdf215a314c02c82ed173931d638782b30112067c1278c9f01f215c41b480110e920f4402a84c720a6337a37ec50118ea333420186fc98eb140419284a9007e0b1c37086ed202a31ce61681db191131b66398c7518ee31e4254803f080649e4370870f23ee093c63640b187760f0c1c48201194a02c46668cc919a2100c27e86fda02a1bf433191f7049e326a058c9e1016230c41568cbf1fa902c61568fd50dca1d5c37586730dc21bb4196803f13c212940588cd59852076c64340b1811613f4185808b016132964f08d011a32343c66c8321080612a401f82c70dc21c3c8fb824f1949306e20186e10e1e47dc1278c1a997f12ac8fc4c0788d211b481c4b5d8cba1c3c1b4836708fe0bec16949e199aa2784603813b197e094c5ae4cd584ae2d72655cbd908ce11ac59c83eb16852f66233846b17570fd48c642d780c2134416b4b5d96ba3354655925519fa0c749378d1496bb32ac234846d250a2f6481c8cfd16ba347c1918d1524664a0c1788baa96bb11b46558469250a2f6481c8cfd22be0bc45d58b5d25063452942c9e1250a33f419383251a3e345493d8c0705e204e45d55285a4da48dc68f832f05e234549418baa9a170fd459246618cc619825aec9e116ba04e42018c0724ee342a941c9e1077e04e460352818df6482a655d1d513c2119c2358caaa3ab1894233846b0c6617947e74cab87da32aa5aec9e10c4a119c235863308d217948ea8b5d16994756233846b08d20fb48ea527f876e490a341c1130d061b9c160527d88ce11a41e08452a4f71304866527986420b1a93bc3b9248147e689491f8a4eb11ac234846d062a0c4c0129273892e0e1a938c46908da0274289831a8dbf1b9c36f49e193c249be233846908ad499e233846d24cd49b6234846d062a0c4c00a926b89120b32934c75b0b21499e4e183e913894996234846d12ca25b417d8966a4a708cc92949e19a2a119c23489e0a4c711ac234923ea4c30cac163525f885e10b44dd49e192ea497c4ee844313c1497e218843713cd49762168af4a4b70bec57a524fa49e11c292cc3f924af1c74371525588d211b481c923717b20cb468f52538c9e14bc0c790e7a1ce0aa2928c64d2196493e86e8556a49b193c15150e7a1ce1b62925c97b04522682924d12d0c0d491e1c4838d24822f4291ed23d17b1491607f8386a48311ac2349240a48715dc1bf524181fe0e0291fc2bb207d48f65dd81db178548ee12d823aa4732f348568bbea46f11a423692358a0e0c4a919c46708d2114a8acc31d06562f3a895c44b0156060c3208233225645628f5c4790589001e25987690ede1afc37480070589452e27e84af23d545068a0914aa463) (ReplayFast.packedGroup 6 0xcdc1ca84a900860b143738721021211ac234842b078e2f6420383f724ba2cca203c45306ff0f44639436388a60b3c27282f6866f127c61040af9776055c618400d88a60b3c235846909ca2e64629837f18920bdc25484210712003415d903f188202bc16286eb0dce19cc3ad8337167a313c6348b250aee317c1c3831d002e007c1b18bbf0116055c05680d501010d8e234800d08d60aec81f8c4108420e24229837f189212a427280af058a1b9c3ad8337167a313c6348577070e007c16782f7002e039c040433790ea0eec62f8c690bda0d8a057c04518250036210838906fe3124254845305d231641e8800d0e22198c37786e705b2017e00082c4801b114c62c83d108420e242728b9918a600345df80b101ea0da41b3856d0bea101c2298b9918a60ba41bf8c4909521394058803b05ae1b8432e82d3066e0b6402e805f0dc6197c37586730642022c5b6846708da02bc233846b16060ba422e854706ae13bc49485d3032241e2006c45307a210841c4837f189212a416784e505ee2e6462982e908ce11b4073800d063e0d6c632854717ea1b843a882c509de010c5de85ec801b114c16784e506fe0bdc07383d108420e2462484a91732314c5b682af05d2119c235845d08da0afc37086e30cba1bb432f82d905a61204006800900be017419b8749061615b42fa840706b624a45818547032213bc0b585d30e9910861bf8c4909522e64629845308d611a49198c5f073a0c7415f86e70eb6108462c83d108062cca210c46b08d2139415d903f2482490c6208b3d189e31a21bfcb9918a6114c312863309ca2f8c5df837f18be474457b437f97c62efc0278b9918a610848af8c650646189431984e5059a122c261837f0bca31a42f68c59071e2bf2210cb9918a6114c312863309ca0bc45bf9277078631642f285ed07a210825bfcb7f08a611ac23484e5167a04e460183b718b20f4420189d298071894233846b0c6611a427285e50bda454c7e74be39732314c27280b117c6317c178815716fe04e49324be389ca2e6462984530c4a18cc1688af7a46617942f683b115ee10825ccd26f09ca301c5df80b118be49c461d8395173231242548043058a301c3758bbf0ce60cac0ab91ca9733317c2338469180e2efc0ab82f116fe25d609c897495ef0f4462c49df81e615ac85f8c4e8ef7066c3bd90570f0117b62e78c68872b0e542f683a5074e336a2f6c391072a0e2492183a519990e562f6838909160dfc2619233072917b6178838908d611a42f689df188e0e024efc9df17420e6c1688bb293bf07841c88c2c872b0e5468d839b1a0d0e561d683951a2117b61c485ed24860e841d38d1a8bdb0e841c88d0688a717b4235846d08a517b62f681e117311dd62618fc68bdb0bb464182ed03b63092265c0f523c9131e1cd8594861330940ed8c8285d313242658be3188a2bdc17485ed18361dd2174c2e90992132c6228af70b9e18cc27286250bca2f8c2638b3d139e0efc18444c785d213242658c4515ee173c31984e50c4a17945f184c706120ec44e7430988d2277c23389e524be0c22263c2e90992132c6228af70b9e2f8c23c847f0b2a1dbc3428c0d0eea03d463642e98c6613943128c450bca2f8c60184c90996131c6558c7718f2042409c8c7507962e641748c4d00ce483263cc4e51806094459e4c1b8b9e11e423f8c1a98ef13242658c4515ee173c5f1847908fe11ac23484e5057640fc63a8b3d0eea49dc60d85ec98eb13242658c4515ee173c5f1847908fe16543b486bf098e04e45cc8c750bda0ba46268c9d210603cc91d4c758b9e11e423f904c98db01040894c4584a6300a5f1c4c909960e246228af724862f8c606838d0bd9311626484cb09ca0e3c1cf83a7181a0c2443a8b3c97c70e2426484cb09ca490c6068391071602c418491d117c5300e26584c91806077c3ba4c1b808a42ea606c46b08da31648568ce2973311ac2368b99215a2dfa601c46b08da32bc8568c448ef31a843bc4be388d611b491c477588d611b43ba4bbd967a02c44f0846917d22f8c6168bbb177a3f7c93e8c29184230c4254831d0726306c15f4bff83b607845c44bf596ba19749144bed8cda1bd25a6c3d116992fa61dd924097c72cf44f081db03be095463d4b3f81ce427259ecbe317d22782592c3b32485146628c84ee816302c491b80b124e20284103468f83061a3a43ac3b524811dd626584c908a7304c8568c2485af0c8416140af86b6035405742d188ce11a41de8452816349bc05882d118062fec1928c0d13c2189423386330bca173c5928a1508622c52168c0b105a20b5c3ba8875064a4752592c469161d21d616880b105ae1dd4192927713c2173c23384691a22100c585846b08d20fa4580477593c2340c43a85cf0ee921d631286330bc91dd693b8cf308ce11ac23482e519be0f445a68b53085a2c1a386c70d06711206240847d245517b6235846d0996132462490ad1989127e0ed8c7e85af0b4405889e10c4a18cc2f282d71992336c2e787751892127c265819d0b9e0e7c25382b1080633345128b250ace17b23baccdb0b9e0e7c25382b108d611a423690ad198a132424f8403199a0aec81f8a2519362c942b381a10bdb1d243ba449f88ce11ac234915116990c0e85682f685af18cc05886250bca0b444f082d70b9e2cfc2f642d793c2)) (q (ReplayFast.packedGroup 6 0x29ae7fc902507d629aa82bc3211ccd0dde1bb8428a0ab19243258adc86ef109c1bb845a95172a2c834504d8a3e2aca820c193030e06344b1503f955e147c57041fd8a1a07f2612c16f184940964f489a90452260280ac9e3134a08a44be500d9a3e464a68dc9a5030228022bcc5791a353f6e0d2820694d729bc1148ad289b33f6c53543438686136417b5001889610dc5854ffb8a160c5a7fccb6515be08a453a4fdb96a208a45674fd5812602440bf40d38026005406949c987d2272268dcd1b07953f3e012811c9f770fd47dd4fcd8efa46b27e2c3ed14d53eee1f98ac49f5f10dc5564edb87e62b2a41cc7cf050220e2769c7a105021e523a7c465166a17dc3a7412b84de09b409581bc9ceb0b741ec4e2b8346069c136474f8e521d3a269c4d309f5387e2248e13a34a050c8b34dd59cea0e347334db586ea16126d0c04d0239347e15d82b707b1346e0d382bb0b061282120c24104dd346631186310b3a0a2c2f34d15834a068c6064d119c5238ac18f8e3086e30dc41ec497592ea078c8cb4d078b1e181a681c2fb0e1933061ef8cc107b133f62f881450c0e1e163c2815a99ef076c0e18d6499df35540ed8db099cf079c0e681d91d15338e1fa8a5299b70fd446a4cd1825e09ca666c1d91c5d049614c85b322da0492662c16d08492a2e1438279151533060948384997f3b1c0ec8da08e5f1944812872e966f0fac59b4cb78592169c2624caf9f9a37e46f9831f1be932ae6da8da9064e34c2653c31f1a5240c46c7478b863e1e2a652c12f04e103667ed80d899473ee470e83211f5532860c2878e993f1ca436a4c9d828a45a48bb415f888645e481a815e80db42b40368216993700041614c8996ca27a4641c3eb16ad072e0f281cb1d1531ee14489a698f301bc0df4c7783c6072c6a24c699d9237541908ed2968f31a44f48b4707e22d9263ac9a915be0fc45644c1398263b4c764831d1db501c603881bc98e735140e78d56989b01bc6264c6998d2278c1f789cc98d30fd41f98b4098cb0bec7094c618c4618c42f54c5f8b5e048483c406580ce01941394c5984a61792629c31f0f11313613281be98930c7c6a84c47864e0ce2622c5d11dc12fa65f48e2e988300d46a64c3b8ad603cc6604be98272355a2fac33f1fce2fa2185c5f5061530960bb80ec9837188c31885e49827304c76283231d85304e18f83291d9d30360658216980f1d043b0854e9807300c76183271b99300e196831f1b9d2fd60b6817501d92fb67d78fbb0642387a5f4c54520aa0c5a5f1c33f20612f6602183af17ab15ac8364bc58ad603cc11e4bc381e600325dfc03d1ff52ef601e8ff8977746bc8b14b99831e445216bc03f05ad2e1618f914a8d7714c435d4b7f8c9e444a5b8c18f22312dbe8dc904096db0e8c43a45ed89a617b2229d0a308a510860c8842096a712a48614b4f8536318259fc0c522892cd60a491269667064488d49d3896e274a592c18522712c061568fd495ef0ab47e24781833e1e02397c6510e5d28b61dd91ba93a701141614975a32e075c0f28d5692d7022427f81f290eb12cc16247db88220c623ecc5c522dd1d4e04a80911fd50cee238917106751b8e012801701d202da339c6310c56161485045ed8a0612e425045d3a32e15b60f181e92339152614581ba893f04540e381c3170912063ec87db094111760c2818f03162332229c9d913ca27641f38b52884308ac05e917f2195101e3289000872b02fc297833a86ff026c20c831886c316942f442d18a5e4942042c185227500362b5823a8013002493f8085001a0b44683400d810a114c006800905d213941e8846b05a23f7c59e837f06c20bc45d2813912d50dfe59e846b05e22e9409c89b086c32f5401d80ab06c2016c09c82d917da01ea1b1c13913a90216229846708d611a404283d1015e04d45818435169504d62358469088210c458040af88ce11ac2348a0d145a10b45174085801a002493f84e517a202c40ab846708d20bc44ba8ba0801b1394004845324fe31cc93f91d11fbe003459e8c0707a20bc4233846b08d202145ce81391362274c21689d4810b119c235846908062d2c580843f169d003659e8c0708d611a42368d0719ee0f441788ba5027226c44e982fb137d002604284e500122cf45f480b1066e12a4229800d178a2f445dd92470ae203e41e8804523cd00362728009167a114c00682cf167e0bda056c70f06d1021e1e891c6810b1394004824f1679002619b8009010a498c04380f5185a077c1248cb6810f0e542548a82810b002419b839509522a0c077808501ea03cc650408588d611a42bb8386801300341b18337072a12a402182c50dd619cc235846906fe2c942bb8387002e021406a800901ce49d46468bc32282321c0ab808b01590216033808080130cdc1ca846b0952010c16286e30cbe0ba4233800909de0fd41f6835716a100261b180e701aa114c19b839506fe2c942728135026612a402182c50dd619cc370865d0a9248f40ed800924ea010c61880af22b202b2004c45d00120224042808701161d4c203870d24e22dba203c45d010e022c5b8870c86ff114c1bf8407066e0e5422984a900860b14371865f026a1b8432e82e905a60b6402e8421021249bc1e3442189520ba4233846b08d22f645998b3509de193429784710e761c1492d8338880f) (ReplayFast.packedGroup 6 0xc1615257a4ae0fda94dc46508c24a6a364c6c904c14abe3738721253d1136230845f08994ab61cb92aca1a3434416252ad858a4344955c46108c615a41b252a9812e00ba226c60308994a9e231845f02720e441fc91c3254b1c3c38d52a3a37a470a950c7210de50c16232846109fa0c1294fc13907f1310e232846318854a7639083f8a537022c183521780860e6416090d12387118423180f506cd1cce3768732828f016c16a408d9fca02340fa81470cb508ee2b8823a9667110c59946b9833e1ae2397c1930e5d448614e85bb0c753f2e2939120813b027490b41c19f96070273cc5c107bd399e25a91c28b7b39e4733831d1ce1033e06781be8af715fc2bd863a87c316f431d857f07c14a660668feaa52f135c0df52958302060c46a45758aea15cc31d50d5818a4352949c5b70b6a1282948c52f0aa943ce0c790f2a51f16e42f2528d89f2319a908d2110cde482a945c18f00f208b4879d0f301bd496e119917e953308bc54c51158b720f7a85fcf47073a3caa776d115217d074e92d8eed03be074c74041178a5e045a944c65508ed46be8d7802f2156019c10e4ef38386075c7795287831e3972942c18f054d4a0e87980dc875b0eb47928f47075e390292dcf1d24b63a4a93ec50f062549e66b983231add49c6315861f0ac9444630f86290bc9002600489e0822f193c88882a28223045c0028110a4d312e42488505209e13ea933c2fb0a5e190428f84330be2153c3b286d10e16103c19cc165067143b68768de8a4cb130429552618426490a92fc64d0c862b9292ec3af18c547e67938de906423cda8f1c03523c50b5e25482d6a27b08ac89e51cf896e47e268dc5171a3544660c49118a0ab191c82a42418b7e09021b8c5bd06e12db601c8b6c994b1714652407189c201c25f1c50b17c51c36232870ca2db03d48e74343a2da0d0a776ceed038a3a7a92dc1c91dc9494678f8f15065a3772894d2511631274e78f8f151bba3a4c25789d322524322925d25b24962aca92dc2850512266a4e9c2c313a600fc6e552559e423a4c78a83a318c5494658983f5136d493e2e885d51e95492e14189b896870e9c5de4b3996722d0a8dfd1bf07460e9472352479c8a3d2478889df1e9942a62858312a04f0fb45964e77a04e42a41d2838d1ced2cde59b8b40a48b3d0c7a38f0d13be390252ec22114b9490e03391e4a48305cc212523b8e6a1b921d6c3ad1c8e0ea471d43ad875a0eac7955239844208bc5325233850a2792915c0cb01d9136e26d81baa4530fac568519393360fac5554b37966e27348b1c3e313ad2cde1f88b3695032a0413e89a694e7458c110822f14e51ae628086b90f0145c68b88adea1bf193486f855498e731cc8c94cf799ee45fa906c11b00a5301e3268c0708e145be8cf90f59aee0784750508981e62ef272eccf721e92f562e78bd499ef1d9c8b74c97811e325a030c061211131ce6738cf718e539567288e5d072e39526aec1dd1ab9477607a8399150540668fd912913a51ad63ad86b49d1700dc03d90192015359625a8f4c9a8b3a2c6b28d571a8a074c6a54d65a3ba077c0e28d64a3bb47746ca4e8ba41a07a40e881dd1d1548369068e8303aa3af2906c1e1038e3bca8fcc4af09523b7a8f3c4ab096212dc7d551e589b606f28eec1c91abd417e82f84b5096e3caa7c6c56920d93dfe7bf83af07323e327bfcf8707363dfa6cec5690ad6360a69fcd9d1a7a34fc1cb8d429b3b36741d783991b5d36766d2839b1b3947562b58596a397002c54151bf9e560e9c71d51bb809a0ed46415193a11e35d48c98d46a11f46ec8478e80a37707840e38eeca33b35d40ef8d46a32707840e48d5ca31b08944bb516395ba089452750a38c9a493a83cc4fd1df1160e2c190789f77010469e4d1b895e41122a2c50d0a8921b68b1886c98eb31d47dd90a290db410468d4839907221b28bfc64f055145c656783ed1349428e85189a4a04b09ec1438986907340941438838a2df193c2aa50dda1ba154a8aeca8904f2278a851c3ef133d2eae0c0915c96732ce41f589ce93932eac85189c9139545b615b82b505ed459e0fb80b3040d458e820818b030a25ba59ac433166945662f981430f0945462f88145086e10323c2c7850c11452e0c5818512e543e6380873c9f4f45ec22b437782960dda436c86d0fc50dd61ba845a9f3710fc238433f8a160cfc1894f97a2661b3c3a191789c0338047cb8fa7065e0cac7cd4b358c8a2cd487c91aca28b0fb456a46118892184289cc51f23593f367e69132a24f05bc23b511b808e02da7d7cfaf156944568ee9115158d44660c5818111cd44561138a64a17f42fc48b511385da1f6285fc943045223ea85dc5030a5542e68c18470a1631db430240d981b211c283fc2dd0fb141e608283848677190c19d4fc98f7608a43d24a6d94da3f2447e4a6d94da08ac1138ad094db292c1198a6c9f932464114894a94ef41e47e48ae3044e29da7e4cfc920fd41e64ac8fc9124129be1f58a6e9f8b0fd47e250698032009c05b4b7d80262df2681c4651a05409641c827b0f9521b643682791085405625f852a9ff3193c1524c898c960a92641c0ff023929ae6448a6b1ff2278a535c3f507da2d4226cca6b1906136480a8ff987d2275a641ca6b1ff2320c8124a6b94d6136480a83e9249513661fa83ed09b1)))) (q (q (q (ReplayFast.packedGroup 6 0x122c84682b309063ac428d8f7b007a016c1e8838f0ad21de432e870f05aa0d9419a840106250ace178810f09de003c75a81e11b11003e1e884c9055e173c1c7856906d2003c00582d90de61974377875b0ea2121428c8590821f0acc17882e51afe078475440ef821e03bc159c2ef05ca3d92077c32f01de043c15983890076129417882e51afe103c351454b8ad2399a159c2b307623da2159c2e51ec1043e0778389021e0ec4159854b0ade0bc4277c4ef1b0515be07a83698ad2132425683d10b9e0da4388870f0cbe1da490f454b8906028c177851b85e2361a241c2ef1ee10ace077810f07620ef41c48f7301460bc46c4410f81de0cbc1598f77076e15bc0878f6e85670cbc2b7832f01de0e2402d8eaf027212b428d40a3827203d4159803b0145043e09c80f505660e2401d82e50d46028e02d83d10a96120c23f82d90dea1a1c3368011021e028c03d46a39ec60ef47b3454b827203d401d805b07a20da42a587188adf0bc46c2451ba4363a2c35480ab0d0a04421b5c05b07a20daa207c5cf027247321b5d2cb06cd03be193832f081e0dac00b80ef004a0b3424484c30a3604e42b78b431eda1f6c7bb456f9d5e1f6c755451b86d6005c20782cd097a0b9407781390ade0e4428d456f8ade2ef4758436b8d460dac20782ef05ca15bc7b88eb1027203d45de456f807604e40f08ea91d5a016c1e891c901ea1bd42a5c6870cda043c055807a86d7152c1b5840f064e15ba2a5c40f065e152a7b4c2e51ec538165df914703c23aba5dfc1e11d551a8e1b5840f064e0cbc1c8851b0a9615be8a38eab05de07847b5454b9d5e0bbc0f08f748a373ab417781e11ee10dae2078327065e125c24582cd002a0dac1d383910a960bbc18c851b1eea10447b8454b9ed215dc7b6451b892e0c64277857708223dda277c1e11d590dae24582cd002a125c2b3840f064e0cbc27782ef05ca3dd47b58f650fb60c5c18c805b1ee20cd420080f507a24b2c1b544ef881e122c1668015092e159c193832f03c23abc755831905ca100475484ef0fb63ab2277c0f506d646f4972440f864e0cbc84982f11a9236146c082ef05ca361c6bf84c922b6130c97f8015002e452c6c180f507a2103c2b3849706d20c5c38883350dde0b4a207c5a90b924324351865f0d521c8c350870f0cba132415784b103360c9c6c0832f1b0a13bc28d854b0e92159c8a38d8301ea0f44702856f177e0b4c1b383f703020544207515b9a9212c46c490c90b9e1a9c351875b0cbe48742cc509385e236146c0909325fe005c1c88d83229715dc8a3c4110709424e1d38d88993b10dc64e49e9830e10c482e915b0819067611782311245003635f819d0ad603cc3a4865b036600323bec46b228d03864f6877d13ca26a44f48973088645e439e868d212603824f4c97313da1df44f2914b01964c147f5457d8afa090a3bec77d11c24c1c1a989e88efb0d644f4914b01963fac0f689b9133227b44b9930122661df486e50778c8241da8a5c9a913da14ec4f4852d1372147c117914b1cb94c2e245852aa61308cc72e5307846626a2982c1ed1f2e2662981c3cd0fb60f2a8e6c56901ea4732980c9ed089625ca97fc3bd25fb130c166416186420b02070c0851331036e06d816101c1305e1d0839f1c8d2de608a8b79039a305a2c6c58d0a3a181297dc645028a10dc8ff50f7817e46ca207c42d05f6103a86dc0bf21b60e52207c47122b6103a38ac31f0e290a4e87b8143052543763209138a197032c6068feb02fe150463c4ee5a1ba432a0e2c1c5038e35a26aecd5d1dc93dfe2dd85ea9cab3dfc72a485790b2215c01747d38fa61f44017423b81f208ea52eca5d148a08945584a5d845e297297cc48f1fb54bde25c92f30a5531ee1428c7aa5eb27a41418ae28eef4bd43bb8b0707ce26e23bbc3e50eed4bd64d78af507da2bf2979c491091213ea247c49b091e14aa978c499091a14aa977cfff1fa532963ec807119494bb614f86570a7618ea975c5bb04dd4ba685085649bab37541d283911f414b9e27f85249863282c57f844315f12e965d28c30a5c7067c044865a80c306740304c8d88ce11b4073835a974b4b8c64682f5174932360ec8c8ca5cb0f448e452e393c2076c64652e181ea0e6c2b4836aa5bf01140218e24a5bb13048ed52db809e02da8a7c0bd229d4b662dc83d88b3716842cd84a0829b0934804414b829a052a954c04725514b5e09c8baca2d345a4303477787e626c21cccd0d0732335a2ebc7770bad45768ae8adca2cb11248b286108ed70ae425f876aa5ab0e9c602414b829600ba969c36f06e246141ed86290b8205cc7ec84a1062210a2897d12f0549455e8ab82a4a5a30e8c66952cf82ea10a2966d1bb19e117e62fc85fb09414b2e8de82d4a55b12cc95652c981360c62963c019005604727e7c0151f9d4b1628f8cd6a587163c59752c1809e025c05b400388ca118400152bf873e333a95ecc43172d4a8662192a123b14a9695292aaa577078461752b983c230aa95bc3a716ed1dae28384a0858700fc94d86f705851c762ca871d0ed514060f08c1e861b1194230808f0a020c3295ac46508c2118c22f8b4b05ba2c9a959cc99048e32a2399c3050e661132947c653251d4ac632a928ea4af34348dd8c08a3b3118c22f91d8860f495c16240038de2197437d86e1060e) (ReplayFast.packedGroup 6 0x3e422a5c7d5223a1f22210c0ab08410f4e230816b0d2e1d3439483d2899732242c542d985f641aa0b0c2b7057643347db87cb10860fd441e835306aa21043d087e910762114895913d0b16204a0add0a7109d043e0c2814502b502b6087849d091a126424a81610996042442e82d90496094441c84810ffe1e1443480ad1d6a075c78940ad82c2132c08782d904a220e4084885d09321254246849d09021ffc3c2824b056a0aec0568ea71be23d6c01e854a815b12cc37e85690b2a41b43b48005015921a615a82bb1eaa3d3c6f78f53007e3e323c2c18108560ad415c83f51156114443c88a9116205142f8863f0f0a33f428b85d1195d20e6265810f04a2092c86682b705763edc434883918c63a92434d0cd056e0aec7db82b510723d3a16cc24b05b121962dd91a685b3094416c82b70dfa0f447548f511ece01142e88f8c90bb00b400d811c85b30ad415b82bb05b23d6a265c161021e4264265825904ea1ff4453884d06a206143c786cd8d9a4692265d099021e1f5c087849d005a0adc15d84cb114a0fb444e8fb70485132e84988a1048a127401691a70b76090a0b0c10f04ae094c12682b502c23a9c7a781d71e0d058637e92df02c2392471281d71c6d058615c8c631d4a372475584cb20ca058237ec2bb1d5a3d4c0eb8f0a821f0aec087838d074a1bf412b824d1c991bf608783a3071a0ad415d8e7704963dca087c2b505761bf473b824b056a0aec0878f5a8dfb0ad415d8257049a392c1c88f5a8d3f011425b831d240a1bf2136c5bb04d90db6231846106d9066e0cd84b109fa1a7c8054859895e314a410c58b10412126298852f10424474439481da0220b12291c4af0a46401c3c447ef8c52187c2f347a788b638020e9c1cb03a50d4643883510fdd0f4e1e9840c86a346243d3881d239e0d44434481d90ca061c32188590896162c40e885d08e21cec39e87050d1a1db48a1884922760c9c8d647a7a31221940c3864310b2112c3d384710e7a1a343458848a39f21642c5881d227a0d2c3d3518990b246241a98868a313162c40e913d06aa1e9a2c5c58b0fde21c48c48869109217cc42c851f177a0d54432518986ae162a869c647017e14bc11884ed21a545b613381bea2b7028489d514b88ca1f527dac0791a4d218615a82bb0b4a0f123e7c3eb0f891c1e2f98bbc8d7343fc383877e8b17162c43283530f9d1a2e055913a8b17162c32188708b171e9c2c5842b03221a2c238873d0d1a2124215913b0fdd1a2e3d3885901561fba2c5c8590f9e00a400d80b7223a217415a82b91c02157c8a0858b10c210b417d8fb503b63b3a2c5c42310921fbc0ba90d910e207b47cb44cf828617cc14b86410a5e02fc23284492276442c8b4868b0a3a1b2c382874b0b1644cc87f8395099e1ae23e7c7a70f9e216443488710c82147c42c87a70fde112c055910b10911f3e0c487cea23b150c15b82b901a20d12866c5b91a3d430615b82b90a5a14bc1a2888a904b0adc15c80bd017e2092849c3f507d6424c45285b91139424e1f58d1f11393fa60688fe8904b222c7f48824a11b13e494750618a3e437a634cc0318d140a6496822d155d3e9e2248a109ef70a2414289aa9bfb44cc3668ca09bb33e9c22d4dc58b4617a247bc8f7148a088c4894cd1a23a115a5dec443030e440a5a1c6550bd529465288dcf007e3b0a528c03d008a37f20e5cb4303962ef22fec4130bf9073e0e78cd1064237140e18a509b8b37640ed8dc49eef121c2954f758a06141431d4f71846208bc4694f6f92b608b45724f6d845e245a7b5c9531ed308b456e4f659c1e12842848fea9ec7140c28490f09ec30fd45024f5f8b4613127aec213040d3d5e1d28c629deb45ac7fd8ef4925f08bc116892e977f2efc4894ef7934e48a456e4ef59fce08625abc3e716ad3bce1f88b509d93237c11689a69d7b15dc1c24eafa3ce473c76484a51d8d25664ac8231045e24824acc959045a2b8a742ce8512853a1e8b58fe69d0b08b456340cd853e033404d817e9cd339a41cf8e629c9f13742dc82e29c0b39941d38fac9b0b104422b4d83a47229241128ac69b0336041118221122d3606524822d11f535fe22d84571afb10441e54d39a312116a1bbc37708ad073e69c8e85039e3b1a69cc1db03863bd2668ccd103b6070c77b4cd19da2073c7434c6d896640a228cc4970a3129460e78dd28b3f167c98149039f8629444814bbf84622ac247bc22d044223da528c2230442247a481c903045a29425decb431d06073c75e4b4383b63bca4f4cebd0b9e3b02099c13301e231b23bcc39122d91d46065821c8d4716e41ee4687828a27a232fc187086211c2302c72702ca10322a8c60520c215422e2d0c1022116462e28cd08b0710442c1451983f2386a077c0ef065a14647ae8ea703b63c1a2b7d2ef2159146e91391c881470e44051451981de0cb478380ef065a0bd46be81d91d4d13be7f3820689930ecc8a544838632103c90c44178a1e105c18c440f813a435c18a4369a53a1bca04cc09906820c5216cc3d11ead0ace20b927c821f0e3c7af40ff837e1d740358fea81df0c9c17782f101de3dac5df8d8081df0bc417780ef01fe393c69c81e11c4903fe17882ef021e0c9c1978fdf00a20acc7bb8d851eea12b40078f6f077203fc166848b1c090ace7ef82ef021e43341df84a30912)) (q (ReplayFast.packedGroup 6 0x6c15b83db02de347c31084770fbe433446083f3004602b2016c22f080d00a629793088037004415a82bb0036008e1e28257078d006e06080230ffe126424a848d093a1204008802d056a006c15d889d023a04347398e6307163982011c011005a006c06c88610f0a047432a835506a60d1c1a8847708ba0a540b681710846008c1f381230ffa228c44f87b1111643044128877028a340a011c02d004600a400d87dd0fae1f5415587d281b305841a880d907da232c405835306aa231c3df912b110903661a8802d004600a400d87e50f8a0d4c1aa87e10f2a44ac3e940c180220364060886106bd030600880d9093a123424c849509020fd443088ae80230ae4265835102be03041f587e10856064c82e873d0d1a0f4c00880a1107602143e644cb87a60ae445f84cb0a96147c462454b87a61f7c0af80c1002220ec0c080a10856214c46286412215132e1e9815f107a030215cc3d302be030415c816106bf0fa41f587e28573004401482b500360adc27c901705ed0aae15c82bb06be0bec15583a51cd5115678a8f17063e3c7a0afc0110052006c05b83551a3e18a415c82bb056e0f6c0b9842908ad03061a888b10ffe030424c8495091a1274240818b0022028415a82bb07a622ac06c85a5079604240af43d3802200a400d8355016d030624c8495091a127424088af07e6227406088b082b70fc43e440d988de12742468499092a1e14394889c818312742468499092a12043ff8841115d004606c80110182056c0b0c8131181056e15a801102c2056c15b92f109f20bdc1ab908a81b300440b0815b091a1264295801107d6058421583d306ae115415b82b505ee01cc3ca83510156061c32880d9017e02f42a544558f9e00421e9c01102c2157c0ad42298c9e08a42ab4161818220f4008415b856a0adc15d815b02c20aac19383d31bfd056e15b82bb02b620a41908e1707a2382a060c0c100210f4e1e88dfa85570ad415b82b905761bf20b0c32d063e0aaa0adc2b5056e0aec7d083d11f2503061a9842b06aa0d1c060812302b61144978816111121fdc44187ab252a21ec43986410be2051442480bf07a60a5414d882082c305843fd889508aa226a0b0c1610f6a1ef43e182fb0a3e20a20b0c16105f620a415580ab1012147c40742ab856e0ae415d8e0907a238320b0c8011172162c45a415b82460f9c231842b10ee20e43d8888b030602fc42682970286443434540c186aa0d1c3ca87d501821f5c011801b005a00a43e987e1056a0aec3f292f10a3e04746ea40c18046006c01680290fa61f8415c84510f8a1f9497887dd0156147c632401182b600443fb82b71a3e0ae415d83db02e618a421480c108ad030e2978c06818300b4011802900361f4c0b08181056e347c31882b905760f6c0bb834502e618a42148299219a221443d8873111211840a2863f0be20d4c1aa88830f56212405f8c5e815b424c4504011856e056c68f82b905760f6c0b986290852115c060815b0022347c15b82bb07b618c415c8177068a05cc314842902c20a642d5835510021fec404880f0f32118417d86410a5e17c405f874d0e1643fa008c15b015a030406182ab1a3e0adc15d83db02e60ae43148429023e05848668fb70856132c00888b9116a0d543da858ba27a44ac2c5882a89970adc68f863105720aec1ed8177068a225444d835508ab1ebc89e912b0b16208a008c18105320d5400842ab856e0aec1ed81730572347c314842907121162061c2b71a3e18c415c82bb07b605dc1a281730c5210a40b082990b56433421587e30fba1f543f086470a5e1d3c3e640c186a60302008c2b505720bec528814508c20aac008872d0e621c2436e8699228602fc3ce87bf1da6132a060c0ad02b61ecc15b8d1f0c620ae415d83db02ee0d140b986290852058414c811f219a10ac15582b508aa0e2432481810182230445b889705f62944008872d0e4e1c2439d914308e220d4328858a8183047c15a82b907ea22cc44882fb14a20514230818105320aac008872b0e5a1cc436287090d32463c8a180bf035620bc7fa87b8802305140d0877f0816185407c91c70e1a1c6406080c3002119260d082ab056a0ae43ef87e30fba1f548a58649030e051417d865f14a21cec39386670816030406180f90cc2471a3d9c3530f651f261f787e28f671f143d983f510091ece866880a82b71ffc0ad88ab06a622b41aa87b310f21f241a3888c8f931f2c0c180ab0f911f2e119822b0f951f2629780bf20ee22c20adc15b113a12742468499092a1ca20adc49d091a126424a815b115e1fa4458863f08560ad415c82bb08a21ffc43c88a90be205143e487b3030602ac64e91690a2e161c2e883cb04a232ba3e4c87911620d4c456910f069e22320adc8b102b622ac22887ff10f21f24454415b885612742468499056a125415d83510b4a0f2c3ff810902b6120434686d521c521060c2864b08560fd414388ab1942114436d86d510f222a434886d10eda05140ae906b064e45da41ec02d004600a400d887f07d61f4a41dc7cf100920a615b82b9057620a241cc3e70ff920a67d983d11f61204e1f687de8fd322ac1fa84808f97162c41447c98f922234887835311591f2688e834f069a20a43d9913d11591e163c288a10f43424c3eb478587c60f9c3ef472987e2120237ecf9507a2) (ReplayFast.packedGroup 6 0x2c61978323179d02be248846908da49d481c83150d1600749369053015e02c41978bcd17be2f4425682ef001e2782058c68b08562f7417780b102120f22057c68b07860d8c6058d0f17ba33b41e88157015d0d8e233846b065e2f345db8bd105e20f445ba813506c51a2e3458cd9065e2f22345c32906562f7209ac135015d19260ef81dd19550536129814c8c5b10fc397458b8b461674250442180e21f62115c22b09f20f4e1e989c507d226fa1e9c3eb1a1508ae59189c309f2409a0aec3d1027203d41fc871b0cba1c3c8e9402b877218b2010c0210f820084437880d02ba00ac464415d87a6221a010c0210b1600ae1a4815c804305741a483470d160084015822b117500ae0448643032210fc23887410ec210843244021805600840138019110221f43f98b3310ad1a2e04487a90d161eec29886410a3e15543af876d0f46437422587968d171ea40ae834d0f6e10fc87587a48c931d2c403460b865e3ca22d5c43f21d51086320851f22e90f4e327808901562dc2136c5b90bcd09762f88437054508ae04485311186147c9438862844f10dc3e3420d8306112c34541a7888210820ccc36f07b505ae17986ed1fc50576044815d0f2e02240b585470a6206643d687a30f8219042c581430112031423281a703460f4c3d282a70db61b4c5a79037236a047c10785ab04ba09cc3cf4199811205760b5822b00560084013801904da215c0b58089045602f4298928702ba46ca0b5c20d02d6066442887eb108e022411390eb0882212a0ccc7a302d708343e7816b0f2e1edc3d290eb08861f020b5c7390322022405e87cf02d6068c0cc90ef0c921b6c33e80df0abe182a0ccc1990f261fb2324c0890ca219245b84739841a230c106816b0e721f3e10680890f9e089c3f6886301121f3c11381990f271e4c299886e8f9f022411087a48e7302240d18863111e19145b8928501421b6c369867d0e1640dc39c914321aa0be430581c705de157c634887c8e97110c8758866841b0d4c0b5c8930b16232440388550be6050c43387bb100e060c044853508ca0a6c0d381a30c8a083436d86d3169e1d2c08f85ab02d609cc41f47cd9392114c59c47cb89ee13cc25047c9887e41723e3c145219e327c65047c583224252000c0010016044a3e1c5f9029d02b6219852f01591efe228847702de45ea3dec43f20c11ee62bb83b720f5177e26b81a30976177c7fb85750a221282008c0111ec9146600885188b3700442cd47b580224aa22fcc0110bf11ece00892d28f630044974414b8022052a3d7c011235d1eae00892928f430044891479d80223f2a339c0110ce517b600885ec8f3700445dd40c98022032211fc011047d1e660088e0e8f2b004488f4791802240ba3c7c01121411e160088e1a8eff00447eb474f80223f62017c011005d128600884a08e9b3284896854a881f3f9c20790a925311cae2bf8413070d1ca602087198ad6399a34fc0f30ad64802160c03f058115e6245857888470e7c211439387261a7a16cc43305b11c3632291ac845314c411446fd808e405a0e2c1c303890b0e19082c28ba701cc2e9449f893e2de2363c18f24b51ae623392ec8ccb194492f465f8022082404490aa8af3124c2bc461183021842092c4630249182e673908e80db435c03645b182c23a0474981d11a8d162e044858b044e08ac433458b9f920222267c08904420894433416b8da640dc36d829b017a063c4c6825d02d508363229285164a1e5a0a4c5af02420a6c230814902d6317c363820d04c10576050815c86b302fc87942fb850a13b415d426d84da1fe440687ed0a3e00a60c7802884db02ac0c1826d0a5e02fc87b907710dd09b644c912b10b508e6141928a846f060c2674089811206ce68a81a3034a412c83492f882170bec35c4089903e02240d9810b06b220b2085c83702161f9c40c88150be608dc05080850d26162a11bc7e71fb6145c5de41b3821620643f381850f3641a405588370c8a2054885815d8a2e3f6a085c7e7089620da044c8370fce09b432f8831102a1c343e381a70346022440885910516209c1f68832811320640c2878f0da61b2c89991a50be6050c36a876d0db61a4436b86c50c9e1e440cc82370472048437e810b0c1605743049047011225ac82186b70b6219940d982608dfb20640c2878f0db61a4437e470d903206143c786db0d22069c12c81090dfb182c853426d9032069c0d182750f8e0a1c13c826d1065197e32f87e684db09b4408465f9032061441888370b0e193c40a81430be6182c8b480a125f119260508fda8c1b1104875413f831201e409f460b8896207a2c5c18708861d1c89a454b8c1a183c30544cb8302110c09d8e12893b3a1c60640078ad6001c2ca4499832614bc15d4495812e445a246c4b709523a7a151c64524920a8a240cd9d1b1215c46d7406189a20182211c3a3071e3e7a1c5c39f073a0e2c7d143d3830a060c3d2435f9bc63c8c1968f3886a33a141188f6c867324bc5df42bb8c9e439a15ccf711d910ade25c852a856b194c85e42ab8ca62f920b0c1c51ab9057e2dd827082b73f446fb40d99e8a1c5479a40c197da38547ce83271c0d008e2328022815b1c2c36882fb067243ea011c53523e9006e858873c80230ad415d8011015a006c01187a0803702b400d90cd02b502b600882bb056a))) (q (q (ReplayFast.packedGroup 6 0x266a433c8671a5a0c7c6994867865a0c846d548638ffe35cc77581c71d3910f62378a2b0879218608087948b8f171c1e6485d83b607646d8485b88b6104c1e545378ca614da21ecc31087610f450b485783b23b6242ac43f0882281a29bc5370ac9006e321801b08e1214e1f88aa890a310fc21c8aca909f16ec946484d81d603940bf477d8efa171226dc1611d26352c0e68e82838b14ec26d416182c207140ec81d71abd18ee0d186290b8618ea425c09b0629212611e81bc904f13d425047ff904e358c0e18d548d3f076c6318f828a73406478a45378a6e14e43ff4671822a19c22c8c69f2015066e158819a884310842c8484782e6027c3bf484582964b22421c27d150921068c98aae907f0f3441ec3cb082a115a41dc1ad21a915b62b691968b5315d42d443e187c239e4250437382520dca41cc53b24850e4e78a8f171e363c1478c83931d2520de8108d6a8c4b189408083ca906b488457e48338efe0a323c3c7d917dd0abe1448283140901763c3805c80c30abc030472ba46626922e3c72b0795135626a85c6826316e409848318086388a417c4b11ac903be6ed80ef1e211e8e63787a3204a266a3d1c7a3171d20b609d813d1a6d20ae17587d890531454250437386e60f6a413c1d9039a3a221bac37508ad20964be8fc514e912de25984b71a363b8a411c7df1cf520862ba857b0795207e32a90e48c47091412881068bcf18c431185e682f318d40bc83de9033094c1e64119823200ba40ad22d238d204e7f6900e90231eac2f2480f902245dc4078a5490232b6c8d68a8e901f2cfc8bb8ac085571eac155480d847a06e20e0c6710381202e07480e302fd20262e185c4900f306c035c29f04323fac03587f8900b01ac0df47cf803a1f3a400c0b115f109c6138824504e51ffe2c58c1a8ffb3f4c17b47fb86ee00ba3fcc671037d1fde0cb828d04ca05fa3f6c7ed15c11f3e00987ce8efb1df42e084a08fdb26ac1f58ad48fd70f8c4cf8ac307d62b121f1c3e307e20f9c56747e985ee0d2485647e79bf237d41918df68fc3040483d47a38f461f823f2d0571ce11f8e6df8dc3063e37023f0c28114f51f7e1d283a707423ea22e1c5c30b7e1282184c95506111f762fc814b084d1f5e10480890a8214fc2cd8c1a8c73143c2e245e18b9e04e407045db8bb617842e246278c4e18e42b247d58272365a3e9c4df22d91f3e00f87ae8f8f0d141ad47c198ce17a425f87aa884b052c21247bb9202088448e47b78e9e0f6a3d8c72107ed11a62cd84688f5b08bc1128a548f5317e421344038116100a3d2c4b923b51e8e13c8287150d1e7e09381068ec70c3c2fd92cf06891a5e3c981d903b636da304c62108ed126e224849a8a97163c224854a847b01bc035817e80bb12cc01f856b055e03cc1d7900518da1d8c37086e7030241b40a886bf0eb62f0c11e8597024217cc31f86091f9a1db4971805d0d2d1e5e25990c28ec70ebc3b1906510e91e4e7518f4b03c235e20fec21303f9177e2ef813d0272389a2efcd4b027634d2004c0090bbd033600480cc8ed300247ba457d801215f23a5c00921950f8600483e08e7300247ea457b801215ea2bac0090ae9070600481c08d170024934468380124482080c0090201018e0048062842b002410a46718012420231dc00916dd18de004904e8c6700247fb462580123fba2e2c0090c7505fe004817e8adb09d42b689752339126e31f8d0688db06148ab90a688d70884111891887c726941f189a088d31eac2f340af946e02ba233c03f20d910c62e784a707a2003c5834403a19200f43384363827231b219bc48b09f50026004926f17490c2646e88db07d22382180c13b00861a0a105c3d1041646f48e342fda4e60c6a174c0430b89082e1e8901a840700f4733417d896a475209acaad085e2ad2058d03d13620fc457a40098012119c23480af162e2c2c21b8a10815f00ac50b842f141d00ae218844316210026233846d06c602bc00480b1005633241ad82eb05ea035466f8b9d00b600e41ce813517f604e403d866d0dd6466c6144135815e02c401580090d1634041b18135144a125c15b4135816202bc00482eb19be33cc1e88135016202bc233800905d6337c67983d108d611a45a5843316a902c600482f5063a00ac5ca8c7f03b23082015c2ef001302bc24d831d00120cdc4f04009801227841728308801302c4057849b064a18dc0be846b08d200ac1788b7517120ba4004927f03562e8410e840307a2080c534820b17010ba615889e105d21894319846908da2ecc2f284a70b9e1ce45d0927724c62cf45c681a10ad6313c3b4874905fa0c04594473988d611a43c9402b93c200ac0ea8008805702c4057849b13c218943198739167a00ac2f2874b08d611a461c8c2d0b9e1e4e2018b4c8e9701cc5ff473986c62784312846708d618cc23481390bca29ac2769152816302bc24d832313c20d8c0588c8d175e079c64940af88d211b491b80af0625126e643874b13c10d8e24d83630e7227842368469062633523a5c1db18511ce624d846d08d20d8c18982ef0d16157c680449b89360c7419186370c4a336417785648937157c192820524790d8e248849709361e741b1415d80b605721b1c625015e0d8c3458d01063a3362345c329064633221b1c4890936125c17787b0816302c45ee83251a01) (ReplayFast.packedGroup 6 0x1eac19c807f201a040a2dbc05d01a6172412982f120be091412891bf113231546e38ea11d463a4485b8b008b23189c50944dd9182280a032c0651205040e19c8a5d00fa03ac072835503ee00bc08083cb1cee2002069c2f101a6018c52e828d0f0e0a3412d80d304a20914129805d00c6228490988cb25e6137482f91bf020631547518e910b9e001a069c0d30f0e0a3226ed05f1e563a5478385911c75034e4c480d284230a3414f8f5d036e08442e287c30fed034e128824504a609d4031828d04b60bb403280310096417c17a91bf0fb2034c5f78777079a0f2c228835d0c761372032c8a9114202043d7863100c90cde249833680d321fc53e827d133d017602e806300d2271417a90150922074e7b189f280d3017403489d90caa0bd463090730bd61a0c2db908303a5276617a82ed00ba271403189d913c227ce88281d293b301a42ce806313b22786248901493b300843b589c99fd20d6a4e2c05d00d20bd42f4446788ce42fa02ec25300b926fe589822f155d26c6117891c80bb0174034828b00c626c417a80e51836297410e8f631eee420a4d8c05d1313018c19c405d84a60bd403482ed0516018c1788517048a094402e91c52105119e1d1839f1e49080e1018dc71d46119c74a4203a032377c1018f2a930f40641d28e2283930724793497d87ea28424aad24f1e3a173c790492f8fb2420a494cea320323caa465c8cb1bbe00ec71d48cba032232601f8dc6918f09a412c48c5a2fa1e6a460c22113e521be11289ee89bb284c2768a1484e3110c4f541c99dce072474a421b9e4e406474f406985ea01a2033d1b900ce46dc065821a80d309c4034886f03a6068c8dc80671fa646dc84180cb09be086c0fb807f201a137245ac1b7094121be138878785da1f6426ec35517dd09c6178806900c6492c19c88a682073c9c62a8e9e80d31e1c146806304a6094445888b505e20a7403487d90eee21bc1e58103024e2132034c34f00d2444c171886f215a13740938270916b0bc445a48bf91aa24c41f68928916b22a403188b104a2094c3c3828d05da1f6443748b1892e4c2a454c017210921be3bb8387879a0f2c22883868c77189c2768b1d1566089c587462796362ac41138b0c80db01c4270806c81a73d2c7938e4318763c3a031c34900c63f9c17882f5116214dc43780d3195e0d4c17689850e561f644ec8c6903be075c6318f2681a70d5c1a480631fce0bc445882f50a6e21bc31391a906a60bb4146825b0fb218ec3e6824500ca094c41f8081018222740e787f70422034a44ed23123f2277c077453786ae008429b486f916a21bc1ab88b10692018c7f381ed05e20d4c2a3924b04ae220c44e902911520fd445dc22d156521be1ab924b05ea22c493882f100c622d41a48fe703da0d4c44181d3213a22ac81483f110de2fba45ac3530f0f0bb43c3828c91630804031463ba13a18ea41ccb5d0d011d8e3b183211ba51f067958f3b064237b2031c20700c6194c1ab82f50042149c29487c104a620423b1cf990bdf318c76845c798c60c846e345a98b52171c76283251b99171e18e83211ba116a66e78ec306563b3a02ec7631b8e306474a8c151d223a5c711805d1d45160611682230bdd138e1908f3b17aa3c22031c5a905ea081c0e985290ab61584293835705e20bd41a982ed00420a3414e87d90b861714271858104e605cc0b7812700c622c22d4c35706920bc417a835305da228484e91b91072019c0408017040e488c29385610a5214642e288b52106086c2498177205a0a344c285c7187a16a41c48bef11731a7c45bceb91b960c8475b48b58ac217142b087d91162171c1ab802106121f34116822310421e740db85ef94a6292c1f689768b8f145c43685ef0f9a2fbc2e392312282161c21588b30e5604ec00d90eb135522ce78b8ddd06423c52458c2530f0b171c3e64763a0323c9c0e48ee68c77228402480810f42091c03240118366004228cc6210c7500ae220802a8913122428c4579892e15e2338c1b30f0914f629e8762863310441d884890632009424583848bef06ac33841498bee05222a8c6410aa122be0c0916480470a6c01148ad8a0e4c0a1cdc39b23991d2e14f874a801f129c007408d833e0232345c64721c11636323858c8a07140c345423f9c5608fa455ce391e2a3a4c92e8f20915323541fa893090df21bc41a44e38a520d5c010879d0f1e138a223c43d088e289a453c5391d2522968c1828310a9228e0eb81e51db1228600a906e90470e7441147df8fbe39a244fc56b208520a61ab80211051208e1d18822913b3c5478f8e931e2e38e402283a51709226e41f87cc91333cac7838e950e5238ea440d01d1101225e14592ea912b47dc916823a888b2b8455784451589224e55a844313ed224621484270762116a446c96f0896279a198c33121f211c2445cf6112c51cae395828305122b7a41ec83d08b51e8671587a0911310a41d887a8910f111c51e8445144d221618f8f888b3f167c2504883936a264c4dd8f9712c922064cd8277130d21fe1418277131121ee6c5832d1b2d21e61938f889087210c4d54447888e112c5a24877830a21da240c481040521de322912e90e717e42c2441b8836115a1eec74f07b920a63c7882890e326ac4c886432359100e193840290df20fc66883cc887710ec55a4869831a)) (q (ReplayFast.packedGroup 6 0x14c429789f0816320040588b0307ce26d2351cb4513a22cea34fcfad1f323c0c3bd8e6482b726841f489a8808f16941e64007800e039c023408182b625fc11089a6808f001c0238b7d010118e632a8f7e82b708bc8c640679fa2056c033831d1be9189e3f187e5064e0cb472f460b8f862cda189c3010625171e3ed8497228d167e3e085cf23f115664db8b0507da2c6228cc5191bbe182c79245198a320ca41958dea8a333d141968de689bb3f9c08144cf924e2bec554835f95d2193c1ac410382060d7a24ec50b0a1e18dc97943e19102229a1e9cd7d07990c06285863883bf0df435141d39ff61dca0bcc04b25fd03ae34187f881cb29641f58a5a819b0dd41e5407d853a16ec3b4400785e2001a034c55907c1019e7e88df280cb185489840638ed214aa02ec1790ef9009e14e8808800f019402e8063000e009c03382f506c201a41aa834b040e3f9c3d340699b8a133c4818351040e07e43d585eb0caa1eba033c00700ba040c1af8067004e001c02e82f500ca17a41b0810306be49440318021040e3f9c659834722d60c04034807d2332147c03fc843050609dc4c7407da2ba28ac1f890eb134d009e003806500ba009c03f834b040e3f9c03e407f804e001c032805d00c6081c03e8fe7068e0ae44ac83f50f0d01f663481d7195d009e003805d02060d7c0138067869613ba013c8a10042001c02e82ed00ca49444c287d902060d7c17a82071fce144c65983471dea1f3484e81b7196e167a003c06500c6137417a80071b8a14ac8e281d2800f1374075834b06aa0bd40138063099e0bb403e807f0a2e019402e80e50a0e21147f39223238a22c4295886d000e2614069872b0fb222941e981e50185001e25189f3099e1dac24e80670e96033475b89e91d82096c13483a3000e3a92072c4dd01ca0d5417a802700c6133c03e807f00ba08040ef89850e560a7442388a5109a052c22b88a283bf1374013820100c601741aa82f500fe019445b81df00cf0bb486280670fb20f8c34f41df80c6471417a806513e5009e26e851700ca017403181df0a0e0bd41aa834b2446009c8e288b10a561dac4368dc512aa4954069872b114a437c875852f157d077e17a81de89bb018c45084dd120614642e392228a33018c26e890305da0bd40328fe906b6146463090730caa0804341806a8b6f0fcc1a8451989ba018c4ac805d05720bd403285b70a32477c1c488b88b6f256414482b88a330fcc4f48c631f06173c7c344dd80c6017403282f503be228491191c50402435c4f941df916647e40ef8dc71d2a0c8474c41cb99821f32081c519229237aa032c25100ca072c031805d09ba0bd47af85c904a6091410385b701aa0d541a58fe71c0231a4060845b0712040a2dbc4cf05da228448181f9102219541ad8fe926061ebc1a8410398c6189c08187190b6d072e128806300ba0194129851709ba133c1458275238a420c17a91111836072c03f807d06aa03941a5875114e60804332886d0392110439784710e761cf4382876d101e21c41f887eb1afe0f346c147eb8296109c04f87fa8397018c0e589028ee71dcc2e24519863e1462271c65506b51376128806504a617248df8211848a073e44c8c631c463a445ec8ea28397306c8e28201210608620e4c4dd045e21ba032c1c9051a0a7402e806500fe0bd41a583550396081c7f3825304a2380441e884d04ca073a0e5c2ed051a1f6403184cf04a6094410081cb1afe138a0e5c0e5053a211c44d884c80cb018c0e484cf05da0a3402e88a11152240c15c895905ea01940e5820703f2094c26285c304220d1c7f38c6901820fcc63185cf1c063e641938faa8423240c267835b0cb208448b540658092091c03241cb92061f640e5835b0b8f080486b41cb84a622c41c3835120f639da0e4c1c9051a096c02e85c7048a081c17a834b04a609447f381ca8b8f0724146807f053a018c129825104024be41aa80e522261f341e6883f1afe211c42644e3879a1f320e4c8a1051a096c02e81c9048a081c17a82ed04a609443ec81cb1fce144c1a393030f99072e44e87c083930a3412d81c9114201740318253048a09448df92f7068e488c8fc87c12462173c4ef88990b8e3c220e4c28d114201740318253048a09448e28201237e4bdc176835b0fb2435c3e69105115a07248fc81cb0b8e138c6f14519864e377a11fc1f91169086e2dd823e83970114464405d85e20172069cc7b25e9017602e80d304360bd428c80d300ba081c93081ca8f9f0d5419c451998c21fda180c1f9036e162a10dc0d305ea0c046e2836100c6086c267805d040e29740fc81f70f5617ac32a82ed067201fc80683e310010c06031821b00ba081c52e81f903ee0bb419c830106aa1d44243892f17dd0c063e784cf05da0ce403f83550ea200bc5f7851902520f7a10dc0d300ba0bd4176821b06aa1fdc1b089d311021f6405887eb050626d210dc2f501a601744e9821b24960d842f4805d01a6274c843824d10fe40644c38e231d2203cc180487f83be3a523fbd24b13a5034e129825105e2034a1f1c3e3045e1f0e3e1916313c51f0e1f38ef281a70bd406947af85720fc43c3cf6b0eef08c44d8463b845e464a313c1db1cfa3f043948f788b6f37c42018f58820700f40208dbe81a7018c06985b700ba081c52e81f703f20a7c26782ed098a) (ReplayFast.packedGroup 6 0xa401882cb098214ac8e290bb25ba0a7413a81ab04ce1da4031863d248a08dc21184cf0896055c38681391a4d133e382896d0272233c4af86bb12e1108e014802122fa1f742114029917e15643a880290e31108e211843521da112c5b184ed16c1108e478896d0272258438641a78a96130429585090a2e09d41ad90d7034d012e10a828d00620b2c260852b0a1214148e290bb25ba0a740038251004209d4481833904323fac8be90d70fa6098c13281750f220d6c444810700c60d74281894506fe2174025437f886a112c56d41a797de29ac18483430a620dfc8b881a7111508de6dd8e431c8e289c71e419d886627fa025ce2d1aaa3b642f08edc8063085426082cd0096004c8e28031037a31ca018c21504a2091414682750061045e0ce8f6e80631304295850921ae082412d82cd009600c48af8517046e045c2678423126a02ac3fe8ddb1b7640ec6f64237898214ac28490d70a2e08dc1a8454b85ca1f6208bcc17022d08de4ae89e108921e0a08bc9e1022e152c3a685f310ee2acc5718921157e21ac11b41178e1a0fcc5988ae7022e2daa3c1c95d13c2152c0709119021a1d342f9915910ee1904571474d95362a5455280291221152e1f9858f0a961d343c1899b11a62644348820c93c323c41f98963119a259c014897092bb27844ae48f191e2281451f802914411c1651f870506fe281228dc3d10a35289e2e78a25064a24c45598b1900522bc2512cd7303c23a723e3c2e50f8d2866177821492db35e42e78d7492c3259c4b08963166a25b22bfc57f07b108560038214842f07dc10b43dd9f9e320c1ee47b5804247b43da49f39c46315471d49f1a09235aa467c8cf11be23345bf88d2938f3a8c77881c71af126060b8847692f70fcc5ab48db87ca236a412cb17086a2d7a1a1c82512f60d0c4c0497b904a3f14537494591ce08c45014503845a08bc2818951044e256a281c22d045e23ba10ac215093e140a403ce8719651d8e34b8ee1242a356a038c07118e5085e32f82168d3f079c0ed8d548b6f08c4772459f9b3e318c6aa434387d20fd44bd430394ee29b41f28eec842b094c1a1835518e6271c1a1824504a2080410285b720be435c69191c5189a11bc13a82f7215e0c0c8df8fd30ade1f4c1e7825b042a458491a859f060e224a10ad1bf042a4914449842318c60cac6e345b785720804102834304a20ce486b820905ee0c0c4038fd312b216dc1c49161246a1d8c34f892983ce076c6a6476398c625142e78762842b11cc23a82148b3f167c49485cf1c863a7c92e8f2692bb2dac573823312b927861f9870c902319544084195832a48aa403c65505164444403406388e6018a4e3c07105ed224e74a8f2703c235aa42ac85511251ff60558fb48e1b271c47189ab005227aa1a1c3430ffa31ca1a1c34304a2145c13a91df08b621b463a8b471ff21b543b687af088e1cbc5a2870d15390d0e63983430ffb0a2c3fe434384a2094c1e583cd18b61964146826504ce34e46ec834293b31a5c6ad81e71dc1274e3eb89d18cbe3faa4e2ce9d1e8607846b949b182724772181c3470605263e0dc875d215d211e4f6844312e515e64238272848f091c2bc437f88ba33da1a0c37f068126262bf85fc926b245c4a18117126908568e28459037a10542098214928b25146eb44cf945227ec47580291431108e267892700f226ba1c5c38b08451d9e3b3917e8efb18843be41159ffe1f32034c1ab1fa604541ef862100d1108e2118fa9071a3ef24c3c4ed0aa510ee276902a887310e421d4447888e30c23bec6290c621df24bfc29b229d036e05580da92ab14bc83b47678ece154a11bc0ab046d25161908ed48a07140c15b46358c5218c431a877c927f03447e98fe8925f0c841968fb891ef418c6d1832f1a55232e2fc8428919310f47d38b1691830d5c47b4341868205fa423c177241a211a45cc32d1b3d22de6c5831f1b1d22a643d8d28803710fc00d488591522214195832d1f1d22166fc83291bed1ce645b87390652221245bcf851f1e0c747c5483593b6279c1f489ec87df20d48c083f107de26e245acab311672abc1fa899a915b3e0c6c581e11d6d1ce67c083231ef902de39c80b691533e147c0832f1be522962588c0f2015228e29d88c4913b02dc04b81fb0a29053e00f814e913712f41664899863a3ce21a2c2eb068921fe29787bc90e30bac3e3486f9a9e0f446a9484da52e0582422cc631b1516c66a384db98c635aa0b0c5b109b6058463b421f897a427a068c54301a2087a421c82d20e903fe26b80fe8f0b3a740ee8d7286871e1485783430b8920fe0818bee829f00740a7823c907b27444ed482382561d72407c03900f513ee25d84fa90131f2c28685110c651f8e3ec87e2900301e40c490d28f631b9c2e787b08b3346445b445938b3211ec2c947fb87724b623fbd29120660e523f5c18b22fd046608d81188f8b10bc8d187c50e76059439390ce8fcb08f488047e39fa631e488a47df9ffe3f4c1ec83db09be31e23edcca5037201c40dd812d1cf11f0e8bf82a920aa2d923e0c0c1074e189a3d7c8230fbd1e9e49f88d907da251234fc69f1d8d1e1e5aa83e713cd1d463a88aaa8ee71dcc3c383e507da267a3c3c9a907ce2b223b9cad313420fcc561475193360fb4559474b8bca15ec3e5471995e22bac1f689ac8e0b))))) (q (q (q (ReplayFast.packedGroup 6 0xdc693471987121c623a6c9e90baa311238cd07b071512061ab84808d9b2d0c6e287aa82631a0c098465f8a3e261a32cc5a52119159600885648bdb190428f92908aff33dc36d867d0e16311c06e41f589fe07d22bdcf8120323aea2bcc6cd1649146e28d8aaf031626d228dc19310d1106e08084c886f311441b787bf08ee18a466242fd86ae0042140c7e91ae9012e7878d6703c23a42014c029009509ce721826783c234da11fc3cd05020f2a0ddc267037507f66e38d2703c237a20e5c183015605620dbc6030b261d647f8414b848a0a340db84210396052c0db8355040e32cc41f83550ed1072e0db814b051a096c1228fdb040e32cc1aa854b0f9a0b941aa8357196e072c26c851a83970d5c5f784d9248a1e4c14e85cf039506de0a5828d048a0d5c0d9819522ce081c5fa8c250cb207e40db8053098a170c13981fd047e15ec46241b7829630945fa820722ce065414682450a961f340fc81b3196e0b2c2e1827303fa0de20a5c28d01c603a40a584c50cd207fc0d9874d181a43c4133865f0f31052e146835701aa052c0db82fd0bda0ec47ff835505ca1f744058c73083617dc0de8bef09b21c642bc80550afe3a2c0f087e98272390a0dbc355036d0bf607480e306ae0d541a5854b079204043ee880b05fa2fbc26c8a6b138a072c276829c8fbb099463941cb9e920c8c79b414b83fe02cc07480e3016a0a340d9874d181a43c441981b504ce197c4058799029632dc1aa81ca8f6b0dbc01547b39bda0cb4795479f898208523cec3b10599072e17281ca8af315e474f4795801e3a6a3a6c62b0c4707fc878457b8af6188a28dc2cb0712115c1d884010f66146c3a68bee8f2346944cb478386ae3bda3b4c35709b10f4e1e9809c8e9b1d341938d6f1e6638f40518f2c8ea310cc09c86268e9b3cfc7988e45014635da38ccd791aea35b46bb84311ae11c3627f90788e0b31a40ec84328ce708bc4fb454589e6151431b466980e20bda219c8670865129e25884a68cbf06cc13181b510c21612222c445112512de25b90448c6b203c01c86688c5f31246ac45ed88e619622e0caed154e089c57944198832212a2dfc92f064e3e622c0c215040d12ae2558e031c3a0ca470c44ab89563eac1958fbe89570cbc1968fa485fb026c20f82fc804f1a7c01344a7894e3b7c2568ee0894f12ac25384a51dc515fe4178ea1094a3a7a2bccea11d463a6c0078e968ac32c543458aee8abf1e54612455ba222109a293c41f062912061288480838720dc8108d4d03863582240c4810022149c1a983cb079a07fc22b8d3906de156c27c82f5051a014c4518bef0612160408144818022149c1a983cd0796115c1b784810ab7001c3f48c72890313c427a84808a4f0f4c1a48fe72072081a240c0cd08ae216c4144445925232fa21cc329063e39b2219cda31b360c9c695442d86a61f321a1c44510a20d0c5544135826a10fc216434388721112155d0d5131a249214fd0d9100a08620bac45d12c50176244857f00b901f622f846308ca2c8a008c29f05ea0a7c155855f0972004410082b7217605d432a807d02f703fc0b04175853e157c25c80111162476c2e085bf02ea05c40bd87e502c10aae14f855f25ed0a7e00380110ad90a768b986351639009e42b8db08023009c1298010820f076c0f3886e804f008401382530555009e2af8353004e041c14681b78a961f32013c35304a6091412881b7051a041c13a829d0a4e13040038205040200842b0855b0a96009c1e4857b0f3a18bc3868bef061218d432f896d0bda01e444641b7a44a0a340838245077a0ec426080210ce60d4c22b84011ffe0e2429382050402158417280270bf218bc0038bef06860c24111851b01561c1403c8d7912da12046a34107842a001c102820100420944122825300a610cc29d90d913a205d40bb81070556080410a904b0a760a7c14681b70f3a15842bd44338866094c1288215244a157c00383530f5e111c6c089c48867094c10a80210556094c12883cd004208542948527051a170c12982450866124c1a983748867008410a85290a4e0a342e18245000e0814100879d06a61c646c284330af11c661298251079513862ce87ca886713c427082f6885b04d42168ada815f0fd44d5402b805602bc5088a3d086628d2386c70d06110336066845a8e1b271435d8cee8e0b25bc8c389728a37146c6f646bb83b2079c06b8dd28cbf08b41118855149d146e6938de91bc237942b4851a8c6b45cc520844116d10de64628379047d17b6220885507d218b4519433183220cc21bac45706ea21ca1bcc3790f3d0aae2948527055517ae0ed81e71a6911a63d585eb09e611a22e0c2eb139105761c8815c819f2df43da402b8056033a10dc28b0435018e2e08062850314144c441df8252077a0a4c281029117862fc88888b7f00842f6887087af0f5c0bf4559892616fc09545098cbe140e3cc8fea899f45f40da86310f41122631086348847163c4ac437f8ada427c0b042e3800e15b211bc621224d069e17b834705c50676323854e819f4004412406385be0f62025cfaf13ed00c649988e9086e24aa014c37f033a281a008ca190052001c1458021042a13048e280110a9231ca008c52b238a22c424480cf002100a650c800718e6145c10a828d0a96001c02581a7068e094412d8245040a) (q (ReplayFast.packedGroup 6 0x3f624f80fc8ab306340c08a10842f005410b451b830a266a19cc2cb00a5085e0128216832b06542e4924b0672146c4df85590b7d15961f689648ab3165412188b48a371f3c19cc33906ae0d4c8148cdb03290ce6116835311660652121c4430e5d06562b2855909f20ce41aa858908560d5c0ca80b3016a16542df866f0aca26fc121851a8b130d5c0ca80b3016a16542df866f0aca172c2e689bf0b12090e0c28243036645e4397873b0e8e220436586dd0efe171a2e6c81f0ac9172e2b2881f0a370d5c12185bf1336060455885950cde08244df85890b9506561ab8595000e090c2df866f0aca08240ca8c250a3626fc2c484710e761d1c36586dd0b8e2ac44cd85cb88e21cf43b6868d0e761b2c54685f302861c1c7cb91a52276411c838861112d61ad48e045c786ae0a9413a888125d608d48d28a988b2b165455a4589937e16fc2c484430b2b08bc58d458990aa2aba2b2c5650b2915662ac85890b2b22ec49845898ab215961ab8b19045e2aca2acc55906ae16542b28589137e214c11783f115f516fe3398a128b130d5c2c4459586aa15622c4c9b7045e266a2b2c559000e090c1ab87d721e207b42b289bf0ada220c2ac8007184a149c1ab83eb05163f4c88a863b1609159631182428ab30ce412186530a761592011c1230045123688391328487230452e419b86523152051cccd1a81021e04381110ab1021e74f848d1e4e00447a482f11aea021c05185891389028e1728f2f02fa3cf412180a31e96474408240879d3e123479382f11aea00dc0088f4905ca3cbc7218fdf0f2616547a1817d1e7a066c1c78f0f0266021a2cac48d1e4e00447a48589865e4b04082448d891a15660088f48891b1234293832d065237a47a18b7d012e12542418e4308223cf400389b11ae914a61d183a51009149e0038c728a4312bc18f86b10f0113461d48804886b2aa4565851f158d042e21a810a80e701cc76f44cd86aa116a0bac851223205d2211c4d7104507160d1878f0a7615640e243fb8fbe01b21c1c33d206100ee01d8382836f12b40db4383806a010c695437394aa088c491437185fa4b7218cc2fd04290996132880c82bf0a2c0af42ff85fe0bbc72142ff9c460bc413341c186a2108c08b419b849607741228e5882fb0c641d882cd002a005c2e341338962312a092c2db08fe403a088c527063e0c9c0398e03020b0bc442b4073800e149c18f8445024a4744039810505e21a5a07ec0fd1b41041617881c100e612c409281050a4e0c9c27e82e505fe486c3528757022205f42904111a4361aa439183a709fa04446d6813307621ca422d837308de04ec1ff41338bfe18041d3921b0d521a1409986a10d7e01042e885cb0b120dc40cd411183b204421b8cda717522e9c1b984cd09a218743648bc282fb149c1938073024a07041728371074e486c353875b0a3e164c0be85d103b20dce6c382451b290dc608284fd02230e9c90d86a90d0a04cc33586a100820ac40ff8f2f1aea0a046478efd00b6044403d877b011a060c4bf42ff80e6090e258878c8383049408281c105e235020e0c125020a483c0394105809e04120d0c04f07720b34243848b20fa1f645be81be824b01cc2938323063e3e941788db103b23d0a039c52706463b64293831f1d8e01cc1788d5680e7149c1938dd3009e01cc082c3bf093e03f408e40738a4e01cc717409386e20f647ff87b707b60dcc3108629012602540b78509038101ce03982e51d9901ce1938dd323a216fc770848b094614a476b83b100e615ac0828eb080e701cc5f48ee1074e1d3413a805b006a13f415883fb0b9a041475881a101e640ec80f86810d0a19743a4865b0ede134426682ff0b2e0b542ff8124820b04141c1854b04850fee1d3859507060f3c38e83fa8b2b0e9c758859501e626523a6c5e90e9a273a294cee1074e14a22dfc3271ba6013c166879d05ca0e2476b8ecd0a5303d401a813907a220e408945278a2e14a470885270b7d1a66239845a8a53149c7cc85291cde3d5c76845ef82721a62294ccf9009a03f408e83890bdd03f607e876923d9149e1788ed10a4e36a2000c0011d15149e0ec8f36898f1a9c3ad86a9008215a43bc84c68137026c29345038a521e7a0dcc1bf0926068c2438503037117d681187c28a17142c2fa43dda58e0f72034c1a300d114260d98508881317c421784088d330e9425791cb0c690a6e1aa8010841f1cec81b874705361a64107811f2299216e22191790e0e3e5c39e851703da1a348ad8206816f013405b48579a6207f40ec8dd290a306040c1818511a514ae3cf852a907f1b8443a46e38b4213dc2f4466f8cde193c3228b1a8cdf2ac43208ab4870b30fc208849701320e143718100807b325c337803c900b38cc723880503b2350a402ce3305ea39fc0ed8e4684df05dc1378804906f0ca444c449f800e127a419c3a5073a3902414cdcb1a5207646ee43d787ae171201ec03d1975209689985968bef17dc1418289152917de4cc8285132106ee31486210bee06ea2d7c77712a5131e2b484c684f7193c14a827b0b5e46c4363480f868e2a9a3fed07318c203aa3bec77d07b11fa614592968fbb1e0c4d387d9222a2a2a3cbc3af0f2d1efe208809c80d707e403545bd9d720c7c75f44398b7a10e473183231cbd0b1e91d82c68ed303ec4054759807a) (ReplayFast.packedGroup 6 0x25418c46c7826646ec0d4413383521a5c34086c719964aac38986fb007a335c0ff8c71061a331c04b86fd1726307c01b81328dd70bd45c946e5a436307a36ecb7718122fe40a3831f00051a5e36e81a90d020e8c372869723761bac6318b7a8dd70e8c01c92ad18c630aa34bc6eb0d021bfc37c8b9b0d2e2fe237fc03900862dda37cc3570d020e8c231845f03324ab443a86e70e420fdc2e886f90d2e1d2c5fe8bf1093a30fa372c6dd03521bac3728b9b092a1be65bb86810746010c0cc8ba908c6117c3cb92ad0dce2e7c3908411187e0fdc81c85d117220d2424e46e58d0200e45b686970dc24ab432e81470dca1be45fc91f117f91be624a92cc8dd71a041d1803d0dd600e434b84b5255a495a375c03d175a0c7c0ca8b868dcb337424a8bf68dbb1a041d182f505da318c61192a1186506a601981a9178d1a5e1d7846308be4abc5b644b5860a1bdc3c541a980662ee40198045007a2f6c34084b516e606a45b644b580661a0402283a303320bd45eb448988be122438e41a98dd61aac0d44489868e2be223ec46508be01f41b78b1e85871184231845f16060dbc5854033807a00cc1618cd7007e1bfc675803d0d020e8c25a88751a3a1b8417a865d0e8d0b0e01e82ef05e234745d681e1186900ce340846508c6117c16182e505de0bc401983fd08fa173c1fb871b0e3e197437687351886482c24486dc88fb11942318ce91752016c16a86f30de21cdc37d920b08fa1226197844c87fb119423183fd0de61a5c2448ce88d2f118c22f85cf18860fdc9528ce087fb118c22f86630e424aac1fb85cf1a1100ce1c7803300eb2e7c95c8d08806711941cf807508fa00cc90586fb0e3d01d62328b9717522e8c621817d0de24a045cd4033873e0e9c256846508c6117c019847d24163f8490886f90b1e1bbc1fe807505aa2fdc02886968dbb33740be8ce48d2f0e24641447d88fa4aec689447d82fa33ec0f08c2685871a04256846508c61da417a82eb05862e4c661805b05aa1bd435580332016307a161c76905d61a04256846108be00fc36e832d0d2e0b0c373873708fa33741d1871d089a0d1c6728411161511f601f86970dca1d5c370865d0d0212b4161832d0dba1da417a846508c60b4c0a3847d1736404c1d18ba30e3a0d1c6c247698d0212b4232846108c6117c3b48cd3007e1b7437f832d0d2e0b0c67486e10dca33ec32e875705a611f48098d1325a2104438e834716151da6340874d007e12d23a6c501000e2e4a3a5c46308be301496a929e8e930b941758cd28e8f051c5d6471d88ca11842318aeb15da0dbc57446ff8dba1a0425982c3007e00f4232846105d61ca443a871d0dce347467d8737065a113419e86ff1a251ca61d186808e3b1a0401f81988dff104457646dd8d0200fc956803d1a1a1a5c370865d0d6a338417584b51a111ad662181470bc3342417a8b9e896b0e8c0cc448985aa016c5d4431998e20c3466341e5832a31f20ccc46308be12d201ec205007a066428382e509820bc4232845f00220d2c1aa8c25111e01f424483de833300f4340820509820bc4232846108be00441a582e506aa30945fa888f164e01f484b85e1222a2c7c9618b2c807b066418c803d03ca30740ed8cbc83cb00f40cc81e503ae30ca0f2c1e50079066610286b503311b26244918483331194230845f0022001c1a582eb06aa309403e8b1f03322c9a35ac319007a1a041d186b519511b1e1c78cca8d6b075c60f403d807a0042358c875098f404462144b58f6221d217fc4b5098d00f6102868104020d5c06a8bc118d6306401e8c850a0e0bfc10a82b705c50bfe1788b8703c20bbc647403d88ca00f41868321064a1bfc63e8c8b0d5649ec90d82fe8d3f08b41118a4e8cc3470c07a86608d031a040038bb08d031a0434f8d208d0330dc17a868117611a7e0f08c368d2f12bc903414788ca118c0a34305863e0c12340c1d9192919ce1a580108cdf46a46ec466b84ea18ee925884f110109de1ab8a8106ae0a0c13b898a8c6f3adc1968ebe8b57063c9414351831a0d422bfcd810afe25e41418a488aff29242d5834706a6297c2bf8a648b57298c53385ab14ad15fe0c688fb0afe295a0c9c4e50a4d06360c6835503260d5c31b89cd14522d2414182428c6f111c0c6822f0c6e26bc30689688c6f06341178283080d064e0c983571682272c1418af9088e18da212c02f06fa10920c9c1930316272a31bc64f1ff21b6c36a87430eda41745a2913915390d0e32091a0831b0d541a58ab706ae2b1c2978acb000e267c562818d15520d0c21a87bd0186116c34f449f928e250448b824311d50e1624f838484cb127c1324093893e024a05bc49f016d0f5e24f83d68c67127c3be4625893e1ff220dc49f0835052e24f814a8a8b127c2a24623893e21221a0c49f0681187624f87e4829f127c0a74601893e189224ec49f093917fe24f87e083a7127c0e94301893e0c02189c49f062503ae24f80ea8bb7127c3a545cd893e20822e5c49f1015171e24f87f88b8b127c2ed423d893e08f22bec49f0af915d624f85748203127c08045bf893e18da2cac49f0c65134624f85c482ff127c0bf4213a2f60dbc9204009893e084c00441a5893e069440441878886061c8bc903522750eae1d584d08aff063c119852f017e15fc36344cd86c213322c4c0791335))) (q (q (ReplayFast.packedGroup 6 0xfcc57c846308be2c0c2328aef05ba14f443e80330d9212ec052c00705ed016e01e805b015601ec19684b305860af4019846308be029401084bf1292004416e844d181233ac208830f073204cc4a08d1d09761b22052c03d00b601ec19682c308ca117c1a589c3000e02941a792d718110d3e1a78032814b00f403d832105862fe40868c63184d016e232845f143a016c1a588ec80b700f403d845f14220cb42328a1d1006118c51784b3058600fc15e82ad01aa0294226801105ba10446048d0d19d60e64330813300b6347417a8bac897f119422f8a1d15de02ac49c44b389660d2c161807b007a119422f8a1d15de270c25f832b021a3002259c4c708be004418c84b31421131e01e807b08be0cb40ca8a11098e055c64544c7832a0b0c5f344bf858601ec15e846508be11f41e38b1e89670b0c01e8c0902ae345a251c07b007a0c841958cf4889b01ec01e8321065a004467f43a9873a32e21bcc46508c208dc19e8aed02c70de43108162846f0f6411b83da863301ec01e832d0656345a0eac0ab129d05a6192819482c7187c109407b807a0c6403d81d517e611942308163068e0d541a9816914122bb40ab8ccf08a22ba408689ac82d311940b48a1f0022335c28f8a2282d31194055893b00224b1449e416388ca118422f8163164e28740ab8ccf08b60dbc6658007254e2e4a0b1c0330b0e185c0b181690c26117c1a582dd19860ea449681951422055c667845b162e0e2430380cf1ff90ea61a4845f075228e43398cd70a3e28f21d4c3490696117c05589530ce64b144ab41d5807a118c22f81d5145e01f41a58b03015625220eac46508c60d541a38a1b15d602ac49b407b863201ea07cc63325b247ba03dc03305e20b94177807b07120edc07c8b77172e2e7c95182c681f303e4067815da54e338207cc033180a2ff407c8beb03d204961248bf080f70bbc1788d23024a0bbc17283a902ba01ec0f08ce880f7051c37a866d00b604e403d86bb03c2323a0aec03325fa005c00982ef05ca117c6198c23019e05741d08c2b185e3af43dc86990826152c0ea85c718210ff61d080ce87530bbc1788ba906d72dec0ed8b86824b2ddc0928c0481f3119423080f906d60e7e1728bf6871f0b9417687490a022e4a1b6c4a51fc10d3e25f82fd23b50c6618c834e86d3051c375431986321bac18c8c7d03b2307a1a7c3190e9a334a18ccfdf00650b1e6218147175100f601e8bb50587095c01941a98ae203e41b641a185860d1c38e419989520b1203ac4a921a2470a01ec03d178e0bc41778b7317ae07845dc403d874a00f45e3807516e60bb45e582f517ae04ce2638b5281cf0acc23984d080eb00f45e3846308be033c5e5813907f21c843738af705d62f5a01ec2f105ca2dcc0678bca806700f401980751772039c1788b7281cf00cc03a803d05de07845eb4075807a1a04177807501ce0bc495b92d5074e04960f08be081cf01d401e82ef0d020bc4172812501ce2ea49508b96824b30149508bf681cf033c67481e11845033e231845f02720da40a34075807a0bbc17880fd07120ee403a80e7173d01d60928075007a1a04232845f23b21c6c32e870f2556033c1dc834e824b00f41778c8f03b230ca03ac03d05de0bc403a8681024a0d741c783fc824b0b9401e40e78d0200f45d4838f25420b945cb4075807a0bc417780750cba0b9407392bd1751039e01e80750cba033c1dc804f059a128c17282ef0d02051c674846308be310c61185cf20b21aa439183f7073e46ec67240cf807a0bc41778463173e34248e482e519c101d601e82f105de01d4350803d05e20bbc027868107720b3417284a3019e416401e82e505de30cc0ea81a11821033e5d48b9725420e7c8dd8ba2807b1a04099803d257e1ca401ec13301ce033c01c8c63007a1a0461782c71869039e0738133006600f43408bc719ae333c18c8cc7024a1a8424a86e517e504960198bc70d0200f466b8133199e0c6466380e7092a2fcc09283a90ee10496340865d007a335c0998ccf0632331c30180cf08ca2fcc0928cc3067a0f34590412588ca118c02d8124819f039c0998033007a1a040cc8bc719ae333c5c981a90632033c66343a98d561b9218cc3230e6506a60cc81330d8d066634083a30632039c099803d0332345c5d181a9180230bc02284b5092a33d20d4c1330d02010c1768ce50d620bd46894199807a1a040d48bad186a01140cc82f51a3906a634084b3065206a218cc681096604cc019803d17b62f4c19483a90353113439b86e7057d039e09983190352164c01e80e68b2700cc0038b7286331a5c099831917e61be401e8cd70d0204cc6678603095a164c3b886ab007a335c340905b183d164e2cb85930ad6174495946f982660c64363d2bf0d010c663638318858f12cc16346c78d020e8c01c868116da066437086e70cba1cdc0a386c719ca0bac68946c78652113218cc03d1922076461a40e781ce2e1c18c8194858f0ca4163844c8d2f0424099846508be1ebc1e6834f86aa0d2c58f431997460ca45d641a980662f1c0738b9282671a04230846308be06a434b81330d8e2fcc1d3831901ce2e4c09c834f139627741b789d4869f1194230834f138211444de43198d2e307c0d486810d2e1b1c5f983a708c6117c90d86a10d521bb4391831922364a7c5c94319812e) (ReplayFast.packedGroup 6 0xe0a0a3c5bd1d6d04f609d87d480bb125c02e4133806e3eea092cebb18aa3e02080c1d9039a3882067c26b09be06fc00f857c81130824044879880fb45c40ad83eb07ea2b4a001c003041d01ee001827a80eb000c4bf405f80061a5202dc0030d3500f60018666806715741ad400b801620c474a400b808a010471d4005897615d42504003807a01d4001803d006600141758ba8800b001400583a50272049201ec033000a00f409c836a807b001400583a50086118c22f9259033100ce1768003800600cc5cb8c2305ea017c67440338006001400583a502720494611400b800a000c01e8033071e330c02782f125fa2e5c1db815c800b000c00282c3073e2fca002c00b000a00f401983bb009a320a002c00b000600f40198bf7000a03a4071810106aa016c1c4830f03de3af420a83d50b95016e1a5847d25690016005803300f62ddc0088c0900fa10ac1d9805b000901f603e801118120d1c005830f18020ca438e407d80fa0044604407d80062fdc95a800b08ca117c067807d08fa0dbc1ce8005063e2bba067c00317ee118c22f833d05ba2fe418f8b0280b7216437b83048017000c0058bf705da016a03dc00305da2fda02dc00b00062fdc02d82eb1809016e0058b770dfe2ff41c6807b00b604f45f8405b80662bdc370870f035209245f5400b80b6002c067813d000604cc1758cac82670954019405b8016033c09e805b0066095465e40cf80b6000c067813305da33a2099c2f5019f016c0018ba905d62e5a005c0cf007a002c092c46308be4964901407b88c6117c1c6807b07f1033e02d807580ea30ca03dc46108c61c6c390870f0dce47cc1b2407580060bac611405b80b601d400182ed184501d602d800305da017e0ed8c8080b700cc02d8b9f071a2dec90186e10e1e06a41278b8a80b712a4231845f0072016c16286e70e420fe409e81e10066095460e405b807a002e1c480fc8007000c00582cf0149000e001800b05ea016c5d68cd7028e1bd435591fb1869016e102803c80070bd40014005807a2fe41c28c008007002c002803300060e2402d8ccb17260eec0678bf280b70e2400284af00b60ca415f86e10cba068435a405b87120014019805b0dfe0b14370865d028e2e7c1d98ba280b700cc1e083bb1a09000e01984bb0016001401e800319962e4c2bb81470de21bec02d8ccf070a331c1868c71034a47a202dc00b007a001466581e507fa0c8c5f98cc717c600cc25d8a2d083a16548f44003800a000c02f8b9f00b60e74194848880bf000c2578517000a0b3c01e80330072051c32e86e10f120b14194805f034601d46788d0523c6025c5f1841717fa445c2ca804d06aa1edc229407580be135c0d181470cba1b8401984bb007a15dc25091e300ea0e148dd86dc80eb00cc2bb81a3007a33d460080970a1e013483e8a2d222e109420f80e90479017e01c81470cba1b84162803d006601d48f1807b070a017a03dc1470cba1b848f180330dba314412a81d1196101d60a3865d0dc200140198c5723c607445fe82551969017e6008c5d04aa07441d4405b807a2e7c5d18385173500fe18e81948007119423184af063e0c1400186ed05aa1b8464d400b85e200cc2618005007a3f7c7e38389076e2ff40678b9e800b0014019800b07120e4401f805f0352016a005c00500161c44377805f00ea2fcc0678b9318860bd4669407580161c4437782ef05e20b1a02fc7110dde00140198fdf18860da4669400b800a11942308463238606a41b38365001611fc16d86f30e4200cc231845f07ee017c03a8bf317d60bbc60285d5024901d601983c3049e326202fc033007e016e1278fdf193100fe01e80330eea2fca002c46508c2118c1c6803f06ce0d9400282c0807f119423187110cc61bbc37382d305aa11e402f403d80b6075403a803d00f600fc232846108c60e34099836706ca0b06005847b103a0b52099c07b03aa01d402d838d007a00fc23284630e22198c37786e723d60b4a02dc1d500ea00cc16082d700b611d41a782c300f62ff41d280cf026617820eac03305820b5c02d8475069e0b0c03d803d08ca0cf41768355002207545fe8b9f1a1a04e419689ac83ab016c160833d05ae0d5400882c300f600f4232838d0632302419681d508a22ba218cc05b06aa0044176807b007a485c953832d175901d601982c105ae016c23a834f058600f403d803f17ee0c6467083a500ea33a21a7c4110132106a18cc07b05862fdc1d2805b007a0d1c1aa82f500222e5c67592a7065a1c7467042d785ae0b0402d846508c60d1c1aa801106322ba438e837915d50b5e161830f00f50b06161807b05ae0b04187c3a5073a3002160c03d05ae128c187929b0dda1b84160807a861f0b5c25182c300f600f4230845f19ea2fe41878157089e1cdc36f42d780b60e64228842b058601ec01e834f06424a6c0ca86ed0dc20b5c22683a517cd113601e807b0642065402d803f0066161c30d861708ca12d45748aff0aa20d3457d434f80b60e64228807b007a1194187834f19fe0cb41a38ae8873300f403d81d506420cb467f834f8536016a0eac05b08ca11840ea430f858601ec1d28bf883ab0d1c576405b88c2117c02d8a3508ca2c9c01e834b03aa2c2a02dc4b300f60af4019805b061e0ecc22d430f88c6117c581846515de0b744da92d9162a)) (q (ReplayFast.packedGroup 6 0x18e0d180fb00de00bc7f98073000e44040fb879b21ae14fc03184b9040e025c7e78389014a3a4c6318f14814b06540a381d90399018e88081a300c501ce88081a3097a0144031c02f03ee02da01fc0891fd500c62d2803105ca0a6c0318073014a0eec1d9843904a605343d1803e814b018c7ff80a50782094c4c28212814b05ec12a829b00620b940398fff02f6261439c8195049e0e4a039c031022a0d1c93e884b215202641eb817f08e60f5412b817a80c700c408a83470212018c93e884b215202641eb817f08e60f540bd406380620bb4172829b00c602941298073027204ec45b813c80e700c417282ed00860a6c1758eaf08de0f3c1c483f90e4a1c8435586e7058a094c03180a500620b94176804305360bac757900b028e01cc0f48d4c814b094c1a3835306aa00c41768109014202940ca8842814b266c4db88d521ee26b2031c03105da0b9414d82eb1d5e161c08a838900c60494052825302123adc2ef817105d10296092803105da0bac172838904a60292092c14d0f45029663188ac80c731a421981d90205010e0218041188100c60188353022a0d1c052831500c64b6411b83bd06aa13ec45082f6814b00c41aa80210b4e18cc11b83c1077a080405282f507b218a414d86310a2a0d5401081fb0e9e07fc19c403187664a241dd83b706ba0d543ec8353022a0d1c14d838904a6058c3d1821300f616442e0812502ae00c20b1c98502c508061ed83df076618220bdc23705ca0f1a0b8c195133626ec12e89b282d3266c4dd8227136500c601490f70061058e44290390e71045622881628193192c3228b6a80cf180c584405582223efa015c011000e471401580c900aa130417790bb06c207441668013037a351202ac02b019205ec02a8205022a019c0b481950a7104560088007040a309401580c902f6080402a829b022a011c0b881951102210c05889af029a119a0bdc50723b60adc6e24171a282075c2d441158496095c97585e90bce05ea064c00700564bdc2b6402b802214ac14d80c90a0642ec0e88505042a0bbc8ed800700aa0454213802b04a60a34128824504b6152c26c92448193004428190bb03a214ac282821505ca0bbc8ed8275000e015414d8205022a30942139115005627140408a730e5e0fac3c182251495027e093855e80ab004411d800700aa0a6c22d83b524f6115c8e2848f013e12e43d28170813f001c17b834b0ade351202ac29b040a4be445891c500aa1dac1b88d7e80ab004400382050536116c19c92f908ae08f41bb8201022a032404f802f00aa10a41d98891071222c411d80d5187a133c11f88ab1086417c2d8863520a108fe04085df03ae0764422423d8a0a4054932823e84770044003829b0a06085422d83b108ae123c8e291db02e3232c08ac20517e902de94b9101118a228c2848d1909a5017640a823a800b158c11e82fd0a760d5c01084f1016e07e4002823d022a0bf4045853b06ae008417584f509e20bbc1a48353016e07dc0fc8fe7094201740b8911709ea13c41ab802109420bf44c2866b0b860dd4700417186923f9c1a982ef05fa07fc6578bee816f0d5c86c820702e205dc05b423d822a096417a853b0aea12ec08a82fd01160d5c010816109ae0d4c25081f921b20a7c10380b920120284184807d045a2e6442182398ca2192c4f241158a76045417a857d003e213208ac2f50a76022c1ab802105d613d427882ef06a61f640b0826b09a2092c12685f9247e0f2c08a421b85320a5414b8a7882d33aec6e58eb902d23a4a109c2131a76389c0ec8e38807f084c69d8e27007e36f472b8e39032a0cac10d8e508427389c17a823d1cb100fe72b82131ca208e41098e511cae19cc8c58e39007e394a11cce5b065208e210bc2171de908f60ed8e388473065471c421b85de078472c42139c4e0bbc1788e5903c234ea0d6c1ad131a1864130420f83f214220f7d13f0a89028e2f580a281170d5c00884f9056901ee107807b0aca283203dc965041e25f41a9819513ee084c22e820f0c96259414382a90db21d8436d870b11d20d1c50480bf079e1fc43fa8a1303de14bc94890ff24a60e542d584fd09ce13a416791c901161f6437886ef13ea1bec242830b00f5084e4b2820f06aa25f2107ca15041e11bc10d823912ca0fac50683f1141608f43f985b904ea0654109840713ed08f627b85a105920854262423993ee259410d8a13041e065411c89f504f21fac36d874308de15643268a150fe60fac1f88a0d141616e43718471042710ac015821306de018c2fc4239841e11bc4b285590436284c1f583f1141a282c3ec8fff22c241fc167835d141e282450b802b0be214bc8d1833b0c0a1cea10dc21b0692282210dc35711d202fc10789f70ca208e44b2420f94220d4c508896513ee0a0c1aa88e900f20d1c0f7c8e91426193c0ca83591411079679487151e45075634f87ba83a3080487841cd9b16365c43d8ca68373001c6ba41a98372149a0d0c50b020506667f5910082bb13e417e853681fb06d410d409590660e8471d407181fa02541a9834905ca0bac176815d03fe01c41ab801104ea14ec10c8feb215a05dc337825309021ebc223849f138a08b463a40fd85d60b8a04ac34905da0d5c07e8161222e42b4048809521b21f6a07ec2e504aa120407e415d85fa0bac29b415b8602) (ReplayFast.packedGroup 6 0x172c12882b680a305fc1778c1b00a200040ed800703c205fc177876305ca35b40078d710a4e49e46b783b1064e07f407180e91f8e400c2ff84870fc5014600081db000e07840bf82ef0ec60b946b6800f1ae2149c171834b1fce026c0be90f1144a0cbc0fe80e90266172a000c4b102fe0d2c01582ef000e035417187630a4e0afc028851f02223f9c0498c1b21e21eb40dc800104a2390a049c2e3000e08da028c2ef0a4e068c1728355000e065400a828100a204741f78bef05920ee4049411d832a001c177801505020b94797817f0ec60d5408e80b107720efc79e8067004d0476028911525b204a41dc811c857f0b941778355000e0d5c15f8111032a00548948b1305020fc41f582870ff62c1215fc17f05ca0d2c01582ef06aa001c1ab8fe7040e038c074804f17c6025c81882511fd6081424881330c460a7c15bc09b07910ace74c81e11add05fe129815681270f6c0498c2482631ed408d40998476467a012c2b308320c5419f809902fe0074012813084df0444651403f80a20ee464140098bb21674004826f007d000690d86a90d0a04e41d38000856b14a471483a71d950aae0ca81770556081c1298e770f5e1efc3e042ab855605dc10382531fce0f4c1a48350855706540bb80070e0901962258064854705dc4424045808a402a135c8db11c1082e31b8dca831f0f9c1f9894c80e7063c0c288ee80bb088c473405382ee365c09e82ef05d6362c43d8d8d06520c7c6948d931b1e025c5f184170b2a0a8c6c8805307a2017403984d10ac629ac28f8b5b13b60fd45aa405d82ee04f41758d8d05de21ec6948d971b160ca46c9831f1b1e0a8c6c883d100a60e345f18097082e16542b984d504b60584135805d1af5014e0bb813d05de362c43d8d291b2e0ca46c9831f1b1e0a8c6c8838d05d636341ed80531abe082c1268d7a85470ecc1c2429f86b610642e5404d86ae2df402640ff8d0603fa14ac5bb0eb90a1e56382a3053e250c514818316920a1c14a825c853f0a7c56382a38506273214fcac706aa2d04514824316910a6e0bb8206852b02ac11e428782862a7a13dc60f0c2a155a13cce2303c2390a013c027138909a65e1804a84bb097400a826906aa2aa44938283032a0d4c1a3835f15f509a6003825d032a099622d811b1ae5097600a8079031a249a0f2c0d92062146204ac833012a3c9206cc0d9106e079212ac53f0bce15042cd42398b6a16120dac013003a06d43d0422b89f20a3417587d905de0d241a984f905fa2fbc11c822b09ba081a11cc35705d61f641a984f9061208b403e422b81420bac3ec82ef05ea0d241a984f904ea0d5c184822b00fa114c05f85b10b5601e411c424f8be60a8a124c5b91ce9046e21e8887023503ee0c180ab01f5090614284ed05f60aa430c85d6847f16ec2d2828b234d08f622591fc847743d40f381db1ab108de128814a842b23dc10a422798c6070a10acd2f117236ca102c2f724d60c5a067c621019d0806323843a826705cc13240c98c9e0322022c045026506060c0851a83f706342bf41cd827204020e2c49306e906fe0ca8560826304c4268417183221f12080c1011c6905b6371846882d3275c11989a0821f0414255406580ca3972053c6431f35005600a89b5032a460c875899a802b06544dd807b13362c9436a876d021e029c13a81bf136e190400a8587039a181a087c1c506aa23540ca89bb00f610ac22489af13362c9436d870b086e26cc0538275037e26dc3e886550dc60d1c9448469135a05b424890e905f21ea2053c07b137607142e4835511aa043c4d98437014d043e0e281fb135e16940ca89bb00f6266c59286db0e160d5446a81bf136e1144944834702da26b492990e909ca0be42ad40a7832a26ec4cd8b250daa1db436d8691037e26dc32089b302d205c42f892fb021e411c053839a83f726ec03d8449032a266c0df89b70c82264c2f9846d074e0a8a0e6c5f3132507164dc807b037e26dc0ca8355068e4a544d6899b0a5e0bea0e0c275002906fe3358353136a266c0ca90230db61d0c4cd8353136a19441ab88d5031e42e20ccd183080d05ee0ca82aa82c70bc42b6415785e204ee177856c811302248f2411b9192111a033c3d100cd03ee28f834280c70824880404d81f6058200cc11b0031012628685110b7d00660bb825100a20044026801908b6146402488a7027610f43c24019809a081c0088051068e3f9c081801100a2094412b88a7002b492c43288808023095c128804912ea004c0b0910102c6006400a811900a2013400b817b0022081c12581f9201206640ab8063048106661a882b9033216ec8d383e2833325640e082891d8207646cc417b984a0d540c682eb0482116c3ec871882ef0044015c3570055058e426897482af13c4413414d8ca6138a09ec1951ad104ee4da8283155d049e1948d76824b3f9c289834081cf1c841ff40b78aa619fc06d407180e20bda031c06f016d014e029806300de3fcc26b88c7037d014e177806f252e014c03784bb09ae068c09280e70b1504961348ff3038a427a073c53f0379014e073812703fe001c031806f09ae014c3cd81bc81f7001488040e780de05dc0cc40b7a2023fcc0024073868e039a031cff300de03ec039800702ee05bc031804d01da004400380a5114e001c0ca80a5a4a220a443d81d90c6d)))) (q (q (q (ReplayFast.packedGroup 6 0x3f9c6098111028e13dc3e585dd0137091c0e240818056000404081d9040e3f9c60140818056000400384ef08650146117835510da00fc0ca88550a3e301c30a9102807700fc2e4803b00a201fc14489632496147c383899080a300ec276803f00a20fd41aa886d0696026c8c18243214614bc4ce4051807600fc1aa886d09da08bc02889630886005428f80c306962672028c3f5007d00ee01f8f7b007600b4057403b87ea460a001c03f06aa0d5c028864d000600ec4368081045e17d401686d90ec202941fa8241130e08043018982814b0d5414e40818c9a0d54436885508e21d043b08081014a089467140a5814a02041fa8a530a621ef455940a595ce080452a403b8006014401f807f10aa00fc028800300fe0d54436864d0002001c23887410ec20204157828915ce00ec2fb408192ee08044d4407f845e0a14141884721d5000e052800305060144117803f00df460c8754003814a0d544368051007e0004003806f010214c400187bd151a01ec01d8014800714c413a835510da193403f8a07152e16ec0a1834b15822154062800308e10206052835510da014401f8001000e27bc52a8977148600ee8bc873d0eda1a34221803a80df02941aa886d00a200fc000800706ae08943d68081039201bc8bc873d0d1a1db4521803b8e0e061c2f9814309964294838851d0142184401d827e814b0d54436803f00a219341a580a508e21d043b0802d018e08943d6819501c6291c28f84e52165031e01f8051014a00b41a5835510da031c52a8a4710fe2912063c03f00a20294326835510da11c43a08761018e40aa052c35510da014401f800106ae10ac037811b10aa460c2d29023078a1b6c36c81310e861d840528229018f139407140a587d603943e48a7080df1eb422181c880cb0a0c138897080a3019401f806f02de03a407182eb09e644540638549005600041aa800706ae01443c180a5050625c4040860d00290296052824300f5031e01f835506ae057c13b808507d601443c18243146101be063800702c2038c17580c7007e0d5400383570fb6440430e806f02822fd405080ed0fba01441418971030e265a076c35510da0d5c04283eb00a21e0c582823d1461038e00080070cd1031e032803f000209d41458085018e263c29340c786960a2c0bb85c9007e000400382530bc6177427b84f30eba070c1f88c63018e02cc0e9824504a2073c0e6862f0329031e1a58001000e0d5c0768581018e07ba032c03f06ae034c032808586ae25c44f58243134d01961fa8b6b147e090c571403f869600ac1aa803f15762b845008085000e0194557823b089614bc32080e30a9d01960428355207e00fe1a5835500ca279c1418085045e230c01f886d020e2cba032c08506aa21b4117811d02520a0c4b78065002904a61178355000e33dc3b3852d0a5e14c4094834b14c104a60e8823a823b0d2c042851f002a0a0c117803f06aa21b443e8aef020f14bc15d80d589ca0d54000800703260bdc8578fd3215a393c2b7809f051637640988f1a807f021401f864106aa03545008adf09da0d2c55d8aaf0a5e147c225819d01c71d7c3b691ad15210356042822f007e0d54395886d22fe1b643b080d519ee147c1a581be81ab0d54436872b22fe1854296852f0a62035453a90f1154607b41498a3a81ab1b643b0803f06aa0d2c32f8aee807f0d544368ae116d200fc297834b165d02161aa835715ba0d5c1aa89e305060d541ab8a3916ce00ac5898aa10896328436986cb0db61a4424680848163178c2ee80490bb5026e1ab897112c612644b3409384aa43c2033d0b51dc50006177802b0002001c04c405186ae27ac5ac83eb16cd0006177852705ca00040289115000e068c094812d0abd0146000854b05de0a34171403f845e0bea000c05106aa0d5c0008a6b0a3e20d48ca8598800301441aa83570002182c28f86a30f0e0fc441e400182fe0bbc2f4800104ea01441aa8357007e27ac4f1862d0f0500fe0bf82ef0bd2000413a805106aa147c3f689e7045e0662000c2ef02fe17a413a805106aa019c28f87ed045e062c327917f0db61b643a1876100020fac82e844114650006028851f000205fc172834b05de0d540038b2f0a5e155c3b18e971a8e003c09c8e9b007e388a033c17f05de17a41728355000e0d5c03383eb16ce024c4ec85270c060afc01383b1020d024e1aa82ef02fe17a43c1818b06ae019c1f58b670c8a09d415486d30d9640dc36d86910dae1b1445e834b1656048c01584a700a20a2c5448a39154216cc130825f1076112c1279133227606c444f406782fe0bbc2f4827500a20d541ab8b5916a210fc3978ad080a300540ca800102fe0b941778355000e014405887631d2e351c09c8e2307720efc74d80671d39014600082ef000e00540ca85270fbe00fc86340018002076c0f0817f05de001c171876300a2024c00382e51ada10c46b8817f00560bbc1aa80070f9a0ee40a540938a960a32028c001000e0bbc29382e303b6078406a80931ade014420181fc80a30bbc01582e502fe00040f081db05c6001c3b185270b9e01440498d6f03fe306c1aa90f10376179431e8207014203a409991150b9602c44208141071201ec0db91fe81270d2c0158fe7040e05fc1778c1b06963f9c87882e506aa001c1ab80e9009e025c0998205053e) (ReplayFast.packedGroup 6 0x125c24e8481228d00b674a82ad0b0e351c01b8e8102ee3a8425684ff033e3a6c2b4802d0d6e1a740d787811d32085c1e581fa805b3a546a386e9005900e627281771d4213fc215827503564404917929703d60824748825b0d5e2f0c36886c30d821c5c359878103e607c474c91090106120c97084111d35002e006800704a207fc0d981b704a6002c12a8045007234dc080804104f101163b189c7008301bc02040398122486c35086bf007201bc02082ff1dd2071c6b84041897a013c880922f252e1d4c45185090c5608e410f40398a4e06a412d826304d1002e0db8251000e094c00540378202070c1d789c6801746fc26d91bf006e05dc41780450d521a140058c63027211140e18113245e03cc783403798c638ea006c00704a207fc0db80730072073c12a8083001a094c0bb8037008207840e3806301263912031c2ef0221010693c8d76806f05dc417807b006e35cc6bb8d370082022a01bc177105e00dc0e380631c8a022c7204063905e024c0458efb004e218c79a80631e8d024e7a68eff01323ce4777806380c61dea045d00b0d421bb40458603086e3c041798f3a8117402c3528757026e4b9c77c400d82ee3a8474e8d471d1a388c74c8e8f033e00d4158832300f605540a982531d4612b4301816b0a4a10143aa8fe50dda015c0fa81f3192e0cd45a785350d7a1b3c0bd800d052100e60bb8095011600e47508e950652206412e4039812a05dc04984450386094c91783cd00720972049c09518c5022e04a8f2518c63a72039c00700e6022c17780268117094c039800704a206dc1e687af004e1ffc880929706a2022c415809280e7094c0ca800703fe05dc1288073039e0bbc04c81110646079c0ed8d5080e7011c1e683510236074c86c8657130100e601c80731e9a3ca4722925d1d4101ce1d680b100e6388c720819b1c7502c679583291e8d01ce0398f2506c63c32039c32920421114783929704b602c2000c00100e500ce000803280bb000402e425580024b6a010c02104a905ee000817a829b00040a641d58002075207cc02101f1021e000808682eb00040ba424f80020dca123c00110a1045e0008116848700042d7424180421b320e2c021038905b6010816c847b00043e3423b8042204211bc001113908ce01087b6845300043bb422580020c2210ec00108d50816010858a840300843e541fd800212520f7c001222d0796000895883a700046c041d180020ae20e7c0012581072601085f8837f00843d541bb80023f0a0dcc001120506de0008b7c836b008480641b3800247b20cbc001032d06c600088de83470004479402f804200ba0cec001121d0666000890a83270004468418f800223fa0c6c00111c9061e000890682ff000447a4169800224020afc00111f1056600088d68297000448a41418002238a099c001122d04c6000894a825b00044a941298002247a093c00111f9047600089048233000446e410980022422083c00111cd03c600088ee81db000446640e98002256a072c00111a5038e000891881c3000448e40d580022482069c0011219033600089128197000449140c7800224ca061c00112a102d6000891a816700041ad402180020082058c56b10262f0a057c25305de011a052c58f115d027e78a8e9503ba35aa015c02b04b9024e3b98001012610b41818233050e25ec0b483e501c1024e3d3818f0125026e3f3832f10f1024e13588d8810b17142098458810341ec000838706b5002604084d70011020614a842280ff05dc8d4405780ae03c432d406f8762475a032c0ab22a901462f9849a808f011c15a805103b246fa028c5291b4a0e9c69e4047856a0bd402381db237d011e2948e04807f1d440ca403b8f5e0d4201ccd73024e35aa016c039058900ae00a8003821a01ea000c03f06ae00ac0008ae514062a4c3838f97030e145c8834001805600fc1ab80030cca0d544368007000211c4397873b0d9606cc1ab827504ee034c14185bb036a25c44f5809f112e08d43c84001805600fc1ab806500560d5c1aa842b005a00fc000808507ea0fac1f880a5050e16941e28195026210fc5ac402d805600fc1ab866506aa21b400090eb08560a9c8c1811b0db60fd41f580a50e8616941e2813116b2029c582402b80a200fc1ab866506aa21b41a5807f005a00ac141806e805b215423890a30e8214bc3b08ac1154e147c2a9402b80fe0d2c015805100760d54001886d0366032c01f8001057600b48bf852d0856029408d86d7043a43c402385a50d5a06ac0fc81f702320f140f581e5215e02c429c407f8696014401d8003036600fc1aa8007010201fc06a829d005901fe272827500fe07a41b082648103001c0018051005613948b7834b007606cc01f8855010203540f48d7304ea1332040d04d15cd0146003805109ca1534015809880a308bc0018051140e26ac01d8ae7007e0d5c332835510da06cc0008007156a2154238873d0d1a0d2c56080c30102028405a80b30126026c0fc8fe7152e04440a187cb09c205645d58109019a167a04dc9ab21e230342a080fd18f23f4c1f5911515a9024e001822f007601445738ab506960d54436803f10aa2b040618081016602d4074802b135606cc065800103c607641f8818d0b4a180405790f10126274c318853f1ff613dc3e5809b182502be2d281b303f2)) (q (ReplayFast.packedGroup 6 0x65400282750086013400a818b053601540f6807b05421b4c3658079018e44cc0694055809a05dc2a38d771ade351c27e8759114900160028157032a001c021863b02ee151c01d8f171e2a3c7c27e8522800b010c0028055009a05dc65782ef00fe010402e80230d720044032806a80ab05dc026805501363e3a002c06103d201840218177000a0bbc08881e31e910016026817704de00140814061809a010c003817708660bbc324804d02ee01846ac404386920134021406d8176037a026c0070016013409d807080d701f4116822480cb115c6ec81731121018669283271aa1017678f8ddd064e3c5a02ac42b01361f9c1928f8a80a3001c01d4005800a008a01ec20903e500ee01d813b1b1500ee01d81771b2d00ee01d803d03fa363c18f813c80770af401d403d857a084c6a58d8b007a49746cc403d80a215b201dc517115204f201bc111020a01541928fb88007005403d80cd00d62a9c05f80031556048c03c8195000e2e0c01b8d6900da00ec0058d268077062433c86750d1200f40a8813e806f000c555806100ba0f9c12e4003802a000c12e8065006d000e00180611ffe0d743ec82cf068e2a9c03d80cd022a2ab455a91510e5a1c241ca803a80cb000c0308065047e0972032c003002a01ec0c0812f021a225c54682351c3e2ad201dc353156100de1f98ab2800729ec03080cd0006045400a803711020624090803b148a01bc33a86cb156a2ab403d806503da44cc546406f802a01b60668061006e06240ca9067101d00ee0ca80bd01be19e433a86c5206e00ea035c34700c101960a28a7b05320334393803d21fa02fc17c893f154d000e030825d002a0d1c5538a7b024203340c48881006e065483386790d12000c09f406385ba4612030c015155e01848c983f104ba02cc00a83f50cb22aca030caaf00c22abc066801506922ac41fa8ab3006e06548c983f10b724b6412e835d230a2ab40b88ab480c30b748c9405d838216949254059817e042a02bc0bf12a9014e0c1806480a3094c029404f8c62033a024c01103c901160bb8eb2808305dc938403f8916071201dc223035900de2c480cc806b147c4d3403383560342016c5b90369008e0dc81bb004600cc11689ef049e290c016881b102e14ca019c023037200440c6817f030e068c08e82851942061436d86d50e861b443b6805103f600cc01a913703a900d61a6811502be063c16c81948067004408e812707d20d4c0b4402380220884111824f00ba066406a863f0be6050c019821d0b5a008c1f481d48047088c11081b9069a052c1108247004600d2019c22100ba088c0cc8143049e17cc00880d50c7e06e412380350066074c01b81d5069a04540a580b5018a05240848ca5048a108201bc01107ea0352019c63f014900b61a981d4802305740dc801104a600cc01680110516001c17b8fd30a4d00ce0208037005a004401d8047006500ee0bb8049040d00ce008815d005a00dc01d835107960114019804102ee00fc10340338826114401985be807f057400881d103ee00b401b803b06a20f2c022804105ea05dc18d803e808b178c2a190d70b7e17340fc85fc808705dc277403b879a00ea020c00b002100de1288010805b0bbc0ae801103a2001c172800b002205dc04c815d022e081c0fc825304a21d8c0518603074e009c1a882c9076208ec96c802d07d600e2008c01118c2010401b86550c7201ac1204037806e16940ae835103a20fc40164041802241ca01bc5e9002300dc0ff8011049a435c0a687ef0bce03fc10c403782ba00dc08b8011046a05d40e8804102ee081c7ae81ed019e010c022822d1526280c8d3885b005901160ce81290be60a3c141920880870574118822f020e06647cb91a7005901060038160806f0934008c01104b212ec2ce8009034a19c2008c257006e07fc0d980110bce274201bc17705ea058412b820703ee004407e8036807300e4071822f026100e6116823115a100de94b820703f2478401b81970caa05b201bd297029e1fbc10085b51b6900d6072822312ed00b612182291ed100361728e96801700b417781ff001600dc0dc90d702ee00b412984b7032a00340038251036e011c059835108de0f2c228840f006a172401c8d11008601043f481c280830b1431786e70272039a01cc253008e0a2c94b8226806b00d4016825304a206cc19b80810fb20a3201bc00d06a6094c240845a806b0bac016c00703fe002c12880a304a61d8c01a802d05ed00d62938177013206540db81cf04aa044404881e703b606a412d826313be3522016c177000e02640ff800d001609440518253094e1d8c0db85270fa6065403683fb079e0f546ec82e508de0e9c222804308e60c1c0ad85cf0221002e005802d04a63a8a016c2510016388c0038d4703fe06dc016803504aa3a541b182451d2100d674f8527012206a412d826313be3a42016c17700163a842568587000e351c1288e23006a07fc74684ff001a06dc01c8e810082020c04b8e99006e3a6c01680f50ad20b9c0308e96806f0ac46a38e8100b2388c01a84ff033e02840378e95006e0c7c0224041800e002c6a381b7001a07fc74682511c4600e474080590b0e00d40bb8ea109fe067c0d980a104aa3a5401b82ad005a010474c831f011e01163c5807b0dc2015c2f78183011a01d42904041987e) (ReplayFast.packedGroup 6 0x103420580c7004500c6012802d0322005c0088005000600c401187ed135616e48c28079059e436c16e8ac08063064405387410cf600c403c83eb01b6419c4fc89fd0b72018a018c43f0322015401a87bd0c2a426a00dd1a30e761c9c2f88321065a102487d801b01ee0e5c41f402f89d614742a9402d8006032c03a80298166005a012c00500d6005c008817715c200e40014017802e001406784ed004a00b40178087011e26741688029000500be0028017019e00941fa802d81c226944008aba804b033c002802501c21cac4d2807907da0144567907f0519009606783f50006033c00b84ed010e00a401285b6805311044b14025806a000a010c54302ee3fa404a82ed0865007621785f1028a1a1c05581cb23ba0cca00bc00500de01ac1fa8054800b000c00b800500520d1c00e8021005a00945738ad901aa016455f402589da014c28f89870eca1d7c348867d0da21c0c3b68025015601dc0c180b701ba0ccc55c807902ca17c48a881cb0b1a4772012c14b05b202d2010c049013208c4276814b24ce02d200ec02900ea01c4011807f00c20b640a287310d2646aa00bc3470022003400b8025036e1954129801d05ea1894293401d804a05dc008801704a6001481c8027018a115401a8459078220b200bc025036e19543a28017037a149c17a800b02c1005e00b80250caa001400881b301a2007481c8177001605b401087ef2249007622c838107160072012c347004900b60388a0713f202b44ff4025800a00b423a8655002205dc01280d2805b0044061401d826627ec05580b102662b2c55b8057133d005e2dc80050caa0d1c18981770022001c013800d018a00d423a8459071200c4958826d0e8a0bac12885b10fc60732002c005068e045407680172562168c0028347022a03b400b92b10b722d0c32a801d005a1f7c1bd808901d6021414585fb251205bc034402d8a4e005e0028347022a03b42dc8655002200b400b801d02ee0bd427b84f30392134401782ef004e0584051809b1b4202ba017c4f309ee1f8c2b7837b011100b60028115068e00bc067802d01d2023a016c005068e045401780cf005a0b3c07380e90c7e021c02a803501c500be002811500b605dc00e8007002216e41ee80ef03be00bc072802d05be0bac06c800b0ea20c44102405b91364bf4958402d803a001c0ba8005022a0d1c0bb87d9005a3f3c02d8049019e195488a811f02de03bc23b827501ca10ac0bb80270136086c02f851f00ea01c403f806500f2043405f81430d1d017e0658a0715822a5c03c810d017e050c02f40ef804e210c01a402d805e0df4119401d800a04541a38013003a0b8401680ed819e016e0748087011e01544b180771339014e065807715810016002801100b601c40118075068e01fc02986770d1a0834032405b800a00440ba80e501da032c5038ad500f2048c06d867b00b60d1c560405b819602fc54b82970286016a076c0050167004405940e5802205dc01a8026800b033c0bb80ed01ca147c013800507da023a076c05507da0132074c3f3016204cc4008ab681cf3b6c4d540e5a28a26aa02cc5f100b102b605685ec80af062402b40e38fee2672056c0ad0ec9021e0a0808701c6046400a851f068e056429780e502ea023c72e40e3a08203b442d819280ef014c33f868a80db01dc03640d9a562069a069c00d02050346008800c819f03540378a951566281407d8ae6819b0af410581fd028d03260068014818f185413d836d0aa9031600680d8818700340bb85188177003428c40b382ee00e628f8026800b001401c4001800a0002058c005050d029600280c8814700140d0409b800a10d204cc005022d025e002837e812b001411e4093800a0d42024c0050091023e00281d0811b0014332408b800a427a043c00503610206002819c80ff001455e407d800a04b203ac005025101ce00280f080e30014501406f800a2b8a035c00515b901960028a9280c3001456b405d800a03a202ac005134d01360028ad080470014572400f800a030a006c00d02ee009a006c2ef00aa00340378dc700aa0192006c06f001a0784193805d001e0184178817d1add003e00782f105ca35b2007c02305de01bc007804c80c30bc46b8400d864e008c02e806f00c23a8c3ca800c80c305f474c402380ba05e47ef806f0046099c711402380ba4bfc00b817905de0154037806b00c20c9c038802302fa07846b840719d36132474c406b800a130c02e83bd02f201bc1c882870a3e0b94035839106ba0f4407c8b3a80df0bbc043405d85de0172035ce9703c235b202ec05500b9019617881e11a4d017602e8517021e0bc4030cd2703c2371a02ec32f05e2271202ac00b02c501361788762806b001401a89aa8087001400a89e70a3e278a020c005016500de0028037140608b40784037846208bc0834027804e001c6bb4027804e3a840f08f48804f0bbc79480271c8a3a8492e81dd1e9a094c78f40279d4207741288f1e800b001c0024023810e0c9c1594005800a08ac002807f0046194c62c402380ba01340bb8005051a0d4c02a804304a6008c01b8027053a173c3b14023800a01340bb825104a6091412d83530082010c22d837708ae0e2416583b10802228c01180ef248e22540888e3f13be3d0202ec055008601340bb84330206079c13740558006))) (q (q (ReplayFast.packedGroup 5 0x4748402f8002351a016c0011d2500a60008ea2804b00046ab40238002375a010c0011ab5007e0008d58803b0004770401980022fa2009c0010026349200bc001008a019c7184013800236e46eb8dc9216a374a000c1770002005c1778013000e00640b0801d004e007c8fd9019063e096435086a91fca1ba401081ff036e07f40f791011df21c34041803c8043009c19680231a4d005e17180018002002c10381ed002d00061288027096209d4003800b04a61d641038003201607b400086a10d4e1b4c35f875b0d960084177802501a602ec4038d7f08ea3fcc09240218026001c3b1804b004215ac006807b00522f141d388248053001c13940258026001c0238c5513e63c1c6ef89f12111008e5b687b28027004c1778007048a15b200dc283050a006a010d1bf000e318c222401384960934009401f8976002404540138026002c00e852918c5006600380188027091400e817700250076003809f003307640eb803a8027001c8fd901918c61aa400c838907561ba40ee8013003a160c72a401d8c4e1e5c06040198712085421985831a7d005e00181d7045a08bc00b401584ea005a000c2a1249a0002009c2a30af5002617a80090046095c2f391a70026159c12b801102ee1724177824b007e119c00a81fd03de01040488344802b02ec10140138012008c00884f309ee05dc17782010026081c010824b03f204ac1f04009802205dc01382ef003a005404f8329063e00642ec80088033004404f8161115609648df87ef0bce1e140278c6309a211cc6bf8e988027006400485bb00250026001801102ee009c27b82ef003a00540b0809f065243ac02191a7049a0022009c20109ee058494b875d0026007c1074019840205dc00c82570fde179c11b40238032004427984f702ee0bbc31486310b6a16ec0df83e1046e0086103909101a500760088842803726a44b989ed0af2266200bc073010201746fe8074800b035c0434003800a009400180b107e20152001c003004a00140148acb07e226aa002c005003a1fb40188025005a064404680170022000c09a8041014e1d0433d806d004601e41f58fdd01be2b34026885f014202a400d80b9017a147c1988a4b05f20082011c0170022001400e87ed000605dc01c8054803b00c4012802d0322023400b8011000a000c09a84710e7a1d0434687010ec2010401189ab1346015401a802f003a258a011c335004a00b40c88135011a11c43a087610cf61cec393873f0d8a000c00b8011000a01e47ee80df014202e40b28167017a014c1ae802315b60184526907f0f7a008453f8619013a09f4019826080a7092400b4023a19e) (ReplayFast.packedGroup 3 0x8b41fa807d01260f341e5835d22a21144007400b806a00a4019803106c600ba003c0030506023a002c00504ea0b8a002c03f04a2094c006800500160aaa002c00b05e205dc122800d002600140038017003d001e006800702ee081c0f68023003a153400a82f101ae0082003c0070019001601280190009001e0038049011e173c00c400d805a0944006803b04a600cc01a8029075e173c108400d804e0034128802b0065009e01682510066001c0bb80270076129401783890272032401a8a8301e60914018403f8ba60142000c001019900f600085de8077000474f403980023ada01ac0011d2900ce0008e228063)) (q (ReplayFast.packedGroup 2 0x12dc016802f006a00a42e88b6d07461b9c3ad91c1049600c2001c003001600f40474003800a002c00480030976025a001c003000a002c0048259046a006c016400b800a0bd4128800d0022001412982ef048a002a006c175000a094c1778047000609d412280a5054a1b6c368800b011e012404c8037045e) (ReplayFast.packedGroup 1 0xa0bd400480070016000c004800505de05dc01c80010329002600182570006001400582ef02ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26252 : (runProg 6 (evenMask 217) (s26252,get4 s26252 0) p26252).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5894 := (m.poolC false [20] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u84 := (R u20 Z970 20)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26252 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4172 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z5144 u78 78) u96 96),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2295,Z6155,Z2295,Z2295⟩,⟨Z3188,Z6997,Z3188,Z3188⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4610 u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1404,(R Z5605 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2518 49),(R Z6367 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3412,(R (R Z7174 u82 82) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z447 65),Z4809,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1879,(R Z5802 u102 102),Z1879,Z1879⟩,⟨(R u49 Z2719 49),Z6624,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3672,(R Z7410 u88 88),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z759 15),(R Z4964 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2131,Z5972,Z2131,Z2131⟩,⟨(R u113 Z2956 113),Z6810,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3875,Z7648,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4336 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z1187 20),(R Z5170 u78 78),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2342,(R Z6196 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3249 127),(R Z7037 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z247,Z4660,Z247,Z247⟩,⟨(R Z1627 u30 30),(R Z5702 u93 93),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2540 113),Z6428,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3488,(R (R Z7213 u82 82) u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z518 15),(R Z4857 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1931,(R Z5822 u126 126),Z1931,Z1931⟩,⟨(R Z2775 u22 22),Z6707,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3729,(R Z7511 u88 88),Z3729,Z3729⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5006 u76 76) u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2149 44),Z6008,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3005,Z6845,Z3005,Z3005⟩,⟨Z4000,Z7757,Z4000,Z4000⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4460,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1265 90),(R (R Z5192 u78 78) u126 126),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2363,Z6244,Z2363,Z2363⟩,⟨(R u63 Z3266 63),(R Z7091 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4716,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1734 u36 36),(R (R Z5731 u96 96) u126 126),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2573 113),Z6490,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3557,(R Z7237 u82 82),Z3557,Z3557⟩⟩,⟨⟨Z618,Z4885,Z618,Z618⟩,⟨(R u104 Z2007 104),Z5847,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2850 127),Z6745,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3761,(R Z7556 u88 88),Z3761,Z3761⟩⟩,⟨⟨Z969,(R Z5031 u76 76),Z969,Z969⟩,⟨Z2181,(R Z6047 u88 88),Z2181,Z2181⟩,⟨(R u127 Z3061 127),Z6893,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R Z4046 u126 126),Z7852,(R Z4046 u126 126),(R Z4046 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4536 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1366,Z5484,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6282,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3323,Z7131,Z3323,Z3323⟩⟩,⟨⟨(R Z379 u40 40),(R Z4749 u76 76),(R Z379 u40 40),(R Z379 u40 40)⟩,⟨(R u100 Z1800 100),(R (R Z5749 u96 96) u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2636 113),Z6579,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R Z7291 u82 82),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4909 u76 76) u78 78) u93 93),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2095,(R Z5867 u126 126),Z2095,Z2095⟩,⟨(R u104 Z2899 104),Z6769,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3829,Z7599,Z3829,Z3829⟩⟩,⟨⟨(R u20 Z986 20),(R (R Z5050 u76 76) u126 126),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2241,(R Z6103 u82 82),Z2241,Z2241⟩,⟨Z3110,(R Z6950 u88 88),Z3110,Z3110⟩,(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4180 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1129,(R (R Z5157 u78 78) u102 102),Z1129,Z1129⟩,⟨Z2316,Z6163,Z2316,Z2316⟩,⟨(R Z3201 u30 30),Z7001,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4620 u102 102) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u20 Z1414 20),Z5647,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2526 113),(R Z6380 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3434,(R Z7184 u82 82),Z3434,Z3434⟩⟩,⟨⟨Z459,(R Z4827 u96 96),Z459,Z459⟩,⟨Z1894,(R (R Z5806 u102 102) u126 126),Z1894,Z1894⟩,⟨(R u113 Z2733 113),Z6663,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3684,(R Z7493 u88 88),Z3684,Z3684⟩⟩,⟨⟨(R u15 Z763 15),(R Z4984 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2136,(R Z5976 u88 88),Z2136,Z2136⟩,⟨Z2966,Z6817,Z2966,Z2966⟩,⟨Z3881,Z7663,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4348,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1191,(R Z5175 u78 78),Z1191,Z1191⟩,⟨Z2347,(R Z6204 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z7043 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z260,Z4676,Z260,Z260⟩,⟨Z1631,(R (R Z5718 u96 96) u102 102),Z1631,Z1631⟩,⟨(R u49 Z2544 49),Z6455,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,(R Z7218 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z551 79),(R Z4870 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1941,Z5830,Z1941,Z1941⟩,⟨(R u86 Z2792 86),Z6719,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3735,(R Z7529 u88 88),Z3735,Z3735⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5010 u76 76) u96 96),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2153,Z6019,Z2153,Z2153⟩,⟨(R Z3012 u126 126),Z6860,(R Z3012 u126 126),(R Z3012 u126 126)⟩,⟨(R Z4014 u102 102),Z7765,(R Z4014 u102 102),(R Z4014 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4472 u93 93) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1318 90),(R Z5457 u96 96),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2367,Z6256,Z2367,Z2367⟩,⟨(R u63 Z3270 63),Z7095,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4726 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u100 Z1752 100),(R Z5736 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2597 49),Z6540,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3579,(R Z7255 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u15 Z634 15),Z4890,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z5851 u126 126),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨Z2866,(R Z6751 u82 82),Z2866,Z2866⟩,⟨Z3765,(R Z7564 u88 88),Z3765,Z3765⟩⟩,⟨⟨(R u20 Z974 20),(R Z5036 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2185 u108 108),Z6064,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3071,(R Z6904 u82 82),Z3071,Z3071⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4544 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1381,Z5494,Z1381,Z1381⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6292,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3352,Z7136,Z3352,Z3352⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4759 u78 78) u102 102),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u100 Z1848 100),(R Z5789 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2658,Z6591,Z2658,Z2658⟩,⟨Z3639,(R Z7314 u88 88),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4914 u76 76) u78 78),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2107,(R Z5871 u126 126),Z2107,Z2107⟩,⟨(R u49 Z2920 49),(R Z6794 u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3842,Z7606,Z3842,Z3842⟩⟩,⟨⟨(R u20 Z990 20),(R Z5054 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u44 Z2248 44),(R Z6116 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R Z3121 u108 108),(R Z6956 u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩,(R Z4140 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4318,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1167,(R (R Z5161 u78 78) u102 102),Z1167,Z1167⟩,⟨Z2326,(R Z6171 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3234 63),Z7013,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z221 65),Z4636,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1470 u30 30),(R (R Z5659 u93 93) u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2530 113),(R Z6395 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3456,(R (R Z7202 u82 82) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R Z482 u26 26),(R Z4847 u93 93),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1917,(R (R Z5810 u102 102) u126 126),Z1917,Z1917⟩,⟨(R u113 Z2744 113),Z6672,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3699,(R Z7499 u88 88),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4991 u76 76) u93 93) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u44 Z2140 44),Z5983,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2986,Z6823,Z2986,Z2986⟩,⟨Z3915,Z7733,Z3915,Z3915⟩⟩⟩,⟨⟨⟨Z35,Z4358,Z35,Z35⟩,⟨(R u20 Z1201 20),(R Z5180 u78 78),(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2352,(R Z6220 u82 82),Z2352,Z2352⟩,⟨(R u127 Z3257 127),(R Z7051 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4692 u126 126),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5722 u96 96) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z6463,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3517,(R Z7224 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R Z562 u76 76),(R Z4874 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1945 u40 40),(R Z5837 u126 126),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2815 63),Z6728,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3741,(R Z7537 u88 88),Z3741,Z3741⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5023 u76 76) u102 102),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2167,Z6027,Z2167,Z2167⟩,⟨(R u63 Z3036 63),Z6878,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z4024,Z7774,Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4498 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5461 u96 96),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2375,Z6263,Z2375,Z2375⟩,⟨(R u63 Z3274 63),Z7108,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4739 u76 76) u93 93),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1783,(R Z5740 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2610 49),Z6556,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R Z7269 u82 82),Z3613,Z3613⟩⟩,⟨⟨Z676,Z4895,Z676,Z676⟩,⟨(R u104 Z2066 104),Z5857,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2881,(R Z6756 u82 82),Z2881,Z2881⟩,⟨Z3793,Z7569,Z3793,Z3793⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z5041 u76 76) u126 126),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u44 Z2191 44),Z6080,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u44 Z3087 44),(R Z6913 u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R (R Z4086 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4552 u96 96) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1392,(R Z5498 u126 126),Z1392,Z1392⟩,⟨(R Z2478 u40 40),Z6311,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3375,Z7150,Z3375,Z3375⟩⟩,⟨⟨(R u1 Z408 1),(R Z4766 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5794 u102 102),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2679 100),Z6607,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3645,(R Z7319 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4918 u76 76) u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2112,Z5922,Z2112,Z2112⟩,⟨(R u49 Z2932 49),(R Z6800 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3849,Z7620,Z3849,Z3849⟩⟩,⟨⟨(R Z1045 u22 22),(R Z5094 u78 78),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2255 44),Z6123,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u63 Z3127 63),Z6961,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4153 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4326 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1177 u88 88),(R Z5165 u78 78),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2330,(R (R Z6179 u82 82) u88 88),Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z7031,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4646 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5677 u93 93) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2535 113),Z6411,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,(R (R Z7207 u82 82) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u90 Z495 90),(R Z4853 u96 96),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R Z1922 u102 102),(R Z5814 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2755,Z6696,Z2755,Z2755⟩,⟨Z3706,(R Z7506 u88 88),Z3706,Z3706⟩⟩,⟨⟨Z811,(R (R Z5000 u76 76) u93 93),Z811,Z811⟩,⟨Z2145,Z5996,Z2145,Z2145⟩,⟨(R Z2991 u26 26),Z6828,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨(R Z3980 u78 78),Z7745,(R Z3980 u78 78),(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4428 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1248,(R Z5187 u78 78),Z1248,Z1248⟩,⟨Z2359,(R Z6232 u82 82),Z2359,Z2359⟩,⟨(R u127 Z3261 127),(R Z7083 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z300,(R Z4708 u126 126),Z300,Z300⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5727 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),Z6479,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3525,(R Z7230 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u44 Z580 44),Z4879,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z2001 u40 40),Z5841,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),Z6735,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,(R Z7544 u88 88),Z3756,Z3756⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5027 u76 76) u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2171,(R Z6035 u82 82),Z2171,Z2171⟩,⟨(R u127 Z3050 127),(R Z6884 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4036,Z7815,Z4036,Z4036⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4520 u96 96) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5475 u102 102),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z6272,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R (R Z3316 u96 96) u126 126),Z7115,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4744 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R Z1789 u36 36),(R Z5745 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2632 113),Z6564,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R Z7287 u82 82),Z3617,Z3617⟩⟩,⟨⟨Z693,Z4901,Z693,Z693⟩,⟨(R u104 Z2076 104),(R Z5861 u126 126),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2885 u40 40),(R Z6762 u82 82),(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3814,Z7589,Z3814,Z3814⟩⟩,⟨⟨(R u20 Z982 20),(R Z5045 u76 76),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2236 u108 108),Z6092,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3099,Z6929,Z3099,Z3099⟩,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4600 u102 102),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1400,(R (R Z5587 u93 93) u96 96),Z1400,Z1400⟩,⟨(R u49 Z2509 49),Z6336,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3394,Z7168,Z3394,Z3394⟩⟩,⟨⟨(R u1 Z426 1),Z4805,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1871,(R Z5798 u102 102),Z1871,Z1871⟩,⟨(R u100 Z2690 100),Z6618,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3663,(R Z7403 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z752 79),(R Z4959 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2119,(R Z5962 u82 82),Z2119,Z2119⟩,⟨(R u113 Z2947 113),(R Z6805 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3866,Z7630,Z3866,Z3866⟩⟩,⟨⟨(R u86 Z1053 86),(R (R Z5140 u78 78) u96 96),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6139,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨(R u127 Z3162 127),Z6980,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4158 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4173 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1112 86),(R (R Z5145 u78 78) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2300,Z6156,Z2300,Z2300⟩,⟨Z3194,Z6998,Z3194,Z3194⟩⟩,⟨⟨Z194,(R Z4612 u102 102),Z194,Z194⟩,⟨(R u20 Z1411 20),(R Z5606 u96 96),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u49 Z2522 49),(R Z6368 u88 88),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3417,(R Z7176 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z450 65),Z4810,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1885,(R Z5803 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2727 113),Z6628,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3677,Z7450,Z3677,Z3677⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4965 u76 76) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2133,(R Z5973 u88 88),Z2133,Z2133⟩,⟨(R u113 Z2958 113),Z6812,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3878,Z7649,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4340,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1188 20),(R (R Z5171 u78 78) u126 126),(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2343,(R Z6199 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R (R Z7039 u82 82) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z249,Z4664,Z249,Z249⟩,⟨(R Z1628 u30 30),(R Z5703 u93 93),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2541,Z6436,Z2541,Z2541⟩,⟨Z3489,(R (R Z7214 u82 82) u88 88),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4858 u96 96) u126 126),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1932,Z5824,Z1932,Z1932⟩,⟨(R Z2776 u22 22),Z6713,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3730,(R Z7523 u88 88),Z3730,Z3730⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5007 u76 76) u96 96),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u44 Z2150 44),Z6015,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z3006 90),Z6846,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨(R Z4002 u93 93),Z7758,(R Z4002 u93 93),(R Z4002 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1287 u93 93),(R (R Z5443 u93 93) u96 96),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2364,Z6246,Z2364,Z2364⟩,⟨(R u63 Z3267 63),(R Z7092 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4718 u126 126),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1735 u36 36),(R Z5732 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2575 113),Z6535,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3560,(R Z7249 u82 82),Z3560,Z3560⟩⟩,⟨⟨(R u15 Z621 15),Z4886,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z2009 104),Z5848,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2852 127),Z6747,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3762,(R Z7561 u88 88),Z3762,Z3762⟩⟩,⟨⟨(R u20 Z971 20),(R Z5032 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2182,(R Z6048 u88 88),Z2182,Z2182⟩,⟨(R u127 Z3062 127),Z6899,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4538 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1369,Z5490,Z1369,Z1369⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6286,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,Z7133,Z3324,Z3324⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4750 u76 76) u126 126),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1817,(R Z5750 u96 96),Z1817,Z1817⟩,⟨Z2645,Z6580,Z2645,Z2645⟩,⟨Z3633,(R Z7292 u82 82),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4910 u76 76) u78 78) u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2096,(R Z5868 u126 126),Z2096,Z2096⟩,⟨(R u104 Z2902 104),Z6775,(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3830,Z7601,Z3830,Z3830⟩⟩,⟨⟨(R u20 Z987 20),(R Z5051 u76 76),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R u44 Z2243 44),(R Z6104 u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3115,(R Z6951 u88 88),Z3115,Z3115⟩,(R Z4116 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4184 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1130,(R (R Z5158 u78 78) u102 102),Z1130,Z1130⟩,⟨Z2317,Z6164,Z2317,Z2317⟩,⟨(R Z3202 u30 30),Z7007,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u1 Z201 1),Z4624,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1424 90),Z5650,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2527 113),(R Z6387 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,(R Z7185 u82 82),Z3451,Z3451⟩⟩,⟨⟨Z470,(R (R Z4838 u93 93) u96 96),Z470,Z470⟩,⟨Z1896,(R Z5807 u102 102),Z1896,Z1896⟩,⟨(R u113 Z2738 113),Z6664,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,(R Z7495 u88 88),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z764 15),(R Z4988 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u44 Z2137 44),Z5979,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z2971,Z6819,Z2971,Z2971⟩,⟨Z3882,Z7665,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4352,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1192,(R (R Z5177 u78 78) u126 126),Z1192,Z1192⟩,⟨Z2348,(R Z6211 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R Z7045 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z262,Z4680,Z262,Z262⟩,⟨Z1659,(R (R Z5719 u96 96) u102 102),Z1659,Z1659⟩,⟨(R u49 Z2545 49),Z6458,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R Z7219 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z555 79),(R Z4871 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1942,Z5832,Z1942,Z1942⟩,⟨(R (R Z2800 u102 102) u126 126),Z6721,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3737,(R Z7530 u88 88),Z3737,Z3737⟩⟩,⟨⟨Z917,(R (R (R Z5011 u76 76) u96 96) u126 126),Z917,Z917⟩,⟨Z2154,Z6020,Z2154,Z2154⟩,⟨Z3018,Z6861,Z3018,Z3018⟩,⟨(R Z4016 u102 102),Z7766,(R Z4016 u102 102),(R Z4016 u102 102)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4478 u93 93) u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5458 u96 96),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2368,Z6258,Z2368,Z2368⟩,⟨(R u63 Z3271 63),Z7097,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4732 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u100 Z1753 100),(R (R Z5737 u96 96) u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2598 49),Z6547,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3589,(R Z7256 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z657 79),Z4891,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u100 Z2063 100) 104),Z5853,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨Z2870,(R Z6752 u82 82),Z2870,Z2870⟩,⟨Z3767,(R Z7565 u88 88),Z3767,Z3767⟩⟩,⟨⟨(R u20 Z975 20),(R Z5038 u76 76),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R Z2186 u108 108),Z6067,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u44 Z3074 44),(R Z6905 u82 82),(R u44 Z3074 44),(R u44 Z3074 44)⟩,(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4547 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1382,Z5495,Z1382,Z1382⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6295 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,Z7146,Z3357,Z3357⟩⟩,⟨⟨(R u104 Z397 104),(R Z4761 u78 78),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5790 u102 102),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u20 Z2660 20),Z6595,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3641,(R Z7316 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4915 u76 76) u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2108,(R Z5872 u126 126),Z2108,Z2108⟩,⟨(R u49 Z2921 49),(R Z6796 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3843,Z7609,Z3843,Z3843⟩⟩,⟨⟨(R u20 Z992 20),(R (R Z5055 u76 76) u126 126),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u44 Z2249 44),Z6119,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3122 u108 108),(R Z6957 u88 88),(R Z3122 u108 108),(R Z3122 u108 108)⟩,(R (R Z4142 u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4320,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,(R (R Z5162 u78 78) u102 102),Z1168,Z1168⟩,⟨Z2327,(R Z6172 u82 82),Z2327,Z2327⟩,⟨(R u63 Z3235 63),Z7014,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z225 65),Z4638,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1471 u30 30),(R (R Z5660 u93 93) u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2531 113),(R Z6396 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3458,(R (R Z7203 u82 82) u88 88),Z3458,Z3458⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4850 u96 96) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1918 u102 102),(R Z5811 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),Z6691,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3701,(R Z7500 u88 88),Z3701,Z3701⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4993 u76 76) u93 93) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2141,Z5991,Z2141,Z2141⟩,⟨(R Z2988 u26 26),Z6825,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨(R Z3931 u96 96),Z7739,(R Z3931 u96 96),(R Z3931 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4362,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1202,(R (R Z5182 u78 78) u126 126),Z1202,Z1202⟩,⟨Z2356,(R Z6223 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3258 127),(R Z7052 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4696,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5723 u96 96) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),Z6470,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,(R Z7225 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4875 u102 102) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1950 u40 40),Z5838,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2824 63),Z6729,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3742,(R Z7540 u88 88),Z3742,Z3742⟩⟩,⟨⟨Z937,(R (R Z5024 u76 76) u102 102),Z937,Z937⟩,⟨Z2168,Z6028,Z2168,Z2168⟩,⟨(R u63 Z3037 63),Z6879,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z4028,Z7806,Z4028,Z4028⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4500 u93 93),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5462 u96 96),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R (R Z2395 u102 102) u126 126),Z6264,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3295 127),Z7110,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z349,(R (R Z4740 u76 76) u96 96),Z349,Z349⟩,⟨(R Z1786 u36 36),(R Z5741 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2621 113),Z6559,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3614,(R Z7270 u82 82),Z3614,Z3614⟩⟩,⟨⟨Z678,Z4898,Z678,Z678⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5858,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R Z2882 u40 40),(R Z6758 u82 82),(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3794,Z7572,Z3794,Z3794⟩⟩,⟨⟨(R u20 Z979 20),(R Z5042 u76 76),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u44 Z2192 44),Z6087,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u44 Z3088 44),(R Z6914 u82 82),(R u44 Z3088 44),(R u44 Z3088 44)⟩,(R (R Z4088 u76 76) u102 102)⟩⟩,⟨⟨⟨Z141,(R Z4592 u102 102),Z141,Z141⟩,⟨Z1393,Z5503,Z1393,Z1393⟩,⟨(R u104 Z2494 104),Z6312,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3380,Z7159,Z3380,Z3380⟩⟩,⟨⟨(R u1 Z414 1),(R Z4801 u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u100 Z1860 100),(R (R Z5795 u102 102) u126 126),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2681 100),Z6608,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3647,Z7340,Z3647,Z3647⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4919 u76 76) u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2113,Z5955,Z2113,Z2113⟩,⟨(R u113 Z2940 113),(R Z6802 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3854,Z7622,Z3854,Z3854⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5099 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u44 Z2258 44),Z6131,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u63 Z3128 63),Z6972,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4154 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4327 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1179 u88 88),(R Z5166 u78 78),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2331,(R Z6184 u82 82),Z2331,Z2331⟩,⟨(R u63 Z3244 63),Z7032,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4648 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5685 u93 93),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2536 113),Z6412,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3464,(R (R Z7209 u82 82) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u90 Z505 90),(R Z4854 u96 96),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1923,(R (R Z5815 u102 102) u126 126),Z1923,Z1923⟩,⟨Z2756,Z6700,Z2756,Z2756⟩,⟨Z3725,(R Z7508 u88 88),Z3725,Z3725⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R (R Z5003 u76 76) u96 96) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2146,Z5999,Z2146,Z2146⟩,⟨Z2994,Z6840,Z2994,Z2994⟩,⟨Z3990,Z7746,Z3990,Z3990⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4436 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1259 u26 26),(R Z5188 u78 78),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2360,Z6236,Z2360,Z2360⟩,⟨(R u127 Z3263 127),(R Z7085 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4710,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5728 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),Z6482,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3536,(R Z7234 u82 82),Z3536,Z3536⟩⟩,⟨⟨(R u44 Z581 44),Z4880,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z2002 u40 40),(R Z5842 u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2841 127),Z6736,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3758,(R Z7545 u88 88),Z3758,Z3758⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z5028 u76 76) u102 102) u126 126),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2172,(R Z6036 u82 82),Z2172,Z2172⟩,⟨(R u127 Z3051 127),(R Z6887 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4038,Z7817,Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4522 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1341,(R Z5477 u102 102),Z1341,Z1341⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z6278,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨Z3317,Z7116,Z3317,Z3317⟩⟩,⟨⟨(R Z376 u40 40),(R Z4745 u76 76),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1791,(R (R Z5746 u96 96) u126 126),Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6568,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7288 u82 82),Z3618,Z3618⟩⟩,⟨⟨(R Z694 u30 30),(R Z4902 u126 126),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5862 u126 126),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 Z2888 104),(R Z6763 u82 82),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3823,Z7591,Z3823,Z3823⟩⟩,⟨⟨(R u20 Z983 20),(R (R Z5046 u76 76) u126 126),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z2237 u108 108),Z6095,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3101,(R Z6946 u88 88),Z3101,Z3101⟩,(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4604 u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1401,(R (R Z5599 u96 96) u102 102),Z1401,Z1401⟩,⟨(R u49 Z2511 49),(R Z6356 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,Z7169,Z3395,Z3395⟩⟩,⟨⟨(R u65 Z434 65),Z4806,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1873,(R Z5799 u102 102),Z1873,Z1873⟩,⟨(R Z2695 u84 84),Z6619,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3665,(R Z7407 u88 88),Z3665,Z3665⟩⟩,⟨⟨(R u79 Z754 79),(R Z4960 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2121,(R Z5963 u82 82),Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6806,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3868,Z7631,Z3868,Z3868⟩⟩,⟨⟨(R u86 Z1059 86),(R (R Z5141 u78 78) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6140,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨(R u127 Z3164 127),Z6992,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4160 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4176 u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5146 u78 78) u96 96),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2303,Z6159,Z2303,Z2303⟩,⟨Z3198,Z6999,Z3198,Z3198⟩⟩,⟨⟨(R u1 Z195 1),(R Z4616 u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1412 20),(R (R Z5607 u96 96) u126 126),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u49 Z2524 49),(R Z6371 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3418,(R Z7178 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z452 65),Z4811,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1892,(R Z5804 u102 102),Z1892,Z1892⟩,⟨(R u113 Z2731 113),Z6659,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3680,(R Z7489 u88 88),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4980 u76 76) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2134,(R Z5974 u88 88),Z2134,Z2134⟩,⟨Z2961,Z6814,Z2961,Z2961⟩,⟨Z3879,Z7650,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4344,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z1189 20),(R Z5173 u78 78),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2344,(R Z6200 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3251 127),(R Z7040 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z251,Z4668,Z251,Z251⟩,⟨(R Z1629 u30 30),(R Z5705 u93 93),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2542 49),Z6444,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3491,(R Z7215 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z531 15),(R Z4868 u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1933,Z5826,Z1933,Z1933⟩,⟨(R Z2778 u22 22),(R Z6714 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3732,(R Z7527 u88 88),Z3732,Z3732⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5008 u76 76) u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u44 Z2151 44),Z6016,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u90 Z3007 90),Z6847,(R u90 Z3007 90),(R u90 Z3007 90)⟩,⟨(R Z4006 u96 96),Z7763,(R Z4006 u96 96),(R Z4006 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4468 u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5455 u96 96) u102 102),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2365,Z6248,Z2365,Z2365⟩,⟨(R u63 Z3268 63),(R Z7093 u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4720 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1736 u36 36),(R Z5734 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2593 u82 82),Z6536,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3575,(R Z7253 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z622 15),Z4887,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2029,(R Z5849 u126 126),Z2029,Z2029⟩,⟨Z2855,(R Z6748 u82 82),Z2855,Z2855⟩,⟨Z3763,(R Z7562 u88 88),Z3763,Z3763⟩⟩,⟨⟨(R u20 Z972 20),(R Z5034 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2183 u108 108),Z6052,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6901 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4052 u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4540 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1375,Z5491,Z1375,Z1375⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6288,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,Z7134,Z3325,Z3325⟩⟩,⟨⟨(R u104 Z386 104),(R Z4753 u78 78),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R (R Z5751 u96 96) u126 126),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨Z2647,Z6587,Z2647,Z2647⟩,⟨Z3635,(R Z7308 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4912 u76 76) u78 78) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2104,Z5869,Z2104,Z2104⟩,⟨(R Z2907 u88 88),Z6776,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3831,Z7602,Z3831,Z3831⟩⟩,⟨⟨(R u20 Z988 20),(R Z5052 u76 76),(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u44 Z2245 44),Z6106,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R Z3118 u108 108),(R Z6953 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩,(R (R Z4120 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4186 u78 78) u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1136,(R (R Z5159 u78 78) u102 102),Z1136,Z1136⟩,⟨Z2318,Z6168,Z2318,Z2318⟩,⟨(R Z3203 u30 30),Z7010,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u1 Z211 1),Z4628,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z5654 u93 93) u96 96) u102 102),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2528 113),(R Z6388 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,(R (R Z7188 u82 82) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z472,(R (R Z4840 u93 93) u102 102),Z472,Z472⟩,⟨Z1897,(R Z5808 u102 102),Z1897,Z1897⟩,⟨(R u113 Z2739 113),Z6667,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3688,(R Z7497 u88 88),Z3688,Z3688⟩⟩,⟨⟨(R u15 Z765 15),(R Z4989 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u44 Z2138 44),Z5980,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2976,Z6820,Z2976,Z2976⟩,⟨Z3885,Z7677,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4354,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z1199 20),(R Z5178 u78 78),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2350,(R Z6212 u82 82),Z2350,Z2350⟩,⟨(R u127 Z3255 127),(R Z7049 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z269,Z4684,Z269,Z269⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5720 u96 96) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),Z6459,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3510,(R Z7221 u82 82),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z556 79),(R Z4872 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1943,Z5833,Z1943,Z1943⟩,⟨Z2806,Z6723,Z2806,Z2806⟩,⟨Z3738,(R Z7531 u88 88),Z3738,Z3738⟩⟩,⟨⟨(R u20 Z922 20),(R (R Z5021 u76 76) u102 102),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2155,Z6023,Z2155,Z2155⟩,⟨(R u63 Z3024 63),Z6871,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z4018,Z7767,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4488 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5459 u96 96),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2369,Z6260,Z2369,Z2369⟩,⟨(R u63 Z3272 63),Z7101,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4733 u76 76) u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1763 u102 102),(R Z5738 u96 96),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2606 49),Z6548,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3591,(R Z7262 u82 82),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z659 79),Z4892,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 Z2064 104),Z5855,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2872,(R Z6754 u82 82),Z2872,Z2872⟩,⟨Z3773,(R Z7566 u88 88),Z3773,Z3773⟩⟩,⟨⟨(R u20 Z976 20),(R Z5039 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2188 u108 108),Z6068,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u44 Z3083 44),(R Z6907 u82 82),(R u44 Z3083 44),(R u44 Z3083 44)⟩,(R (R Z4076 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4548 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,Z5496,Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6300,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,Z7148,Z3359,Z3359⟩⟩,⟨⟨(R Z400 u88 88),(R Z4764 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z5791 u102 102),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u20 Z2665 20),Z6596,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3642,(R Z7317 u88 88),Z3642,Z3642⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4916 u76 76) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2109,Z5890,Z2109,Z2109⟩,⟨(R u49 Z2926 49),(R Z6797 u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩,⟨Z3847,Z7611,Z3847,Z3847⟩⟩,⟨⟨Z1023,(R (R Z5056 u76 76) u126 126),Z1023,Z1023⟩,⟨(R u44 Z2252 44),Z6120,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3123 u108 108),(R Z6958 u88 88),(R Z3123 u108 108),(R Z3123 u108 108)⟩,(R (R Z4146 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4322 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1174,(R (R Z5163 u78 78) u102 102),Z1174,Z1174⟩,⟨Z2328,(R (R Z6177 u82 82) u88 88),Z2328,Z2328⟩,⟨(R u63 Z3238 63),Z7015,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z226 65),Z4640,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5661 u93 93) u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6399 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3460,(R (R Z7205 u82 82) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z484 u26 26),(R Z4851 u96 96),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1919 u102 102),(R Z5812 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2750,Z6692,Z2750,Z2750⟩,⟨Z3703,(R Z7502 u88 88),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4996 u76 76) u93 93),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2143,Z5992,Z2143,Z2143⟩,⟨(R Z2989 u26 26),Z6826,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨(R Z3976 u76 76),Z7742,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4364,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1235,(R Z5183 u78 78),Z1235,Z1235⟩,⟨Z2357,(R Z6227 u82 82),Z2357,Z2357⟩,⟨(R u127 Z3259 127),(R Z7054 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u86 Z285 86),Z4700,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5724 u96 96) u102 102) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),Z6471,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3522,(R Z7226 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u44 Z578 44),Z4876,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1977,Z5839,Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6731 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3745,(R Z7542 u88 88),Z3745,Z3745⟩⟩,⟨⟨Z960,(R (R Z5025 u76 76) u102 102),Z960,Z960⟩,⟨Z2169,Z6031,Z2169,Z2169⟩,⟨(R u127 Z3045 127),Z6881,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z4032,Z7812,Z4032,Z4032⟩⟩⟩,⟨⟨⟨Z88,(R Z4502 u93 93),Z88,Z88⟩,⟨(R u90 Z1330 90),(R (R Z5463 u96 96) u126 126),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R (R Z2396 u78 78) u102 102),Z6270,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3296 127),Z7112,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z353,(R (R Z4742 u76 76) u102 102),Z353,Z353⟩,⟨(R Z1787 u36 36),(R (R Z5742 u96 96) u126 126),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2622 113),Z6560,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3615,(R Z7271 u82 82),Z3615,Z3615⟩⟩,⟨⟨Z684,Z4899,Z684,Z684⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z5859 u126 126),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R Z2883 u40 40),(R Z6760 u82 82),(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3810,Z7577,Z3810,Z3810⟩⟩,⟨⟨(R u20 Z980 20),(R Z5043 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2230,Z6088,Z2230,Z2230⟩,⟨(R u44 Z3091 44),(R Z6915 u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R Z4092 u76 76)⟩⟩,⟨⟨⟨Z146,(R Z4593 u102 102),Z146,Z146⟩,⟨Z1394,Z5504,Z1394,Z1394⟩,⟨(R u104 Z2495 104),Z6320,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3392,Z7161,Z3392,Z3392⟩⟩,⟨⟨(R u1 Z415 1),(R Z4802 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5796 u102 102),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u100 Z2685 100),Z6615,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3651,Z7359,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2115,Z5956,Z2115,Z2115⟩,⟨(R u113 Z2943 113),(R Z6803 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3861,Z7627,Z3861,Z3861⟩⟩,⟨⟨(R Z1048 u22 22),(R (R Z5118 u78 78) u102 102),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u44 Z2261 44),Z6132,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3136 63),Z6974,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R (R Z4155 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4328 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1180 u88 88),(R Z5168 u78 78),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2338,(R Z6187 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z7034,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4652,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5689 u93 93),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6416,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3465,(R (R Z7211 u82 82) u88 88),Z3465,Z3465⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4855 u96 96),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1929,(R (R Z5816 u102 102) u126 126),Z1929,Z1929⟩,⟨Z2764,Z6703,Z2764,Z2764⟩,⟨Z3726,(R Z7509 u88 88),Z3726,Z3726⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5004 u76 76) u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2147 44),Z6000,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u90 Z2995 90),Z6842,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3992,Z7747,Z3992,Z3992⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4456,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1260 u26 26),(R (R Z5189 u78 78) u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2361,(R Z6238 u88 88),Z2361,Z2361⟩,⟨Z3264,(R Z7087 u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z308 15),Z4711,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1712,(R Z5729 u96 96),Z1712,Z1712⟩,⟨(R u113 Z2570 113),Z6483,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3542,(R Z7235 u82 82),Z3542,Z3542⟩⟩,⟨⟨(R u44 Z585 44),(R Z4882 u126 126),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u104 Z2004 104),Z5843,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2846 127),Z6738,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3759,(R Z7554 u88 88),Z3759,Z3759⟩⟩,⟨⟨(R Z966 u84 84),(R Z5029 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2179,Z6038,Z2179,Z2179⟩,⟨(R u127 Z3056 127),Z6889,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4040,Z7839,Z4040,Z4040⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4524 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1361,(R Z5478 u102 102),Z1361,Z1361⟩,⟨Z2401,Z6279,Z2401,Z2401⟩,⟨Z3318,Z7117,Z3318,Z3318⟩⟩,⟨⟨(R Z377 u40 40),(R Z4747 u76 76),(R Z377 u40 40),(R Z377 u40 40)⟩,⟨(R u100 Z1796 100),(R Z5747 u96 96),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2634 113),Z6571,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R Z7289 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R Z695 u30 30),(R Z4903 u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2083,Z5864,Z2083,Z2083⟩,⟨(R u104 Z2891 104),(R Z6765 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3826,Z7594,Z3826,Z3826⟩⟩,⟨⟨(R u20 Z984 20),(R Z5047 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z2238 u108 108),Z6096,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3106,(R Z6947 u88 88),Z3106,Z3106⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4606 u102 102),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R u20 Z1402 20),(R Z5601 u96 96),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u49 Z2514 49),(R Z6363 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3397,Z7170,Z3397,Z3397⟩⟩,⟨⟨(R u65 Z437 65),Z4807,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1874,(R Z5800 u102 102),Z1874,Z1874⟩,⟨(R u49 Z2706 49),Z6620,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3666,(R Z7408 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R u79 Z755 79),(R Z4962 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2122,Z5966,Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6808,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3873,Z7644,Z3873,Z3873⟩⟩,⟨⟨(R Z1075 u93 93),(R (R Z5142 u78 78) u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6147,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨(R (R Z3175 u93 93) u126 126),Z6993,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,(R Z4164 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4178 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R (R Z5147 u78 78) u96 96) u126 126),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2313,Z6160,Z2313,Z2313⟩,⟨(R Z3200 u30 30),Z7000,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4618 u102 102) u126 126),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1413,(R Z5623 u102 102),Z1413,Z1413⟩,⟨(R u113 Z2525 113),(R Z6372 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3420,(R Z7180 u82 82),Z3420,Z3420⟩⟩,⟨⟨Z455,(R Z4812 u126 126),Z455,Z455⟩,⟨Z1893,(R Z5805 u102 102),Z1893,Z1893⟩,⟨(R u113 Z2732 113),Z6660,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3682,(R Z7491 u88 88),Z3682,Z3682⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4982 u76 76) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2135,(R Z5975 u88 88),Z2135,Z2135⟩,⟨Z2965,Z6815,Z2965,Z2965⟩,⟨Z3880,Z7651,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4346,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1190,(R Z5174 u78 78),Z1190,Z1190⟩,⟨Z2345,(R Z6203 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z7041 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z258,(R Z4672 u126 126),Z258,Z258⟩,⟨(R Z1630 u30 30),(R (R Z5717 u96 96) u102 102),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2543 49),Z6448,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3493,(R Z7217 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z550 79),(R Z4869 u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1934,Z5828,Z1934,Z1934⟩,⟨(R u86 Z2783 86),(R Z6717 u88 88),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3733,(R Z7528 u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5009 u76 76) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u44 Z2152 44),Z6017,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3011 90),Z6853,(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨(R Z4008 u96 96),Z7764,(R Z4008 u96 96),(R Z4008 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4470 u93 93) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1317 90),(R Z5456 u96 96),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2366,Z6254,Z2366,Z2366⟩,⟨(R u63 Z3269 63),(R Z7094 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4724,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1737,(R Z5735 u96 96),Z1737,Z1737⟩,⟨Z2594,Z6539,Z2594,Z2594⟩,⟨Z3578,(R Z7254 u82 82),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z630 15),(R Z4888 u126 126),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5850,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z2859,(R (R Z6750 u82 82) u88 88),Z2859,Z2859⟩,⟨Z3764,(R Z7563 u88 88),Z3764,Z3764⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z5035 u76 76) u126 126),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2184 u108 108),Z6063,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3068,(R (R Z6903 u82 82) u88 88),Z3068,Z3068⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4542 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1376,(R Z5493 u126 126),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6290,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3327,Z7135,Z3327,Z3327⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4757 u78 78) u96 96),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u100 Z1847 100),(R (R Z5752 u96 96) u126 126),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2652,Z6588,Z2652,Z2652⟩,⟨Z3637,(R Z7310 u88 88),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4913 u76 76) u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2105,(R Z5870 u126 126),Z2105,Z2105⟩,⟨Z2912,(R Z6793 u88 88),Z2912,Z2912⟩,⟨Z3832,Z7604,Z3832,Z3832⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z5053 u76 76) u126 126),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u44 Z2246 44),(R Z6115 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3120 u108 108),(R Z6955 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4130 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4188 u78 78) u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1154,(R (R Z5160 u78 78) u102 102),Z1154,Z1154⟩,⟨Z2319,(R Z6170 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3232 63),Z7012,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z213 1),Z4634,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1469 u30 30),(R (R Z5658 u93 93) u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2529 113),(R Z6391 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3455,(R Z7194 u82 82),Z3455,Z3455⟩⟩,⟨⟨Z481,(R Z4846 u93 93),Z481,Z481⟩,⟨Z1911,(R Z5809 u102 102),Z1911,Z1911⟩,⟨(R u113 Z2743 113),Z6668,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,(R Z7498 u88 88),Z3697,Z3697⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4990 u76 76) u126 126),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 Z2139 44),Z5982,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2977,Z6821,Z2977,Z2977⟩,⟨Z3886,Z7683,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4356,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z1200 20),(R Z5179 u78 78),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2351,(R Z6219 u82 82),Z2351,Z2351⟩,⟨(R u127 Z3256 127),(R Z7050 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z270 u22 22),Z4688,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5721 u96 96) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),Z6460,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3514,(R Z7223 u82 82),Z3514,Z3514⟩⟩,⟨⟨(R u79 Z557 79),(R Z4873 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1944,(R Z5834 u126 126),Z1944,Z1944⟩,⟨(R u63 Z2814 63),Z6727,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3739,(R Z7536 u88 88),Z3739,Z3739⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5022 u76 76) u102 102),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2156,Z6024,Z2156,Z2156⟩,⟨(R u63 Z3025 63),Z6873,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z4020,Z7768,Z4020,Z4020⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4492 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1324 90),(R Z5460 u96 96),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2370,Z6262,Z2370,Z2370⟩,⟨(R u63 Z3273 63),Z7104,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4736 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1765,(R Z5739 u96 96),Z1765,Z1765⟩,⟨(R u49 Z2608 49),Z6555,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3595,(R Z7268 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4894,(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u104 Z2065 104),(R Z5856 u126 126),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2880 u40 40),(R Z6755 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3774,Z7568,Z3774,Z3774⟩⟩,⟨⟨(R u20 Z977 20),(R Z5040 u76 76),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2189,Z6072,Z2189,Z2189⟩,⟨(R u44 Z3085 44),(R Z6909 u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R (R Z4080 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4550 u96 96) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1390,Z5497,Z1390,Z1390⟩,⟨Z2454,Z6302,Z2454,Z2454⟩,⟨Z3372,Z7149,Z3372,Z3372⟩⟩,⟨⟨Z406,(R Z4765 u78 78),Z406,Z406⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5792 u102 102),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R Z2668 u36 36),Z6600,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3644,(R Z7318 u88 88),Z3644,Z3644⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4917 u76 76) u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2110,Z5894,Z2110,Z2110⟩,⟨(R u49 Z2929 49),(R Z6798 u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3848,Z7619,Z3848,Z3848⟩⟩,⟨⟨Z1037,(R (R Z5091 u78 78) u96 96),Z1037,Z1037⟩,⟨(R u44 Z2254 44),Z6122,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3124,Z6959,Z3124,Z3124⟩,(R (R Z4148 u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4325 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z5164 u78 78) u102 102) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2329,(R (R Z6178 u82 82) u88 88),Z2329,Z2329⟩,⟨(R u63 Z3239 63),Z7025,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z227 65),Z4644,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5662 u93 93) u96 96) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2534 113),Z6402,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R (R Z7206 u82 82) u88 88),Z3462,Z3462⟩⟩,⟨⟨(R Z485 u26 26),(R Z4852 u96 96),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1920 u102 102),(R (R Z5813 u102 102) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2753,Z6695,Z2753,Z2753⟩,⟨Z3704,(R Z7504 u88 88),Z3704,Z3704⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R (R Z4999 u76 76) u93 93),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨Z2144,Z5995,Z2144,Z2144⟩,⟨(R Z2990 u26 26),Z6827,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨(R Z3978 u78 78),Z7744,(R Z3978 u78 78),(R Z3978 u78 78)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4366 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1247,(R (R Z5186 u78 78) u126 126),Z1247,Z1247⟩,⟨Z2358,(R Z6231 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R Z7082 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4704,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5725 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),Z6472,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3524,(R Z7228 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z579,Z4877,Z579,Z579⟩,⟨Z1989,Z5840,Z1989,Z1989⟩,⟨(R u127 Z2834 127),(R Z6734 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3746,(R Z7543 u88 88),Z3746,Z3746⟩⟩,⟨⟨Z961,(R (R Z5026 u76 76) u102 102),Z961,Z961⟩,⟨Z2170,Z6032,Z2170,Z2170⟩,⟨(R u127 Z3049 127),Z6882,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4034,Z7813,Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4518 u96 96) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5474 u102 102),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z6271,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3298 127),Z7114,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z365,(R Z4743 u76 76),Z365,Z365⟩,⟨(R Z1788 u36 36),(R Z5744 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2624 113),Z6563,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,(R Z7280 u82 82),Z3616,Z3616⟩⟩,⟨⟨Z689,(R Z4900 u126 126),Z689,Z689⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5860,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R Z2884 u40 40),(R Z6761 u82 82),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3813,Z7588,Z3813,Z3813⟩⟩,⟨⟨(R u20 Z981 20),(R Z5044 u76 76),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2235,Z6091,Z2235,Z2235⟩,⟨Z3093,(R Z6916 u82 82),Z3093,Z3093⟩,(R Z4096 u76 76)⟩⟩,⟨⟨⟨(R u20 Z147 20),(R Z4596 u102 102),(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u20 Z1399 20),Z5506,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2503 u108 108),Z6328,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3393,Z7162,Z3393,Z3393⟩⟩,⟨⟨(R u1 Z424 1),(R Z4804 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5797 u102 102),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2687 100),Z6616,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3661,Z7374,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4955 u76 76) u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2116,Z5959,Z2116,Z2116⟩,⟨(R u113 Z2946 113),(R Z6804 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3864,Z7629,Z3864,Z3864⟩⟩,⟨⟨(R u86 Z1052 86),(R (R (R Z5139 u78 78) u96 96) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6135,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3140 63),Z6978,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4156 u78 78) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4334 u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1181,(R Z5169 u78 78),Z1181,Z1181⟩,⟨Z2339,(R Z6195 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z7036,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z244,Z4656,Z244,Z244⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5690 u93 93),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6420,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3467,(R (R Z7212 u82 82) u88 88),Z3467,Z3467⟩⟩,⟨⟨Z512,(R Z4856 u96 96),Z512,Z512⟩,⟨Z1930,Z5819,Z1930,Z1930⟩,⟨Z2767,Z6704,Z2767,Z2767⟩,⟨Z3727,(R Z7510 u88 88),Z3727,Z3727⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5005 u76 76) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2148 44),Z6007,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u90 Z3001 90),Z6844,(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3998,Z7755,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4458,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1264 90),(R Z5190 u78 78),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2362,Z6242,Z2362,Z2362⟩,⟨(R u63 Z3265 63),(R Z7089 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4712,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1733 u36 36),(R Z5730 u96 96),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2572 113),Z6484,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3553,(R Z7236 u82 82),Z3553,Z3553⟩⟩,⟨⟨Z586,Z4883,Z586,Z586⟩,⟨(R u104 Z2006 104),Z5845,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2847 127),Z6742,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3760,(R Z7555 u88 88),Z3760,Z3760⟩⟩,⟨⟨(R Z967 u84 84),(R Z5030 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2180,Z6040,Z2180,Z2180⟩,⟨(R u127 Z3057 127),Z6891,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4044,Z7849,Z4044,Z4044⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4529 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1364,Z5481,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6280,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3320,Z7129,Z3320,Z3320⟩⟩,⟨⟨(R Z378 u40 40),(R Z4748 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u100 Z1799 100),(R Z5748 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2635 113),Z6572,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7290 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4906 u76 76) u78 78),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2084,(R Z5865 u126 126),Z2084,Z2084⟩,⟨(R u104 Z2897 104),Z6767,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3827,Z7596,Z3827,Z3827⟩⟩,⟨⟨(R u20 Z985 20),(R Z5049 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R Z2240 u108 108),Z6100,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3108,(R Z6949 u88 88),Z3108,Z3108⟩,(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4608 u102 102),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u20 Z1403 20),(R Z5603 u96 96),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u49 Z2515 49),(R Z6364 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3399,Z7171,Z3399,Z3399⟩⟩,⟨⟨(R u65 Z441 65),Z4808,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1875,(R (R Z5801 u102 102) u126 126),Z1875,Z1875⟩,⟨(R u49 Z2707 49),Z6623,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3670,(R Z7409 u88 88),Z3670,Z3670⟩⟩,⟨⟨(R u79 Z757 79),(R Z4963 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2130,Z5968,Z2130,Z2130⟩,⟨(R u113 Z2955 113),Z6809,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3874,Z7646,Z3874,Z3874⟩⟩,⟨⟨(R u94 (R u86 Z1110 86) 94),(R (R Z5143 u78 78) u96 96),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u44 (R Z2268 u36 36) 44),Z6148,(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3182,Z6995,Z3182,Z3182⟩,(R Z4168 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26252 ok26252)
