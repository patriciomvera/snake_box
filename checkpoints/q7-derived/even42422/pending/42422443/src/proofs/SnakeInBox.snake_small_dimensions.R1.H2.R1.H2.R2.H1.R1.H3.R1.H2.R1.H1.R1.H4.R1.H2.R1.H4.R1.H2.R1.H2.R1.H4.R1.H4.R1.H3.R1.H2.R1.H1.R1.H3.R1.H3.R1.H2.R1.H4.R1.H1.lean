import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s24151 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490127) (lf 57349) (lf 57349)) (node (lf 10805813393) (lf 9297861658262689251352) (lf 10805813393) (lf 10805813393)) (node (lf 51132727140427) (lf 1004411578487455764) (lf 51132727140427) (lf 51132727140427)) (node (lf 128108541542568) (lf 8707773033276978577468) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 9740061028098481635332) (lf 3506559) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 352293) (lf 1116978477548830748) (lf 352293) (lf 352293)) (node (lf 1744981) (lf 1099000917242314812) (lf 1744981) (lf 1744981)) (lf 68727597867093)) (node (node (lf 5570207763) (lf 878304193596047406) (lf 5570207763) (lf 5570207763)) (node (lf 1351829) (lf 105565599039546) (lf 1351829) (lf 1351829)) (node (lf 9224371956933029675162) (lf 8560036924712169029644) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139105067180221)) (node (node (lf 12550643867) (lf 123158389325902) (lf 12550643867) (lf 12550643867)) (node (lf 16980091037) (lf 1117012562409111628) (lf 16980091037) (lf 16980091037)) (node (lf 876579) (lf 8707628904894762926116) (lf 876579) (lf 876579)) (lf 3490073))) (node (node (node (lf 1597575) (lf 3490139) (lf 1597575) (lf 1597575)) (node (lf 1351717) (lf 10201464856) (lf 1351717) (lf 1351717)) (node (lf 51132458639373) (lf 936838887815766052) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943787) (lf 8707800059272789360708) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 981891930814890000) (lf 13624254603) (lf 13624254603)) (node (lf 11068532865973654683660) (lf 864783492532666408) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 134705007206611) (lf 1004418179181199434) (lf 134705007206611) (lf 134705007206611)) (lf 8121147479)) (node (node (lf 46731190542357) (lf 981891933365026870) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 138551351017536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767837) (lf 8707745985290935238668) (lf 53332555767837) (lf 53332555767837)) (lf 115457138689183988937637950)) (node (node (lf 51131384569877) (lf 1117012567442522202) (lf 51131384569877) (lf 51131384569877)) (node (lf 565315) (lf 9298276029010826690656) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 8117477209723059650596) (lf 1597603) (lf 1597603)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 1008889886931681304) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62127843434573) (lf 1004417077253636134) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 9003002010946742485066) (lf 7584211023) (lf 7584211023))) (node (node (lf 85771571798148) (lf 981891931351760920) (lf 85771571798148) (lf 85771571798148)) (node (lf 925743) (lf 1008898681950797864) (lf 925743) (lf 925743)) (node (lf 65426781003847) (lf 1062977070374420584) (lf 65426781003847) (lf 65426781003847)) (lf 2040053)) (node (node (lf 5838659603) (lf 12885450816) (lf 5838659603) (lf 5838659603)) (node (lf 1531963) (lf 1116998268758130752) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 8117333085738890510356) (lf 123709890928797) (lf 123709890928797)) (lf 8658067553)) (node (node (lf 6936696433977169445004) (lf 92368640737296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 125358554259650) (lf 1004410478170505224) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638241445) (lf 8707908129171172032550) (lf 15638241445) (lf 15638241445)) (lf 3506491))) (node (node (node (lf 2617368583) (lf 3424633) (lf 2617368583) (lf 2617368583)) (node (lf 11342766217) (lf 8265006121918684200988) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 1004411580500721714) (lf 1728595) (lf 1728595)) (lf 8255348851)) (node (node (lf 5435957257) (lf 1116999920441557020) (lf 5435957257) (lf 5435957257)) (node (lf 16308953267) (lf 837769593765707830) (lf 16308953267) (lf 16308953267)) (node (lf 1117015867253227672) (lf 8560136001704948105224) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16846119099)) (node (node (lf 10268893321) (lf 1597552) (lf 10268893321) (lf 10268893321)) (node (lf 4094124061) (lf 14227996756) (lf 4094124061) (lf 4094124061)) (node (lf 1827031) (lf 8707773011286746021908) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 1826971) (lf 9150449830861283524624) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 1004413776973873164) (lf 50033081294923) (lf 50033081294923)) (node (lf 15638257831) (lf 8560136024794692288562) (lf 15638257831) (lf 15638257831)) (lf 3162439)))) (node (node (node (node (lf 548869) (lf 3227987) (lf 548869) (lf 548869)) (node (lf 15100813465) (lf 756688305382555672) (lf 15100813465) (lf 15100813465)) (node (lf 59928551710789) (lf 1004423673115541524) (lf 59928551710789) (lf 59928551710789)) (node (lf 1925227) (lf 9002956967253887303740) (lf 1925227) (lf 1925227))) (node (node (lf 6198790635083801870468) (lf 1597475) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4093992997) (lf 6863008542915004121128) (lf 4093992997) (lf 4093992997)) (node (lf 64327135158341) (lf 1004418178778546244) (lf 64327135158341) (lf 64327135158341)) (lf 13724936103172250566740)) (node (node (lf 5570453523) (lf 107214061289518) (lf 5570453523) (lf 5570453523)) (node (lf 16443220133) (lf 9298140900131284402234) (lf 16443220133) (lf 16443220133)) (node (lf 53332555817045) (lf 8707628891700623392780) (lf 53332555817045) (lf 53332555817045)) (lf 139104664527037)) (node (node (lf 14698111115) (lf 963886881576763476) (lf 14698111115) (lf 14698111115)) (node (lf 516151) (lf 1135030259721961548) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 7674692301558441803812) (lf 1990885) (lf 1990885)) (lf 3490077))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 1026913085091496068) (lf 83570400526360) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 100344827939109294114897932) (lf 1044957720103157796) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 8707908145663846449220) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 107212048302096) (lf 13624500363) (lf 13624500363)) (node (lf 61026049777679) (lf 8043645199630836695080) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832804037) (lf 1099000918181838922) (lf 14832804037) (lf 14832804037)) (lf 16712130791)) (node (node (lf 10182981046450943836164) (lf 13087752250) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 2039991) (lf 105560633081920) (lf 2039991) (lf 2039991)) (node (lf 68725718556749) (lf 8707773006888699510796) (lf 68725718556749) (lf 68725718556749)) (lf 2105535)) (node (node (lf 85837127663781805736280076) (lf 1117015865977405536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 122606687084582) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 8117513238520078680100) (lf 7852597349) (lf 7852597349)) (lf 3457325))) (node (node (node (lf 13221568645) (lf 3441003) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 6715371533333206204444) (lf 22542605918217) (lf 22542605918217)) (node (lf 62127843434513) (lf 1062972118746890278) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 9003074072938827055186) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 878301993364799516) (lf 5301723143) (lf 5301723143)) (node (lf 335889) (lf 954855487496159272) (lf 335889) (lf 335889)) (node (lf 12618104422856248573974) (lf 6051162634893771505672) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2056315)) (node (node (lf 14429659287) (lf 1008913531800387648) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 14227767372) (lf 103916399583387) (lf 103916399583387)) (node (lf 1008927827197329564) (lf 7305757411287486660628) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8658034753)) (node (node (lf 270359) (lf 7084333429808762830864) (lf 270359) (lf 270359)) (node (lf 1026937276495052932) (lf 1004423672310235144) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 7453331375972059414570) (lf 16443547845) (lf 16443547845)) (lf 3408193))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 15637749925) (lf 10469621788) (lf 15637749925) (lf 15637749925)) (node (lf 50033618214931) (lf 1044957721042681906) (lf 50033618214931) (lf 50033618214931)) (lf 8255332435)) (node (node (lf 114908697043081) (lf 878304193193394216) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061901273685835922) (lf 12214452278) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 8707908112678497615880) (lf 1794139) (lf 1794139)) (lf 68727732084797)) (node (node (lf 1253525) (lf 116553870311459) (lf 1253525) (lf 1253525)) (node (lf 8389140541) (lf 15033303136) (lf 8389140541) (lf 8389140541)) (node (lf 12987084341976450695248) (lf 9002956945263654748180) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3326211)) (node (node (lf 8191210140627507527822) (lf 123154966773776) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 50033081278475) (lf 1044957718492545036) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 9003074055346641010738) (lf 15503777959) (lf 15503777959)) (lf 3342663)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408215) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 9150341748868272947224) (lf 303139) (lf 303139)) (node (lf 59928551710733) (lf 1004393987374891044) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266891) (lf 9003056046445689634876) (lf 8255266891) (lf 8255266891))) (node (node (lf 756688309946753156) (lf 878294295977984016) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 303117) (lf 8043600163634562908200) (lf 303117) (lf 303117)) (node (lf 51132995510293) (lf 1099000917779185732) (lf 51132995510293) (lf 51132995510293)) (lf 16980582645)) (node (node (lf 14161191059) (lf 107214061568046) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 12885524544) (lf 1499191) (lf 1499191)) (node (lf 51133398294605) (lf 7674692288364302270476) (lf 51133398294605) (lf 51133398294605)) (lf 9445872513900345131196)) (node (node (lf 15944730714125) (lf 1117009268907638868) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564855) (lf 1008926169741606990) (lf 1564855) (lf 1564855)) (node (lf 1990887) (lf 7453367401470543560740) (lf 1990887) (lf 1990887)) (lf 3440927))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 83570400542744) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 61028197556295) (lf 1062972118612672548) (lf 61028197556295) (lf 61028197556295)) (node (lf 110016824881924623630630988) (lf 9003002008747719229510) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81000833945388945089052676) (lf 878304192119652376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 9298023796645367906344) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 1099000918584492112) (lf 14295802005) (lf 14295802005)) (lf 70926621122665)) (node (node (lf 14295441557) (lf 963877535123947578) (lf 14295441557) (lf 14295441557)) (node (lf 1581209) (lf 1008911876090347584) (lf 1581209) (lf 1581209)) (node (lf 105180088500219139439820828) (lf 8707908114877520871436) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 2023663)) (node (node (lf 103914386186381) (lf 83572547584016) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 122609103093823) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 6936741474914936373286) (lf 7315693637) (lf 7315693637)) (lf 3359031))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 9150341751067296202780) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716473473078771788) (lf 1004411579963850794) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 7584211049)) (node (node (lf 11745222795) (lf 107212853313564) (lf 11745222795) (lf 11745222795)) (node (lf 925713) (lf 9298167911833444024360) (lf 925713) (lf 925713)) (node (lf 9076798001593970114710) (lf 6936714436824497684488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615675)) (node (node (lf 7896026202252887867526) (lf 1335372) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 917580) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232471708) (lf 8560136008302017871892) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249050873)) (node (node (lf 516119) (lf 105562780467216) (lf 516119) (lf 516119)) (node (lf 12027736550504854511682) (lf 1004384090159480844) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1892455) (lf 8707746001783609655338) (lf 1892455) (lf 1892455)) (lf 3522881))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 981870486714155036) (lf 1400875) (lf 1400875)) (node (lf 120410953392339) (lf 1004411581171810364) (lf 120410953392339) (lf 120410953392339)) (lf 16846332147)) (node (node (lf 7674566190327676371080) (lf 954870334661230632) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 2007219) (lf 138550679928886) (lf 2007219) (lf 2007219)) (node (lf 51133398212635) (lf 6125057699778824273932) (lf 51133398212635) (lf 51133398212635)) (lf 68727329366109)) (node (node (lf 1946378259) (lf 123158389325900) (lf 1946378259) (lf 1946378259)) (node (lf 106115557187741) (lf 116553870327884) (lf 106115557187741) (lf 106115557187741)) (node (lf 12987084341976450596896) (lf 6272640672762163413028) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3326217)) (node (node (lf 4362346525) (lf 79172354031632) (lf 4362346525) (lf 4362346525)) (node (lf 99740291179273090748661770) (lf 1099000914021089292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642341) (lf 7748515319844572790844) (lf 66528037642341) (lf 66528037642341)) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 7822257240352062128152) (lf 1351843) (lf 1351843)) (node (lf 59929625501773) (lf 1004406082002976804) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846266603) (lf 7674755369545411149892) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033517067) (lf 13087408144) (lf 5033517067) (lf 5033517067)) (node (lf 892941) (lf 8264979106917989695528) (lf 892941) (lf 892941)) (node (lf 14295916741) (lf 1004423676470984774) (lf 14295916741) (lf 14295916741)) (lf 9298276040563618513108)) (node (node (lf 14161240211) (lf 107214598144054) (lf 14161240211) (lf 14161240211)) (node (lf 12282388647) (lf 119859653066816) (lf 12282388647) (lf 12282388647)) (node (lf 51133398229021) (lf 9002857861673805905932) (lf 51133398229021) (lf 51133398229021)) (lf 9445872510601273245884)) (node (node (lf 51129505521685) (lf 117660831318102) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953559201) (lf 8265123247394833252438) (lf 12953559201) (lf 12953559201)) (node (lf 1925315) (lf 8707745998485074772004) (lf 1925315) (lf 1925315)) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 127005338443943) (lf 9298113859841822457880) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929432590) (lf 1004406082137194534) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16913375466) (lf 8707800062571324244042) (lf 16913375466) (lf 16913375466))) (node (node (lf 702640716170477700) (lf 107212584894488) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664227982) (lf 123156577386536) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134705007206549) (lf 1099000918718709842) (lf 134705007206549) (lf 134705007206549)) (lf 136905775554793)) (node (node (lf 1677910035) (lf 1116999922454822970) (lf 1677910035) (lf 1677910035)) (node (lf 12953395353) (lf 8265123235300205346880) (lf 12953395353) (lf 12953395353)) (node (lf 139103053766869) (lf 7748371182666264117268) (lf 139103053766869) (lf 139103053766869)) (lf 9445859000902036996286)) (node (node (lf 103914386137229) (lf 6420223621556246741008) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953868503918561476612) (lf 1004384089891045384) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778560549) (lf 8707773021182350671910) (lf 6778560549) (lf 6778560549)) (lf 3506487))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 7046766601) (lf 837755300114546716) (lf 7046766601) (lf 7046766601)) (node (lf 1712272) (lf 1062972119015325738) (lf 1712272) (lf 1712272)) (lf 8657969257)) (node (node (lf 18143082815497) (lf 981891931620196380) (lf 18143082815497) (lf 18143082815497)) (node (lf 1466419) (lf 105564793733166) (lf 1466419) (lf 1466419)) (node (lf 15101255833) (lf 8707610875103090622472) (lf 15101255833) (lf 15101255833)) (lf 16980599027)) (node (node (lf 1261025489527685140) (lf 14362894422) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1548349) (lf 14362001486) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 8117450179329202356244) (lf 778327) (lf 778327)) (lf 17248821441)) (node (node (lf 1319055) (lf 7896071233846752313360) (lf 1319055) (lf 1319055)) (node (lf 117661100425350) (lf 860290892316508172) (lf 117661100425350) (lf 117661100425350)) (node (lf 7047274535) (lf 8707854088174666743850) (lf 7047274535) (lf 7047274535)) (lf 3227973))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 85769423798300) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8043744303020015894674) (lf 1044957721713770556) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9224480056519836713138)) (node (node (lf 936836693155217544) (lf 1008913530189774888) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 16443138197) (lf 981884781841825846) (lf 16443138197) (lf 16443138197)) (node (lf 104576584825608357357895706) (lf 7674584201973245181964) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 114852675792889672658288700)) (node (node (lf 3959644171) (lf 116561319460942) (lf 3959644171) (lf 3959644171)) (node (lf 139100906021021) (lf 981901273039798348) (lf 139100906021021) (lf 139100906021021)) (node (lf 942181) (lf 6936741473815424745508) (lf 942181) (lf 942181)) (lf 3293461)) (node (node (lf 6509830169) (lf 702645109988229144) (lf 6509830169) (lf 6509830169)) (node (lf 119860392116362) (lf 1004400583371014164) (lf 119860392116362) (lf 119860392116362)) (node (lf 13282196222757368004648) (lf 9002893916859104002108) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3490125))))) (node (node (node (node (node (lf 90117) (lf 3539279) (lf 90117) (lf 90117)) (node (lf 12953329821) (lf 6420223625954293252120) (lf 12953329821) (lf 12953329821)) (node (lf 59928820162635) (lf 1004413777510744084) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117020816129425576) (lf 8707800054874742849596) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 92918464454791) (lf 3539327) (lf 92918464454791) (lf 92918464454791)) (node (lf 499755) (lf 7084333443002902364200) (lf 499755) (lf 499755)) (node (lf 51132995625029) (lf 1004411581708681284) (lf 51132995625029) (lf 51132995625029)) (lf 112434676557187077582389332)) (node (node (lf 5570224147) (lf 11678277678) (lf 5570224147) (lf 5570224147)) (node (lf 2007205) (lf 8265006138411358617658) (lf 2007205) (lf 2007205)) (node (lf 9224371956933029609626) (lf 8707610877302113878028) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224719085)) (node (node (lf 14698127515) (lf 10939662414) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 1135026961187029068) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106994141370981130044981282) (lf 7231970443788607258660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522841))) (node (node (node (lf 1204363) (lf 3539291) (lf 1204363) (lf 1204363)) (node (lf 10773348921001831055364) (lf 83568118824984) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59928551661581) (lf 1004417077119418404) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 9002947964452679057476) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 1008895936393117712) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 864783492666884136) (lf 1433647) (lf 1433647)) (node (lf 121510330785941) (lf 1004423676739420234) (lf 121510330785941) (lf 121510330785941)) (lf 8121147447)) (node (node (lf 10182728842672787832836) (lf 1008913531129298998) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581239) (lf 954868679756578880) (lf 1581239) (lf 1581239)) (node (lf 68725987057741) (lf 8707754992490189996044) (lf 68725987057741) (lf 68725987057741)) (lf 2105595)) (node (node (lf 51131384569869) (lf 1135026965952036954) (lf 51131384569869) (lf 51131384569869)) (node (lf 581699) (lf 1135043453861691504) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 8707773020082839044132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 9298167903037351002136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523155985) (lf 1004418176765280294) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 9003074068540780544074) (lf 7584210991) (lf 7584210991))) (node (node (lf 1171471) (lf 1008913529116033048) (lf 1171471) (lf 1171471)) (node (lf 7583834159) (lf 92366493548584) (lf 7583834159) (lf 7583834159)) (node (lf 47834326425623) (lf 1099005867393450088) (lf 47834326425623) (lf 47834326425623)) (lf 17249018089)) (node (node (lf 5838921751) (lf 13087801408) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 1135012667536048192) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218653) (lf 8560054943508725055508) (lf 139103322218653) (lf 139103322218653)) (lf 8658067521)) (node (node (lf 8117288054694580748428) (lf 756683909751963664) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 116561454579844) (lf 1004411577682149384) (lf 116561454579844) (lf 116561454579844)) (node (lf 16443613413) (lf 8707664936990316838954) (lf 16443613413) (lf 16443613413)) (lf 3522875))) (node (node (node (lf 4764852231) (lf 3449251) (lf 4764852231) (lf 4764852231)) (node (lf 15637749927) (lf 864776897878818844) (lf 15637749927) (lf 15637749927)) (node (lf 50033618231379) (lf 1004413779524010034) (lf 50033618231379) (lf 50033618231379)) (lf 7852679251)) (node (node (lf 79724190736521) (lf 1135014318951071772) (lf 79724190736521) (lf 79724190736521)) (node (lf 12550824083) (lf 105565330604086) (lf 12550824083) (lf 12550824083)) (node (lf 136353804877976) (lf 8707709954294892953608) (lf 136353804877976) (lf 136353804877976)) (lf 9298289549712696230074)) (node (node (lf 10268893321) (lf 16644595832) (lf 10268893321) (lf 10268893321)) (node (lf 8389107771) (lf 119861129461846) (lf 8389107771) (lf 8389107771)) (node (lf 1843297) (lf 8560226080294565445652) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 1237135) (lf 9298023783451228373008) (lf 1237135) (lf 1237135)) (node (lf 43435877294091) (lf 1004417075508805644) (lf 43435877294091) (lf 43435877294091)) (node (lf 16040911047) (lf 8707709977384637136946) (lf 16040911047) (lf 16040911047)) (lf 3211591)))) (node (node (node (node (lf 90119) (lf 3277139) (lf 90119) (lf 90119)) (node (lf 12953329809) (lf 756688305516773400) (lf 12953329809) (lf 12953329809)) (node (lf 42336231399437) (lf 1044957719029415956) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 8560280145480326545468) (lf 7315742795) (lf 7315742795))) (node (node (lf 684626317392527492) (lf 878285499884830736) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315365931) (lf 7084369471799921393704) (lf 7315365931) (lf 7315365931)) (node (lf 46734814781461) (lf 1004423676336767044) (lf 46734814781461) (lf 46734814781461)) (lf 139104664576213)) (node (node (lf 10134659219) (lf 954870335063883822) (lf 10134659219) (lf 10134659219)) (node (lf 16443220117) (lf 1008908578629353530) (lf 16443220117) (lf 16443220117)) (node (lf 53332555817037) (lf 8707664920497642422284) (lf 53332555817037) (lf 53332555817037)) (lf 139104664395965)) (node (node (lf 14698373275) (lf 981901280086278228) (lf 14698373275) (lf 14698373275)) (node (lf 516143) (lf 136347495825484) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 8560136017098110894116) (lf 1876163) (lf 1876163)) (lf 3522845))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1116976278525280280) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 1062939679261188132) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389533805) (lf 9003074065242245660740) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 878287699444989976) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 8265006128515753967656) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482325) (lf 1004418179583852624) (lf 16443482325) (lf 16443482325)) (lf 16577650871)) (node (node (lf 10182981046451145187332) (lf 107214866579514) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953510057) (lf 1116998268757835840) (lf 12953510057) (lf 12953510057)) (node (lf 51132995575837) (lf 8117504218126684389388) (lf 51132995575837) (lf 51132995575837)) (lf 2056439)) (node (node (lf 85837127663780156267462668) (lf 1135030264486920288) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 122608163479612) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 8707854084876131860516) (lf 7047258181) (lf 7047258181)) (lf 3162419))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 7084306414808068325404) (lf 57727112241189) (lf 57727112241189)) (node (lf 62128917192781) (lf 1099000915765919782) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040943791) (lf 8707908158857985982556) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 878304192388087836) (lf 5301985295) (lf 5301985295)) (node (lf 925737) (lf 8265123222106065813544) (lf 925737) (lf 925737)) (node (lf 14430134471) (lf 6936606350433440595976) (lf 14430134471) (lf 14430134471)) (lf 8389615731)) (node (node (lf 14429642899) (lf 105564055928896) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 14362001484) (lf 138001394393259) (lf 138001394393259)) (node (lf 9298167940976811344028) (lf 7453331363877431509012) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8657969249)) (node (node (lf 270351) (lf 783705507516235792) (lf 270351) (lf 270351)) (node (lf 56630687948871) (lf 1044957718224109576) (lf 56630687948871) (lf 56630687948871)) (node (lf 16443547813) (lf 7674692304856976687146) (lf 16443547813) (lf 16443547813)) (lf 3440961))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 119857237147676) (lf 128104447385737) (lf 128104447385737)) (node (lf 102158438020456222141603906) (lf 1062972119552196658) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 8255332403)) (node (node (lf 114909770817677) (lf 864783498371137576) (lf 114909770817677) (lf 114909770817677)) (node (lf 1548467) (lf 123157516910646) (lf 1548467) (lf 1548467)) (node (lf 51133398278219) (lf 6051198665889813790732) (lf 51133398278219) (lf 51133398278219)) (lf 70926889558125)) (node (node (lf 10805780617) (lf 116561319460940) (lf 10805780617) (lf 10805780617)) (node (lf 68723839311901) (lf 16643981424) (lf 68723839311901) (lf 68723839311901)) (node (lf 12986944728738600452128) (lf 8707854076080038838292) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3178761)) (node (node (lf 1318945) (lf 9664593936) (lf 1318945) (lf 1318945)) (node (lf 58829174300683) (lf 1062926485121654796) (lf 58829174300683) (lf 58829174300683)) (node (lf 1908841) (lf 7305793462074738245692) (lf 1908841) (lf 1908841)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 9297915701458217795608) (lf 319523) (lf 319523)) (node (lf 51132727140421) (lf 1004396186398179364) (lf 51132727140421) (lf 51132727140421)) (node (lf 7181262891) (lf 9003074060844199149628) (lf 7181262891) (lf 7181262891))) (node (node (lf 1138699) (lf 878297594512916496) (lf 1138699) (lf 1138699)) (node (lf 892965) (lf 8264961092519480180776) (lf 892965) (lf 892965)) (node (lf 64327672045589) (lf 1004413780866187334) (lf 64327672045589) (lf 64327672045589)) (lf 16712114389)) (node (node (lf 12013723795) (lf 1135014320159031342) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258023) (lf 12885540928) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718605909) (lf 7748479264659274694668) (lf 68725718605909) (lf 68725718605909)) (lf 9445872513900345000124)) (node (node (lf 33537051025429) (lf 1135023667417153620) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564847) (lf 136347495825486) (lf 1564847) (lf 1564847)) (node (lf 1892547) (lf 7748515306650433257508) (lf 1892547) (lf 1892547)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 1134990677303214104) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 43435743043599) (lf 1099000915631702052) (lf 43435743043599) (lf 43435743043599)) (node (lf 138554371817700) (lf 8707908146763358076998) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321394720907) (lf 13087473688) (lf 86321394720907) (lf 86321394720907)) (node (lf 855780147877691534) (lf 11274911784) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443416725) (lf 1004423677276291154) (lf 16443416725) (lf 16443416725)) (lf 1693423836756623476)) (node (node (lf 14295474325) (lf 981891933633462330) (lf 14295474325) (lf 14295474325)) (node (lf 2040001) (lf 8043735284817523802176) (lf 2040001) (lf 2040001)) (node (lf 123709890978005) (lf 6936714443421567451156) (lf 123709890978005) (lf 123709890978005)) (lf 2023647)) (node (node (lf 121506572230797) (lf 684626315713904656) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 122609640030271) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693605) (lf 8707628905994274553894) (lf 7315693605) (lf 7315693605)) (lf 3408183))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 6863008536317934354460) (lf 2751766537) (lf 2751766537)) (node (lf 12396716465226540220432) (lf 1004418177033715754) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129722695761)) (node (node (lf 11745222791) (lf 107212853329948) (lf 11745222791) (lf 11745222791)) (node (lf 7583834153) (lf 1116985074618597416) (lf 7583834153) (lf 7583834153)) (node (lf 15101255893) (lf 7674584199774221926408) (lf 15101255893) (lf 15101255893)) (lf 8255266907)) (node (node (lf 1253401) (lf 1597516) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 16643981388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1826911) (lf 8707709960891962720276) (lf 1826911) (lf 1826911)) (lf 17249050849)) (node (node (lf 86441664369572614215221262) (lf 864770298393133072) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 1004392886252634124) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 8707755008982864412714) (lf 7449944167) (lf 7449944167)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 3959808043) (lf 85769423781916) (lf 3959808043) (lf 3959808043)) (node (lf 133605092925651) (lf 1004413780195098684) (lf 133605092925651) (lf 133605092925651)) (lf 16443662547)) (node (node (lf 936828446616682632) (lf 981891932425502760) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443220147) (lf 100063074943030) (lf 16443220147) (lf 16443220147)) (node (lf 67626072694811) (lf 6272631652368769122316) (lf 67626072694811) (lf 67626072694811)) (lf 68727329366077)) (node (node (lf 1946378251) (lf 7516815395) (lf 1946378251) (lf 1946378251)) (node (lf 139101174472891) (lf 119852807864396) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101305041) (lf 6936723459416915230756) (lf 15101305041) (lf 15101305041)) (lf 3326221)) (node (node (lf 6509830173) (lf 1116971880479064080) (lf 6509830173) (lf 6509830173)) (node (lf 99740291233316286277107722) (lf 1004392886789505044) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642281) (lf 8117450201319434911804) (lf 66528037642281) (lf 66528037642281)) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 837753101091291160) (lf 1368227) (lf 1368227)) (node (lf 51132727140365) (lf 1004410480049553444) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906726091) (lf 8117477227315245695044) (lf 15906726091) (lf 15906726091))) (node (node (lf 9597722763) (lf 107212048007184) (lf 9597722763) (lf 9597722763)) (node (lf 4093943821) (lf 837761897184313384) (lf 4093943821) (lf 4093943821)) (node (lf 16443416787) (lf 1062972120894373958) (lf 16443416787) (lf 16443416787)) (lf 2023543)) (node (node (lf 14161436819) (lf 107214598160438) (lf 14161436819) (lf 14161436819)) (node (lf 12282388631) (lf 123158187999296) (lf 12282388631) (lf 12282388631)) (node (lf 68725718605853) (lf 7453367388276404027404) (lf 68725718605853) (lf 68725718605853)) (lf 1007735)) (node (node (lf 51129505521677) (lf 1135024766928781398) (lf 51129505521677) (lf 51129505521677)) (node (lf 17248559293) (lf 1008923971792142422) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 7674737337554715590692) (lf 1925283) (lf 1925283)) (lf 3260709))) (node (node (node (lf 4630618117) (lf 3228003) (lf 4630618117) (lf 4630618117)) (node (lf 100617059360903) (lf 8265123213309972791320) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644899552838074382) (lf 1004410480183771174) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 138554371817700) (lf 9002947967751213940810) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 79174300680324) (lf 954870333587488792) (lf 79174300680324) (lf 79174300680324)) (node (lf 385065) (lf 11275206696) (lf 385065) (lf 385065)) (node (lf 134704470204565) (lf 1044957723861254236) (lf 134704470204565) (lf 134704470204565)) (lf 16712130793)) (node (node (lf 3691192343) (lf 1135014320964337722) (lf 3691192343) (lf 3691192343)) (node (lf 16711688361) (lf 1008911877164236864) (lf 16711688361) (lf 16711688361)) (node (lf 121510733455517) (lf 8117306064141126238228) (lf 121510733455517) (lf 121510733455517)) (lf 2105473)) (node (node (lf 121506572181645) (lf 6715371526736136437776) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953940561512599404548) (lf 1004392885984198664) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906709733) (lf 8560226090190170095654) (lf 15906709733) (lf 15906709733)) (lf 3522871))) (node (node (node (lf 1543577607) (lf 3309941) (lf 1543577607) (lf 1543577607)) (node (lf 11342766245) (lf 9297996768450533867548) (lf 11342766245) (lf 11342766245)) (node (lf 15034097808) (lf 1099000916034355242) (lf 15034097808) (lf 15034097808)) (lf 7584161873)) (node (node (lf 1140957193) (lf 1008913529384468508) (lf 1140957193) (lf 1140957193)) (node (lf 11289920813158002606098) (lf 864786793483468846) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101239449) (lf 6936741458422261956616) (lf 15101239449) (lf 15101239449)) (lf 16980599019)) (node (node (lf 1261021641035644936) (lf 14631329882) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 4362575931) (lf 15033172046) (lf 4362575931) (lf 4362575931)) (node (lf 778319) (lf 8707745989688981749780) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 1826977) (lf 8043645186436697161744) (lf 1826977) (lf 1826977)) (node (lf 126457193447558) (lf 1004406080392364044) (lf 126457193447558) (lf 126457193447558)) (node (lf 6912794663) (lf 9003001993354556440618) (lf 6912794663) (lf 6912794663)) (lf 3260741))) (node (node (node (lf 22541666230281) (lf 3383707) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053937981793255562) (lf 981870488190664732) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8929188018558074372242) (lf 1062952873400721468) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2007157)) (node (node (lf 1204243) (lf 92369916395560) (lf 1204243) (lf 1204243)) (node (lf 1548453) (lf 1008906379606097974) (lf 1548453) (lf 1548453)) (node (lf 121510733439179) (lf 8560027917512914272268) (lf 121510733439179) (lf 121510733439179)) (lf 114852675792889672121417788)) (node (node (lf 6107389979) (lf 117660831105102) (lf 6107389979) (lf 6107389979)) (node (lf 12953559197) (lf 1008922871206674508) (lf 12953559197) (lf 12953559197)) (node (lf 876647) (lf 7674611236765148987428) (lf 876647) (lf 876647)) (lf 3326229)) (node (node (lf 6509830161) (lf 8043483061248158040088) (lf 6509830161) (lf 6509830161)) (node (lf 128656485138570) (lf 846758098034458644) (lf 128656485138570) (lf 128656485138570)) (node (lf 136904835899561) (lf 8707755018878469062716) (lf 136904835899561) (lf 136904835899561)) (lf 3359055))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 15100813469) (lf 6715371531134182948888) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921869) (lf 1004417076045676564) (lf 44535388921869) (lf 44535388921869)) (node (lf 136355080093864) (lf 8117513251714218213436) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 92918464454789) (lf 107212852977692) (lf 92918464454789) (lf 92918464454789)) (node (lf 352269) (lf 95668786282536) (lf 352269) (lf 352269)) (node (lf 64327672045651) (lf 1004413780731969604) (lf 64327672045651) (lf 64327672045651)) (lf 13724918087124272316500)) (node (node (lf 3422773267) (lf 13087653934) (lf 3422773267) (lf 3422773267)) (node (lf 2007189) (lf 1116994970222952506) (lf 2007189) (lf 2007189)) (node (lf 9224371956382669815962) (lf 6936741460621285212172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224653533)) (node (node (lf 12550627475) (lf 13087146062) (lf 12550627475) (lf 12550627475)) (node (lf 532543) (lf 123152819290188) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 7305757420083579682852) (lf 1892581) (lf 1892581)) (lf 3391773))) (node (node (node (lf 1335435) (lf 3277149) (lf 1335435) (lf 1335435)) (node (lf 11342749829) (lf 954846689524023320) (lf 11342749829) (lf 11342749829)) (node (lf 59929625468941) (lf 1004418176631062564) (lf 59929625468941) (lf 59929625468941)) (node (lf 15772246187) (lf 8707854102468317904964) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 1008913528579162128) (lf 11476885643) (lf 11476885643)) (node (lf 3154468903) (lf 7822284270745919422504) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1044957722653294666) (lf 117112149942421) (lf 117112149942421)) (lf 7986667575)) (node (node (lf 83418980732527781374738436) (lf 1135014320695902262) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499305) (lf 981890277923455040) (lf 1499305) (lf 1499305)) (node (lf 53332555702301) (lf 7674755338759085572108) (lf 53332555702301) (lf 53332555702301)) (lf 2105583)) (node (node (lf 85837127537679366701088780) (lf 123156241973344) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 614467) (lf 122605479125012) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 8560226089090658467876) (lf 1876069) (lf 1876069)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 1384489) (lf 1116976278525575192) (lf 1384489) (lf 1384489)) (node (lf 62128917192783) (lf 1004423674323501094) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449960527) (lf 8707854110164899299410) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301739535) (lf 1135014318682636312) (lf 5301739535) (lf 5301739535)) (node (lf 7583686673) (lf 1116985074618302504) (lf 7583686673) (lf 7583686673)) (node (lf 12618104422856248672326) (lf 1099008066416705644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249018089)) (node (node (lf 10268893331) (lf 107215269232704) (lf 10268893331) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 9298276011418640646208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053717661) (lf 8707628896098669903892) (lf 139103053717661) (lf 139103053717661)) (lf 8658034801)) (node (node (lf 8117414157133615939732) (lf 9150341744470226436112) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125357547602052) (lf 1004413776705437704) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676933) (lf 7231970447087142141994) (lf 15906676933) (lf 15906676933)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3506553) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402121) (lf 9150449837458353291292) (lf 128104447402121) (lf 128104447402121)) (node (lf 63228026200147) (lf 1004417078058942514) (lf 63228026200147) (lf 63228026200147)) (lf 7852679219)) (node (node (lf 114908697059465) (lf 819747494782369827) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308986035) (lf 864791189114060854) (lf 16308986035) (lf 16308986035)) (node (lf 136354475983000) (lf 8707745983091911983112) (lf 136354475983000) (lf 136354475983000)) (lf 2072701)) (node (node (lf 10268876937) (lf 16913031292) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860061) (lf 14362214486) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555735073) (lf 8707800032884510294036) (lf 53332555735073) (lf 53332555735073)) (lf 3293443)) (node (node (lf 1564815) (lf 9664299024) (lf 1564815) (lf 1564815)) (node (lf 58829979623499) (lf 1004418175020449804) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911015) (lf 8707746006181656166450) (lf 16040911015) (lf 16040911015)) (lf 3260743)))) (node (node (node (node (lf 155655) (lf 3342675) (lf 155655) (lf 155655)) (node (lf 15100813457) (lf 8264898033328603856920) (lf 15100813457) (lf 15100813457)) (node (lf 59929625469003) (lf 1062972117538930708) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742763) (lf 8707854098070271393852) (lf 7315742763) (lf 7315742763))) (node (node (lf 756688309476966532) (lf 878287698908119056) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 7315218445) (lf 819747496258879528) (lf 7315218445) (lf 7315218445)) (node (lf 64327135158293) (lf 1044957722250641476) (lf 64327135158293) (lf 64327135158293)) (lf 16980549875)) (node (node (lf 10403094675) (lf 981891932828155950) (lf 10403094675) (lf 10403094675)) (node (lf 16443023509) (lf 9298167921729048674362) (lf 16443023509) (lf 16443023509)) (node (lf 68725987057755) (lf 7231970430594467725324) (lf 68725987057755) (lf 68725987057755)) (lf 139104127525053)) (node (node (lf 8043618171440365453450) (lf 1008922877850550356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581247) (lf 1135043453861691468) (lf 1581247) (lf 1581247)) (node (lf 1876131) (lf 8707709969688055742500) (lf 1876131) (lf 1876131)) (lf 3359007))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 1134990677303197720) (lf 30239724216359) (lf 30239724216359)) (node (lf 61028331806791) (lf 1062954526426628132) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584194637) (lf 7748542346939895201862) (lf 7584194637) (lf 7584194637))) (node (node (lf 42333143965709) (lf 756688302966595608) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 864783494948585512) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832803989) (lf 1044957723055947856) (lf 14832803989) (lf 14832803989)) (lf 2039929)) (node (node (lf 10537345173) (lf 107214866595898) (lf 10537345173) (lf 10537345173)) (node (lf 12953510041) (lf 1135012667535753280) (lf 12953510041) (lf 12953510041)) (node (lf 68725718556701) (lf 8707800028486463782924) (lf 68725718556701) (lf 68725718556701)) (lf 2056431)) (node (node (lf 85837127663781805736230924) (lf 136352529055856) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1663171) (lf 122608700391487) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 8707908128071660404772) (lf 7047258149) (lf 7047258149)) (lf 3277107))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 8264898035527627112476) (lf 2751782921) (lf 2751782921)) (node (lf 53331750395921) (lf 1004400584847409194) (lf 53331750395921) (lf 53331750395921)) (node (lf 16040911023) (lf 9003074078436385194076) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 864780749122306076) (lf 9731956875) (lf 9731956875)) (node (lf 532497) (lf 1008898683024703528) (lf 532497) (lf 532497)) (node (lf 14430134423) (lf 6051198663690790535176) (lf 14430134423) (lf 14430134423)) (lf 8389615723)) (node (node (lf 14429642887) (lf 107215269527616) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 14630469708) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135030266232520860) (lf 7748479269057321205780) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8657969217)) (node (node (lf 221207) (lf 7084369458605781860368) (lf 221207) (lf 221207)) (node (lf 47834057990151) (lf 1062972116733624328) (lf 47834057990151) (lf 47834057990151)) (node (lf 15369543845) (lf 8560136020396645777450) (lf 15369543845) (lf 15369543845)) (lf 3473729))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 15637749897) (lf 10469900316) (lf 15637749897) (lf 15637749897)) (node (lf 102158438002440724053245970) (lf 1099000916571226162) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 7718199347)) (node (node (lf 114909770817673) (lf 11274616867) (lf 114909770817673) (lf 114909770817673)) (node (lf 1466533) (lf 12214730806) (lf 1466533) (lf 1466533)) (node (lf 51133398278171) (lf 8559955859918876213260) (lf 51133398278171) (lf 51133398278171)) (lf 70926889558109)) (node (node (lf 1253513) (lf 117660831105100) (lf 1253513) (lf 1253513)) (node (lf 8389107741) (lf 16912449648) (lf 8389107741) (lf 8389107741)) (node (lf 12987084341976450695200) (lf 9003001981259928535060) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3211529)) (node (node (lf 2214830105) (lf 136349106503696) (lf 2214830105) (lf 2214830105)) (node (lf 58829979607051) (lf 1062926485121916940) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642343) (lf 7453367414664683094076) (lf 66528037642343) (lf 66528037642343)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 783709905562746904) (lf 352291) (lf 352291)) (node (lf 59928820162629) (lf 1004400584444756004) (lf 59928820162629) (lf 59928820162629)) (node (lf 109412288176133265261412394) (lf 8707755023276515573828) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 5033271307) (lf 864780748316999696) (lf 5033271307) (lf 5033271307)) (node (lf 499725) (lf 819747498674798632) (lf 499725) (lf 499725)) (node (lf 64327135043605) (lf 1004417079401119814) (lf 64327135043605) (lf 64327135043605)) (lf 139104664461525)) (node (node (lf 14161207443) (lf 878304194132918326) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578646) (lf 116561118134336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 51133398294557) (lf 8560136003903971360780) (lf 51133398294557) (lf 51133398294557)) (lf 9445872513899808129212)) (node (node (lf 51129237069845) (lf 981902379597906006) (lf 51129237069845) (lf 51129237069845)) (node (lf 1581121) (lf 9298140914424935563348) (lf 1581121) (lf 1581121)) (node (lf 1892515) (lf 8117450188125295378468) (lf 1892515) (lf 1892515)) (lf 3522847))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 100617059377319) (lf 7896161310237346398232) (lf 100617059377319) (lf 100617059377319)) (node (lf 61028197523471) (lf 1004396186532397094) (lf 61028197523471) (lf 61028197523471)) (node (lf 138554371817700) (lf 7748569370736682729546) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 86321394720901) (lf 89620398833688) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260774) (lf 11274928168) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007206597) (lf 1044957723190165586) (lf 134705007206597) (lf 134705007206597)) (lf 1693423836756623464)) (node (node (lf 7822122132367603810436) (lf 1008913531397734458) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1384601) (lf 8265096213702441074752) (lf 1384601) (lf 1384601)) (node (lf 139103322218715) (lf 7231862348601457147924) (lf 139103322218715) (lf 139103322218715)) (lf 1958111)) (node (node (lf 88521223348365) (lf 6198808649475800924176) (lf 88521223348365) (lf 88521223348365)) (node (lf 46734412128261) (lf 127558314950719) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 7674692302657953431590) (lf 7852564549) (lf 7852564549)) (lf 3424567))) (node (node (node (lf 13221798021) (lf 3178869) (lf 13221798021) (lf 13221798021)) (node (lf 7046766629) (lf 819740899189112860) (lf 7046766629) (lf 7046766629)) (node (lf 1835217) (lf 1004423674591936554) (lf 1835217) (lf 1835217)) (lf 7584194665)) (node (node (lf 1187857) (lf 954870333855924252) (lf 1187857) (lf 1187857)) (node (lf 7583637521) (lf 1134999473396514856) (lf 7583637521) (lf 7583637521)) (node (lf 16711868629) (lf 8707601867903835865096) (lf 16711868629) (lf 16711868629)) (lf 8255266875)) (node (node (lf 13745439023113) (lf 1597518) (lf 13745439023113) (lf 13745439023113)) (node (lf 9224227824150619963546) (lf 16912449612) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 794719) (lf 9002857866071852417044) (lf 794719) (lf 794719)) (lf 17249050817)) (node (node (lf 1319067) (lf 864770298527350800) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 1004393985764278284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 8707773023381373927466) (lf 7986815079) (lf 7986815079)) (lf 3178821))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 102816082649227) (lf 1116978477548535836) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361361107) (lf 1004418178241675324) (lf 133605361361107) (lf 133605361361107)) (lf 16443662515)) (node (node (lf 936836693155233932) (lf 1008898681950502947) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12013838485) (lf 100063074959414) (lf 12013838485) (lf 12013838485)) (node (lf 67626072629275) (lf 6936714439023520940044) (lf 67626072629275) (lf 67626072629275)) (lf 68727329235005)) (node (node (lf 3959660571) (lf 13087146060) (lf 3959660571) (lf 3959660571)) (node (lf 12685107357) (lf 7516831820) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005126304) (lf 7674593222366639472676) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178773)) (node (node (lf 2214797329) (lf 6198808653873847435288) (lf 2214797329) (lf 2214797329)) (node (lf 99740291233317385788735498) (lf 1004393986301149204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044900) (lf 8560172059089269456956) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3391821)))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 105563317338136) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 1004411579561197604) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 8707773037675025088580) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403029131) (lf 89619861979152) (lf 10403029131) (lf 10403029131)) (node (lf 7315365925) (lf 9150422822457658785832) (lf 7315365925) (lf 7315365925)) (node (lf 14295916693) (lf 1099000917913403462) (lf 14295916693) (lf 14295916693)) (lf 8121147507)) (node (node (lf 1220629) (lf 954870335600754742) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 12885819456) (lf 12282290327) (lf 12282290327)) (node (lf 53332555767885) (lf 7674728317161321299980) (lf 53332555767885) (lf 53332555767885)) (lf 1007727)) (node (node (lf 33537050976269) (lf 1008926176385433690) (lf 33537050976269) (lf 33537050976269)) (node (lf 1153027620231151776) (lf 1117015860944175200) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990851) (lf 8707755005684329529380) (lf 1990851) (lf 1990851)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3260771) (lf 2483200005) (lf 2483200005)) (node (lf 6715398561535624495238) (lf 981868289167409176) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1712209) (lf 1004411579695415334) (lf 1712209) (lf 1712209)) (node (lf 16913375460) (lf 8117513259410799607882) (lf 16913375460) (lf 16913375460))) (node (node (lf 85771571798154) (lf 963859940656201752) (lf 85771571798154) (lf 85771571798154)) (node (lf 532527) (lf 92364211847208) (lf 532527) (lf 532527)) (node (lf 9003002017000365523092) (lf 1062972122370768988) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 141303956283625)) (node (node (lf 5838675991) (lf 12885426211) (lf 5838675991) (lf 5838675991)) (node (lf 16711491737) (lf 9150593972437638709312) (lf 16711491737) (lf 16711491737)) (node (lf 139103053766813) (lf 8560027921910960783380) (lf 139103053766813) (lf 139103053766813)) (lf 8658067577)) (node (node (lf 121508719730837) (lf 6862945479326081286160) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940565910645915652) (lf 1004393985495842824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443580645) (lf 8707800042780114944038) (lf 16443580645) (lf 16443580645)) (lf 3359035))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 92919941079177) (lf 105563585773596) (lf 92919941079177) (lf 92919941079177)) (node (lf 15034097808) (lf 1004406082942500914) (lf 15034097808) (lf 15034097808)) (lf 111225898279995991999184976)) (node (node (lf 44531361882121) (lf 89620667564060) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 11677859886) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136354475983060) (lf 8707628889501600137224) (lf 136354475983060) (lf 136354475983060)) (lf 16980599003)) (node (node (lf 1261025489527685128) (lf 15033983072) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738222026781) (lf 917582) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843423) (lf 9002893894868871446548) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 1269911) (lf 8265006115321614434320) (lf 1269911) (lf 1269911)) (node (lf 1035945575395639430) (lf 1004410478438940684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 8707908131370195288106) (lf 16040927463) (lf 16040927463)) (lf 3293509))) (node (node (node (lf 79790579942186610048679940) (lf 3408255) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 1008892085954936860) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206032956583854226) (lf 1062954528037240892) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 68727597867123)) (node (node (lf 1812111379) (lf 107213658914856) (lf 1812111379) (lf 1812111379)) (node (lf 1548437) (lf 9298167919530025418806) (lf 1548437) (lf 1548437)) (node (lf 9224371956933029675210) (lf 8707601870102859120652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792886373586534460)) (node (node (lf 10537361555) (lf 119859854393422) (lf 10537361555) (lf 10537361555)) (node (lf 16980123837) (lf 1135023662652096588) (lf 16980123837) (lf 16980123837)) (node (lf 942183) (lf 8117333094534983532580) (lf 942183) (lf 942183)) (lf 3375385)) (node (node (lf 6510092321) (lf 8264843990133075312664) (lf 6510092321) (lf 6510092321)) (node (lf 1053962173196812426) (lf 1004406080929234964) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136355080093924) (lf 8117477222917199183932) (lf 136355080093924) (lf 136355080093924)) (lf 3408207))))) (node (node (node (node (node (lf 286725) (lf 3162451) (lf 286725) (lf 286725)) (node (lf 10805780625) (lf 6862945483724127797272) (lf 10805780625) (lf 10805780625)) (node (lf 51132458688581) (lf 1004418175557320724) (lf 51132458688581) (lf 51132458688581)) (node (lf 136355080077480) (lf 8707809062073997606972) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 92919001391241) (lf 107214597963811) (lf 92919001391241) (lf 92919001391241)) (node (lf 892971) (lf 783718701655769128) (lf 892971) (lf 892971)) (node (lf 51132995624981) (lf 1004417079266902084) (lf 51132995624981) (lf 51132995624981)) (lf 13724936101522781798484)) (node (node (lf 5570256915) (lf 107214061273134) (lf 5570256915) (lf 5570256915)) (node (lf 12684927125) (lf 9150566947541339553850) (lf 12684927125) (lf 12684927125)) (node (lf 1810525) (lf 7674611223571009454092) (lf 1810525) (lf 1810525)) (lf 139104664527069)) (node (node (lf 12550627467) (lf 138551552344142) (lf 12550627467) (lf 12550627467)) (node (lf 516155) (lf 1117015860944044108) (lf 516155) (lf 516155)) (node (lf 1925349) (lf 7453331372673524531236) (lf 1925349) (lf 1925349)) (lf 3473693))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 15369314469) (lf 981868287690899480) (lf 15369314469) (lf 15369314469)) (node (lf 100344827939109294114947084) (lf 1004423674189283364) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 9003002007648207601732) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 89619862257680) (lf 13624369291) (lf 13624369291)) (node (lf 7449468971) (lf 7896071247040891846696) (lf 7449468971) (lf 7449468971)) (node (lf 134704470319253) (lf 1062972121162809418) (lf 134704470319253) (lf 134704470319253)) (lf 16712130803)) (node (node (lf 10182981044251920580612) (lf 864793393975787578) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1499289) (lf 1008911876090331200) (lf 1499289) (lf 1499289)) (node (lf 68725987057693) (lf 8117477196528920117260) (lf 68725987057693) (lf 68725987057693)) (lf 2105567)) (node (node (lf 85837127663781805736280084) (lf 123158389456992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 680003) (lf 122606552866852) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 8707800041680603316260) (lf 7315726437) (lf 7315726437)) (lf 3391789))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 1134990677303492632) (lf 2751782949) (lf 2751782949)) (node (lf 53331750412305) (lf 1044957720237375526) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449960495) (lf 9003002015344788996178) (lf 7449960495) (lf 7449960495))) (node (node (lf 5301723147) (lf 878297595318222876) (lf 5301723147) (lf 5301723147)) (node (lf 532521) (lf 92366493564968) (lf 532521) (lf 532521)) (node (lf 12618104422856248672278) (lf 5460866824533992112136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2040041)) (node (node (lf 10268893319) (lf 954870336271843392) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648939) (lf 639052) (lf 103916399648939) (lf 103916399648939)) (node (lf 1135030266232520916) (lf 7231970434992514236436) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658034785)) (node (node (lf 270363) (lf 9297915697060171284496) (lf 270363) (lf 270363)) (node (lf 1026937276495052932) (lf 1004418174752014344) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676901) (lf 7305757423382114566186) (lf 15906676901) (lf 15906676901)) (lf 3375425))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 11342749833) (lf 10469605404) (lf 11342749833) (lf 11342749833)) (node (lf 63228026216531) (lf 1004423675128807474) (lf 63228026216531) (lf 63228026216531)) (lf 7986896979)) (node (node (lf 88520417976457) (lf 819747495654899752) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619585683) (lf 8265006136212335362102) (lf 102816619585683) (lf 102816619585683)) (node (lf 136354475966616) (lf 8560226073697495678984) (lf 136354475966616) (lf 136354475966616)) (lf 68727732084829)) (node (node (lf 10268876937) (lf 13086867532) (lf 10268876937) (lf 10268876937)) (node (lf 4362575901) (lf 14630649946) (lf 4362575901) (lf 4362575901)) (node (lf 70925010313249) (lf 8117513229723985657876) (lf 70925010313249) (lf 70925010313249)) (lf 3318163)) (node (node (lf 1826959) (lf 9664315408) (lf 1826959) (lf 1826959)) (node (lf 58829979639883) (lf 1004423672578670604) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 9003001997752602951730) (lf 16577781927) (lf 16577781927)) (lf 3293511)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 15101075617) (lf 756688307798474776) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688525) (lf 1099000914557960212) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960523) (lf 8707908141265799938108) (lf 7449960523) (lf 7449960523))) (node (node (lf 756688309946753158) (lf 756694357259911184) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 499749) (lf 819747496393097256) (lf 499749) (lf 499749)) (node (lf 64327672045637) (lf 1062972120760156228) (lf 64327672045637) (lf 64327672045637)) (lf 16443662549)) (node (node (lf 12013707411) (lf 1008913530592428078) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675118133396) (lf 1116994970223247418) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 53332555816989) (lf 7305757406889440149516) (lf 53332555816989) (lf 53332555816989)) (lf 9445872513900345131228)) (node (node (lf 1286173) (lf 116561319690324) (lf 1286173) (lf 1286173)) (node (lf 1564859) (lf 1008923970718318670) (lf 1564859) (lf 1564859)) (node (lf 1925351) (lf 9002857874867945439268) (lf 1925351) (lf 1925351)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3473761) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 954846689524039704) (lf 56628540153895) (lf 56628540153895)) (node (lf 61028331806735) (lf 1062939679261450276) (lf 61028331806735) (lf 61028331806735)) (node (lf 8389501005) (lf 8707800060372300988486) (lf 8389501005) (lf 8389501005))) (node (node (lf 5167620109) (lf 756688304778575896) (lf 5167620109) (lf 5167620109)) (node (lf 131403384971407) (lf 9150449844055423057960) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416773) (lf 1062972121565462608) (lf 16443416773) (lf 16443416773)) (lf 66528440393833)) (node (node (lf 117108525703317) (lf 954870335869190202) (lf 117108525703317) (lf 117108525703317)) (node (lf 1581225) (lf 954868679756595264) (lf 1581225) (lf 1581225)) (node (lf 68725718491165) (lf 8707854071681992327180) (lf 68725718491165) (lf 68725718491165)) (lf 2056415)) (node (node (lf 86322065875085) (lf 1135043458626453624) (lf 86322065875085) (lf 86322065875085)) (node (lf 1728707) (lf 122608834625599) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 9003074047650059616292) (lf 7852630117) (lf 7852630117)) (lf 3309875))) (node (node (node (lf 13221601413) (lf 3441009) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 756690506821730332) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192721) (lf 1004410480452206634) (lf 62128917192721) (lf 62128917192721)) (lf 131407344877742)) (node (node (lf 11745239183) (lf 13087506460) (lf 11745239183) (lf 11745239183)) (node (lf 925761) (lf 9150593959243499175976) (lf 925761) (lf 925761)) (node (lf 16577650839) (lf 6272631650169745866760) (lf 16577650839) (lf 16577650839)) (lf 8389615707)) (node (node (lf 14429905047) (lf 1135012670153392192) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 15033172044) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135028616763703452) (lf 8117414150532183326740) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8657838145)) (node (node (lf 221199) (lf 100065222246416) (lf 221199) (lf 221199)) (node (lf 56630151012359) (lf 1099000913752653832) (lf 56630151012359) (lf 56630151012359)) (node (lf 9003074085041038983332) (lf 8707709972986590625834) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3506497))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 1044928033423917192) (lf 138548935098396) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102158438020455122562727954) (lf 1004410481660166204) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16577896691)) (node (node (lf 720655664502898824) (lf 13087604776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1466517) (lf 136351656640566) (lf 1466517) (lf 1466517)) (node (lf 67626206978123) (lf 8707529812508821061644) (lf 67626206978123) (lf 67626206978123)) (lf 70926889558077)) (node (node (lf 1269787) (lf 119859854393420) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 138555109113976) (lf 12953559227) (lf 12953559227)) (node (lf 106390194929471084095471648) (lf 8707908119275567382548) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3293449)) (node (node (lf 2214830097) (lf 79172354015248) (lf 2214830097) (lf 2214830097)) (node (lf 99739700883462732043010058) (lf 1062972117002059788) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500754985) (lf 7674728343549600366652) (lf 66527500754985) (lf 66527500754985)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3539287) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 7822239225953552613400) (lf 417827) (lf 417827)) (node (lf 44535388872717) (lf 860290893927120932) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 9002902928456405270596) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885804043) (lf 878307490117713936) (lf 2885804043) (lf 2885804043)) (node (lf 892989) (lf 7084387486198430908456) (lf 892989) (lf 892989)) (node (lf 14832804051) (lf 1004418178912763974) (lf 14832804051) (lf 14832804051)) (lf 16980549845)) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503480342) (lf 117660629778496) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 68725718605901) (lf 8707709956493916209164) (lf 68725718605901) (lf 68725718605901)) (lf 9335178535360133824700)) (node (node (lf 51129237069837) (lf 1008923977362178134) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705601568) (lf 1008922872280514644) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990891) (lf 8560172045895129923620) (lf 1990891) (lf 1990891)) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3162467) (lf 1409392645) (lf 1409392645)) (node (lf 96218610196615) (lf 8043735262827291246616) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929465358) (lf 1004400584578973734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906717924) (lf 8117504252211544850506) (lf 15906717924) (lf 15906717924))) (node (node (lf 702640716170477700) (lf 107212584878104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 117659019165736) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121510330671253) (lf 1062972121699680338) (lf 121510330671253) (lf 121510330671253)) (lf 1693423836756607080)) (node (node (lf 1237015) (lf 107214866874426) (lf 1237015) (lf 1237015)) (node (lf 2039977) (lf 9150539929242110165056) (lf 2039977) (lf 2039977)) (node (lf 123709890977949) (lf 7674584206371291693076) (lf 123709890977949) (lf 123709890977949)) (lf 1958079)) (node (node (lf 121506840682637) (lf 7084252365015470014480) (lf 121506840682637) (lf 121506840682637)) (node (lf 11953940565911115702338) (lf 1004379691844468744) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7852564517) (lf 8707709970787567370278) (lf 7852564517) (lf 7852564517)) (lf 3473719))) (node (node (node (lf 1105927) (lf 3195253) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 819740901605031964) (lf 57727112224777) (lf 57727112224777)) (node (lf 15034097808) (lf 1044957720505810986) (lf 15034097808) (lf 15034097808)) (lf 7584194641)) (node (node (lf 9346855575561) (lf 963877533110681628) (lf 9346855575561) (lf 9346855575561)) (node (lf 7583834129) (lf 100067235512366) (lf 7583834129) (lf 7583834129)) (node (lf 14430150809) (lf 6936723444023752441864) (lf 14430150809) (lf 14430150809)) (lf 8255135803)) (node (node (lf 18143619751945) (lf 14228676692) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227823600260169882) (lf 14227767374) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778331) (lf 7748515297854340235284) (lf 778331) (lf 778331)) (lf 17249018049)) (node (node (lf 1319063) (lf 7822284257551779889168) (lf 1319063) (lf 1319063)) (node (lf 126458200121538) (lf 1004400582834143244) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047274567) (lf 8707800044979138199594) (lf 7047274567) (lf 7047274567)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 837765199679471754) (lf 963856087936253980) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056162730178) (lf 1004423675799896124) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 16309182643)) (node (node (lf 936836693155233928) (lf 1008898681950724136) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 16443138213) (lf 963870383332311094) (lf 16443138213) (lf 16443138213)) (node (lf 104576584825608357357961242) (lf 7305649320498383061004) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 114852675792889672658419804)) (node (node (lf 6107144219) (lf 138551552344140) (lf 6107144219) (lf 6107144219)) (node (lf 16980091067) (lf 963886874261880908) (lf 16980091067) (lf 16980091067)) (node (lf 843877) (lf 8707610890496253411364) (lf 843877) (lf 843877)) (lf 3277077)) (node (node (lf 4362346521) (lf 702645109854011416) (lf 4362346521) (lf 4362346521)) (node (lf 128657491845314) (lf 1004396185324437524) (lf 128657491845314) (lf 128657491845314)) (node (lf 13282160193960349040680) (lf 8707746011679214305340) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3457357)))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 864774696439644184) (lf 1466531) (lf 1466531)) (node (lf 59929625468997) (lf 1004413778584485924) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 9002920942854914785348) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 954870333050617872) (lf 11476770955) (lf 11476770955)) (node (lf 7315169293) (lf 105564391079976) (lf 7315169293) (lf 7315169293)) (node (lf 121510330785989) (lf 1004417079669555274) (lf 121510330785989) (lf 121510330785989)) (lf 8121147495)) (node (node (lf 15944596496403) (lf 963877534855512118) (lf 15944596496403) (lf 15944596496403)) (node (lf 100617327796375) (lf 136352327729216) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 8117450174931155845132) (lf 68725987057749) (lf 68725987057749)) (lf 974959)) (node (node (lf 51129237020685) (lf 119859854573658) (lf 51129237020685) (lf 51129237020685)) (node (lf 1597507) (lf 1135030259722092640) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 7674755351953225105444) (lf 1990819) (lf 1990819)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 9298140881439586730008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 53331750412365) (lf 1004413778718703654) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 8707854105766852788298) (lf 1957999) (lf 1957999))) (node (node (lf 85771370446980) (lf 963877532842246168) (lf 85771370446980) (lf 85771370446980)) (node (lf 385041) (lf 981877083783921704) (lf 385041) (lf 385041)) (node (lf 1761367) (lf 1099000919389798492) (lf 1761367) (lf 1761367)) (lf 16712114409)) (node (node (lf 3691175955) (lf 12886237248) (lf 3691175955) (lf 3691175955)) (node (lf 1116998272919339160) (lf 9298167925027583557696) (lf 1116998272919339160) (lf 1116998272919339160)) (node (lf 139103322218709) (lf 8707601874500905631764) (lf 139103322218709) (lf 139103322218709)) (lf 8658067569)) (node (node (lf 121508719730829) (lf 7084306408210998558736) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681115943859833552900) (lf 1004406080123928584) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 9003001991155533185062) (lf 15638241477) (lf 15638241477)) (lf 3391803))) (node (node (node (lf 4764803079) (lf 3375481) (lf 4764803079) (lf 4764803079)) (node (lf 128104447402149) (lf 864776895462899740) (lf 128104447402149) (lf 128104447402149)) (node (lf 15034097808) (lf 1004410480989077554) (lf 15034097808) (lf 15034097808)) (lf 1990771)) (node (node (lf 5435957261) (lf 107212853608476) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 837769591349788726) (lf 12550856883) (lf 12550856883)) (node (lf 123159665344664) (lf 7231970428395444469768) (lf 123159665344664) (lf 123159665344664)) (lf 16980598971)) (node (node (lf 1261025489527668744) (lf 1335408) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 68723839311931) (lf 16912449614) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827035) (lf 8117477200926966628372) (lf 1827035) (lf 1827035)) (lf 3195139)) (node (node (lf 1269903) (lf 864770300809052176) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 1004411577950584844) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 9003074050948594499626) (lf 15638257863) (lf 15638257863)) (lf 3342661))) (node (node (node (lf 9740061023700435124228) (lf 3441023) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913991695749628042) (lf 9150593952646429409308) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8929206034056095482002) (lf 1062952873400983612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 68727597867109)) (node (node (lf 3422724115) (lf 878301994572759086) (lf 3422724115) (lf 3422724115)) (node (lf 2007229) (lf 1116992771199991862) (lf 2007229) (lf 2007229)) (node (lf 8191345281055680184474) (lf 6936723446222775697420) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067180253)) (node (node (lf 10537361547) (lf 123156241842254) (lf 10537361547) (lf 10537361547)) (node (lf 139101174472861) (lf 1008926169741606988) (lf 139101174472861) (lf 139101174472861)) (node (lf 942187) (lf 8560054952304818077732) (lf 942187) (lf 942187)) (lf 3424537)) (node (node (lf 10805813401) (lf 702645112269930520) (lf 10805813401) (lf 10805813401)) (node (lf 44535388921925) (lf 1004410478975811604) (lf 44535388921925) (lf 44535388921925)) (node (lf 1117020816129425576) (lf 8560199080687033729084) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457359))))))
set_option maxRecDepth 524288 in
private def p24151 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1a76cc25d1db13b4610d8ed0999b0ea46664ed787523b5a6d4c38f1b513ad60fd8eb49e0f082c75d40a1875a0282756c6771d593a861d68ea09cfb0e8473e4e8580de3a12692c3ad1a49398e027863c8fef17343fb453d8a7a398a736c0531cd90ad61c982b484ef087413b427b843a09ea13cc21d04f113f62af84fc87870ea41e143c187520f021fcc3ad07f10fde1d683f686430e441904357871e0d5a1a8c38f06a10d3e1c7834e8483086c12042438436090a13ec21d04f911fe1d7847e88f30ebc23c423d843608f2268c56109a139861c78e6085d3087c174427f843a09fa1eec3ab07b90f6e1d583da87af0eac1eb43d987560f621fdc3ad07f50ff61d683fc88fb0ebc23e45058abe1412280c55f0a0113fe2af84fe8a07157c28145758aba15d2777c3ab1ddd3b6e2e38ea288ef0ebc23b4ecf843a3b3a2d0c5a11db50dfe101837e8fe7013c3f9431d84360c7225dc05309753c160ac877f905a1796431877e856f08f412085e5056d1e3e3c781d29e0700fc1de4f018202382277fc7b9102b20cc40a47b590c61ed277ec20701ed3bee3428ef9877a3bde3ee885a9deb03fc7044ef384060e72778c77910b50f262e283c89ddf01dc2f483dc81a7034c068802a877b0e841de4eed8036162c0604eeb8aaa1d3c2b64ee985920b2c4ef45218e9e14840908edf0f0a3b9208dc3af02353b9e10c85e11d52004c1204ee583e20d740c4c175034d03360c480cd03d120463a385591b26118c40c881b10f621c441488110ada0724263478b8fa61e2a6c9c17b0dae118c27b4d398dbe0d4269acd391b2634d42438d948ae315542b843c780920f1a771c5610aba1372770c82d10c3218c4304edf8aaa07cc290856c8bff17842ff4ebf8b9a3afa76ecd6d1c4e122c7234e09874200fc0938ec10779046e33b811a9aab303c65c848b192111ee6aa8e09091637e208dc11b08f53b6e2c9802104810d4e1c783529db3011c03680889daf01541e445e78bce3b4276ac5610aba1382769c2e9005609d40c383549da301b412044778abe158423b45e78bce179439c42db842e0b6a6d4c6df06a534e66d48d39090634ea6d4c491091636a2711c3af08f5211e423876f904e1dba70fc3ab0bbe0f6a70bce171c3e10ac7114355871e0d52767c625015209f215cc39305713b2e6848d05050e345a684c29705063422764c5ab0bf134be326864b0b450ee61d083b89a3f3b247658d1f081234ba765cec91d96101c6904ecd8b560ef2765c40d1d9334a4693841f1a353b1e207840b1c493b162d883be8fbb209c3ee4779904e1de2761c3a10842067c73e8e991d831f7c3bdc7c50ef53afe02a80c08dc7161c2c486e28db316ec2f086d89d7b1d64107839c9d77033c07a437f86fe3ae63aa839c9d6f1d0c1cb4eb58aaa1d2c227856e9d67082c1ce4eb1874210542d883ba8ea31b643a887389d5f0eac2b083dc8453083411447ab90d21eaa07cc62b0c5a2e22079c0f903b203ca756c11b08fd0c561c483149d571db43eb4ea98b820302753c03507753a962e08ea3809a0302050c0a107f138862b0814d1c3300ac0be81e88f0b20ac36dc8710f091b6636d86d90b4534b61058229819e03da060c219045102f605e8015018108fe10d823e9a4b02841fd4d1d9a4a388468e8e189a4b349420584091a59349671c84231a49347620884091a393a8605083fc9d3f1f3c418c83310613a76025810b00553a6e067820b01dd3a6624a80ff02513a5e2d682229d2b01fc3cc876d90d61db2749c05f1d23054c0404e8f84221e5c1114e8d837e02fa745c80f10f61df2744c75d0fa93a1e38681469d0b162c2c283da9d0702dc0d781b503d13a0607480ba909721744254e7f8de61a1a3b1c76310b21a1a3f5c7eb10d21f521e2c027002a0f1273ec5b5007e12541df4e7b891a04040944e7983e6074c2b6878d10f620a273bc1291ceb1e6c3bbc84d0eed1ae635c86bd0e7139ce09e86a102ba1ad4738c78110662192734c61d0b46009c13e4091871204ec35183170d6a1ec443d885e811f0244009808e8013100c00446c38bfa1aee35d86c30e7104361d6810c863b1784131831d00ea0902086c62501520fea085c10d021607a23fbc5bf0b8a36b23d0c7f70f4135f61c982b68e330a2c6be47178e2e1c8c38c40098012000c73447e7904e1f9a3f0c8690fd51d763ae87e08fef21a442147878f0e1fb642987f689770ea425d47e38fc61fb2405c763101539be0048001108b175c1e947618ec221123d6c7630f591f8e3b087e29cdb0ea425883c29cd70ea42e683c49cd3182c1f847a390d61e8a25dc5c909751fce1d485bf078912ee25d83c685670e4c15947678ece1fca733c3a9078d399643487a08c7b0ea41e246398bb217e20a6c14b029a00aa0a3c63d0b0e18e20a2c147028a00aa1cec38d0739398e36e81830a0139861b882030739397e3de887b10d9397604180850055396e14982910502342272cc3ad0752396470084231bd93966208840b1bed394e4b7846312d91ca6394872303020d4a4a2ce531289395e32b865b1c1d395672b8e55169e113c4f24e5796a22da422689ea9cab112c2208b5a9ca7241c16189749ca31ca43938ceb80e201d40f44ccd809e0f22663ce51198e00bc0198cea998f39446668039198d39460188037007a3322727c1fd072d) (q (ReplayFast.packedGroup 6 0x1c941ce836f1e653ea6197864d013e0874067820b1f520e743918725057216847d58d2d008601b4768802b0b1e09f40c282e306a53eae1058fa9073a1d5c7c38af1887a2bc27d4c32f0c9a027c067836f1e663e9e13e858f1f4b09045b7c013017d2bc65b781f90ae220b43da8fa115e13a7604f821d1d392bf60488afc9f4711145364f0b9e163baa326c32f0c993e8609d86a3062d3e7e14c829319f52e166d682911a6103e607c8b9f0c5e2e12560cb8505962b027aac21d04ea3d541a94f9d95d617cc0484f9b829e1342500c50d14013e660fc815c9f2f1a843594f9582763e227c9c58f04f9046668f886b1c36108c71f4115823204540f4464d8c9a1d6422a8f0688e311c40c581e9026e0572238cecf04fa008c05280cd08e214127c8c62d14593e36317862b14512c1652282cb142128ae5c58b0514562e3431586d106c607e475b464d8416033c74d864d073a0dbc19883231f1a0ae40368ed10b1e09f400a808c9f1f0b2c5284f8d819e0ab47998f8b802a00740464f898e8e1dfe0fc877e8c9b35f4159864d065e0c8c7684f8786fa3ae215bc323056e3e16009801d017d0e3e1c7818103d13e0e0c083549f031d2c31586cf0a1a1bea7b5c1431ed53d9e04f8b938c3a09ea4f3c43f089a279a5a9cb53171610fc5c94b5388962d4a303cf670351181630285850c0d3dfe02180b69d07155409e8e830ae13df602e82329ef7188c13e4f7988b215d27bbc6cf0df52e1e0ae87810f7129fe31483f494eb29d453f852f170d29d6293852314e93dd67758ea70df13dce18a8f718f761c8275bc7411d6d3dbe06982b89edb0ebc1d684fe88e311c40a84f6b8d4a0c52401c79110053da63ac8574960f1b443678b069ecf1e243e043f582ea1b441fa81a89ecb16ac1dd4f6382ee13da7b0c76110713d0e7a183f29ebf1d843eb4f5d809e0f227adc06900553d667538eea9eaf077c07b43c380920f0a7aac1130055030e0618768834b04840d24f53903620aa7a8cf2d07793c663a98f18847708ec173802a816702cc05a8e209e9f04740ac4f3b82ea3cea7a6c07902b905fe0be817f00553d2e0c281e89e770d9479d4eb984163ae23fec81b0ff93d261f08649086d3d1e2fc8f458ec21e627a1c7670f253d0636e85350e293cfe0ba835d03513cf60ba8f3b8da20d12683c2911a0d3ce640088409e6f20fc40984c88eff15c43bf815c9e6b013c1e14f3385660ae4325827c9e6306a436d882b0ad53cbe1118f2d8f3e1f7a795c6d707c213e2766c3971d9a0572794c0cb08713c9e37085049e4b04840ac4f23810e081c0774f218c521cfc29781770d9e0f8437d8f1309f121de36d878e87eb1bec1e7c78b10ed073e0bd84f882e704dc0f441718e8207cc293856f105621643fa86db10521fec057862f1e3e10a40d481ad084e1bf438e86cd0d9e1b2c0e7817102e6125434288550fc220dc3ad83f5079e10e278fc7410a4618bc75bceb70add3c762f0823e9e3705b40474f19840a150c2ba4f1782ee146c78ac6cf09f13c4e3e288749e2307fc09781c29e1f1e0c4114f0d8f9e20c42b847cd819e35f23d4c7a90f993c2e3c281a89dd306a43c2856e9da71e240d44ecd8f021f3a763c1770d9e118c27b4ec590161f6a761c6cf09ed3ade37d8ea790b220aa74cc43d0add3a5e3ee87929d071da4414406980d201ac0f44e798eca1e4a734c1d31081393e2da8efa9b2721342c14d098f8620d2441c21f1da522062da8e8e90ff012c741487d8aaa39e215bc21b056d204635088108bcf086c2f3487b852a34222b6c7470ad921e610e8e6890e30b1c77440cd8abe0332437c5571b2521ae2088ec690d300d476646d984361b62431c3851d6d21761d08ec490a70e847534845807e3b0a419c3a31089209e1088e96904300fc74c43f5874a0fd22b7c5550add0f461d183d087ab0e8c1ea431787120c5a119c213046508c6109823087e30e941f842238422088a16ec21705b91f4e1c28e4e872f0e141cb43bb87420eea1dbc3a1076d0efe1d083be88db0e9c23643d387460f4a235c3a708d513e62ab84f8886f156c21b47918fa61e423e8c7d30fa11f0e3e987c28f771f4c3dd47838fa61e0a0e9c83303a51e2641987888ff320cc3fc4801906620023e2c83310411e06419878080231f14008479f8f8a1e7a3b9c7c50ee51dc63e287708ecb209c3b2485190a621423ffc8530ffd1ea642987a89027218c409485990e221ba40dc87110351fd643887f48f7f21c43df47a790e21e9a41ec87b10791da643d8768903321ec40c480f90f6203a3fdc87b0ff51ef643d87bc8f6321ec3d8484d909a2162412c84d10491fbe42e87ee900b21ac402483790d220da3adc8690eb5201e43488068e43220c390484990fa1c82420c8810e4120fe43f8720907b21e43904615909218522c1c83d0b0520ee41d8582907320e42c14837906e160a3cac8410b051e4e41f858283a71e4c0e947918f2a074a3c6c79103a51da63c681d280231da400847658eca00423afc75f00211d6e3ad80109e13014c25b8e66868b0e1c1a244f78aae13da262c5590989131e2ac84c689931564264443b8ab610ea21cc55b08710fbe1d283ee87e70e941f9446f874e11ba775c5550ad915a62aa85688ad715542b543c987520f22773c1fd1dd5097e12f8ee69a730e3c69c43c78752) (ReplayFast.packedGroup 6 0x3e60d981711f0e11c407c41b3866206cc0b8832f08e20c7456644718416033c326809f1f560cbc456431d9f0e1934105833302e206cc067809f1f5608ac197827101560e345ce8b9f14820c8c57d8fa10f661e9c2d0836f073a1c9c18e81470c0e0db42388a7c8c0f0a8412a8e0e8b43027c13880ab04fa2c2c303836304aa0a82214cd8d04a6338a0d9c3310416033c326809f1f560cbc19181b3115e3af20d9c171065e0ccc0d982cb159d06ce10580cf0c9a027c7d5832f03661c7c39f832302e208ac0558f87071a1fd41ce87270d6e23d447b8a931f421ee43d987890ff21efc42c85a11a5a10f40a388e7063a27d412085850ba23a8c4ff8af9005a02d45608a4d0a5e0db437d84290dfa363470786cb0d9a16ac41b888093ff05bc0c0818b149a2b2c0f6836d0a3606a24fac727002601d41c780be91cf09c413e8a990b1e1b441b18241068a05bc72845a18b42027c10e804300da3b4457c802b0b1e061413e46b78c9a082c04f80cf1f5606cc38f873f064605c41158f9c863b033c105831d071e1ada303c58f0b0e187430347f58416033c326809f1f560cbc3fa48af86f60dbc7d3473b8f7e212238fc1b302e2082c19980cf0c9a027c7d5822b065e3e1c191871f04fa0dbc75e839d17422b4439d85f315f91c7e0b8820b0666033c326809f1f560cbc7c3858f0b0e18741208ed11d4617fc00980bf06f63af45d08ad10be61c7a0d9c1710416033c326809f1f560cbc7c381b3148622b675e87f586f60dbc1918fa688e302d40c08af883670b2c39f8171065e09c41998a11141a3af41ac837b06de0c8c4fa8a07140a0e1c3688f3d0d46282c3df855b08e105c61058333019e193404f8fab065e02ac7c3817106620c8c0d9818f03e61fd45098a0f115e22b43a0852713fe05f4503836f0d6e0db44738013005a013402782411412051c6fb85d108963c7c7078d8d0b561b2c36688270f3e1e524ffc62914111fd6198833302e23e1c3fa89ff0c563e4250dc2d90cf60c3a4ffc331066605c47c38f8d148d1fd60d981f3031e0c8c198820b066605c4067864d013e3eac19780ab1f0e0b2c5228a470e8e149c0be8a1b06de1adc1b688e7008601340a3871f04aa363235bc5e11f49181e7688ea30bfe1c7a0d9c3230662082c1998171019e193404f8fab065e3e1c35b81b3073a0dec3fa41b38736181c105838d03661fd616589fe83671c9c391809f019e02d40a38af91f5a060c0c081b304fa2c142c38ea30bfe3e3438f85f3143628f41b1850d1c191c7e67482531b591ade191833104160ccc0b880cf0c9a027c7d5832f1f0e0e345098a0f13ea02d41bd8a09028e0e74291862915f206040d98a0706c63832303c2cb148d11c6320884887eb05d41b2860682fb0d941fa417182fa2bc40fc864d065e09c405587f502e228ac1b6847105961ada0b8c7f50e3e05f457881f90ac6082c067864d013e3eac1978f8706de0c8c53a817114573e3c54041718e82027c055836d11ce004c0168043009a013c12081471a5a36346fb85e11c1e338c21e82110b720e8412b81711589239e2d0820b073a0874067838d15f205bc0c281a900561b6c036882b1d3234b23fac71f02fa2bc40fc81530416033c326809f1f560cbc7c3838d016a0dec0a3839d06461c8c3938af91f5a060c0c081b31a5a2c1c13e843d0b0e3a8c3fa8a2b11cb14345c047f58a463c7c1478daa8e3f05f4578862b0c5e2e2a303c6071e791ade5408b0f0a4e3cf40ba860688e31d0454e8a5115a6149c31583f482fb05f4578874103f2082c067864d013e3eac115832f04e202ac191871f0d6e0dbc238471f83f204ec7d087b910621e042b8815d087a01e469646b78e821adc5448a8d14922a54291836514fd1ade35b87f50e3e295c1b28ae08e3f17cc38f47f595be0d9452a471f8e82148c22586291dd620b4417886110a22a4435a46b78d6e17cc38f8a5514a6148c22586290da23ada38fc7410a4e3bac4168829105621843de88590d6a3cf438d8adf0c521bea35bc74114ae2b842938f3d1a123baa238c20b073a1c9c39180cf0c9a027c7d5832f064605f4578874103f208ac0558f87071a2bd40098043009a09040a38d2d0b1e17442f0843d0ae220b43da8fa108e2295c54a8af306da18bc707825919c511c60fc87410ae220bc428882b0fea1b6c41688610bca158c23888e7151a2924472862d0a460db40d684291b1a383c6718f1f024221a42dc86cb0d9a3a5a238c1530be61adc35a8a8f0e3e15442a6865d08e21bcc1298d8a95eb193404f817d017d2a3e35b86b5151e2a4638f865c951f1bcc3788e0a82fb2bc43a081f90416033c326809f1f5608ac197821d01560e3405a837b073a0c8c39187270b423eb4696843d0ae220b4414882b0f6a218440c87f51f422bd457c816f02fa060c0c081af04fa161c2cb8ea305d20c3c33d86b70be62a445448a8d151e14347954af98b421c9c3918e5103d209047aa8f9295eb1c9c3918af30c5e148c21383df15ea0f8457c81830a0a394408a802a95e3082c067864d013e3eac115832f1f0e0e345d18fa9016a0dec1ce832306661c8c3938fad15e11eee2b88fa10f7620d27d6c5a1043a01b4768802b0b1e05f413e8f5503d12bc65788d2c97473e1c3a5874706662e8a7d4c20b019e193404f8fab04560c8c7d44fab8572))) (q (ReplayFast.packedGroup 6 0x27dc091863d0e5e1c9c2ae855f0a92151c51c8a27144a118c65a84770ce60e043884a398aba157c2a3854919821cbc3938a31191a28cc652841117d206fc50887109467157c1fc83f7002a161c7334a31884610246524a29887e11145144a239446112c51840c9818e03243ad49f793ee048c2af8a33147e1c1c6618e6d095a32347378a37091232d2519cfaf194a27dc09184ad0c7a39bc51d8463196927de2af8faf194a27dc51f8a3307c228b24fbcc0b1f5e3294091855f0e0e1c3466189f714723d746468495146e28ee51283e1145d28e66618123090212a424b8c8d196a00fc2da81010cc63f124fcc4811986048c4fc89fb895232324fcc5610abe00fc2da8e7d0fbe1f6c3bd884d024e1a1c07d81010cbe11fc65a49f798f2302c0ed81e10abe2fa40e0819d13ee27ec1f089f88247048c65d855d0abe28ec4fe81db03c228e418281c494730bfc091c1231816330c65d855d0abe28ec4fe813305fa39bc63c8cb50dea121451c4123998632ec2ae855f147627f40c781db03c2047424981c505d60bec1bd8c69185203fc332803d0b6e048c3ba87770ef21eac3cd885b05b6088c3428311048a2bd27e5c55d0ac21ab42724fc98ac2157c7dc4fc788420efa62bc55d0ac2139251dccbb0e5e1c9c51d8fc718ae1c4a7e3c6e505d61c2417e82fb18d2330c6058c2901fe199424985b7007a3f160938a439de21a1a51dc72f0e4e1c5417f870e93fb27f45218a3b0a4e28fa521c50f0a36290a62bc55d0ac21a5c34884e096b3157c050810d1f5e2fa462b828d19812d2e76081248c7b18f42b08b4a8c7b18f42b08b588c7b18f465285610abe0f845b1463d8abe0fdc1fc84230b0e005431e8c8c9f8712ec64644238abe02847d78be9084633027e0c4950916330c7d48cb49f7b0f641eb80130b0a18f2088c11108fd2f5e2b0855f01f6040407f8be517ae19dc23f4fb18e0e151a737c5610abe3ef231ccbe91f622f6c2d58639008239bc5e946398c722fa27dbc481092a122c5f88be51f5319cc23b46399f6e3ec45ed85ab0aba15840ed81e10abe39bc5e982230f3a1e643ee876107760ef431c84810d5a3ebc2708fa902d22f9c7dfc1c10a913ede7d88bdb0b5639bc7db4fbd822211e2737c30106060bb45e88bf117ae00fc24a866501fe0ef43ea87df0fb61eac3bd8e6e9f772f945eb8fb9875e3ab27d8cfb105f63ede12a8bd29f6706f42a54fb19f6616ac7dc8fb71f613ee67d985ab07763ede3ef879f05f6088c5e94fb597be3bbc5ea4fb3808200fc5e9830717a13ec67d78fa917ce3eb424084ad077a00fc5e84faf8abe186e30d83f69f5b15742af870d0a8d3eae03783d88c7316ac2b089ff17be3bbc31c8bd49f53101c2108be09f471d0437e466b8cd61b4416e4ee18aaa147c340856d1dc21aca534c3771b5128067d18a6893fb27ec50089fc9ebf3d7c2fb4acf822a2b3a7d3c25914e13e9603382309ee708c411986470d463dca587c095081e2c3a7cec46d001a0f527c8c4610a0e3e427cdc19d1cf53e4e36e84fc9f2313f4275840f16f13e3e30e863a9f1b187431b4f7d8c4a0ff27bac57308a93da600583d29eab151c0c185509ea3060c2824f47868209f2787c25714a53bfe12b88269deb175c02f83d297472e8c0ce885b0ef239ea762c31904811e8e2ec8f7c8ebf1e8c3af480d901a3a663bd8126814f029c05483548d571aac7cd4e7f9d8a0efa73ac7a30f3139be42682dd104239461b28686812f025c3594e23907a217c35a4b0d8b6e199411182db0f561e5a584c1090cda11ba52dca411081025e3e8886680c32c24586850f14b50046109809700c20042705c7dd1cf934260118017017533a601180be974712343318e7e970301fc5c0823097433c3c0ae4b81858a17da587c4eb07e52c2e2eb805f0bee01fc22483d2960f175c3f1c65b0bed002621580090fc639ba582c8430bed2bf615f82cd15b52be62eb85f693e310ac4f84af58d5a0cfa578c101024d29fe53f8222837306e405f4ae18d5a1a1256fc035077a3aac03f4ad180822a32567c49b1c451f9e0a98e088fcb1f9c3c947638ec61f92565c58f0c652b1609e8f97158339c40ac4a9d8c36349254cc5c30e0e1a62549c4951de92a3e0208a8f04452a4602f8080951f1e643b089fe951b3d441114a898fba0ef2540c7610bed29fe3ce87dd077529d603f82d10bed29c632a85f694ab20544204a538066209a528c0130c79293630983f09493005c7334a4789d629c2522c5ad1e8e209a520c55b0196074a504c0ff1411279e4f38b5b088627a251ec5e900ee090a515c61b1d4113ee27d8ea0942317245084a1389520f22506c04f1419284625a8ccc941b16ec31e4a0b80aa17347334a09824e39d44134a078bae017c1ea4a05824e39d411149ff8bae3b224fac84d0f3523de024863c91eb199434248e79dfe13221c8c391072601b411e48af870e1b4441e48ad8f621f1a440c21d04360ad23fac46307c2144471e47bf8da21bea39fc0ad03de06a234ac68b0d2a34ba38fc2390b451b8640585828d9b1a8409e84c88d6f017401a80811d560ee2326c18b0dc21402303c7411ee916861078f6888e31a940a18316863b0ae479987251cc10ade1b682731e7903e6105838d019e193407c8d7d05661c941ce837b065e0ada0d9c527035105c609e86a1098d) (q (ReplayFast.packedGroup 6 0x198c3428005198613dc028811d08c20ec40a986ad1daa12f42ae86630b6a0efc3ed884d0fbe1dec404c55f0f1b39ec34386f1831e28e2028ccc309ee198c02885b5077e1f6c426800502a6302c3c686ad0d0e1bc43f78cba8f1b330c27b866300a216d41df87db109a1a0c3788c0b0dca32ec2ae855f095a151a378c4eb0de219ae51f8ca489ef014466185b5077e1f6c42687d50f561f7c0028bb50ac2154c2af8cb5075e3ab46348011093a302a008c6650ef616d41d0882101fe1a1c34281ed02ee19ac16e82db0a3613dc1b2813b103a208c3da87c30f223e840088f3c80a3330c2da83bf0fb621343ef877b0faa1eac1d08005176a15842af8051196a0ebc7568c69042e19944048cbb093a302c41080ff0d0a07b40ca82db0192149c34340c98aba15842a9855f17322e440a181710192204c3c6480999861f6c42687df0ef616d440486e5092e15842af83af1d5a31a42ae8e6f0a96302c0c788209013330c2b0855f075e3ab463486650d0d1fbe2568ed4824b04f40fc87411e0a3baa028ccc30b6a0efc33187db109a00140a9855d0ac227ea002cb59194a01443058f01191a10240928cbb1e2232d4275848300061fbc661866308de003c00283f30fd621723f7cf11196a049465d8b59194a13ac7808c8d090601440018b0918d22bc417c8c0a80071024305880910161fbc3ed83f300062172578cf01191a049465d8f11196a120c5ac8ca500a2102401f810115e13c460928cbb00a22d646528f01191a10242b0855f075e3ab4634849d181600fc24880ff15e33a6442e449d893a39ba092cf110fbe1dec7808c8d1f66302c01f812509022bc27d9c4ad02493ec60378eae9e23049424080511e0232345ac8ca50812217401f84ad1815289602e875a8c7b12542448a25181504960288b59194a3c0464684090c4e18f439787270aba157c2a38549031e3c445f481bb037e302c388803f1f823ea442e8b79196a1f7c234877b02493c4614c80509e030144313880d1e023c447d5829917d13eae39787270aba157c2a38549037e1c42788cf011de232d44068cc300a2189c5ac8ca50e5e1c9c2af8cbb0e1e12145cac4eb0de22e52780cef1196a20346618b59194a0144313872f0e4e157c2548cbb0e1e103427586f117053bc624c855f0ac23afe23c8477148f1624524480d895e15e63608ee2825715847d54051825601442bc84af191915e6028812b09022d64652849b096612ac65a8c0b1976040401f840709d6291c1df8579101a11ba523c12b00a2126c65a84b3181600fc08084811d31048e2758b4c80a304ac0288cbb095a014465d812b092e330c60580511976048c64685b5025612047808cb4824712a4095405180a22fa46608123191a21162e28e628247141c0958b59194a048c1d884070262323466184810ac2157c60584bd007e39f41d78ead0fbe31a43bd80ff024d04ae0288be9198215842af812b196a0ebc7568e6f08f211dc7d48c691816005c07d865f0b12330c2528cbb0926399c64685b51c1112962ae855f1eba3afc2a38549191a1b940c785b50d0e3bc4410412b80a22fa4660855d0abe291c6618663094a32ec7ae85470a923234372818f037616d42448c0b007e290c09544a5948e330c6608b59194a157c2758485108a17142524a47998229ac5238cba94d715742af8fb0948f33042e18b59194a13ac422848709063f0c605484580a22fa45ac8ca50abe398c252cb79080e3232028ccc116b232942af8051094a32ec2078845191a291c7d48cb509d6120c5bc4a47948e126c65a4a47894a12cc65d8b59194a13ac09180ab03c23c442af8c0b13ef067c5354845895e12942e18b59194a32ec20780ab0ac2076c0f0855f1cce12ec00b8c0b038611e40cf8a471969129638384ab1cd50f06383855d0abe12e42a340519982330c2528cbb078221147378cb51e1232342448b59194a014461485b7007227dc63c4f098b8a3c2263cc40b077d27de2db8e6f196a198c2ae855f0fb62134343829b0dca3ecc63c40519cde32d43318b59194a048c2ae855f00a20f24646840b007616d424483bf0fb6213434386e5025a152a422c4ad07833f1460583c1108a27da7e2c0ab1f2315740ed81e10abe15247d681c09d7f15842af8481092a12346468cb50792005c23c4af1892e2bc465a43c196b232942058c8d0b8a12a41e048458aba157c0c7819d0a9a1c3463c44a5908a00dc01d8c0b094a3232422ccc3024621142528ebf196a04c47374ebf824604c45ac8ca5198632342478ebe894b2d6466184a5196a12c42428ca51d7f1cbc7c844a5894a39ba422cc0b108a323475f829118512116249819f16b2329420788451cfa31a43ef8fc90ef632d408081249d7f048c19a8ebe9efb15842af83f907ee008c2cb847e9d333a643ef4e6b8aba157c2a34b4b8abe02a47be4af58e16152a51fcfaf198128ee2ae855f14731b942a64a2d8986130421984311cd128967378cb493ef120425684a9092e12ac6058c8d196a330c01f8e7d02022d2a091c55f024615744fb86e50a9a063c2a384810ac212b425484970956302c6468cb5198600fc2da81010cc604943bc885b13f72b8427249f980aa39aa4fbc12313ee330451289f9146227ea4fcca2513ee048c3978727145a27e4255871093f3048c5128a2d0e1612b44fc8c0a944b) (ReplayFast.packedGroup 6 0xe942b0855f086605045b1848f0b5200ec7e387d5079a04143ad4141981e30245ff848f081e157c23084bd16f104160a0848f0b5200ec7e387db104a21345d285610aa6157c60383af1d5a2fe408281970d421a120cbc4c7102e204c3c8883f0336159c2984123820e123c2d4803b1f8e1f6c42687d50eba0e945d285610aa6157c27584ef180e0ebc7568bf9042e199447a86af0d6220dc30783e71082205409184c5098e01941e941238aba15845c7850f14ed041e2b085d90bae2fd47778c008207103c2af8ef10246301a078c5611f79035e3058c0c80b7126475f400f801e00e625884f6801f00e45848005093a11a41d085ab00761084007805b194232a42418663077e1f5406388370422085c60f82f518c5031e2b085d90bae30fc7778c9280b7108401d80050b560e8424e85610aa602540788bb31972016c2478869018e1f543ef87d70eba39943f087710ee61d841f983f101b213bc12c80d7192e3bbc62185d900ba1e8c11886b70bf217dc351864302761ac427840d78bae017c21880d707a903c6210803b09062c3c3f583be80b700142d5849d0aba158465c8bc7091e059c09583bf192e1f5c3b084e502ca1ab4621824f13fd003e01c8b0908d2108401d80050b560e8424e857b001e328465c80950c1e184424783bf0faa1f6c426805b178e04ac64b80f100ce059462140f1893a04ac64b875d1942025465c85810afe15ec3ad83d5106605041f3880a80b7127406d805a81af17e404086af0d6229540b8405b8842123c063803b0b560efc3ef877301b21f5c3b08bb30aa602c40d1819718ea0c1c6128257144e2b7c35786b100b639a2063c5ab00b2035c56f825706023092007c57f00722c242348421007600142d5855309060efc3ea87df100e1dcc2358bb119521fc45e280c708de003c0068103020e27ec32280f101b210ec06b8adf04ae0c0460f443b900610da06cc4210076066c06c80b081e302ac0f381db087a037407889e4818f2ec4210803b0b56120c1df87d70ec21f54732875d0af615842a986d309da031c77a8c931dde30fc02e82510f4608c435b85f915be17dc351864302761ac406b80d91cd1031e5d884210aa61e0c32284ed0da6108401d85ab09060efc3ed884d0fbe1dcc3ea88070eba15fc28686830d5e1ac441e884110522004063843b0aca130c5bb40c78396031c5b885708acb20040e98565086d1fc6584846b195200e423480050afe1fc23c1c55d169d1c863c1872096ef15fc2bd8f9c96e3108401d850f16e11fc6210803b0b56120c1df87db109a1fc25b8c4470161289e2d582570bf1202e2ae855f00f2059c34286af16fe289c7c4815b08561df440784c88fe31a140b38fca88d72c2401c846908422e42234c55d0ac2321423586ad08d11d9e2b085d90bae1bb661d8eef190511ae648849d1912121433180050b522eb42a98b7118360844235857b0d0a215c3b082550bf111ae24284eb0cc616a41d28b0f0fe21d9c426880b0f261a0c235846f0ba617542eb86e70dda050479b4b718b522dc417a8c5e96e31214331881d100e215434244f189e213bc7344165808a0594570c26112d301b404641118ac2312c7778c9c80a715842af8110807300e424e8cb28073328c5848039000a32fc02984b11916102c2d48481077e1f6c426866315c21a4e2ae856108d305a427243c98aba2b7c02bc0d508b5014e01d84b1191500e6029803b005e00e46458bc9184e17341e34053997e39bc6598663000a16a4651809500ae30a40298c8b0912102c2b0855f16ee2de45b883bf08d20f9c34987d480a7014c1e44057812a0e9465f8005197a10447378cb30b5215842af8e6d17d2322c5e4848910a62ddc5bc896900ae1f5227bc16909ed30a61088217184e0bd46334c0b8ac217642eb8c451dde3262584cb090af1015e234875b00ae326402f8be91791015e02b856107b11a4e3f083a507e21d6c41b8057079a1a4a5f4c55d0ac22f2e0b384de961312cc584829517f92c26184829117e520762758b088d2717447578c9880a31c247c7400580a22074002855d0ac2054c34984e49463157c05049fb8abe2dca335c55d0abe1c1c2a6463d942215740ed81e10abe12ec7df44a58e16151a211c0670bb60f4a028c55d0ac2157c66180510cd6323421185b5146232946608407081632ec5f489fb0c7a15242a3818f03761b94605803f148632d41d78ead08ee31a432f84a49487198c5218e7a93f719ac6468051084632942038cbb198616d400281530aba15842408497196a198c4fd866b191a30a45e58cc3006a12042da8ef8985319ac6468051084632941ff8cad0aba102c5f48bb581d2115a4fbc4a91f5519ae3358af1195919ae02889f717d2101420e866a93ef01442af80a1194a10045ac8cba80a3014464689f716b232ec40e8499196a157c0508ca5172313ac51f4b59809e12a41e48faa95e3157422a4a3f8abe2d324fbc051191a27dc6528a33095232ec5f481db03c212c460581c3033e299a4fbcbe900a23234002815303b607842af8a3f197613dc24c84b1196a302c0e184eb13ed28fe0288c8d000a054c2ae85610952137a24fc5610abe127c23c8477003e1644757481d800a054c27bc55d0ac2137a028ccc300a2120431e405180a200fc0208c0b060230a2028ccc30b6a0efc3ed884d09ee)))) (q (q (ReplayFast.packedGroup 6 0x15f42e88c3d0af611a4253831705e2318218bc03f077a1f5440387ab0aba158407f8e0905b6054c0aa831709c21ee424d881509721324236457b86220c6463080ff05b5099e61e816d04ce011c4b444f18a6200fc27881230bae17642ea85d30aee15f42e885611df61ac42bd83d7187915ee01f83bd0fb621343438efb0aca15842a98eef0af620fc3da85ef05da31822f7c03f077a1f543d580ff05b63e84704457b8ac23bbc374856785f631c22b2c561175e3bbc5d444f18aee15f427845318bae17642bb857d0bd601840838123093a11ac02084b902221224278cefb077a17bc79744ef93ea088a276c72f0e4e15742af82fd02661c4c4fe44c5987a09840368ec4898706ec2a444bb98c23bbc61b44b98ac2310c7778c96896b15841eb44a78ac22f0c7778bbc894b15847da446984c23b421e0ce650ed50be617781068247158409140c7820e018400780050abe11a40638c2517a628ac25d83c1183e306c61385ab080e120c1db87d5100e207417c8c148947027c13d43d9820e003c1ec8be688d71b04235449f8ee21fa2063c107018e170c25d828f050231bc0288c4e818f127c3568107001e00142af86391456095402085ad04461e743cc87dd0ec20eec2fc80c70782101c605449f820e11ae2ae856109661372234c4a71cdd0c3631c8bdc820f01845f9830d181a041c2e18f8d05022fda083caf1181e11a42af800f17a20c346068a2b18060e94002806117e616b41088107180a11ac5ff85c5093e20e43b084a18b5a09543f1449f861a3034304863688d7157c5158c030b5a01041ff83bb0fbe1e7c218c255044510462af8ea0861b01841498bf280c30c0c2188411009a0184002872f03c211ac60685c71db60bec176833504ce0cdc1a98bb9061a284c5ff430d97f2085c2af80a118060e9460784690b52041c397855d0ac21ccc2708481092e21a433c87d5061a20dc3098bf688d710c4313849f08d62ffa24fc41113ee0182235c4310822157c60780a11806182c1d28469000a16a40838409093e19544b9846a893f10c42088c0f08d200142d4855f0142300c30583a5020e19544b98f610be911ae41d879310961f743188681076d11a62b0855f0cc619946038fb917f111960dd855d0abe12b42a4443180c210440dd855d0abe10c42a4443b83ce076c07b443988562d72218c4ad00c1108e388854c8823003c1808bd082cf059c3f743d98c723c245ee4061801e076c0f0830117a201340308309038a2ff405f809f05062fda030c2fb001e0c046078bd1009a302439781db03c207145fe80bf013e2fdc1aa82ed17f21cbc393855d03b607842af83590dea0d0c0e2871300c1068e24d8fa8801f003c7d781a307b2003c5a5828d17ed0fce2508fa887b3068c148800f06022d2c1468c128347003c0028c0d034616ac1f98c8e834700140078c0d052230c47be8cb7169631640d1855f07ee18241f98c8f00760f643ea83bd091208ca1ecc21507b10fce2588a32834715842ec85d703450f661d388370cda198c63582f91989020622a8c86801f003c04083cd895a13da186c73503ce187413c887904720ae2183c455193d0bd6215842284670c3466241c38bb2017412882308347326c7778c48833706f42ae855f09722bd20cbc6a31079050630e827c827f128c73741238bb2175c06ccc111dde3072040cc0301b20202082c55d0ac205b427240d995e20362081c4a91f2103762ae855f096a129431e40d9980a1014058c42b168d0206600808117fe02c460685c501af158452883d881630a7c4fc8bf28103003c60180810ac230047778bf504260e940028107015615740ed81e10abe16ac01d840b01b20eec3ee8fc5181a182c06b87930dca197c2a584770382301c23280b081b3001460085ab0ac23bbc5fa8481049e04ac5dc805d15be0f2406e8c0481af1f64425840b0b56182c32a86308163300c002856118023bbc5fa8213020e102c01d85ab077e1f741d287930fb2212c3eb87610caa18c42fa867d05fe303a040cc01012a141c05580050aba076c0f0855f01ae063c0e0835901b22ffc2d5803b081602042408545077e2dfc5b98b830faa1f7c3f0877307e602c43058611088e07ec75b40819802076c0f080ab01ae070406c8bff000a02040958bb88103102c01d85ab0ac230047778bf5042602541d28107174a154c128805d01020eec60787d50fae3ea473287e10eb61d84603823307e604fc08485f90bee18443a28f7281b315847778bf5042602541d28005020e15742af849f180e12a42a38fad0e16303460785a70c1610443318f4281af00142b08c011dde2fd404a8107174a15742a9855f02562ee401780d917fe102c04085ab0776303c3ea84ab0fc2152c1f9870701ad03662ae855f09521522040c5a900ba0944017809507761f543ef87d71cca1f843b88761046608c41f983ef00fe17e42fb86a30196190c30880dd0d623ce421c400f815600142b081db03c2154c584800f1812300c5d281c3181e0e9404a840f0b52040c5ff803b091e3f1c3ea87df0fae39943f087710ee61d84083812307e616043078611020a3004777812b17ea2ee402e80d904a21d6c7648081046604fc35786b10e420562082cc0f18122ffc24785a900763f1c3ea87e1081e025405581db03c2070c09183f30c22183c2c0857f07de) (q (ReplayFast.packedGroup 6 0x312c32f8efa81b315842af810101fe310c7dc8c36819300fc02080611821016e24080d9019200f42d6805b008a15742b08111032a05945e0419589023ea401e85ad0aba15842458bc702cb095c27886c10f3a13843b78e928223120406c80dd8aba1584360816d09c10366064803d00b6120402280390ac2157c06c8c3b1922123464483af1d5a11e423b8c5f01f6008c2c8865f0b2e0ff464280dd178211a418882551619036606485ad0442084402d8481023a01141d180390aba15842af84950922355465f8c4b075e3ab423c847718da03ec011801f0b22197c2cb83fd1952036416d8311048209142bb8a8e81bb16b410883a300be13c43cb875d0eb620dc1f58ef481b31eb42c1860b198a3eb418740c980b6032406c80dd1836125461940dd890204742ae85610abe044424a8d5501ba312a088c4810aba15842af8c3b1912037612d847908ee007c2c8863081b303242408fa901af0c0c61240c980b6122c2468c1b0606324202dc04500b61734240858908ee172406c85c51f560f0c06e405b89020f1c24080450ac2157c02d80d7199a032406ec111178e123406e8bce822304746638481022230942468579186504462d6825702222a443b6879909e1044612b85ad090200e40a982230f321d8422b85f881af035c240857901b3036465f848d1965036624984871971035e24085610abe0326524847880b7120476b405383821c442a54045874e036402285ab061601542d28e67008a16a408885ab0989011602284a70bd60e9c06c80610062132424080530b9a016c08884a9093212e406b8c990c22159a02dc053095e1322029c4c900a612e424d8053097215840cc8eef06160e842648481008a129c43487db109a1f7c3ea85eb074e036403080310192125c6224053861613242408045094e17ac1d380d900c20594029819500b5014e1d380d905ee11840cc83ab06160e842648481008a129c43487db109a1f7c3bd85eb074e03640308031023a15742af8111097a014c3c6419986160e842648481008a129c43487db109a1f7c3ea85eb074e03640308165006217540648c99092e12e40ca805b074e0bb406c4195874221a43ea88070f5638240aa8266819304443bd87ab06160e842408165023a15942b085530abe141c25e83af08c23ab4029805b042e208477d8e090d0e0b6c0ca81990022149c06445d5874e0c0c06c44c98bd60e9c06c80610baa282c264830a8bab0e9c06c8a0b06160e8402284a710d21f5c3b080390aba15842ea84e10d5a096476445d58bd60e9c06c806102ca1f9a2bbc6ad09b903662b080d888af1ab476a43a7874e15dc088845709720114253803304ae16b42ae85610bd6137c27b8153020e05942468a04874f011425380330b5a13c42408457097215dc0888663074e0114253803304ae16b42b280390aa617ac3cb879d0f361e6440387790fba21343b088690bee17e418586510d5e12c431c81068aef17ac2bb857b88d6041a2bbc577090215e22bbc16508ae12e402284a70066095c2d682f100b6282411181550f2e1eac4038266898b12bc185445788ae068c08844578ac2157c1d78ead00b6115c2628481092a11e423b8a470615131602284a704ae294c3cd884d006619942d6855d0ac21a1450484a58d5a11fe0a984e488af17ac24e8106862f18243058411187d0c2e2b086ec84cf19b416d846d08e21a944734165820203fc0b284b90cee016a12ec55d08ad0116095825d183a011464a855d05222ed4252425d82560972022c12b008a099c1818c1c84cf04ac133812b008a0c2460e80390bd60c2c083803d096905962b0855f01f6040423f84b8808b05942c9811100a604ac02240538ac2157c331866509723ab402d404584ba30741088c3d00da04442d481650b2a164c2c8858f007217ac18b8577001e041c252804500a6104425c8c93074e20dc3098c51013e00ac07d810f098a016a2bbc25d183a044401e8c3d0b520954111879b109a048c0828c830d5a125434243178f2e30f42d48255044601040918c8284bb30f40b2858504ba011c060416582ca0c5c02d4531891631e2262cb4b19260e9404f87ab042e20dc16e86091e8d099e1478c7082cb3ec461e846902ca099c60e44bb84c201b40b6808c82cb059407f8311187a098403685610abe16b401e825504462c343cb879d02221eac3bc857b0cbe19b425c8fa908fe120400b812702a6023225ac5ad04aa12847a2822282cb30f42f58165020d0c5e7d884c480b7158425d40398bae17642e885eb062e1d9c25a8c3d0246129c02d8039020d048e0b6804915c1016e2eb85d90a62044418b87670aca17542e985770afa15842a9855f0062183c09184f10f2e1e743cd88070ef2213431c805b097118e6080848d08da049c23786850d0e04f435886cf1e6d183e2eb85d90a6204442e883170ece12d461e863909721234307463984b615742b0855f093211e400f863184820c9c19484e08c1f17642eb83170ece174425a85670a6204442bb86110c1e12a4605461183421bd4521460f862e282c3b34531862e20343b344f184ae088a18bc5d70bb214c418b84810993125424581111f5212e218bc5310bae17642ea85770afa158427881110d821324777812b094e0c5c1788c36899314c401f85770bae176427881110d820ef43ea87ab0baa) (ReplayFast.packedGroup 6 0x13c42768ecb0a7a336a2b2cac30c5e2b5229ec72d0e6a1c9429e43518e5a1c942e587110b0e0d4414a82830a960b2c127825905da16bc2b285d59a060a6c6d9456585061cb439a872509e213b443d853d19b9152e392854b0aca15de17685ae8acb1cb43928567030215922a5c54b15aa0d8c54d454b859e159c7798ab106c62a5a1a8c3010b9617342d285851bee384c6a9803f092a0ef43ea87d71cca1eac3b0854b003e36dc2ec8577058217da00fc5cd1bee0c046a9803f0b4a172c7098495077a1f6c42687d50f5631fc63d863f04560d4400f8de30cca03fc2ea45e380de0f6a2eace4f05ba0b6c34386b10d4617bc3688f708b5f1cb4392835303aa06041ce8591058e2d0c1b68a628b232b541b48aac8b0735146ef8dd11b8639f433280ff0faa1f7c3d5877b05ba0d8441043518b0e0bb41a8454b8602354c39687350e4a093c12c854b1b6d15ee7af83ba8af315e414b829519f915e667a82991b1915de0e1831719c6019c7428dfa89e3161c2c284f08adb2b541b68a4e8acf0b3c1688567073a082c4e3836d1369159e558836d1495159617683528a97338c03683911d8a0c446f180ff01ad14f61c880e9064e3b62298c2ad0945140642f86b289e701743ea87df0fae39943b8876117010f0e39680a706a6062c1e144f1855a08fc00e827a86a31cb41a88353055a029413d401f8b12161418c8ec5003e0ba2276c4ed052e0a0c6eb44ed9c060a1c6e544eb891a290a0d1c1a3159d13260fc8e828477087c11d44c5807e14c2260c73d1dc112e62d78ba28963169c7d344af9f3e2e120d9c1f303650e461c885e685ef07cc17b419f8a1e067a253c03b18f112762d58f02893700dc7cd449987162902065c0cb1e91121e0bd8f2a88f3145476344778aaa15b2235c74701210fa62dc83e888af28445ac4431874221a2208c74f0fa50c2e023830a87d7157c29e40c98192311a1f4c04107750f9e14782811b950f8e2d5885287bb16342c58585008601bc05f80bb07ba039c0718e2087ab1a8c18a409b813e026c6be43c9830614021e3c5930b1617f21e1c61f07f90e9e2f183da862f176411842ef85de0bac0e2430b84d63aa217cc1f702b10bde2878eea85e722f445f85a28537027c13e42678e4a1cb4387419f82ee067a0d0c1f3034d067e0f981a8833307c479f41658e8e3e5a0abc403022310ac5ba40d999522d2c62d40d78cca0b6a063c5eb01ae20340888c8f018e203406b8111191e0c0c60d85ad0346322406c805b0202055c5ee829b18de1c240b28195807a39dc11141658aba157c0c7819f191612ac2a5415781ae0c0c4068c1b007a068c6448111191e170c06c803902ae12d46434157807a040402d85ad0422011401c81571782017c0b2876b108629d20b2c04500be157c5158c850192086c1d1875d100e3bd43ad809907d20f8c627846f12de2afc7b3861d0cbe1c7a0abc55d1769044606b8303101a0a4c60d40d98606035c40682551835035e17f80d70bd611ac083810100b6044406c803f0b560ef43ef877b04aa0c0c5e981571831044608880410b5617ac235810700b62a32088c0d902220c0c5e94157833a04a2088c045007216ac2f5800f006e016c1de87d70ec217e42fb87450d5a1f7c3b887d5100e1d7406b81010cf6154c1818ba7020a2eec02f8ef515220f5456f864102aa055c2608f97018a217c4338791107a13cc334846e81af03640d18be50522035a06cc04501b2044401f805b03461b040b28105178d05962d583bd0fae1d843ef87710faa1d7402f825916160f2465541118bd615ea06cc5eb0af60c0c08885ab0abe016c01f8101077a1f543ef88070ef61e7c094818f02ca28ac33581950446307c61380d9103a0bcc60a419584aa0bfc06c4165886230c2088c3030bd611ac083810105fe17ac2358107007e16ac02d83bd0fae1d843ef877b0d8215742b081270252054c27084ab0222095406c4111807229c206ccc2703423062064c5eb01b2003c0838bd5093a310c064846b189612242428c3b16b23112064c5eb01b2041c0078bd500c2304424e8c430b5a084402283a30072059462581110cc6054c0ca8c3b01923bec1de86ad0faa1fbc4038837188a18242088c3f05f2207461b419598961274621872f0e4e157c2588a3116b23d7461f8c4518921c3c5ca41658bd603642bd41118bd60364083800f17aa018460885ad042201141d18039093a310c62586630e5e15840f0855f02d2044451a8ed5146e28bc35682fd05de0ca43428c39186e0d4c50b8855143211c441b86d706861ed41f383170c8a1852088c169095a13b462240d980b603640b28c3b0b5638240888c4b032a054c3608ed48223065402d8165187617ac06485ab077a1f6c4268111188603643318e090d0a054c22b419580b6059461d85eb019216ac1de87db109a1f7c3bd81111886065462284ab1896198c2ae8808832b059461d81111886157c0ca8c3f16963ebc0508c3518920a345ea41958abe13ac2038b4c82cb2bc40888c4302ca12a462280451882065461f8b4b146230d45ea8faf051a31220cac55f085613ac2008b7282cb016c0228af1188228cc61f842b16ad044602d85eb1de230ec2d580c91de230ec2b0855f075e3ab461b80d90aba044424d8c4b0cca38242528efa82233bc461d85610aba13747d484770d5a))) (q (ReplayFast.packedGroup 6 0xd561aa8da31b32101c6d547a38fee1e642d7801f0b0e200c1cc85770fb2128c3d18aba8fb31e643fb80f910051e8e3d182590fb236b238fc71f155a0af4543423f80ee08fa401cabb058e2c723fbc7f70f31200616582cf153d1fde16582c1059e2a7c07c8a848f3316bc22c87988fe312bc32a87ef9b020a1467e47e985960b444e047e78caa1f661438d7e8c73034431c47d386f602f23d0c5d903861e842fb47a399aa0a1c66747998f460cbc3cc47af85320a1c67947ad9b4e1eb414c82ad094633e23ccc7990ecd19de3a481f70ced1eb66d382871af51e8e39987998f261a0c363832f0c091e4e16882cf13a1172e39687250b951e3609e813b15ed190e0ef864305651dce3b989c30576272a3b9c2bf05922a1a3b6c9eb057e2b723b3cabb059227aa399c9eb059a2c72390cafd13be0af44e5471f858e0aec56d454b8a9621c44e1470b8c5a02bc1f08d28863700c418d46578e16196c32b8d6e8e17359432a8d628e13033c10086f588aa03da377c20d08a901ae19f82ff05d6173c024808d00da01ac19046ed8e8e07e42b846e984da1752357c13b0efd18462c385850c210e4639b8735049a0e44046816103d2029435743918e6e1cd400e86af00d10cb639687350e4a0e44036832d01191abe357824c8d6f1adc6d146838dd2195c34146e99b5a196c6d346b7881e36aa358c07707b506c604e81b1017d1abe1a48f328d0719546d24531802a14c233bcfa1115a0e5a334c375053519662c385850452193a321c349014a3cca31eca890f5d18e604f82b28c633c142b845ef83fa17ba30ac379017d078e0f180ee8c2334b4327460f9dce3a7c20845ef8e9e3c3420845cd908e01fa2e5c53f0e1d16be17d801e823706fc05e40a787c238fa00fc01f014e046c2de85cb052e362a2bbc5870b0a03bc2b6c0cf0c9d046e14b811a87bb1a8c35a435586aa36542068d9086ab102420f8da08237046c39687250e22161c2d28d8b0b7e360c14385791af2027c13d82ad1ae60f74122826d065e334402e835516da18bc59482cd078700d41e143dd8e4a0f741ce8ef3041602f21eec72507ba15b456a82c7168515b639283dd0c5e2ca416385648acf01bc70f454b859a0b2455643dd859e0b4431582cb138e3acc55843c380fe3aac4294355859e18ac3168b2c823717042e6858706020a6414b82871a2a38446fa8d511b9a0a6c17683411bc20f0c33280ff1bfe0b7420483dc814f007c05385bd0b9636b2053c01f06aa1cb439287110236089c6d7832f014e0b3c1b48b6c814f2c741aa82831b02161c2bc87f71b3236b413685fb05a20c940538b20855f1d1415740a7985e30ac396863f06da1bbc37486f51b56152c52e829b016a06ec08680a708aa34fc6d185410a6e12545998b2307c22cba2a5c9e1139a1a8c71142af8d46197435a8861109d093606782b282371cb43928711003e0d542c585870506152c2bc8daf1b02027c14d84f104f635dc157811b0b5e0d34171824d0b220b1c2b3424d850636042bc809f1de603e47bf8cd5049a15b22b3c7370e6a2ab4438824d19aa010c0738f5a82370a0c6c08579013e1cdc39687350e4a0b3c16882cb0ace3bcc0c08aa1021a26fc5588aa306a6368c05a82010dea0f840f48dab15520534282853b0235152e14182950b0e17042a58d311bba0b2c2bb829a8bcf20bc428865c8bab1b1c30243dd9c161eba1aace0f0b8236320abcad3059e2aba00fc5eb0b0e1cdc00f83550caa0a5c14385d50af235e404f827b055a04341378d8709da0f746c481571b091756113801e814f029c04f80bb017e09ec2c1c0cf040203da1aac01f0bd6161c39b83550b9636342bc82831b02027c13d82ad021a09bc6d184ed07ba369c6ce865b08710d5600f85eb0b16161c3968735044e36342bc85cf0506013c6c0829b013e0d5405d80bf04de038c72e80e703020e3c08983528a7b027c05d45018d461ec42804531803a022a1aac72d009e14c405342f183aa077c07740a786aa3e0c0c380be803f007c1788655014e093c14b82871ae613c46bc40a78b0e1cb4392856515861c442bc8297050e17246c18d7908120a6c0538d8685e3007c39687251b1a160c29e865b15860a0c1788d810e2217246cc83ff021a368a2c1cd8d049e35dc27882831b0114f600f8da71b1a161c2d2872d0e4a15e41418d8109e2027c6bb827b0bb20a8c17887110b9236642768cd503860f0473282d116090f0601a831b80ba070c1e0807e85e3007c2bc85871b1a0a0c6c0829b063614f417885ae8a7b1cb4392856703020bc41a9431b803e36341418d810b0e15e404f827b055e0a6c6178c2b0bd6162c39687350e4a18fc2e78daf009e02fc05d8ef3030208042c88353071e0b3c32c82d9063605345588a8b154e1ba43528f711ed513b60748351808602ea053c72d014e0fea00fc72d0e4a17342e5871106a2196c00f85650a7a0a5c276453d858e0b245948eb313dd13b62c38415083a100c6868d251bd9007e1a8865b0e5a1c942e58711060217342c3801f0a96093c14a828305da16bc2ea82830b0e13c443d8dd10b060ffc6928dd4803f196c18085cb0b9a16946fb8e131aa600fc24a801f077a36dc3eb85d9049e2a021a8c351052e0d4432a872d0e4a172c3888299050e1594127825909da36d466b8cff1b62011c04f8e8089db) (q (ReplayFast.packedGroup 6 0xdc4137823505620b3c18984f1163e171c2dd826f0456170c31385a508aa08342bb8147015628743518745071210f439687250c7e04ec7d087b90f6e1ec43da8b1316221e043fc885110be156c32e883f0bda185438983810b9e07b452e46158a0e14d421385e787c22c622e7c941127a1b9439687250ae61acc0ac87130cc20e041bb8a5d1602048436a8d930d0d13c61b880130b8e16ec1378235059e2b8a189c22b0cb23bf407b81eb163e2c6c5898ae306262872059c58d0b1602ca189c74b088a1eea110ca2100d70b3c50e40138b1a01ac197858d00d6004c11083351441088616783351439004e2c6806b065e004a076c041077d004e2c685cf0626033c15180ed02a6004c148828105260a3c03582450b4a1614110826d04c2178c12684f11a061e6469844f1810a01e42c6858b0b0e1cdc396873501ce027c14d8e5d030a07a409b81130c2a0d4a110c0d5048a08842d285e704de08ac11b82ad09e20e9c6ee80331ba6017c2fdc5cd15f1179e2fd85eb163a2dac0fb8749072e1f2c430832507ba2bb2189c58d0b5e01aa076c58d00d60cdc2c6806b065e03b2157c10b02a103b618982cf05821634009829105260a3c03582450442173c2c585a50b0a0abc076826f01060dc4067824d0bc61ac4073883b0bce00f432d82231b821f4c71946b19a06345c69182fd035a2024732803d1d1d179e2c585a501d2039c41d8dbd1c5e00f440640ed8b1a004c14082930b9e035403582450b4a1614115826101da0ab427886b1006620ba157c26d0bce17ac31f8325163e0abc57145e7887a196458d43138b1a004c03585e7065e07e43a58563059e0884427857106e220b42f2831304de01e47cc861182760c94571431385020a4c110826108aa0c4a2f3c1f90b1a004c14985cf00d618fc2f5826d10d2184421e85e690d307e431f884f0bcd20be6e9882f0445213e16784451625179e3a585e70ae1212e29486fc908f1d3c3bf4117822e07a241dc7370e6a03a474e86569073062c0c2847c905f017c74a482582ba39c435945cf8b9e01aa406c1ad1cea088a405c0e113d51e6669187991cca210c57c47d39cea06b2377c041044513c666e82ad19b10c4e13782ad1bae196c6ee41ad8bb63e920afc0ef0dde03ca035c7a300d6057a0d5c1ab038e06b20e4c6cf107d057e00987d30626091c1498e5b052213c4681415b82be07240ad480999da195467747af839a069a39dc37b1de50c4e404880b0a9618fc199832306de0df41758313158e293c56a8ad3152a2a6c140855b0e7a3cec1c486a30e750c4e31f87af05260a0472d829105a212bc5f68beb09e2342c4e389bd13761d1468183131e761cee368873a901720241bd854a90130a3c14987f18522345a3f7c4590b411f4e2a587d30a961c9477980bc8f5f0b2c16889b48e672c7c1678b6a8e4312fc27246f5859e0b444eb46e9859e0b444f046b7830a3972068c04301a2010c29e82b28bab1d241c844af938a0b4456942418e420b3c16882c11391055e03a824081cb081c37a40e38536027c1ba80be8093055c16382cb1681007e3d787ee8027004c3748049065e007c00982fb009209840718809095e1ccc04182450b4a0394405439183ee3b32072c0e501db161c2ea40e5803e004c17d80e3095e01241308809101a3a141c88067048a0b0418b8e651086195467e87f1059e1ccc07280ed0bb2021c03c85a50e6e1cd432181e9026e10f450e85f91f122c6c2b9810d0d6e2c42406c01300921ccc041801f05f6038c25785a5048a098440486831017176458e85f7057a210c1d38e6507221e66033831681c70124197801f00261ccc07480e301ce0124042808704c20dc42c587370e6a190c12681e9013e053439287991d1a15d23ccc33709c918561ac8b1d144207dc0ae85e50f96218c30a8b6c8e6701242e7c32f06af1e4c399404986ae0124035c5870b0a03e43274049803e004c17d8731009205b4035439199ee0a646ce40498f32004c1ab80e501da007c38f86c105f6173c0248123072120266bb829919e11dce3b982d105820b2c4dc454b8a9621c416782d1137d1e662c3801f00260d5c3d185bf0bab161432745bf9e0e010c196c0cf07320cb41c843579e36004a068c0d10175004e1ab85d5002616be1978371901206c616782c115b1004e00f85af0f320d5c40585d504c6093432180cf0b0e06c41cc833906563a6c14d8371013e1cdc39a81e90b7e115408680bf0026005c025880d02a1205e315862d16a920362b984d3099a0d5469a8b488363203458e843d06b206c42f78b68901b09342df82cf08aa15cc08683551621202e2ea8263049a0d642c3865901e634b4384829b06ee202c32c8b6d163a2da453685270c1d202e1678b1b16262c84222862b1b4d1c7e38f82cf05820b2c54148038f5a2aec15d8adc8f5b0b041658a848f47200440145c985962a7a1abc7990b5e007c3d187ad087a0d5c1ac81b116d217bc1978b1c83632d742c3872d041a15cc2bb8b511a4a0d540d885c916ce099c1f08b6d0c5e368a404cadd0fef0af458e47ad8b0e09bc3d683570cb22d745b487e7887e2d421abc5870b0a193c341826f059e161c15687f10fce11546928da3065e161c69282ad0e5a2c4c58883e1163206c40df853507060bac0c5835683630d54281804f03611f665b6862f16a1) (ReplayFast.packedGroup 6 0x2c9a0a1c01310f60b44167814b01661cb431f87310dd2152c40d888313aa27744f189b70e8a34bc2ad862b06da0c7437a868f064a27341c486a302761044196838305ca19e4239847513b2050c4ed432d9c260cb470644118a66276c79089d2865b1a8c1c4872d0c7e1cc428d86e713b620fc23a87b5082219e218ec7450d020f3c4e941738ae635aa059c0b31442052c059806a829703e43dd40b382962dac0a582cf163e02cc0a5817306561d2c5a98aef02761ac44548d2c8167052c0594173893e03e4024414b8f76052c0b98245065a0c743f38b5c863b0a8c06a831c865b0c940b9c1730f450c7618d8aec82e7052c3dd80cf0e8e07e432587370e6a1c94105839d115234b4783807900860cb40b98261049a190c31c827d03d20c741b9813714023e642f2882d1dd6149c5b6414b8f76052c400884f059e0b2c06a82a3064a1a94571435b928634ba0a5c7bb0ac60a8c392820b073a16fc19588a91a5a01e4130835b029505ce39b873500f209847c4864302e516fe39287bb04160e7445485bf1a5922a62b184548f770d5c1978767065e1fa218dc1f9064220b4430874702761eec18d8f94912f0a1c6bc46a583f20c8441688610e961a9240ac53b1029224623a82e50cf1220e44188a7059a252a441c2cf05a2225240dc81b129a0b34454481b859e0b4444b460f91220b4447e449f893e183a3d7c55b090e1b5c40d470f83da1c3c1cb461183ee1d2439687250276072417c867b0c211c3e3e587cf0bca1e243d741c982761a8c2b8414382860722085c13b0d46296a042c20d0216012c042815e8d171cb439285450d161c3a260c1f9098121ee30b86348b971a5c2e546218c42128a438c72d0e4a21c23d7c7af02b1212643686f89037206c424487982de14122eec5dd0bf921c638888698c2e18da425c773065e090227ac4f5086d211e172835290771cf434086b2905f006c01380be82171cdc39a810b0269205623a83c89027051470c480d8a860e0438a46118c221c42404c6950b951ff60c08a688ff321840a1867b1f2d11ce396873108e61a3c33c47ef88ea19e2352c13b06b615dc18dc31b07b91186021808c82871a940a1872d0e62204c3da84608fa707e40908f051dbd131e10e821b049911862638f6b08c20b6433c47c78c961e6600986368ad71d042b54793815e06623c6c35f0da21a0437c456b8a4615a20cfc1f30ad620ac05786db033d1e165aa843f16bd032e24387fd01951dfe10080be8e1310fc58946fd86d2218a36acf590f7d1ac603c877e8cc319846d282471b75198612a824f1ae9196639e868110950f3e057836d02420f3a00fce5b003d18462f283590f960e5a2b8cac10d650f3e317852f03560f3c37e43218e8e15c20a7c14f06420b1c15d89c88643053c4dc82bd137d053e16482cd057e2a0a066c14f0641008e0f6873d0a4e3d647d1401380460cc406680130046184407c832f0c9f285415d8a0e8c2326cc164832f141d140e16582c1140512be31c8f3286370c6c318449f859612ba23ec7851dd50c4e02f8a07093e01fa009c02306263af4281847d0025183e56982c913e50c4e011832f0a0603340a980130b8e16ec047845d1caa0c4c55d447d88fa051a066c503019a1fa2281c01300463e1c0a3447d8e1a1fba1c8ce870b410d6e09d87451f2a3e6432d878110ca0f720a5c7370e6a2b5c57580cf0c862ba40f48445026e3e22072c37f028d0336197802281670b444f640238f46039401180b306ae021c51040b3866e183c01180b3059a27aa059c60f02a6008c07280790026170c39687250c22033c059820d028e03340a586590e25052e5b583590e9217541c882350f1903362e1832509a608342c285e3019e02140418079019a04dc0ee814b06b617545b5435b8b161624396872506b20d6c1b387131106150c1a98a58819b16342c585890e6e1cd439884d1022a3974066847c81671844307802301ca004c067808302a601e42e184e709ca0c940598b9d16a62bfc09d884681671cdc2818aed02763e542ea843d06ce02cc53645038e5a1c9457d813b0baa0d641b48367173e140c53e46118c1e008c15e8adc8c1f008c58e45c99d1605721b5c52706d6183a281c5450e25008e16780230b9102ce10080b301e9008e1ab861101ca004c2c385850c9e051c167802287231cdc39a83590c8605cc1c84023866e021c0118a1c82b714fc58a40238b8a170c1928b1f15c61a8c09d80cf041a021c04180790e6e1cb439a87250a062c54269853f162e1c4c0ad87b908e208ac32181e906ee05440118f3282b720543c084c702b6118408e84bc8a072c4458980850e5a1c94130824d0cc2043407485730e26190c1c0850314ba2c64057852b07c2349a330c20d1d763c6431c80be8cb314fc271461186ae0b3c308884f1635184630882cf163518460728087059e28743a582cf00f218443bf461585be29a2189c31304b2095466945cf82760f52208c2d907a90c4e6d2825319cd039607287a285631d1c2bb40e5866e0d5c1b880130b8e16ec1378313046a08ac2e185cf01ca19640a3833515da1cb439285730e260d645b58677144103962e385bb04de0ac411a822b0e1203945108b6b15da2da45368fa106ce1ec43e384108b9f2c74189c3130f2515de0fc87ba89e31d2c2b44313866e0cd400985c70b76))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc1ed46b18032009405d45e999d6090a1edc5e907b51aa66b58d5b080e35821a5c34b1ef519c672f83448cdf19c433787388d4f098c2ff46a58d521a9c2d140d3910200ac069806d05711a562c28aca8c33144c3408edc8bf7186431a40c7818e001225cc05f0caa169c12c85fa806f00dc25c468f8a12204231cc5b90c711a363248f28847f17a411f456d8ab628b220ec56d01e9101668e8403880a105420e84031a351a261d6868902951a2e106857488c726644cf8463131d10163458405082e3872345cd2107fe34a2344c0251a5d0e9e03783a68183011c06046798b8a23da33ac5b9008229fa2e3c5b5007e125477c86888183171c06046578b5a193e02f85328c9b0484387464b81322932321cd830816361a31fc1010916382231cc5b10b5636b22d9c5ad0b6616e4714461f87fe36e2308c0351c9d0f0612883c08a97019c10980991cf10926124854a802f005c67445dd8cc61a1a2e5c7eb07e116fe23587a28b232ad421f8ab880e701cc07b456589ce13740a484d08a970174299c0331d2a088a08bc21f022d140e01f84951c9d127e6718e0f1b1a37dc01a83e31e5a3bfa23ec019004a02fa23acd67091235620d0c1770a1e0682239c5bb0c6d11ae19b8048888312a450540b383f602ca208c6810a3e181a1fdcd1f023221ac21284211c390f9e3a1835f090e3c4c3df40b3815a02ca1eac0e1170d0f3e28887ae870704ec04883dd045621941c1826e864307ec19043c990b21bda08bc11700550e0e3c08f4c83571e240d5435b8032009405c432d8cb611aa18ec95d035f06bc4aa43158a4e1b52172c5c30c65045e39b87350226045a0c3c1870d6d078e3a4839683af075c0f141af887e254a0b9cf750e25052e30f83fa8237153425e40a78fd21d9a039c07307b50126053804906621e8a053c335009101ae0d780be8093012403582e50a06193a035c0a700921c94035817305760b9438f8ad304160e7408d836f1f0e0d640f68a9b15aa1cf40a5852f15850b960b9806b065e1fda133c1d51ead06ce58d8709162106c61f38d89050635ea0a5c2b702ea052c3e082991da505ce035804915b9052e1b682b71cbe1efa053c049014e090208dc73b065e293a071c50f02ee21f2066c3af0c9a268a059c5251dd1029e024804c810b149c23e81b280d701ac02481b080d7012419787ac809b0cbc3b9404980922884024814b00d501260098049009a1eec26380a710d202144b08808810b01245b5804900261eec02680a710d2131c0a58b1d0e921e8c0668b61064a02cc2a1808481671d241c2872d0e4a18fc0598a7314f2295c351868d0e22099c1bb85070a6a29643d78a7a81671d2409080b30c222bca066c72d0e4a34bc4c789750166203446f40b386ce0484295870e814f01240598b68809b01245b580130296012402687bb163a131c05387a316da258469784d306d207dc43187cb0e922d943fc832515d9029e0a58049163a0b1c0538b6d0e9207dc1b488630f961f24430885916c21a0441d871b0d461be4294832515e5029e0fb8ad51592164443187c910b22b0c2b28658809b01240a580b300262e744d389a5173e2cec39e8d2f06d20b1c0fb8acd072e1f2c430804d0f6a1cf41928afb0d4604ec18a87f905b211cc5cd404d972e20ec351832515f501260098049019a21a42e5804c810b1a34133404d8026052c02480a7019a21a42ee872d0e4a2034325801310d21e8c06782cf010a2c5408d82cf052e0a4c14c82870caa18b452f81211aa234f46768d43009a038a08dcb1114ba04842958172819b029c2638049059e052c059801312922cc469787c709ce1a54345887104ce29841ac85070a7207b459c8b2702ee0f843168441015e06a43c38426814f012416882cf029602cc009881b1106277405388691011029e0a582cf05a21ba40098883103634bc05989dd13aa012432589d7019a26dc2a187c704ce19cc1f589db13a60fdc3168511014d033616782d113ae004c441881b1a5e1d144ea854b0c961cb4392873103da04843e380cd0e22099c29a811b13a6276c1fb870a819b19ec33a81c9158a27344ec82350199050e009886880930b3c0a580b300261c9443d80490f76131c1008143063a15042ba843d16420b3c3158b131622192c39689431a5e205458c851705c90c760a582cf1642052c1678b1f002601243dd80b302960b3c0a1862b1626131c1ad887b16221104325872d162a1a0429482e50a6e0f243398e4c85cb0fdc58c83e11c7e15cc71c4143898e21ec325872d12922cc459f8d2f0c56139c5938441102a2ce41f083f708aa38e2024c2cf0596052c05980130286131c024831d059e2c84263801310f60b3c3968731128634bc52e862b06da0cb41c1868f05ca19e423a8b1316223c8458c432d96262c442978f211c1a14cc58c431d8e5a1cc459e8a6112922aac5988b3f0e8a0db4697855b0c561a3c1928ae702760c7436886cf1606224459c431d8d460e24396863f0e6220f441f886d0f6a1bec1ea851b05b21fbc59c40498286033c009887b059e052c059831d065a01245a28a65166e18ac2ee8085079d0cb60a582cf1642004c059814b05960b3c0a1831d019e21ec315832d0bba021458a8a5d079f0484296817382e6195a196c74514962a9434083cf15410c7659e8a61167e2cd43a28681079e) (q (ReplayFast.packedGroup 6 0x60c3a0882b106a21643e8828b03f21bf44a18705030222b431588a90df20d8c49b428b8306230436786f906c60da4458894303021c120e4c4ab096604cc14581830e8219ec184850d134223040fc83ab075e2b140e48375932a1aac4904309804e16646a78375061209f469d82811a810a2e0c187410cf6009c2cc836306d2183c4a1827b0e0a060449988b10d9e14340fc8d411dd60a2c1e4c3c9105515b6286852312dd12ce25982ff0ad915c6384860703f222aa2b6c7410ac60eac1d683af0ae2352c6a48bfb1a9a353c293851b11563db427e81f902de077439586c909a2235c2b688d28ae31d0433d85630ae21d341b688ab11b207e43678eeb1056216414b86f68ae31d041d583ad075e1adc7b684fd03ba1cac26888b706ca22ac470857111ad22de3a08939116224c42b8c6a1027a07e42b848b586da0d8c46548ad8dee22a636886cf126522461c2838b0c1e243a441c0c512cd21ee4bc854111a521de75e8942903b01042dc84071cfe2072377c5b90ddd21ce0c0834e90e314d426c8e5281c71d04071486b8c1e2412431c64112cd213e49286ab133521261c4838b11fd032e28580ca8dab0eb41d786d48e9b146c3a688e28a6b14d4394460f8c1e03e44a1481b8646250a40ac3ad075e24a435b895a83df063c2a641a583de260449a88c3131a156c062838702ea205443b81a4902b0eac1d7813b027a204649186ab132d1ffe4b687670ff31aac48c460f9132183c4a147ef8fde26a43a589ac8fdf1d143a389a68c1f0cbc307474d8e9a26aa3dfc8c90d56235a3a6c50f1345183e164860e8e530eb41d78f928a371ca428d852713391ca646d850d11b11c6638c852d0a4e263238cc8d50a3e236a38bc133097914de29b81828a030d943df428985121c646d5428985120a746ec411987520eb408c8970885f1cac2b2430587520eb41d7895512b614441f08e3d1c3612242458e41060a357a0c1c1831ed90bbe29485111345081610288d485bf0ea41d683fb12d5081616f898d040a060c4c581810b16009c2cc898f12d618dc13e862d0a1638341418dd885bf263c16782ee840b0b7c4c6820505df3af44a3420592d63db44c582051326145c3fc4205825a22ec16f898d040a071408e82ef0a0207dc1d583af0fdd0bbe3a6898e85bf04b445d8729085e24bc30a8a69123a0bbc4a385010e9e0b7a280c58b0b3218dc38b42df8cf61a444c8850105bd0bbe10182ee885f04b445d81f910023db44c58557070e05ec36b87ff128e0ccc3828991023a0c8c3a381590c6224743be85e50d461da441f842f12f11ffe7b6898b0ffe2036285896a8fff1d3c7b6898b0dae04b43ff88ba901303144bc480187560ebc09d813d0f811ffe0fc8eeb105220640e7897907c225aa394cf6d1316264c286872913220ccc3fc89468e533db44c589930a1a04b445d81f908ee20ac42c8729125e3db44c5899306c63e044c747299eda262c4c9850d025a22ec0fc87ff128e0ccc4c88477105a1ed416f87291de50b7e16c82df0b9e24723ffcf6d1316264c28687f8825b07fc09681c48ff3264c2c5859912d618ec1b4862f1c191fbe33d86911322072456287c1923a1aac4c444798d9e11e439e868110322122382c20306f6071237fc35f08210a6638286ff0e71023e2e18638808f05b40478047047f03e43d1406f8902139a023c7ad00de05b404680471f1611842b3823f0f820a4414282990fde1f1a3d6c7ad1575177e0ba852506c202bc2ef47f786be1efa3f7cb931ae2093c6bf47c18fde091c3e047ef9a02095467847eb82763e623f4ceb9028d1f9e1558f4b028118e669785a30c3a35f230bc6170c3a1f320a5c14b0c710d2e1a5839b0e7118e608682b48b6716cc31c8d990b4e365a1ddc41700760eea3e3c7c7049e09546bb47c79b5a091c6e042798c3a09e23e0c24f19f51eee33282dc84f3050413c80a305711e4616586748c7b16e456845c9827a172436644f9819e0ae21a3c61d053500be0178346886f0a9431e41a982ea0d940d441cb87c21b5c0bd848709f2207c0e587ff086d1e1e10081c48ecf0e2409d87908ebf28a4511456f8a160f8427cc56f1ea613e23a1c2510d6902ce22680b286e71d54105837307391cde45b88b500551cc61d4871b0e1d0b6e08482da855f0abc0f446338b361634319471b8b32162c319470f880a15cc1fd463d8ebe08c22e5c43d07af079c2ae81db01ea395201ec03d184e0c0c01e8c2705f61cbc393871318ee051c14b8cbc868f036c25c40518ac20f5a01ec737068e00f42e1828f00a231da2dbc09f09d900f601e8347850231520dcc3ff0b960fa201ec03d05222f9a01eccbf03721c3c398871b013e18f41a38c67007a1eac16e83410e8500f601e85b70f2e088c12a8293000a283465e4347813e0d1a31ec09f0e62322c31e8c67068f0d1c3a1c1410e6d18f60dc8cbf0e1e1c6c39b8495007a16dc0a083410c7a0b720dcc73118120a440dc44a78912129c77b85dc89df16dc27785dc83732f9c04f804b03711cde1498cbc8e630a3c63b470f820203fc387471b8cca198c387cc671f9232ca385c66308dd1c2629381f30c0d1bee289886e8deb14547b1417d8a5e18bc0be45df83e63c2a1ebc5df07ad1ba62de85fc8dcf21cc430883a8dbb0df41ce46d58dba141235bc18b1e4d0b6e33682da87b7) (ReplayFast.packedGroup 6 0x256a003c0030d2e04f40d086a10ab2025c0038165019a030c1c287490baa05742e483590efa17943d881190ea614fc38986c90dbe20fc0b88769086a24b41ae88d282e305dc0e640c3819a04f4061877d02b9030e4a1837d0eaa0e3430780cd0d2e04f42ac84bf035200a4010802707520ebc3d880c30233236c44888a502ee04643b44165800e000c0fa813d0d42156437284810e9207dc0ae88250b9239cc3be85e50b52203c0b884670bba21542eb8385073e222441b86d3107e19144aa4007812e0684350855900061b94240839f02ca1df43c0880f10ca05c4366846700be05e406a81f5070a1d2435986b504b216a42eb81c90d0e215442d88570ede1d8403f8af9000e190441b86d3108105e6407817108ce1b3435086e5090205e43a486b30d6a09642d4868710ae1d8457c82d7113105e606687b10d2e04f42ac84bf035200a4010802707520ebc3078943071a1d541be82310187157429f820f097a1c4c19186df109206340bc82af02f6030a0b2c09700061a5c09e81a10ab20ea41d78165019a085c4a182310a7e3d3c25e4231914a01ec19788f8842f033434b83a9075e0e1417c811d097a141c29f88db114a25c40bb81190f1e1b6c1b3873e82cb000c34b813d097e0ea41d781f505f204740b284bc83eb000c7c3894283a3031446941cd82de05ec4658a690c2a0b642e788c8839316a43b18832835314e439441a1800606262a283a9075e1a5c38b41658a7e1392066c1ed03ea2232057c3ab075e1a8406640038006136c001833512ca25740b28003015e07f40be40af815e000c3a0895b0a1a3bac415885912a618bc7bb836902fb0cc44a14165919e0db41d4800302620ebc4ae8165097a3bb42a683af0b16009c2cc83ad0d6e09f431d882f003d059629381f30cf6181c36886cf102902be29d81828007000c057895c82730eac1d786a10d462042057c0af12ca134c46783c7090216641cf83a9075a0ebc29b81330a8212f4172896112c622244ac895b12a6145c31486a91c9638947228e3f0bda17c424e846707ca3a5a092c385071621aa057c003031e02bc4d580fd12ed046e1d68730823303144c040af92a6000c0c780fd13521cf446181ed031e03f41d783ad0a5e04642a686b7126a02bc0be411981fa162c2cc863b105e046207ec58b0b320ea41d6863b00b320bc387400387520eb41d785630006259402c818f1166046c35b854d097a047407e81248237046c459896500b2000c09c836b128504e6293874103e63bac41586db105a1ed40b2811d027206220b2c18f0ac6162c2cc83a9075a0ebc25e854d02ca0d6431d882f080607cc3a083ad075e3c7c05786c910f202120b2c5270e8207cc775882b10b21b6c41687b502ca062649c8179872a183c4808323065e2454474822d1f4105961b281a90a02189c72c411b92ca0164293874103e63bac41487bd00060eb41d7811b06d6183c483896f0d6e0adc49541258a4e1d040f98eeb105a17941d583af02b2049409d837482730d940c4411b831e158c1d483af09d203f408e811a826f0eac1d7891b0d5625ea07ec7410a4e07cc775882b0db60db40d04059916601644b140978ac61c8202cc1f912ca1d0400185630aaa0ea41d583ad075e01643be85e5101e20b43768eeb0a0e12f409980230a361adc7b684fd1196077439588d3115e134421686cd11ad01664b2800307560ebc02c86ab012d01660fc87410aaa12041cf83a907560ebc0b284bd0a0e3bac416882910c2016440c87eb02ba23244438137039a074409e81390a76247c48c892109a21b3c78a8ec30d3620f41f280fd0d661ad42e9846d0cfe1b820b2c11d0266056409d88c880b307e43a08555073e0ea41d787b500b203f448b813b0d46173c1ee8fa102b21acc10b80ff0b5209442ec805d023a00c473d84bd0eea141c73287ab106e3bac18b81791052191c45740fd8cce19f435940598f6a07e402c81590276245a02cc1f90e82155424083a9075e047401884bd0a0e3bac414883500b203f409487750f5605944ad817b122e05e635185cf0f761aca0b2c39f075a0ebc35b853b119622144648179144a3e8202cc8190a0e00c424083ad075e3b0c4ad86b70a76232c01188c9115e1ad42e787671f420aa42e980ff00b2094411881290ef21e9208fc5a909d5025e2b184e4800719ec00188c5135e07e43a380970956060c4d1811f1dd6142c4bb411f905a218408f4097800626bc462867b11c612ac04b860f12260594432811e82cb1d1c0fc83ab075a0ebc41882f713463db427e816f03ba1cac4c3849909a204f44cd411f8e8e0eac1d7811e812f1d1c0fc83ab075e025c08fc6b302ca0336351884e812f219443388310fa20bdc1cb80cd06ba24ea001c48103920a2c255800280470eac1d786a10d461efa001c67b00460c0c00140238e82158c2aa83ab075a0ebc293851b1156238435b8f6d09fa07e4465816f03ba1cac364838709a2234c46b813d0d42008c463860f012e1bf2011c64914b5000e3a080270b320eb41d783090c1e250c13d800306da0a2445a88ab0c4e1adc0fc88d91dd61b3c1e4400387520eb41d785710d921b4436786cb09fa24cc4d088d911820dbc011811f1be637f4702800308dd0c260fe8ee7106a1f4437e428b839219ec25581830ada04743a0828b0ad23bac0fc875e8517))) (q (ReplayFast.packedGroup 6 0x162c00180230d32258c01483a900360ebc06180b30a9e032c3688365010a25bc4b580ad0c3211e409a84d912d9021606583650da2008c0c780030166153c061859d0b161a644b180cd0172032c1b289630e7a1b440ba8003131a07cc18a80850c4e02ac04b40cd8e7a0ea41d683af0d0239047238e270df2102c24581ab10e9032e01189648187030c297852b1325030e4bb852d12d502e6011818f01f902ce059818f12a6008c07e40b38046000c1d583af019902b64b1800312e225dc4b581f30821025e0018023031e15444b183a9075a025c16f83fb03e625dc1b284108047008c1d783eb004e006c05f80ad00461b540ef81d50a6a000c077816d09cd02b601187290a0e1b540b783af07d614d41c38963015a236c468888d0e8e07ec775844d106a074405980cb115502ce2aa83ab075e13243b387be815b009c011801b0daa05bc29a838712c600a401080b3015a25c444d874703e63b7c44188350172030c39b80cb86620b344a140c38aaa0eac1d784c90ffd02e62238966815b008c39485070a6a0d044b18003018602e43a380ac8173008c36a81d50172250c3aa86dc815b229405681a48187258c061874902f9030e19889430173008c29a82cd0bbe2292059c0230e52141c36a816f0a6a0e1c4b18003131a25ac44f88090e8e02cc43e835d1002250c19888ba8047254c4aa895b017214640c78023087a032c1d483ad07c2121c40f87ed0186109c31380588187162c2cc83a9075a02ac31b870e8173032c05c800311aa150c1c082048173032c46785430609008e4ad80cb0ea6000c013801b075a3c6401185a10aea1a2c4a182090172042c06188d511a6223428883e1088638da061c5a100061464061889f12f202b42218d2a8187250c1ae851912c616742c585990b26048409882f3018622e2098c7490c99042e4b18749000600a40108027003625ac46887370a2a0d743264023821625d4098810b0a0e032c78c895b0dae155c1c3896300060eac1d683af0046183c1ca874911be261409083e1090e266423187c50d4238b471a842d1081008e28380cb1e32256c01188c71212121c411878b02ee1e4c4a140238a0e032c78c895b070e258c1d483ad0312008c46986490f5e1d240b28942831304c428380cb12b6258c0bb894306ba04844ac874902f61b5c2ab83870d4221bc41187c50f86210415383448243250c1ae81f112c61d240bd84d9072e1f3c3c487c5034e121c09088b882ef3c641d483ad02cb20bc0bb41318216000c4c7410b8a0e256c4b180030e8a042c09881650c8225e2098c96300060eac1d7813082cb25ac1c387af12f1042e4b187450a0e032c78c895b070e042c468802302ca1ebc46941658c82234a085c0cb1e32256c4b183a9075a05943078943105e042c0bbc4050e1a3af2085c7450a0e05ec36b8557070e00a4010802700360eac1d78863120e05c43e2886f0dea25b443886ab0e6e24644b381ed021505c63a283ab075e218c42086a10d461fe44b6416592c6141c0658f1912b6000c2ce80270752006c1d681f106ba059405c8177080a1c3454c81710f9e078a0b8c35d0dae0ea41d7817082ef0b5c44d4165872a141c0658963041a05940bb80ab1d7625120bbc35d03e205da0b2c35d03e2141c4b18165015605de0cc86db0f92078a0b2c0cb041a258c3a2895b0aba05920b8c7890f8a3b9437a811d091a11ea0b2c3ad0752101428383870b32164c16180f5083a0794067829912121a6c32087ae82bb142440641318d421a8c3e040cb8fde0e1c4b1800307560ebc0b280cb12d625c44ba886312de226c34785550a121b5c75a817112d904963518918819704943f781310c1e032c320815d121a0b1445041318fde04c40ae899f05ae22820b2c7ef000604940bb81650312183c067813102ba262c4ce899f11b2147421f81fd02ea0d742908f3111820b4c0558f2311e506263f780cb0c8205744ce85df11b1032e4d3899f122210fc0654165824a05dc0b281890c82192448841898fde05744cf890d06fe0b0c4a1417987560ebc35086a306e905de2ad87ef070e258c00183ab075e25ac4b8897510c625bc3478509088a1b5c4b6817109e10596092855b0fde0e1c4b1800307560ebc307816512d625c44ba886312de1a3c0fe85090dae25b423b81718d5620a40cb891882cb183c09287ef0262256c0aec15d0a1610fc0e5415d870e258c0018139079e2632098c71d0c82269c4cf81fd087e05ec2b741258fde0e1c4b1800312f226044c2897d12ce1554347844b0a121b5c09b85690d4620b4418884110c219441ee40cd885e03161d683af0a0a3d5427e40c3875a0ebc3fa40079c8a38942448e4c8007258c00184d7000e2562001c3ab075e033435580c312ba001c00181a9018a06bc06a8747035200a401080270036049437685691182142c39b412590521fec41688610e8e22cc48b895502761a8c2bb83dd1f2a04c43a1803106360c4c34640c58e8e155472a815d113220a40fd88b312c2256c092891712aa1fec09d86a30c8203143b484f5107905763768321111504c60fc8630823316ac24e85d71d2d033627280c3800e134c4ac409787520eb41fd8970800f001c26d831d000e136c4ae8007000606a41d483af0d2e06241988131128612f4283895312b6233c1b3819e800f22cc00180070352) (q (ReplayFast.packedGroup 6 0x188c0654003800618e2047c003011d04e60018f6e81a7000c0694137800605fa09ac0030d49045e00181168263000c0c3412d80063a72092c0031a5d0486001823a8237000c36c410b80061d42084c003028903f6001814c819b000c72e402b800600aa065c0030b45031606282811a0d03166bd828519f102e600183930136204c7bf40b383e602ca05bc483103900462ab801081671d0418a40af8ce6068a04bc2570cad007e00c801f012e0af41bf893e80531bb4014882c804b1d4c7a0401f803e0a0c1408024803f087c10e80971a72007c10e8219015e0d846bc847d00b102be00c82c111b9025e00c809704e602bc10e86330166373a04bc097003f007c00c82bd124d02ce10e8219015e006413982931af1025e04b821f043a0d3c0c0847c812f025c057c0af003e087c10e836906da02cc43988cc815f006400f82bd129d009600c8219043608746bc82a51ae5007e00f832f00320aec47d401f85820066481821b043a093400c80af08b5006605c89030032131c44788a7065e0b3c44a4019818a035405c89030436087444082b30e4a076406588eb073a08642c680250b36087400c873b06fa02dc31a801e81970314197893e818b0b5c4af40c3870204b205cc903098e030c06280b9114e111c4c140c58b1a165412282190436180433040c39206131c05789a505aa228a05cc0af018602e445140c3815e113c224897e8173111444e40b3929e0d8c49340af92a2087410d8903056622040ec8725098e167c10c858d0d1202bc1ad8f79016614fc319801e816700642c68e671206131c10d821d11020acc0ec859f0d1202bc1ad80b90166101205cc58d0b3618da059c903098e086c10e88810e4a0acc0ec85731ef102be39284590b1a006478c85750c66150473386b1080902b644b8d8c812f086410e8059010b33d41428d7880b30a041488d0480531a8c09d85e50f6a21840ac85cf0d66047450d40278b720922011c5e104ca3b42010c4cb1ddd006e1a9834f0c46128a003c5d90b5a092c2fc400380060cdc47782c700060ccc4a1400392a62584011802112c6000c2ce858b075a0ebc00386a10d46006c35b8179004e1a6438d80af0d0218a40618e42804f001c1d7869b00060eac014856480370eac1d789310d562452003c021000e0b3c16082d10c1e250c44983731201001e00d8023000616742c583ad075e1a6438d80270d6e0bbc2a3862d07520ebc00340278b3a162c001869912c61d14011802107520eb449a893b0a461a043148e431c56393405985470d92031200dc0290236006c16789428037008c0108963004e006c3ac8ebd06b2016449d8e61017d016631486e70cb100a60148021125100a636f80290ea6162c01385990752006c1d686370e2a1c3c2a180be8053162c2cc83a9075a0de431b80588047000c4ab4021819602b431780ad0196025c00180850042258c39e802311aa14dc4c58517005208141bd894307ce25e2014c8d50b1616641d483ad005206fc31d870e8053235429b898b0a2e1b4401481cf103221b43fb88768053235429b898b07c221ea010c097000602b44b180cb0e7a008c0108593075a263429180290c5e02e4307894312161c6c1988323065e22ec48e824311e208b430f85768053008c00180850196258c39e80ad012e2634291862f131a23541a0859d0052009c2cc83a90172183c4a1827f06f61c6c6fb8dd106460d0c1748de481731fdc7538ee68167148c1ff8409079215aa04bc0ad019616742c5800300461a641a08963005200840138599073e0ea42c983ab075a0ebc340852901660ba405c80970c1e09fc121810912c6032c05685290172025c4a180030046151c2a880c50e461cea04bc0970272042a05cc9630046032c05680b301fa14dc1a080290b3a0ba429486810b16000c34c8021004e16641cf83a90b260eac1d683af01720484307894304fe090c06681099c82391c7138e311bce376c6df866d02120ecc1da85db0c26152a066c7590b1616641d483ad0ae6033431d8404819b06fc77940b98a521a0439e86d107520eac1d686a10d3a1a7c3518179110e05ec05c80cd0ae6385c09b41218a52042e39e86e70f1902ce0598085021614dc467410b87560ebc355800309b903361d680c31e2a20642b9886d1c76105437b40c387c204da05cc39f07520eac1d68e411c4e38c41f083e507661f941e840b3815a032c29489630d0216742c5800300461a642cc83a9075a02cc7208e27081218ec72640b3875e032c4b18681015a16742c5800300461a641d4854f0a8e046c0df81bb08f60d7c40d40ad92c6032c3688003070e0eac1d780ad016614dc4b5896f0aae02e4355896d0df61f140b889748173000c4b580cb015a02cc4b1853712de246435185570e7a1b441c3883b10be20f443189748167021446840ad815a02144b180cb11b6000c46a86810e321cf436880b306c6104437c81c70ce102ce04289630196236c00188d5012e183c13988c6815b25c40568183019616742c5800300461a641a08963004e16644b5896f02ba1a0404b860f04fe241c1398dda815b032c011896300060eac1d683af12d625c42a38f510e5602cc3558125015902ce0018963019625ac4b8809712860cc427040ad80520084013801b07560ebc268814909821cda04bc6d103fa1bfa042c18f0b3a) (ReplayFast.packedGroup 6 0x2f3c33184571782015c01b8bbb008216e4377807d0d0e216c3bc812702a609540c6800480fb030c01e8037177615742af86e500fa1532040c0c3007a00dc5dd855d0abe152403ec1bf051e2efa02bc0c3007a12542458bcf07e62f1a028c099018600f422b803700a2001401c817b00ae321c611804104ae3c3c31e8a450f3a1204356876f1d223b5202bc0370132047c028800502f600e4061803d08ae15742b0805700f60684083807d042216b478780a10f2e1e743cf880709be0e94061803d090212ac24b8c91191205dc080846f0f2a0fb43b2407d818600f42ae855f183616ac03e84810956125c2188c33184a1f7c3ed817902021dec42686870de204a203ec0c3007a15742b0855f09c2151c35686c10dca171c619407b8186119401e4057800a05ec01b855d02a605a40d0810700f6095c787879d0ede015c03e407b818600f460d85ab0c7e30941f98fc9186606bc60a40518aba014422a8c2280a3030c01e84570aba02042dc86c70d2601440a780d504ba30140aa815300f63b54240863c82ab030c01e863f19560fcc7e48cb1035e3192028c6c700a215742b0800d00be06340cb84dd02a630042408e08829f16e41298532823f28c42ae8306814316e40bd82570a66035412e40998aba026472a409d8fae20143c882c908a5026621e843a81271bc42ee4067818600f4612813f17e5015663a8fc918b9014e129863c806f0c0c01b80530aba158426f833d1dc5014e01b826900c2096c0648053000a16ac01f80390902024c5e78053006e09a400285ab04b603241228061007e00e42408093018600f424b8bc70cc604042d5803f0072024c1de80671c12140c3ea87df100e1dec0ae8e7b03da1722029c09d006e09a4002803904b60324030824506021cd439781e10abe06845e0817b05f60bb462f835301fe014c30d8c8500aa09e46274055874a084c04c843680a731bc14b8c8e806f0c0c08f80a100aa0c0417d80c3007a014c2548497006e324208fc0a100aa053c03080050602030c01e872f0e4e115c17d83030342323c63787111922169c37980c3007a15742af854d0a8e063c24b84eb1911028602a814f00c20014061803d0e5e1c9c2ae855f007e047c17d83030e220554240849702e202842a6818f032204a43bb87db08622f342048bc4832303fc0808187081232da0b8c14f000a018402a82fb06061c9c397871102aa1204061803d092e16ac01f8039077e1f5c3b0817102022f1c2588cb682e300142d58061007e1c9c397830305f61c440aa8481077e1f7c3bd80c3007a15742af81ef025105560618e6b0079047e02a811f06020c0c17d8053818600f439787270aba076c0f0855f00a5047e1808055018600f425582fb034d025651c85dc80ab053c03080050602030c01e85530abe189c30d82fb1db601540d0830d023e0e842d5819d090212ac24b81a502f610c43ea87df0fc2201c3bd8295175631cc6408c75081602543318101094e39ec385815d02e2140c3ad873d0d9e07b40c88f7702aa1a842c0821310ea21b441e83f1008a10d40e941a5977e2f3c5e38bc509363b040d2419d86023b6c0618f910079015602a8a12823f076c0f081c1000a06841868c6f033a030c01e855d0abe3e442a684ab092e1b94648811f1911053e2e08ea305f6076c36381e70e4e0e740778c57064e053a01bcc6f17fe2f746478037191106be2da8a92829f1cd40f3825f0572053a0d3c0c3007a157c0ed81e103821574393872f084504667e48c4c813b030c220803c8127093c0d3406780ce084c08080390746157c24e81190faa13cc30488070eb6027404983ed07fa2f120d5c0c3147600f20d4c0c3007a12a42ae85610d8e137206ec0c3007a12ac06e41a789e610c20d2c5ab0989068e061803d095604ba0d0c1a1007e00d45dc41a197fe00c45e0419f9f72325a0ccc03f02523b041dc419782d206362ae85610d8e13920bcc6630cca05e461241898c16183460f8b4b1825061e2b0855f18c63ee465041838ac2157c6358fb9196d05fe0768f2d0ddd05e67e48c1482e339f401f8e988267318c632842b18c104be35f8ee28187030c0b88782818705fc061850703b607840978133030e05e2099c1710a0e076c0f0855f031206640998333038a065c1ac85ef0f0a14345a6412f9f96030e0b8850703c2157c0bf818302fe141c0ed81e1025e071419880c306b205c42af8197031a17ba0ccc8e51719065e592850d165906360b887850a1a28fa0c1c0c3030505fe0bf81710a1e28fa0c4c1710aba157c0c18b7f1712144c5bd41878a0e1cbc393838102661c4c3488ed48307060c28f85091705060e5be850d16f105fe0b88a6682eb165c2c4863682e305c42ae817f0802101c040817502e205fc2ae8455081e10044228be282eb05c4578817482e3157c7d7817107ed05fe2ae817f190a104c183417f8aba11540ba8c9f108a106c5f0417d8b8a18da0bdc05d00be01120bcc381038905de331866519123f2462f417582ea10642068c9e82eb329c2008cae82e3161c2af80a107f20f140b88c8f084a2f720b8c41f08422fba0b7c48b091a37dc5088e1282cb2cac1678b8a82bb0404245846c82b302a4312827a829b017c07085cd160d0006000800d024d0276080846e80d7027403541499a4a1ada0a2c5e1043616f435e86b90cde)))) (q (q (ReplayFast.packedGroup 6 0x1442da855d0ac2198c31f84a50a05002e00680510b6a00fc24a83bd0faa1f843ae802f0002159c01b824500ae157c01c80110306318430d85bb030e01f417a800b186e087430e85e10196197c28186ad0bfd004602885b5007e12541de87db109a1f7c3bd87d50f5600042f5802f00f215742b0855f0cca06bc07f80d710420b742818687071239440f6873d002239cc0598b9880731f843ae802f0002159c02b85610abe087c16c8fb90306325c30d85bb030e01f417a800b1886187401185e105c2032a006c0510b6a00fc24a83bd0faa1f8401780010ace15842af800d0072015410a860d00ca01f45188fba80fb015c21e85610abe061c32581330856067a032c0510b6a00fc24a83bd0fb621343ea87ab000217ac01b83a10cca06bc07f80d70a061a1c41b873d045e024202ac00d00a216d401f8495077a1f6c42687df0ef61f543d580c300aa19940d780ff10420b7434381ed07e901560288001006e091402a85c70d5a181202dcf6907e1015601c800d00a21254061803d0de601540d5818f037e2f5c0cc403980a216d401f8495077a1f6c42687df0ef61f5440380010bd600bc03c86631cf6177431f815d0a0607b43758e72801b02ac2e58056801704646294001806e0144002800107be2d2c7d78a31001a092c01c8495001500e601c805b051a33141818c3080b72f4c1818bf0807303641818c12801b00045188faf07be031c0068cc517e20a3406c400d800a016c005c00114623ebc5a5802f001600e40b6800c807300047d7805700a200fc002807d1eca1f5c3b085ab007217d428186530cca060a006c0c3007a1ab476a849717ca314c1468cb6801700041ef8051007e001403e8f650fb621343ef877b0faa201c2d5802f00f20192000c05700a200fc002807d1eca1f5c3b087db109a1f7c3bd87d5100e16ac01c802f00f2030c01e800d0002329c32985f50d5a002c063805b195205b476a84971942019608086631cf61c2c2ee863f02ba07b478b813d1741002e002824f006d00060028037005e000400580450496018e0958c1c80170034000800b00ae01f4088400b80ae014401f800500fa3d943eb87610faa1d7401c80370ca617cc6188007008a031c2158cc507a6140c005857f0371000602b8051007e001403e8f650fae20143ef877b0faa1d7401c8037005e196c12780450192016c21583d308a6000406a81531db1003601b8245005e037406080a1000a00dc1278ba700ae014401f800500fa3d943eb88050fb621343ea87e10eba16ac01c8037008a031c02d842b18660f4c0bc800b001a019403185030d0e0fbc0cc85f301c6114206ec037048a03740508c1e81bb030401740a1800a015c028803f00fa3d943eb87610072128203ec051000a16ac01c8037048a00fc02b8415082e0ffc03e83bd0fae1d840498ca717c23b6c25081028127014402b8417082a3ebc5188bee810f157c662861b195101f602b805107fe105c01784951f6e28c406e8ca8806f014401f8057018600f42ae855f006e3ac403e80050b563d941dd83bd07fe3edc24084950a8e28c46538707195101f601b807d00a200fc04383b91cfa1204049812f1865021e050802e806f01f401787d70ec200dc04386ad01e20014050c10304d60282081c05700a20ffc20a855f1862186c60f40f181e20142043c0a100ae00bc2ae856109ca021c4f340a180ae15742c84037806e040c04980a082071f5c3b0805700a2001401c85ab0fc503c601c8ec8814301f40d18c32806f03c4049803681330c2c017403781e201f4050809900a216d43ea83a1005e05e40818c31031204141328c11042600da082c07d02f201442da87d50742158455a8ab711da0f2c41b410380fa1d7402b802f0abe186c60f842b05ea30441328abc81e31f5c3b080a1013201442da8057160e0012050c12b005d026602885b50fae1d8403e8057183a024c00280390fc5024e017826b156501f602886ef0f3a1f742dc803f00ae3ac41dd867500fa2fbc1ff8a31194d01f62af80c3007a186c02880570c7a19d4240849507fe29ac654407b84d63b6a02bc057020a00ba02bc02f02da1ab402880c3007a15742b084df0d8e12042568005020e00e42d5803f077a1f5c3b08ec90bea0ccc194805705a62c6a02bc02f00f20b4c3a58a1d0d5e2b8a029c06d04ca3c72028c051005e030c01e855d0ac212a40b684de80a3157422a802f0256320c6438051190a10ac2ae8b5b190e00bc0958c8300a232142158b4708962d72028ca3107ae321a01bc5db106d00be01b805300ae306c0d4800501e230740288bd31776003c08e807d005e30c202bc051006e014c5e98bbb00ae1ab436386c1001e30cc0bc84950c21015e771803700a61a4c5f980c3007a15742b084ab092e30cc61285b508fe18fa029c29100a2015c03d808117a23edc029408181860f3401e407b80a2030c01e807b0102003c0838bdd096e13da040c6c703521a4c5ff407b80a2047403d807d05222f7203ec0c3020600f203dc0c3007a01ec2548bdd053e323a03dc11d018600f42ae81db03c2157c2a385490702070202bc05105222eda028c037018600f42ae855f08ae01445dd8bc10b72010403d8bb900ae02042558497179e2f1c080807d0f3a1e6c3bc884d012604a203ec051018600f403d8bb90102125c5e381010956) (q (ReplayFast.packedGroup 6 0x16ec7c680848037013c29e4009802200742bc802f006a0a0c14b8d81185a33546d684a3013e09dc12c858f0012212c075801b01821eb200dc0eb0e3e09bc19280408013004400e8579006a0a0c14b8d810946163c6d6802f19aa096404f82770d060024133801b157602441374035805e004400e85791b1633446c685a70caa09641438d7902b2128c6c385870116013406a8e631b06102401a83e3097201a455d8d8500e635ca045c011003a15e46c682871af2128c2c381591b0e362c2d3802f19a2090406a8e631b06102401a83e3097201a46c283db1ae500be008801d0af2022c14182971b0230b40ac84a3013e09dc6d1858f06e200bc07486831b4e178c21c8d9c8117004400e8579182e362c6c68655050e35e40ac84a3013e09dc2c78371005e03a46c485e301722d72017c0430ee63dfc19c8203030200bc04540c184de0cac020c243008206047c24091985a0c64020824304022dba004c011003a1a0c120877304de0cac51e800905060a5c6c08cd51b4e36740ac80e113e2368a004c01d0022362c6688d8d1b1236140708287097235e40048090811b0a0c14b8d80803b023400e40b99b0e10ac6c240b186da2c82049c5ab0af502160428283052a33ca048c1591b0d01ce1958a3c803b090405982410022016400e8093087a01cc14a8cc904b20242039c01100b2090475e8cf519a2096406d807313d20cec195833904de27b44e789b104560ac2049c01d00220164049829519f2332432d880a8127004402c8d8919ea037c32d89ea803b004400e8011182e33d41428d791726028c052809280b3362c14a8cfa803b0a0c14a8cf301722e4a00ac05d0bb2096401a85ab01610046147828105260a4400a884b01aa00746e78c7d1a2e1884251858f0b0e188c00886a70c0636dc122826d19c601743f98df70b7214ca023c7f31bed007642580150b760074013c20b1d720e7434a86c50bf9007642580d5002a0a04147801d1ece21146e2871f04da098c66d80271b6100762dd828f1f1a016200ac293051e011c00a801d01d203042148371065e1eb2060c01d011b1fa41b8401d808e090475e845e802b0a44149828f17b2016468b8b93002a007405180a501820dc410580ef000a0584197808c81830a3c1488d1504aa0904048c32f00e7270415f8a84808f0a4c140828f01820dc4061820b1d7202447b384a31c06383c2c782550b5a011c6718073006605346fd404781820dc4197804681870dc475e80c105260a3c0618f671caa380a061c281051e06c46e6865b0ed903061488293051e016468b8d111726028c1b88ebd0142395205cc16d0a6102ce07280bc81631e842fb82bf0b9902460a38dce808f0a4c1478047016205647b380911c02380c6fd87c70856395c56340b185260a041478dcf036237346e38a9d0cb609546e4842b158d028610580f4813b193c6fd40998b763e3204ac0430a790246021806d0121024e298816302d60012048c4a3013e163c13b801f0056090c0c282e70035021e08981508103081c067800480071714001407d897e132c5038dfa80e301d4038800480f3095c31e403f807e0ef43ea87ab00f20c4418c82db1bc501ee70984950c7901e6130806d02da01e46c684610fe101e613081231bee05b4036823d06063b6470982ed01f2378c19f86650d5a140a034c2590bb213ca033c06700d235a42478d5680d3120c2428d5c80cf11d46b64065902e1f62031c0eb007101862dd811b0bf50006000814480b7000405c405780021f9a02ac0010531014e000834a80a300041574045800219ba020c0010bd100f6000838e80730004096403780020452017c00100d1008e000887e8023000435d400f8002042a006c0010d85002e0008738800b07a4000c001001600140408bf2800b00bc00080050616003a005c291000b0004017855d0ac20014240800b17962f42005c00100ae01440178a310016159c0068c0318020ffc21580110cea02741f44011800200bc1858bf2801b030c01e855f0aba1204261400b89020004061803d0aba157c2618106800b002c5188005010201442dc800100ae00bc0838c030ace0ffc0088c00800b0004028802f001a16ac2d885b5000a008c5f9807b1819008e01780c3007a06ec011826b1db608ca011c0c3007a30c43358c32801b28c4000805700a200bc061803d0046001408380610206307c1db87d50fb61d743f0884d00720114063842b1866003401b86848073014402b80230002018408183b70faa1d745188c1f005e0bd40314023805e159c51880430002015c02887350072008c02983110082040c60e8c1f17e6019c1db842b0faa1eac3f082db0c963054609810f013e034a020c02f04ca3a9201cc02f0ace010401c80991839010604c8c10807328c4017830b00ae01440818c1f076e3a2417a400b80022f44005830117a500de35681668017000402b8051005e030c2af85b900162fbc30d83d917c2159c1ff8bdf002305fc076842b0139002e02880410b72030c01e800117a204fc5f280570aba157c20a885d0fb60a744268bdb033606f404a8bf0800300dc01c8a3107be002c000802f010e2fc414f801080730144005802f0002159c02b8037195232741ff80b0806f068c0004011861630ca006c57f0afa016a005c05700a20034005841507fe024c0088186801b) (ReplayFast.packedGroup 6 0xa600880090286026c0068147087a0e4c00f80cf0c2e1f3407580351d7218dc1a385c30dbe00cc11580090f46008411a82cf15c6297419b8335061e2c7c50e82d90b9e0ac409d81ed0f722c6c3c087531e4a056c389400d801a0044004814301360d4404d804301a60e4c07387cd068e015c0c281131b52051a006c0290bc216ec0048393028601840064045808a02c452e404586d20d9c53740298022189c05580010012050c0148cd11b12362c070865b13d6033c3e682291a5a03dc1388b69163a07ac150874f0f520e5a014c011028e00a405e837f06ad00a600880090286026c01f804b0002033c1148d2d016a3bf41ed8a9d0f46008411a82cf005206cc5718b1b1626287452e8c211b3e366c69b813b0e9610cc0c9852510f90106000808d015900fe05d8583017d00f60678617008100ee30b817c806b03ac02d4033819e0e4c05a81810ffa00f4090807101fa0424043402985960b3c52f8b27154207cc19a82cb059e00245938aa1143e1d2c11a8ae5066e05941c1865b0051008e0008d3f052e34ca00ec9ef059e274a00ac09f0c4a3b3c0a483fc8023004421e8009002a033c00085790726008c115801d19ea00cc74d81d705e203bc0408201041a1e8c0108235059e28745718b1b05620cdc58f4033801200042bc8015019e008c0a38eb904c21e8a00ec015001200042bc80850c3a033c011801d1d360a5408686370b8a190c016cb51059e2c42011c1430571007600882610f463af422a4011800215e400e80150012033c07a82010142000402c801119ea33e432d802194da0d9c58e40118002016414a8d89002a002406780f3014215e4008865b052a00042d5803b082e0eec3d187d7048a1d840498b070ba2178c6c2401b8726006a00ac0270002005414a802f19f1006e2e1808f008a18d200ac001004e0052007c5bb0c3a003a00ac02f1b11004633c8d82800f0f6c6c240018012001c00880cf00020ae4363804880071cb400f804301ce020c098811706a500060048011000e0a4c14782810006373c1488d17008e03542dc801519c610a400d809d0bc20ab4067839300ee018c000401b802a10a467185b901aa380c1ed8dfb00be0f0c1ff810d1c0100562dc82ad019e027c1c9804300da039c0698039006e354c703848b007d00460038293051e0a040018dcf0522345c0048011004e380c00a8db7048e027c2dc809519c6017407083c307fe052c7004011813e0e4c00f82ab055a178400884290fe637dc05e8023000300b400086e8802b006c6fb4011808609940368f7f006a0222003c293051e000c00482a31c1e09540108db70022033c15c80490d5a00547328843000d00560e181ad19c60e9c6fd401180060a4c14780211b6e002470782811b9e0a4468b82a3003637dc0088ce3002a0b441e0402180660a4c14782810006373c00482ab1c1e16b412a82911a2e027c1c9801f00aa00846fb804f009a03ac05f818f1cc63cd42c384810536060403880630056354c07d8194809b013c3bf80f68043015467180d50556383c12a8393009a03ac010805b8096016a010cd530c7a025c2458dfb0042381a02dc06300d601c2026c0550556383c12a809f1c0603dc100805b07fe104c05f8e011c1a012c31284fb1aa60134703405b8762127a02ac2ad0556383c2d68255013e0e4c00f804300da034c07380fb007200dc6a98e07017e063c09b81c502de0652026c48b0c7900d60ff805a80670a4c14780030522345c1408dcf003637dc00482ab1c1e09541c9801119c6383c05e80231aa600b401988270c7a1e5c248848b0eba383470381b700fa02ba016c07b1aa5008e04f8023036a01d401c401180220a4c14782810006373c14885b71a2d004614780030526383c701865b0502373c1488d170a7a010c4058ce28007004430e8009003e01340678041000616ec007c00f0c69000e001884500220d1c004804d019e035430e828f07260ab401680e9028e03ac31b80550dca16142e18069046a08dc03180351bea337c6fc8d470066025c6f58eef099637c424684ee806b1b7c0ba828f006a1d4c0b9406f96c20b3c58a406980d207740ab831f1b5100b600188450022027c004804d019e1874147801f00e6091411c81470dca01e411480f71dfa08040ba8637017e023c2d2802d066e088c3cd884d00de18f46f78df51bf212d42be868680f3027c1a38393003e039c09880cd00ae044c6d44073855a027c1c9801f00e6010c073806d08c2034c084805680e734b43d14003802218742398002801f0e4c15685e1001d000e004804d019e004430e8041051e0a4468a8009009a033c06a801f00e608e40458ccb02ea000c0478d0d1a32025c03c8d0f09123bbc2658d1281170984039c04d028e3ae43d140418f320ae201ac245006a0d3400283350c7a021c26784cd008100d66d487fd031618f424088390a9200d423d4069813e00241c9803d000a02fc1a6804b061d015612a825319c1003e2fe8135001d013602680b306ad01361478291005e3444013c02708b901163818044808311ec02a8035892a019a008c009002211640d8802f9caa009e75e83568023185c3cc87cc801300240088371109616ec0134011801200442bc803505060a5c6c08c2d005d00d600885790012305c6c682871af200be31084a30b1e161c311800c803b))) (q (ReplayFast.packedGroup 5 0x2b8a004c0cf054600641c980010056003c1068037002a00b400b8381037e019425e835500160024037400f844208ac0008359000a00fc21e82b10bde2b8a006cce5012e3852004c00900cd002e7248e2b1c8637a405b8e4c801312542498e2480070cdc001400596360b3c5b440038092000c130832f09f20d5a001c00500060cec01d835680070014001826f009200243e6800b1af900262e28f8c800b000c1378237046a08e4000800906ae0cec024800500170d5c1558459000203141c88e54800b0cec19c839907360a8c00c83931afa1874006801b000a3a1c00784cf099a014c005827501521c042fd84ff0dc5003e00284e300a2054401b84bc801b0d2405281408013000c067815e80070cbc0a1835700021f340018346800f0cb4158400386ee051a000c0030002200a001c001047e029a000c5af000227e40008009001a11ac27c832f05720ad4051800308b2001c0a58404801b007c23584f9044a342409c40038012007c000822708d60ae415a81df04f2089409c82e30c3a000a004c25b0001001e00e82cd05a22ca2001ca690c75000600080270005000600880030012033c00082b901d61c941ce85be8003004400180eb000200a41ce82630eae1812000c011000603ac0748009019e0354006804100020e4c0078cd11b1a362c12c8655157608dc01c8023006212e4003400f801203e4008800301d20034000829719aa0104004839301d6033c3d182370072008c0188dad04b203541ed8d9d00be01fc3b587710eba1f7c77a8455001e043402780b51b4616cc6cc80450042214c01282cf0bcd003e0068041002200241c9800301d6033c01c809f003e02fc7ba81370f0d000e008800d0082027c007804301760024009800f00220034020809f019e039c25782b90e4a000c1ce87a28027003c00880430975003e009800f005d004e00680011b120a5c6d3400f8012003c008801f019e099c25782b90e5a004c4238124801f003c0198263014d00ce007800d00021a0c1158009014e0d5c4f582351d7a0cec19c8aed16d22dac51082b1027607ec1ea8fa0801f0024696800f0053098c3d1400f801a010400482ab01ee07ac2c18efd1a5a08a4000868304561e8c5b48021163a288453682350e9e2bb41cb867702761f2c5b587d30f6a2d8423884d516c900360088009001a00f4068800f0b760034004809910d20ad2007c00d04de0034004803d014d00360088009003e0034007802909da050c04d400f8b76003c43487cd08b100a6008800d108a000400483930286116406a80cf0c2e1f3401a80290c6e34cc6688d831b1616942e182591b1e125456f805f000d) (q (ReplayFast.packedGroup 3 0x1b1c00186050001000e19780010d8e0dc402484f904c6000600180011005000e19783710003000405380f90f46000600082fb065e0d5c19b8003009213e411c823508d1000e07c846b04de08d411580cf000603bc791820d00020d6419b800504421ccc003800a8007026c3e6826f046e0a8c00c80010006013c0158e630b0e19a400b4003866a000417582ff05fa0cdc04d80ab0f9a09c41378237046a08ac06a8003048a0d643998221001202d4016800b059e18b43a2800715c629740028fa1027607b411487b90f661edc21e83db16261e043d388510c823c94150865d0c7a0032005caed0cee2c72003c2cf000e) (ReplayFast.packedGroup 0 0xc00080a680070cbc1ab80018002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24151 : (runProg 6 (evenMask 217) (s24151,get4 s24151 0) p24151).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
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
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h86 h88 h90 h92 h100 h102 h103 h108 h120
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s24151 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3686,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z786 79),Z4920,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1926,Z6136,Z1926,Z1926⟩,⟨(R (R Z2696 u100 100) u120 120),Z7710,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨(R Z165 u36 36),Z3885,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 (R u22 Z1077 22) 24),(R Z5190 u120 120),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2136,Z6532,Z2136,Z2136⟩,Z2977⟩,⟨⟨(R u1 Z415 1),Z4324,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R (R Z5653 u36 36) u100 100),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2344,Z6929,Z2344,Z2344⟩,Z3212⟩,⟨⟨(R u79 Z647 79),(R Z4636 u103 103),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1545 90),(R Z5809 u102 102),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2520 49),Z7200,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z864,(R (R (R Z5018 u36 36) u100 100) u120 120),Z864,Z864⟩,⟨Z1942,Z6205,Z1942,Z1942⟩,⟨(R u113 Z2739 113),Z7752,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4032,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1101 22),(R Z5259 u102 102),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2168,Z6608,Z2168,Z2168⟩,(R u63 Z3024 63)⟩,⟨⟨Z472,Z4452,Z472,Z472⟩,⟨Z1393,(R (R Z5716 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2361,Z6999,Z2361,Z2361⟩,(R u63 Z3247 63)⟩,⟨⟨Z690,Z4704,Z690,Z690⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5871,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),Z7268,(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,(R Z5051 u120 120),Z967,Z967⟩,⟨Z2033,Z6268,Z2033,Z2033⟩,⟨(R u63 Z2814 63),Z7814,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4104,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1186 22) 24),(R Z5281 u102 102),(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨Z2203,Z6704,Z2203,Z2203⟩,(R u108 (R u92 Z3113 92) 108)⟩,⟨⟨(R u15 Z525 15),(R (R Z4515 u36 36) u100 100),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1447,(R Z5750 u120 120),Z1447,Z1447⟩,⟨Z2387,Z7078,Z2387,Z2387⟩,(R u63 Z3267 63)⟩,⟨⟨Z718,(R (R Z4774 u36 36) u100 100),Z718,Z718⟩,⟨(R (R Z1759 u100 100) u102 102),Z5992,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2571 113),Z7395,(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3860,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u92 Z1004 92),Z5144,(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,(R u49 Z2917 49)⟩,⟨⟨(R u24 Z372 24),Z4184,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1265 90),(R Z5595 u120 120),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2291 108),Z6836,(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u92 Z599 92),(R (R (R Z4580 u36 36) u100 100) u120 120),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u22 Z1508 22),(R (R (R Z5771 u36 36) u100 100) u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7150,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨(R u79 Z750 79),Z4857,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,Z6072,Z1873,Z1873⟩,⟨(R u113 Z2624 113),Z7585,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3701,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u79 Z791 79),(R Z4928 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1930,Z6156,Z1930,Z1930⟩,⟨Z2700,Z7722,Z2700,Z2700⟩⟩,⟨⟨Z188,(R (R Z3934 u36 36) u100 100),Z188,Z188⟩,⟨(R u22 Z1081 22),Z5235,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2144,Z6548,Z2144,Z2144⟩,(R Z2991 u26 26)⟩,⟨⟨(R u1 Z426 1),(R Z4340 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1332 90),Z5701,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2349,Z6944,Z2349,Z2349⟩,Z3221⟩,⟨⟨(R u79 Z659 79),Z4652,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5813 u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2527 113),Z7241,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z913 u86 86),(R (R Z5026 u102 102) u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1950,Z6224,Z1950,Z1950⟩,⟨Z2767,Z7766,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z239 65),(R Z4040 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1148,Z5263,Z1148,Z1148⟩,⟨(R u108 Z2173 108),Z6628,(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u127 Z3049 127)⟩,⟨⟨(R Z484 u26 26),(R (R Z4476 u36 36) u100 100),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R (R Z5722 u102 102) u120 120),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2365,Z7014,Z2365,Z2365⟩,(R u127 Z3252 127)⟩,⟨⟨Z695,Z4716,Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5890,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z7279,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z973,Z5060,Z973,Z973⟩,⟨Z2040,Z6288,Z2040,Z2040⟩,⟨(R u63 Z2826 63),Z7842,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4140,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u24 (R u22 Z1194 22) 24),(R Z5295 u120 120),(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨(R Z2214 u44 44),Z6714,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3124⟩,⟨⟨(R u79 Z545 79),Z4540,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1481,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1481,Z1481⟩,⟨(R Z2396 u102 102),Z7119,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u15 Z727 15),Z4802,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1763 u102 102),Z6016,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2575 113),Z7436,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u92 Z1011 92),(R (R (R Z5149 u36 36) u100 100) u103 103),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2096,Z6440,Z2096,Z2096⟩,(R u49 Z2929 49)⟩,⟨⟨Z392,Z4208,Z392,Z392⟩,⟨Z1287,(R (R (R Z5609 u36 36) u100 100) u103 103),Z1287,Z1287⟩,⟨Z2295,Z6881,Z2295,Z2295⟩,Z3184⟩,⟨⟨(R u108 (R u92 Z607 92) 108),(R Z4593 u102 102),(R u108 (R u92 Z607 92) 108),(R u108 (R u92 Z607 92) 108)⟩,⟨(R u22 Z1515 22),(R (R (R Z5783 u36 36) u100 100) u120 120),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2475 u44 44),Z7162,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3327⟩,⟨⟨(R u79 Z757 79),(R (R Z4864 u36 36) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1886,Z6092,Z1886,Z1886⟩,⟨(R u113 Z2636 113),Z7632,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3718,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4935,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1934,Z6172,Z1934,Z1934⟩,⟨(R u49 Z2717 49),Z7731,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3984,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z5242,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2154,Z6568,Z2154,Z2154⟩,(R u90 Z3004 90)⟩,⟨⟨(R u65 Z441 65),(R Z4360 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,(R (R (R Z5708 u36 36) u100 100) u102 102),Z1341,Z1341⟩,⟨Z2353,Z6985,Z2353,Z2353⟩,Z3225⟩,⟨⟨Z676,Z4668,Z676,Z676⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5828 u103 103),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2531 113),Z7249,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R (R Z5033 u103 103) u120 120),Z940,Z940⟩,⟨Z1989,Z6228,Z1989,Z1989⟩,⟨Z2774,Z7793,Z2774,Z2774⟩⟩,⟨⟨Z269,Z4076,Z269,Z269⟩,⟨Z1174,Z5267,Z1174,Z1174⟩,⟨(R u108 Z2177 108),Z6652,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3082⟩,⟨⟨(R u90 Z501 90),Z4492,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u92 (R u90 Z1432 90) 92),(R Z5728 u103 103),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2370,Z7034,Z2370,Z2370⟩,(R u127 Z3257 127)⟩,⟨⟨Z705,(R (R Z4741 u36 36) u100 100),Z705,Z705⟩,⟨Z1712,Z5922,Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z7296,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z980,Z5071,Z980,Z980⟩,⟨(R Z2051 u36 36),Z6316,(R Z2051 u36 36),(R Z2051 u36 36)⟩,(R u24 Z2866 24)⟩,⟨⟨(R u79 Z340 79),(R Z4156 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5309,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2241,Z6753,Z2241,Z2241⟩,(R u63 Z3128 63)⟩,⟨⟨Z562,(R (R (R Z4554 u36 36) u100 100) u102 102),Z562,Z562⟩,⟨Z1495,(R (R (R (R Z5758 u36 36) u100 100) u102 102) u120 120),Z1495,Z1495⟩,⟨(R Z2400 u102 102),Z7125,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u15 Z736 15),(R (R Z4849 u36 36) u100 100),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R Z1786 u36 36),Z6032,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2594,Z7451,Z2594,Z2594⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R Z5160 u102 102),Z1023,Z1023⟩,⟨Z2110,Z6500,Z2110,Z2110⟩,(R u113 Z2943 113)⟩,⟨⟨Z401,Z4228,Z401,Z401⟩,⟨(R u92 (R u90 Z1318 90) 92),(R (R Z5616 u36 36) u100 100),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨Z2304,Z6901,Z2304,Z2304⟩,Z3194⟩,⟨⟨(R u15 Z619 15),(R Z4608 u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1529,(R (R Z5789 u102 102) u103 103),Z1529,Z1529⟩,⟨(R Z2479 u44 44),Z7173,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3359⟩,⟨⟨(R u15 Z761 15),(R (R Z4880 u103 103) u120 120),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1894,Z6100,Z1894,Z1894⟩,⟨Z2658,Z7691,Z2658,Z2658⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4995,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1938,Z6192,Z1938,Z1938⟩,⟨(R u113 Z2731 113),Z7741,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4012 u36 36) u100 100),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u24 (R u22 Z1092 22) 24),Z5254,(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R u108 Z2164 108),Z6588,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3012⟩,⟨⟨(R u65 Z450 65),(R Z4436 u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u92 Z1369 92),(R (R Z5712 u36 36) u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2357,Z6991,Z2357,Z2357⟩,Z3229⟩,⟨⟨Z684,(R Z4684 u120 120),Z684,Z684⟩,⟨(R u92 Z1644 92),Z5853,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2535 113),Z7255,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z950,Z5041,Z950,Z950⟩,⟨Z2002,Z6252,Z2002,Z2002⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7801,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4092 u103 103),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z5273 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2181,Z6672,Z2181,Z2181⟩,Z3099⟩,⟨⟨(R u15 Z513 15),Z4508,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u92 Z1437 92),Z5743,(R u92 Z1437 92),(R u92 Z1437 92)⟩,⟨Z2380,Z7047,Z2380,Z2380⟩,(R u127 Z3263 127)⟩,⟨⟨Z714,Z4769,Z714,Z714⟩,⟨(R Z1734 u36 36),Z5960,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2551 49),Z7375,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z989 24),(R Z5135 u120 120),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),Z6344,(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2079 u100 100) u102 102) u103 103) u120 120)⟩,(R u24 Z2877 24)⟩,⟨⟨Z364,Z4172,Z364,Z364⟩,⟨Z1235,(R (R Z5454 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u108 Z2275 108),Z6777,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z4568 u36 36) u100 100),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1500,(R (R (R Z5762 u36 36) u100 100) u103 103),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7133,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u79 Z744 79),Z4853,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1813 u100 100) u103 103),Z6058,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2598 49),Z7484,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3635⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R Z1071 u86 86),(R (R Z5169 u103 103) u120 120),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2131,Z6524,Z2131,Z2131⟩,Z2961⟩,⟨⟨(R Z405 u88 88),Z4240,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u90 Z1324 90),(R Z5644 u120 120),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2319,Z6910,Z2319,Z2319⟩,Z3200⟩,⟨⟨(R u15 Z632 15),(R Z4624 u103 103),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1536,(R Z5797 u102 102),Z1536,Z1536⟩,⟨(R u49 Z2511 49),Z7191,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3418⟩,⟨⟨(R u15 Z765 15),(R Z4913 u103 103),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1919 u102 102) u103 103),Z6120,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R Z2671 u36 36),Z7696,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z787 79),Z4922,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1927,Z6140,Z1927,Z1927⟩,⟨(R Z2697 u100 100),Z7716,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z173,Z3886,Z173,Z173⟩,⟨(R u24 (R u22 Z1078 22) 24),Z5211,(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2141,Z6536,Z2141,Z2141⟩,Z2986⟩,⟨⟨(R u1 Z421 1),(R (R Z4330 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),Z5659,(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2345,Z6930,Z2345,Z2345⟩,Z3214⟩,⟨⟨(R u79 Z648 79),(R (R Z4638 u103 103) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1550 u86 86),(R Z5810 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2524 49),Z7238,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z888 u26 26),(R (R Z5021 u102 102) u103 103),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1943,Z6208,Z1943,Z1943⟩,⟨(R u113 Z2744 113),Z7753,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4034,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R Z5260 u103 103),Z1129,Z1129⟩,⟨Z2169,Z6616,Z2169,Z2169⟩,(R u63 Z3025 63)⟩,⟨⟨(R Z480 u26 26),Z4456,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5718 u102 102),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2362,Z7007,Z2362,Z2362⟩,(R u127 Z3248 127)⟩,⟨⟨Z691,Z4708,Z691,Z691⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5872 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z7270,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5053,Z969,Z969⟩,⟨Z2034,Z6272,Z2034,Z2034⟩,⟨(R u63 Z2815 63),Z7817,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z300,Z4108,Z300,Z300⟩,⟨(R u24 Z1191 24),(R (R Z5282 u102 102) u120 120),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2204,Z6708,Z2204,Z2204⟩,(R u108 Z3114 108)⟩,⟨⟨(R u15 Z531 15),(R (R Z4516 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R Z5751 u120 120),Z1452,Z1452⟩,⟨Z2390,Z7079,Z2390,Z2390⟩,(R u63 Z3268 63)⟩,⟨⟨Z719,(R Z4781 u120 120),Z719,Z719⟩,⟨(R (R Z1760 u100 100) u102 102),Z5996,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2572 113),Z7421,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3861,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u92 Z1005 92),(R Z5145 u120 120),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2084,Z6420,Z2084,Z2084⟩,(R u49 Z2920 49)⟩,⟨⟨Z380,Z4188,Z380,Z380⟩,⟨(R u90 Z1267 90),(R (R Z5598 u36 36) u100 100),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6837,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3175⟩,⟨⟨(R u108 Z600 108),(R (R Z4584 u36 36) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u22 Z1509 22),(R (R Z5774 u36 36) u100 100),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2454,Z7155,Z2454,Z2454⟩,Z3324⟩,⟨⟨(R u79 Z751 79),Z4858,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1875,Z6076,Z1875,Z1875⟩,⟨(R u113 Z2632 113),Z7586,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3703,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z792 79),(R Z4929 u103 103),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1931,Z6160,Z1931,Z1931⟩,⟨(R u49 Z2706 49),Z7727,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3976,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u22 Z1085 22),Z5236,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2145,Z6556,Z2145,Z2145⟩,Z2997⟩,⟨⟨(R u65 Z434 65),Z4344,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1333 90),(R Z5702 u120 120),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2350,Z6969,Z2350,Z2350⟩,Z3222⟩,⟨⟨(R u79 Z660 79),Z4656,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5814 u102 102) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2528 113),Z7245,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z917,(R Z5027 u102 102),Z917,Z917⟩,⟨Z1978,Z6225,Z1978,Z1978⟩,⟨(R u22 Z2768 22),Z7768,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z247,Z4052,Z247,Z247⟩,⟨Z1167,Z5264,Z1167,Z1167⟩,⟨(R u108 Z2174 108),Z6632,(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z485 u26 26),(R Z4480 u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u92 Z1425 92),(R Z5723 u102 102),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2366,Z7018,Z2366,Z2366⟩,(R u127 Z3253 127)⟩,⟨⟨Z696,Z4720,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5910,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z7288,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z974,Z5062,Z974,Z974⟩,⟨Z2044,Z6292,Z2044,Z2044⟩,⟨(R u127 Z2847 127),Z7849,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4144,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5303,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨(R u108 Z2217 108),Z6720,(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z551 79),(R Z4542 u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,(R (R (R Z5755 u36 36) u100 100) u102 102),Z1482,Z1482⟩,⟨Z2397,Z7120,Z2397,Z2397⟩,(R u63 Z3272 63)⟩,⟨⟨(R u15 Z728 15),(R Z4810 u120 120),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1782,Z6020,Z1782,Z1782⟩,⟨(R u113 Z2576 113),Z7437,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1012,(R (R Z5152 u36 36) u100 100),Z1012,Z1012⟩,⟨Z2104,Z6444,Z2104,Z2104⟩,(R u49 Z2930 49)⟩,⟨⟨Z394,Z4210,Z394,Z394⟩,⟨(R u92 (R u90 Z1315 90) 92),(R (R Z5613 u36 36) u100 100),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2300,Z6884,Z2300,Z2300⟩,Z3188⟩,⟨⟨(R u108 Z609 108),(R Z4596 u102 102),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1516,(R (R (R Z5786 u36 36) u100 100) u120 120),Z1516,Z1516⟩,⟨(R Z2476 u44 44),Z7168,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3351⟩,⟨⟨Z758,(R (R (R Z4865 u36 36) u100 100) u120 120),Z758,Z758⟩,⟨Z1887,Z6093,Z1887,Z1887⟩,⟨Z2647,Z7688,Z2647,Z2647⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4936,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1935,Z6176,Z1935,Z1935⟩,⟨(R u49 Z2719 49),Z7732,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z194,Z3992,Z194,Z194⟩,⟨(R u24 (R u22 Z1089 22) 24),Z5243,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2155,Z6572,Z2155,Z2155⟩,(R u90 Z3007 90)⟩,⟨⟨(R u65 Z446 65),Z4368,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1356,(R (R (R Z5709 u36 36) u100 100) u103 103),Z1356,Z1356⟩,⟨Z2354,Z6986,Z2354,Z2354⟩,Z3226⟩,⟨⟨Z677,Z4672,Z677,Z677⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5835 u103 103) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2532 113),Z7251,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z941,(R Z5035 u103 103),Z941,Z941⟩,⟨Z1990,Z6232,Z1990,Z1990⟩,⟨(R (R Z2800 u102 102) u120 120),Z7794,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨Z275,(R (R Z4084 u36 36) u100 100),Z275,Z275⟩,⟨(R Z1176 u88 88),(R (R (R Z5268 u36 36) u100 100) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2178 108),Z6660,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R (R Z3094 u28 28) u44 44)⟩,⟨⟨(R u90 Z504 90),Z4496,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5733,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2375,Z7042,Z2375,Z2375⟩,(R u127 Z3258 127)⟩,⟨⟨Z706,(R Z4748 u120 120),Z706,Z706⟩,⟨Z1729,Z5930,Z1729,Z1729⟩,⟨(R u49 Z2548 49),Z7305,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z982 24),Z5115,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2053 u36 36),Z6328,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2871⟩,⟨⟨(R u79 Z343 79),(R Z4160 u103 103),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u24 Z1200 24),(R Z5310 u120 120),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u108 Z2269 108),Z6757,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u63 Z3138 63)⟩,⟨⟨Z565,(R (R (R Z4556 u36 36) u100 100) u102 102),Z565,Z565⟩,⟨Z1496,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1496,Z1496⟩,⟨Z2401,Z7126,Z2401,Z2401⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z741 15),(R Z4850 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),Z6036,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),Z7459,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),(R (R Z5162 u102 102) u120 120),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2112,Z6504,Z2112,Z2112⟩,(R u113 Z2946 113)⟩,⟨⟨(R Z402 u88 88),Z4236,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u90 Z1321 90),(R (R Z5622 u102 102) u120 120),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2314,Z6902,Z2314,Z2314⟩,Z3195⟩,⟨⟨(R u15 Z620 15),(R (R Z4609 u102 102) u120 120),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1530,(R (R Z5791 u102 102) u103 103),Z1530,Z1530⟩,⟨(R u108 Z2491 108),Z7177,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3380⟩,⟨⟨(R u15 Z762 15),(R Z4901 u120 120),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1896,Z6104,Z1896,Z1896⟩,⟨Z2665,Z7693,Z2665,Z2665⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4999 u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1939,Z6196,Z1939,Z1939⟩,⟨(R u113 Z2732 113),Z7744,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4016 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1093 22),(R Z5255 u120 120),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u108 Z2165 108),Z6596,(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3018⟩,⟨⟨(R u65 Z452 65),(R Z4440 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1370 92),(R (R Z5713 u36 36) u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2358,Z6993,Z2358,Z2358⟩,(R u63 Z3237 63)⟩,⟨⟨Z686,Z4692,Z686,Z686⟩,⟨(R u92 Z1645 92),(R Z5857 u120 120),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2536 113),Z7258,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,Z5047,Z960,Z960⟩,⟨Z2003,Z6256,Z2003,Z2003⟩,⟨(R (R Z2804 u86 86) u102 102),Z7802,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4096,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1183 22) 24),(R (R (R Z5274 u36 36) u100 100) u120 120),(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨Z2182,Z6692,Z2182,Z2182⟩,(R u108 Z3105 108)⟩,⟨⟨(R u15 Z518 15),Z4512,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u92 Z1438 92),(R Z5747 u120 120),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2381,Z7049,Z2381,Z2381⟩,Z3264⟩,⟨⟨Z715,Z4771,Z715,Z715⟩,⟨(R Z1735 u36 36),Z5964,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2568 113),Z7380,(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3848,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u92 Z998 92),Z5137,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),Z6348,(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,(R u24 Z2878 24)⟩,⟨⟨(R u24 Z365 24),Z4176,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1259 u26 26),(R Z5461 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2281 108),Z6782,(R u108 Z2281 108),(R u108 Z2281 108)⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z4572 u36 36) u100 100),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u22 Z1502 22),(R (R (R Z5764 u36 36) u100 100) u103 103),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7135,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨(R u79 Z746 79),Z4854,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6060,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2610 49),Z7485,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3637⟩⟩,⟨⟨⟨Z158,Z3881,Z158,Z158⟩,⟨(R Z1072 u86 86),(R Z5184 u120 120),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2133,Z6525,Z2133,Z2133⟩,Z2965⟩,⟨⟨Z406,(R Z4242 u120 120),Z406,Z406⟩,⟨(R u92 (R u90 Z1325 90) 92),(R Z5647 u120 120),(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨Z2326,Z6914,Z2326,Z2326⟩,Z3201⟩,⟨⟨(R u15 Z634 15),(R Z4628 u103 103),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u90 Z1538 90),(R Z5798 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2514 49),Z7195,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3420⟩,⟨⟨(R u15 Z767 15),Z4916,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1920 u102 102) u103 103),Z6125,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨Z2688,Z7703,Z2688,Z2688⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z788 79),Z4924,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1928,Z6144,Z1928,Z1928⟩,⟨(R (R Z2698 u100 100) u120 120),Z7719,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z179,Z3902,Z179,Z179⟩,⟨(R u24 (R u22 Z1079 22) 24),(R (R Z5212 u36 36) u100 100),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2142,Z6540,Z2142,Z2142⟩,(R Z2989 u26 26)⟩,⟨⟨(R u1 Z423 1),(R (R Z4332 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z5678 u102 102),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2347,Z6935,Z2347,Z2347⟩,Z3217⟩,⟨⟨(R u79 Z656 79),(R (R Z4640 u103 103) u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5811 u102 102) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2525 113),Z7239,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z904 90),(R Z5022 u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1944,Z6212,Z1944,Z1944⟩,⟨(R u113 Z2745 113),Z7764,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1130 24),Z5261,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2171,Z6620,Z2171,Z2171⟩,(R u63 Z3037 63)⟩,⟨⟨Z481,Z4468,Z481,Z481⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5720 u102 102),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2363,Z7009,Z2363,Z2363⟩,(R u127 Z3250 127)⟩,⟨⟨Z693,(R Z4710 u120 120),Z693,Z693⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5882,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,Z7275,Z2541,Z2541⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z970,(R Z5054 u120 120),Z970,Z970⟩,⟨Z2038,Z6280,Z2038,Z2038⟩,⟨(R u63 Z2820 63),Z7838,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4120,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1192 24),(R Z5283 u102 102),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R Z2210 u44 44),Z6712,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u92 Z3115 92)⟩,⟨⟨(R u79 Z539 79),(R Z4520 u102 102),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1471,Z5752,Z1471,Z1471⟩,⟨Z2393,Z7080,Z2393,Z2393⟩,(R u63 Z3269 63)⟩,⟨⟨Z720,Z4782,Z720,Z720⟩,⟨(R (R Z1761 u100 100) u102 102),Z6000,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2573 113),Z7434,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3863,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1006,Z5146,Z1006,Z1006⟩,⟨Z2089,Z6424,Z2089,Z2089⟩,(R u49 Z2921 49)⟩,⟨⟨Z386,Z4201,Z386,Z386⟩,⟨(R u90 Z1268 90),(R Z5599 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6846,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3177⟩,⟨⟨(R u92 Z605 92),(R (R Z4588 u36 36) u100 100),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1510,(R (R (R Z5776 u36 36) u100 100) u120 120),Z1510,Z1510⟩,⟨Z2469,Z7156,Z2469,Z2469⟩,Z3325⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1879,Z6080,Z1879,Z1879⟩,⟨(R u113 Z2633 113),Z7595,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3706,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4933,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1932,Z6164,Z1932,Z1932⟩,⟨(R u49 Z2707 49),Z7728,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3980,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u22 Z1086 22),(R Z5238 u102 102),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2146,Z6560,Z2146,Z2146⟩,(R u90 Z2998 90)⟩,⟨⟨(R u65 Z437 65),Z4352,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1334 90),Z5704,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2351,Z6982,Z2351,Z2351⟩,Z3223⟩,⟨⟨Z669,Z4660,Z669,Z669⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5816 u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2529 113),Z7246,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3460⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨Z922,(R Z5028 u102 102),Z922,Z922⟩,⟨Z1983,Z6226,Z1983,Z1983⟩,⟨(R u22 Z2769 22),Z7770,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z262,Z4053,Z262,Z262⟩,⟨Z1168,(R Z5265 u120 120),Z1168,Z1168⟩,⟨(R u108 Z2175 108),Z6644,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3071⟩,⟨⟨(R u90 Z497 90),(R Z4484 u103 103),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u92 Z1426 92),(R Z5724 u102 102),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2367,Z7020,Z2367,Z2367⟩,(R u127 Z3254 127)⟩,⟨⟨Z697,(R Z4724 u120 120),Z697,Z697⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5914,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z7290,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z976 24),Z5069,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2045,Z6300,Z2045,Z2045⟩,⟨(R u127 Z2850 127),Z7851,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4146,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R Z5307 u120 120),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨(R u108 Z2219 108),Z6731,(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z556 79),(R Z4544 u120 120),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1490,Z1490⟩,⟨(R Z2398 u102 102),Z7122,(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u15 Z731 15),Z4827,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1783,Z6024,Z1783,Z1783⟩,⟨(R u113 Z2577 113),Z7441,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u92 Z1016 92),(R (R (R Z5154 u36 36) u100 100) u120 120),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2107,Z6448,Z2107,Z2107⟩,(R u49 Z2932 49)⟩,⟨⟨Z397,(R (R Z4213 u36 36) u100 100),Z397,Z397⟩,⟨(R u92 (R u90 Z1316 90) 92),(R (R (R Z5614 u36 36) u100 100) u120 120),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2302,Z6898,Z2302,Z2302⟩,Z3189⟩,⟨⟨(R u108 (R u92 Z611 92) 108),(R Z4600 u102 102),(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,⟨(R u22 Z1520 22),(R (R (R Z5787 u36 36) u100 100) u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R Z2477 u44 44),Z7169,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3352⟩,⟨⟨(R u15 Z759 15),(R (R Z4866 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1891,Z6095,Z1891,Z1891⟩,⟨Z2652,Z7689,Z2652,Z2652⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4963 u120 120),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1936,Z6184,Z1936,Z1936⟩,⟨Z2724,Z7739,Z2724,Z2724⟩⟩,⟨⟨(R u1 Z201 1),Z4006,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u24 (R u22 Z1090 22) 24),(R Z5244 u120 120),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2156,Z6576,Z2156,Z2156⟩,Z3008⟩,⟨⟨(R u65 Z447 65),Z4424,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1364 u28 28),(R (R Z5710 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2355,Z6989,Z2355,Z2355⟩,Z3227⟩,⟨⟨Z678,Z4676,Z678,Z678⟩,⟨Z1606,Z5846,Z1606,Z1606⟩,⟨(R u113 Z2533 113),Z7253,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z948,Z5036,Z948,Z948⟩,⟨Z1996,Z6236,Z1996,Z1996⟩,⟨(R (R Z2801 u86 86) u120 120),Z7797,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨Z284,(R Z4086 u102 102),Z284,Z284⟩,⟨(R Z1177 u88 88),(R (R (R Z5269 u36 36) u100 100) u103 103),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2179,Z6664,Z2179,Z2179⟩,(R (R Z3096 u28 28) u44 44)⟩,⟨⟨Z507,Z4500,Z507,Z507⟩,⟨(R u92 (R u90 Z1434 90) 92),Z5734,(R u92 (R u90 Z1434 90) 92),(R u92 (R u90 Z1434 90) 92)⟩,⟨Z2377,Z7043,Z2377,Z2377⟩,(R u127 Z3260 127)⟩,⟨⟨Z708,Z4751,Z708,Z708⟩,⟨Z1730,Z5942,Z1730,Z1730⟩,⟨(R u49 Z2549 49),Z7346,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3842,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z983 24),(R Z5118 u102 102),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),Z6336,(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120),(R (R (R (R Z2077 u100 100) u102 102) u103 103) u120 120)⟩,(R u24 Z2872 24)⟩,⟨⟨Z353,Z4164,Z353,Z353⟩,⟨(R u24 Z1201 24),(R Z5311 u120 120),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u108 Z2271 108),Z6762,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u63 Z3139 63)⟩,⟨⟨Z567,(R (R (R Z4560 u36 36) u100 100) u103 103),Z567,Z567⟩,⟨Z1497,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7127,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z742 79),(R Z4851 u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),Z6040,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),Z7466,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1063,(R Z5163 u102 102),Z1063,Z1063⟩,⟨Z2115,Z6512,Z2115,Z2115⟩,(R u113 Z2947 113)⟩,⟨⟨(R Z403 u88 88),Z4237,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1322 90),(R (R Z5629 u103 103) u120 120),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2315,Z6906,Z2315,Z2315⟩,Z3196⟩,⟨⟨(R u15 Z621 15),(R (R Z4612 u102 102) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1532 90),(R (R (R Z5793 u102 102) u103 103) u120 120),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2504,Z7181,Z2504,Z2504⟩,Z3412⟩,⟨⟨(R u15 Z763 15),Z4904,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1897,Z6108,Z1897,Z1897⟩,⟨(R Z2668 u36 36),Z7694,(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5002 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1940,Z6200,Z1940,Z1940⟩,⟨(R u113 Z2733 113),Z7746,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4018 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1094 22),Z5256,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u108 Z2166 108),Z6600,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u63 Z3019 63)⟩,⟨⟨Z459,Z4444,Z459,Z459⟩,⟨(R u92 Z1375 92),(R (R (R Z5714 u36 36) u100 100) u120 120),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2359,Z6994,Z2359,Z2359⟩,(R u63 Z3238 63)⟩,⟨⟨Z688,Z4696,Z688,Z688⟩,⟨(R Z1656 u88 88),(R Z5869 u120 120),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2537 113),Z7263,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z964,(R Z5048 u120 120),Z964,Z964⟩,⟨Z2030,Z6260,Z2030,Z2030⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7804,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4098,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1184 22) 24),(R (R Z5277 u102 102) u103 103),(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨Z2187,Z6696,Z2187,Z2187⟩,Z3108⟩,⟨⟨(R u15 Z519 15),(R (R Z4513 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u92 Z1440 92),Z5748,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2384,Z7050,Z2384,Z2384⟩,(R u63 Z3265 63)⟩,⟨⟨Z716,Z4772,Z716,Z716⟩,⟨(R Z1736 u36 36),Z5968,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2569 113),Z7381,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z999,(R (R Z5138 u36 36) u100 100),Z999,Z999⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6408,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,Z2880⟩,⟨⟨Z366,(R Z4178 u120 120),Z366,Z366⟩,⟨(R Z1260 u26 26),(R (R (R Z5470 u36 36) u100 100) u120 120),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6791,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z4576 u36 36) u100 100),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1503,(R (R (R (R Z5765 u36 36) u100 100) u103 103) u120 120),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7136,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3318⟩,⟨⟨(R u79 Z747 79),Z4855,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1817 u103 103),Z6064,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2621 113),Z7486,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3639⟩⟩,⟨⟨⟨Z162,Z3882,Z162,Z162⟩,⟨(R Z1074 u86 86),(R Z5187 u120 120),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2134,Z6526,Z2134,Z2134⟩,Z2966⟩,⟨⟨(R u1 Z411 1),(R Z4244 u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5649,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2342,Z6915,Z2342,Z2342⟩,Z3203⟩,⟨⟨(R u79 Z645 79),(R Z4632 u103 103),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u90 Z1539 90),(R Z5801 u102 102),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2515 49),Z7198,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3432⟩,⟨⟨(R u15 Z768 15),Z4917,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1922 u102 102),Z6128,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2694 u100 100) u120 120),Z7708,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3697,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u79 Z789 79),Z4925,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1929,Z6148,Z1929,Z1929⟩,⟨(R (R Z2699 u100 100) u120 120),Z7721,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨Z184,Z3922,Z184,Z184⟩,⟨(R u24 (R u22 Z1080 22) 24),(R Z5219 u120 120),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2143,Z6544,Z2143,Z2143⟩,(R Z2990 u26 26)⟩,⟨⟨(R u1 Z424 1),(R Z4336 u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1331 90),Z5700,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2348,Z6939,Z2348,Z2348⟩,Z3220⟩,⟨⟨(R u79 Z658 79),(R Z4648 u103 103),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5812 u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2526 113),Z7240,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z905 90),(R Z5024 u102 102),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1948,Z6220,Z1948,Z1948⟩,⟨Z2753,Z7765,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z238 65),(R Z4038 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1133 24),Z5262,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2172,Z6624,Z2172,Z2172⟩,(R u127 Z3045 127)⟩,⟨⟨(R Z483 u26 26),Z4470,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z5721 u102 102),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨Z2364,Z7012,Z2364,Z2364⟩,(R u127 Z3251 127)⟩,⟨⟨Z694,(R Z4712 u120 120),Z694,Z694⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5886,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z7276,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z971 24),(R Z5055 u120 120),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2039,Z6284,Z2039,Z2039⟩,⟨(R u63 Z2821 63),Z7839,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4132,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 (R u22 Z1193 22) 24),(R (R Z5289 u103 103) u120 120),(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨(R Z2212 u44 44),Z6713,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u108 (R u92 Z3117 92) 108)⟩,⟨⟨(R u79 Z543 79),Z4528,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1478,(R (R (R (R Z5753 u36 36) u100 100) u102 102) u103 103),Z1478,Z1478⟩,⟨(R Z2395 u102 102),Z7118,(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u15 Z726 15),Z4783,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1762 u100 100),Z6008,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2574 113),Z7435,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u92 Z1010 92),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2095,Z6436,Z2095,Z2095⟩,(R u49 Z2926 49)⟩,⟨⟨Z390,Z4203,Z390,Z390⟩,⟨Z1273,Z5604,Z1273,Z1273⟩,⟨(R u108 (R Z2294 u100 100) 108),Z6866,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3183⟩,⟨⟨(R u108 Z606 108),(R (R Z4592 u102 102) u103 103),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u22 Z1514 22),(R (R (R Z5780 u36 36) u100 100) u120 120),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2470,Z7159,Z2470,Z2470⟩,Z3326⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4860 u36 36) u100 100) u103 103),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1885,Z6088,Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z7629,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z794 79),(R Z4934 u120 120),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1933,Z6168,Z1933,Z1933⟩,⟨(R u49 Z2712 49),Z7730,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3982,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R u24 (R u22 Z1087 22) 24),(R Z5239 u103 103),(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2153,Z6564,Z2153,Z2153⟩,(R u90 Z3001 90)⟩,⟨⟨(R u65 Z440 65),Z4356,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1339 90),(R Z5705 u120 120),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2352,Z6983,Z2352,Z2352⟩,Z3224⟩,⟨⟨Z671,(R Z4664 u120 120),Z671,Z671⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5824 u103 103),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2530 113),Z7247,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z5029 u103 103),Z926,Z926⟩,⟨Z1987,Z6227,Z1987,Z1987⟩,⟨(R u22 Z2773 22),Z7780,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u22 Z267 22),Z4055,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1171,Z5266,Z1171,Z1171⟩,⟨(R u108 Z2176 108),Z6648,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3073⟩,⟨⟨Z498,Z4488,Z498,Z498⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5725 u103 103),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨Z2368,Z7032,Z2368,Z2368⟩,(R u127 Z3255 127)⟩,⟨⟨Z702,Z4732,Z702,Z702⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5918,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z7292,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z977 24),(R Z5070 u120 120),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2050,Z6312,Z2050,Z2050⟩,(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R u79 Z334 79),(R (R Z4152 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 (R u22 Z1197 22) 24),Z5308,(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨(R u108 Z2225 108),Z6749,(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u79 Z557 79),Z4550,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1494,Z1494⟩,⟨(R Z2399 u102 102),Z7124,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z732 15),(R (R Z4828 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1784,Z6028,Z1784,Z1784⟩,⟨Z2593,Z7442,Z2593,Z2593⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1019 u88 88),(R (R Z5156 u36 36) u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2108,Z6496,Z2108,Z2108⟩,(R u113 Z2940 113)⟩,⟨⟨(R Z400 u88 88),(R (R Z4216 u36 36) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R (R Z5615 u36 36) u100 100),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2303,Z6899,Z2303,Z2303⟩,Z3190⟩,⟨⟨Z618,(R Z4604 u102 102),Z618,Z618⟩,⟨(R u90 Z1527 90),(R (R Z5788 u36 36) u100 100),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨Z2478,Z7170,Z2478,Z2478⟩,Z3357⟩,⟨⟨(R u15 Z760 15),(R (R Z4873 u102 102) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1893,Z6096,Z1893,Z1893⟩,⟨Z2656,Z7690,Z2656,Z2656⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3724,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4984,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1937,Z6190,Z1937,Z1937⟩,⟨(R u113 Z2727 113),Z7740,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4008,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 (R u22 Z1091 22) 24),Z5247,(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨(R u108 Z2163 108),Z6580,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u90 Z3010 90)⟩,⟨⟨(R u65 Z449 65),(R (R Z4432 u36 36) u100 100),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1366 u28 28),(R (R Z5711 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2356,Z6990,Z2356,Z2356⟩,Z3228⟩,⟨⟨Z680,Z4680,Z680,Z680⟩,⟨(R Z1629 u28 28),(R Z5847 u120 120),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2534 113),Z7254,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z949,Z5037,Z949,Z949⟩,⟨Z2001,Z6244,Z2001,Z2001⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7799,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4088 u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1179 u88 88),(R (R Z5271 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2180,Z6668,Z2180,Z2180⟩,(R (R Z3097 u28 28) u44 44)⟩,⟨⟨Z512,(R Z4504 u120 120),Z512,Z512⟩,⟨(R u92 (R u90 Z1435 90) 92),Z5736,(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨Z2378,Z7046,Z2378,Z2378⟩,(R u127 Z3261 127)⟩,⟨⟨Z712,Z4757,Z712,Z712⟩,⟨(R Z1733 u36 36),Z5956,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2550 49),Z7351,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3577⟩⟩,⟨⟨⟨Z88,Z3843,Z88,Z88⟩,⟨Z986,(R Z5124 u120 120),Z986,Z986⟩,⟨(R (R (R Z2078 u100 100) u102 102) u103 103),Z6340,(R (R (R Z2078 u100 100) u102 102) u103 103),(R (R (R Z2078 u100 100) u102 102) u103 103)⟩,(R u24 Z2875 24)⟩,⟨⟨Z354,Z4168,Z354,Z354⟩,⟨(R u24 Z1202 24),(R (R Z5433 u36 36) u100 100),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u108 Z2272 108),Z6768,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u63 Z3140 63)⟩,⟨⟨Z576,(R (R Z4564 u36 36) u100 100),Z576,Z576⟩,⟨Z1499,(R (R (R Z5761 u36 36) u100 100) u103 103),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7131,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z743 79),Z4852,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6052,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2597 49),Z7472,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1070 u86 86),(R Z5166 u103 103),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2130,Z6520,Z2130,Z2130⟩,(R u113 Z2958 113)⟩,⟨⟨(R Z404 u88 88),Z4239,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u90 Z1323 90),(R Z5640 u120 120),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2318,Z6908,Z2318,Z2318⟩,Z3198⟩,⟨⟨(R u15 Z622 15),(R Z4620 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1533 90),(R Z5796 u102 102),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2509 49),Z7186,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3417⟩,⟨⟨(R u15 Z764 15),(R Z4912 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1918 u102 102) u103 103),Z6112,(R (R Z1918 u102 102) u103 103),(R (R Z1918 u102 102) u103 103)⟩,⟨(R Z2670 u36 36),Z7695,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5003 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1941,Z6204,Z1941,Z1941⟩,⟨(R u113 Z2738 113),Z7747,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4024,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1095 22),(R (R Z5258 u36 36) u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2167,Z6604,Z2167,Z2167⟩,(R u63 Z3023 63)⟩,⟨⟨Z460,Z4448,Z460,Z460⟩,⟨Z1381,(R (R Z5715 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2360,Z6997,Z2360,Z2360⟩,(R u63 Z3241 63)⟩,⟨⟨Z689,(R Z4700 u120 120),Z689,Z689⟩,⟨Z1659,(R Z5870 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2538 113),Z7265,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z966,Z5050,Z966,Z966⟩,⟨Z2032,Z6264,Z2032,Z2032⟩,⟨Z2806,Z7813,Z2806,Z2806⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4100,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1185 22) 24),(R Z5280 u102 102),(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2189,Z6700,Z2189,Z2189⟩,(R u108 Z3111 108)⟩,⟨⟨(R u15 Z524 15),(R (R Z4514 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u92 Z1445 92),Z5749,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2386,Z7051,Z2386,Z2386⟩,(R u63 Z3266 63)⟩,⟨⟨Z717,Z4773,Z717,Z717⟩,⟨Z1737,Z5988,Z1737,Z1737⟩,⟨(R u113 Z2570 113),Z7394,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3858,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1000,(R Z5139 u102 102),Z1000,Z1000⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),Z6412,(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,Z2912⟩,⟨⟨(R u24 Z369 24),(R Z4180 u120 120),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u90 Z1262 90),(R Z5589 u102 102),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6829,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R (R Z4578 u36 36) u100 100) u120 120),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1504,(R (R (R Z5767 u36 36) u100 100) u103 103),Z1504,Z1504⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7148,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3319⟩,⟨⟨(R u79 Z748 79),(R Z4856 u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z6068,Z1871,Z1871⟩,⟨(R u113 Z2623 113),Z7488,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3641⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3883,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1075,Z5188,Z1075,Z1075⟩,⟨Z2135,Z6527,Z2135,Z2135⟩,Z2976⟩,⟨⟨(R u1 Z414 1),Z4320,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),(R Z5650 u120 120),(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨Z2343,Z6921,Z2343,Z2343⟩,Z3211⟩,⟨⟨(R u79 Z646 79),(R Z4634 u103 103),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1542,(R Z5807 u102 102),Z1542,Z1542⟩,⟨(R u49 Z2518 49),Z7199,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3434⟩,⟨⟨(R u79 Z785 79),(R Z4918 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1925,Z6132,Z1925,Z1925⟩,⟨(R Z2695 u120 120),Z7709,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3684⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24151 ok24151)
