import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib
namespace Q7.Orbit123555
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
def fstPort (b : Bool) : Nat := if b then 0 else 61
def sndPort (b : Bool) : Nat := if b then 6 else 56
def common (b : Bool) : List Nat := if b then [2,4] else [57,60]
def exclL (b : Bool) : List Nat := if b then [1,8,16,32] else [29,45,53,63]
def exclR (b : Bool) : List Nat := if b then [7,14,22,38] else [24,40,48,58]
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
    (degree : ∀ p ∈ [0,61,6,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit123555
namespace Q7.Orbit123555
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

end Q7.Orbit123555
namespace Cert123555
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
end Cert123555
namespace Cert123555
open Q7.Orbit123555
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,61,6,56]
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
  if b then [11,13,19,21,25,26,28,31,35,37,41,42,44,47,49,50,52,55,59,62]
  else [3,5,9,10,12,15,17,18,20,23,27,30,33,34,36,39,43,46,51,54]
def which (s t x : Nat) := if x = 2 ∨ x = 57 then s else t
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
end Cert123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 61 6 56 = [1,2,3,5,5,5] := by decide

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
end Q7.Orbit123555
namespace Q7.Orbit123555
open Cert123555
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,61,6,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit123555
open Q7.Orbit123555 Cert123555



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
private def s32015 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 92368036757528) (lf 7969930297422576746566) (lf 90117)) (node (lf 8338730055520019054755) (lf 819747494782369820) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388921869) (lf 125351171489850) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485231) (lf 7010483400919983849484) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 79174032212100) (lf 9328721964) (lf 79174032212100) (lf 79174032212100)) (node (lf 95668988559498) (lf 1144050653250650140) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080987069898653840) (lf 9150611993433217990732) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 14093884496544902398014) (lf 7674584206371291693076) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11879587985) (lf 1117018059967332363) (lf 11879587985) (lf 11879587985)) (node (lf 65425170161703) (lf 9150638995239772962856) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711950553) (lf 9372063010803357253738) (lf 16711950553) (lf 16711950553)) (node (lf 3309863) (lf 6051252716781923729434) (lf 3309863) (lf 3309863))) (node (node (lf 32437673615379) (lf 1053942375476805656) (lf 32437673615379) (lf 32437673615379)) (node (lf 46734412161093) (lf 1053942375476953142) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 6494001586253917896712) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 7453340379872779288612) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204359) (lf 123151744958475) (lf 1204359) (lf 1204359)) (node (lf 125355601207428) (lf 100060390408220) (lf 125355601207428) (lf 125355601207428)) (node (lf 5436465227) (lf 1117004865827602504) (lf 5436465227) (lf 5436465227)) (node (lf 16174948529) (lf 7969786150348663422988) (lf 16174948529) (lf 16174948529))) (node (node (lf 81000834017446539126980612) (lf 1116992771199516679) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 7527091329569755938856) (lf 3154468903) (lf 3154468903)) (node (lf 1744981) (lf 8855464092651374805076) (lf 1744981) (lf 1744981)) (node (lf 3326211) (lf 7969786154746709934100) (lf 3326211) (lf 3326211))) (node (node (lf 12013756563) (lf 2953019416) (lf 12013756563) (lf 12013756563)) (node (lf 3691323417) (lf 125351036928044) (lf 3691323417) (lf 3691323417)) (node (lf 122060489179290) (lf 6051162634893771505672) (lf 122060489179290) (lf 122060489179290)) (node (lf 3424565) (lf 7453250302382673575962) (lf 3424565) (lf 3424565))) (node (node (lf 1279039888305586188) (lf 116553870278680) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 954875284410613892) (lf 9150539923744552026166) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603336999258325028) (lf 8781442887394336833544) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457381) (lf 7674701309857208188966) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 9328721948) (lf 2483134469) (lf 2483134469)) (node (lf 819750800968704134) (lf 123151745351708) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 16040714443) (lf 123152148201544) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 7969669061156398088212) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 116553870278667) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 1026913080728682536) (lf 1450033) (lf 1450033)) (node (lf 14967054535) (lf 1026940568653824090) (lf 14967054535) (lf 14967054535)) (node (lf 3211535) (lf 8781623037976501747732) (lf 3211535) (lf 3211535))) (node (node (lf 30238650343447) (lf 92362869375000) (lf 30238650343447) (lf 30238650343447)) (node (lf 11732696719070832476190) (lf 116555078336556) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123710025195679) (lf 7969660047360073564168) (lf 123710025195679) (lf 123710025195679)) (node (lf 3309887) (lf 7453223284083444187168) (lf 3309887) (lf 3309887))) (node (node (lf 10671579287) (lf 981901273039798296) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 9371972910223507357750) (lf 44535120453701) (lf 44535120453701)) (node (lf 16644964520) (lf 5534689831825006821388) (lf 16644964520) (lf 16644964520)) (node (lf 3457393) (lf 8781505956480817807402) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 92368037019688) (lf 319495) (lf 319495)) (node (lf 11879653543) (lf 119853613269020) (lf 11879653543) (lf 11879653543)) (node (lf 101553310987325458780586000) (lf 1144042956669141064) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023607) (lf 6272613642368306118676) (lf 2023607) (lf 2023607))) (node (node (lf 2214731789) (lf 1117009264881107028) (lf 2214731789) (lf 2214731789)) (node (lf 450611) (lf 981877084589342760) (lf 450611) (lf 450611)) (node (lf 1108007568218308758) (lf 1117015860944093280) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293467) (lf 7453250300183650320406) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346057) (lf 119852807585816) (lf 48929945346057) (lf 48929945346057)) (node (lf 4765294659) (lf 1117021358502264876) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 7453178234893030866952) (lf 53332690018337) (lf 53332690018337)) (node (lf 3342667) (lf 7231871364596804927524) (lf 3342667) (lf 3342667))) (node (node (lf 15100813471) (lf 1053965465221333016) (lf 15100813471) (lf 15100813471)) (node (lf 99740291233317385788735498) (lf 128649974579258) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 6051207673089068548108) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 7674737344151785357360) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155659) (lf 100064618266648) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 954855485616750620) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104460) (lf 136347495743546) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9372026984762365821102) (lf 7674566187574735667212) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 106507) (lf 139647305891884) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 918826688060948520) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 1144026463994691660) (lf 5704933395) (lf 5704933395)) (node (lf 140204310388927) (lf 6494001592850987663380) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1204243) (lf 131950724382822) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 9372062974519473537064) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 909804098797781004) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244331) (lf 7231844337501482516506) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897477251082) (lf 4832313368) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 55531042086981) (lf 7822338321638029361206) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 7674593206973476683784) (lf 6913024067) (lf 6913024067)) (node (lf 3162463) (lf 7453376408669798318116) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335435) (lf 9328967704) (lf 1335435) (lf 1335435)) (node (lf 56628540203047) (lf 1053942375476805660) (lf 56628540203047) (lf 56628540203047)) (node (lf 5302214727) (lf 116555078336584) (lf 5302214727) (lf 5302214727)) (node (lf 974931) (lf 7674728317161321299980) (lf 974931) (lf 974931))) (node (node (lf 112159850864778) (lf 9328721978) (lf 112159850864778) (lf 112159850864778)) (node (lf 7449468967) (lf 8412535045109425029160) (lf 7449468967) (lf 7449468967)) (node (lf 1531270608053633044) (lf 1080980466318491732) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 7674728321559367811092) (lf 3178761) (lf 3178761))) (node (node (lf 1946361877) (lf 112155286536216) (lf 1946361877) (lf 1946361877)) (node (lf 991257) (lf 123151745351724) (lf 991257) (lf 991257)) (node (lf 53332690034767) (lf 5534689829625983565832) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227961) (lf 7453340374375221149722) (lf 3227961) (lf 3227961))) (node (node (lf 4228128799) (lf 6845693976) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839556) (lf 8634058111277509328950) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15369543845) (lf 7674728314962298044424) (lf 15369543845) (lf 15369543845)) (node (lf 3424615) (lf 7453376409769309945894) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10000343173) (lf 119856096296988) (lf 10000343173) (lf 10000343173)) (node (lf 2751782949) (lf 131948912115740) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 1144037459110920264) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 6125012668180596998164) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 125353654517832) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 7822338313941447966760) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16577667223) (lf 9371972930014716657754) (lf 16577667223) (lf 16577667223)) (node (lf 3326223) (lf 7305604289999667413014) (lf 3326223) (lf 3326223))) (node (node (lf 10256632915856673923078) (lf 981877083783626776) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12819292319) (lf 1144030862041055276) (lf 12819292319) (lf 12819292319)) (node (lf 140202833862863) (lf 5903633718300100444168) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178821) (lf 8191120068630932701216) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 1053958868151468056) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 8855491097756464660534) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355992209000575549482) (lf 6124985642184786214924) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3424627) (lf 8781532978078582079530) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 1008898684568207400) (lf 1368199) (lf 1368199)) (node (lf 11342749833) (lf 1080987063388209180) (lf 11342749833) (lf 11342749833)) (node (lf 123709085573325) (lf 8412670172889455689804) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130777) (lf 7305631310497920057364) (lf 16712130777) (lf 16712130777))) (node (node (lf 3288473609) (lf 119856096395354) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 9371927866530652176424) (lf 12282388627) (lf 12282388627)) (node (lf 53332287332377) (lf 9372026976508780085344) (lf 53332287332377) (lf 53332287332377)) (node (lf 3490077) (lf 7969786155846221561878) (lf 3490077) (lf 3490077))) (node (node (lf 1677893641) (lf 128649974349848) (lf 1677893641) (lf 1677893641)) (node (lf 13356277955) (lf 954863182198292534) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315872) (lf 7010483398720960593928) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178833) (lf 7969741127546529169444) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 125351171489816) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 1053954470104891450) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856897103) (lf 6051225687487578062860) (lf 62129856897103) (lf 62129856897103)) (node (lf 3506557) (lf 8781560002974881234992) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548883) (lf 9060286488) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1080956277062172700) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 114912724033677) (lf 1144046255204073530) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856716849) (lf 7674584201973245181964) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1155211) (lf 954863185889493046) (lf 1155211) (lf 1155211)) (node (lf 1351106279510458404) (lf 1026913080728453160) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698586323) (lf 9371927890719907987540) (lf 14698586323) (lf 14698586323)) (node (lf 140204243140798) (lf 7231889370199221420052) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5570256915) (lf 1117021359777448042) (lf 5570256915) (lf 5570256915)) (node (lf 855784546461073558) (lf 1008906378532012076) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696389844703002650) (lf 936839990213214246) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3457325) (lf 7969714100451206758426) (lf 3457325) (lf 3457325))) (node (node (lf 119857170497674) (lf 123151745237016) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289283) (lf 8633995060882726027318) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442819) (lf 6494019600652427411464) (lf 15772442819) (lf 15772442819)) (node (lf 3408225) (lf 6494019617145101828134) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597603) (lf 136348502523928) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952419553286) (lf 4832313372) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7449731143) (lf 1144030862041055304) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 8191264172823892541452) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 128652189450298) (lf 385041) (lf 385041)) (node (lf 12819243183) (lf 9371765736944066543656) (lf 12819243183) (lf 12819243183)) (node (lf 118761551708356) (lf 9150639019429028773972) (lf 118761551708356) (lf 118761551708356)) (node (lf 3293449) (lf 7674737328758622568468) (lf 3293449) (lf 3293449))) (node (node (lf 83418980732527781374738436) (lf 125351036682264) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909034) (lf 131948912115756) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451359) (lf 6124985639985762959368) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440955) (lf 7453376403172240179226) (lf 3440955) (lf 3440955))) (node (node (lf 6375596059) (lf 139646433034264) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 1008906378935009334) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219110) (lf 7674737322161552801800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3441003) (lf 8191264187117543702566) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074117765) (lf 128652189450268) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 1117004865827602460) (lf 2751782921) (lf 2751782921)) (node (lf 62127843434573) (lf 1117018059967332424) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800679) (lf 7231817312605183361044) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 136348770959432) (lf 1433735) (lf 1433735)) (node (lf 11879702697) (lf 8265096200508301541416) (lf 11879702697) (lf 11879702697)) (node (lf 14966907031) (lf 9150639022727563657306) (lf 14966907031) (lf 14966907031)) (node (lf 3227927) (lf 6272631657866327261206) (lf 3227927) (lf 3227927))) (node (node (lf 819742003734659206) (lf 1053934678895296536) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833775) (lf 123152148201516) (lf 140200551833775) (lf 140200551833775)) (node (lf 14967070879) (lf 7453160220494521352200) (lf 14967070879) (lf 14967070879)) (node (lf 3227975) (lf 7453367399271520305184) (lf 3227975) (lf 3227975))) (node (node (lf 18143888220177) (lf 1008926169741606936) (lf 18143888220177) (lf 18143888220177)) (node (lf 48933166948361) (lf 9372026953419035902006) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407411962027) (lf 7231790286609372577804) (lf 131407411962027) (lf 131407411962027)) (node (lf 3408249) (lf 8191264189316566958122) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926082057) (lf 92368305700904) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747504683) (lf 1053967664244621340) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085556881) (lf 9150539935839179931724) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007707) (lf 8191075026037589147668) (lf 1007707) (lf 1007707))) (node (node (lf 5436219409) (lf 123154362843232) (lf 5436219409) (lf 5436219409)) (node (lf 169328146415636) (lf 9150593959243499175976) (lf 169328146415636) (lf 169328146415636)) (node (lf 66526963769417) (lf 9150639028225121796196) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244321) (lf 7453367393773962166294) (lf 3244321) (lf 3244321))) (node (node (lf 48930482233353) (lf 100059450884120) (lf 48930482233353) (lf 48930482233353)) (node (lf 13624729795) (lf 1116992771199549494) (lf 13624729795) (lf 13624729795)) (node (lf 123710025179297) (lf 6493992579054663139336) (lf 123710025179297) (lf 123710025179297)) (node (lf 3375445) (lf 7453250307880231714852) (lf 3375445) (lf 3375445))) (node (node (lf 11476967587) (lf 1144039658134208536) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 1144030862041055290) (lf 129207314768067) (lf 129207314768067)) (node (lf 110621361578709332567638062) (lf 7231817308207136849932) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3408255) (lf 7969903271426765963326) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1138821) (lf 116557561364504) (lf 1138821) (lf 1138821)) (node (lf 125355601207458) (lf 112155286667292) (lf 125355601207458) (lf 125355601207458)) (node (lf 114362968260748) (lf 1026932871938015304) (lf 114362968260748) (lf 114362968260748)) (node (lf 202317723467824) (lf 7453250294686092181516) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1155085) (lf 1026920779659116598) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 1116985074618040360) (lf 3288719403) (lf 3288719403)) (node (lf 1728707) (lf 9150593983432754987092) (lf 1728707) (lf 1728707)) (node (lf 3195139) (lf 8781415872393642328084) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 1144050653250650119) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220062870) (lf 1116992771199516716) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610245066955) (lf 936856482887630916) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244337) (lf 6493992588950267789338) (lf 3244337) (lf 3244337))) (node (node (lf 15944730714125) (lf 131948912001048) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289221) (lf 8265096208204882935862) (lf 117111747289221) (lf 117111747289221)) (node (lf 55531981545509) (lf 7305703361494888349704) (lf 55531981545509) (lf 55531981545509)) (node (lf 3514795) (lf 7453277330577507614758) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 139647305891864) (lf 1409359877) (lf 1409359877)) (node (lf 100617059377319) (lf 136347495383068) (lf 100617059377319) (lf 100617059377319)) (node (lf 14966989007) (lf 1053962166686400584) (lf 14966989007) (lf 14966989007)) (node (lf 13651140118577370775602) (lf 7231799298206673846292) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 647199) (lf 112155286896647) (lf 647199) (lf 647199)) (node (lf 16040452267) (lf 1144006672785031208) (lf 16040452267) (lf 16040452267)) (node (lf 118761551593620) (lf 9372062998708729348180) (lf 118761551593620) (lf 118761551593620)) (node (lf 3244301) (lf 7969903248337021779988) (lf 3244301) (lf 3244301))) (node (node (lf 116558232961156) (lf 136347495137304) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705591) (lf 1117004865827602476) (lf 69823216705591) (lf 69823216705591)) (node (lf 12913288357382577569822) (lf 7231790284410349322248) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162431) (lf 8191264180520473935898) (lf 3162431) (lf 3162431))) (node (node (lf 10805829787) (lf 112157031759896) (lf 10805829787) (lf 10805829787)) (node (lf 12027736542807803314182) (lf 9371954895824997842998) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16712081577) (lf 8191264170624869285896) (lf 16712081577) (lf 16712081577)) (node (lf 3342703) (lf 7453277332776530870314) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221798021) (lf 139647305891868) (lf 13221798021) (lf 13221798021)) (node (lf 3288670217) (lf 1053958868151468060) (lf 3288670217) (lf 3288670217)) (node (lf 62127843418185) (lf 136347495743560) (lf 62127843418185) (lf 62127843418185)) (node (lf 2040055) (lf 7969687075554907602964) (lf 2040055) (lf 2040055))) (node (node (lf 1695919) (lf 1117004867103031372) (lf 1695919) (lf 1695919)) (node (lf 132503030800529) (lf 9150539916047970631720) (lf 132503030800529) (lf 132503030800529)) (node (lf 999917878626533526) (lf 1026943867188707424) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3162395) (lf 7231871356900223533078) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 100059182366744) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243169) (lf 1080989262411497516) (lf 12819243169) (lf 12819243169)) (node (lf 17114587295) (lf 6051225685288554807304) (lf 17114587295) (lf 17114587295)) (node (lf 3408201) (lf 8191264183819008819232) (lf 3408201) (lf 3408201))) (node (node (lf 87046200935750735069642768) (lf 1117012562409111576) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 119852807815226) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857656139946) (lf 7969660049559096819724) (lf 130857656139946) (lf 130857656139946)) (node (lf 3506553) (lf 7305793455477668479024) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605869319544422404) (lf 1116985075625295912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 58827831861283) (lf 136347495743516) (lf 58827831861283) (lf 58827831861283)) (node (lf 1008921229322190992) (lf 8412724216084984234060) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826975227999) (lf 7010501419716539875348) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 14026940557) (lf 1117015860944044043) (lf 14026940557) (lf 14026940557)) (node (lf 4228309015) (lf 9150611973642008690728) (lf 4228309015) (lf 4228309015)) (node (lf 12691792317210304249880) (lf 1117024657037197414) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162407) (lf 7674755344256643710998) (lf 3162407) (lf 3162407))) (node (node (lf 1269787) (lf 981884780365135896) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 981884780365283382) (lf 15235375299) (lf 15235375299)) (node (lf 123709958062240) (lf 7674584199774221926408) (lf 123709958062240) (lf 123709958062240)) (node (lf 3490133) (lf 7305703376888051138596) (lf 3490133) (lf 3490133))) (node (node (lf 12013854883) (lf 1117021358502264856) (lf 12013854883) (lf 12013854883)) (node (lf 8634058123378647646346) (lf 1144034160575987770) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507192090799) (lf 7969687071156861091852) (lf 132507192090799) (lf 132507192090799)) (node (lf 1879244807) (lf 7969885260326791331908) (lf 1879244807) (lf 1879244807)))))) (node (node (node (node (node (lf 155653) (lf 92368305192984) (lf 8191327257303536304202) (lf 155653)) (node (lf 1351717) (lf 92362869375004) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1053967664244621370) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144046262788374734) (lf 7231844329804901122060) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 756683911430455428) (lf 119856096297004) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1053937981793255562) (lf 819747494782402600) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1728595) (lf 9371972922318135263308) (lf 1728595) (lf 1728595)) (node (lf 14093884496544365527102) (lf 7969732111551181389844) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14027071633) (lf 1117018061242564708) (lf 14027071633) (lf 14027071633)) (node (lf 105015642841255) (lf 9371999924124690235432) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 9372063014101892137072) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326247) (lf 6125039693076896153626) (lf 3326247) (lf 3326247))) (node (node (lf 50031738740763) (lf 1080963973643681816) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 1080963973643829302) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 7231871349203642138632) (lf 6913040483) (lf 6913040483)) (node (lf 3440987) (lf 7305793448880598712356) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335431) (lf 125353386082328) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 918834384642424860) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 981901273039798344) (lf 5436465223) (lf 5436465223)) (node (lf 132507124760752) (lf 7231979437793722482700) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 112709673787525) (lf 1116992772206690358) (lf 112709673787525) (lf 112709673787525)) (node (lf 4228243499) (lf 7822239234749645635624) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 9150611997831264501844) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 7453340371076686266388) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 100059182235672) (lf 14161240211) (lf 14161240211)) (node (lf 8120623145) (lf 112155286896684) (lf 8120623145) (lf 8120623145)) (node (lf 120410617757850) (lf 6272523563778688778248) (lf 120410617757850) (lf 120410617757850)) (node (lf 3473717) (lf 7969759136447480545306) (lf 3473717) (lf 3473717))) (node (node (lf 1302559) (lf 119852807815192) (lf 1302559) (lf 1302559)) (node (lf 1026932878448541828) (lf 9371900852629469298742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 195719848296484) (lf 7453340364479616499720) (lf 195719848296484) (lf 195719848296484)) (node (lf 3506533) (lf 7305793449980110340134) (lf 3506533) (lf 3506533)))) (node (node (node (lf 4630618117) (lf 112159514787868) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 125351037042716) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972615) (lf 1053965465221333064) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 8781325800401094754324) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 119856096297032) (lf 1302673) (lf 1302673)) (node (lf 62125695688749) (lf 92365822427176) (lf 62125695688749) (lf 62125695688749)) (node (lf 14967054487) (lf 8634103167064992415834) (lf 14967054487) (lf 14967054487)) (node (lf 3244303) (lf 5903651740395191353366) (lf 3244303) (lf 3244303))) (node (node (lf 84022336846697872777953286) (lf 92363808899096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11732696719070564040734) (lf 1053958868151468076) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101321423) (lf 8191020976244990836744) (lf 15101321423) (lf 15101321423)) (node (lf 3350935) (lf 7453232291282698944544) (lf 3350935) (lf 3350935))) (node (node (lf 12819095707) (lf 1008922871206674456) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 1080963973644075062) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 5682263784414951669772) (lf 1925227) (lf 1925227)) (node (lf 3482023) (lf 7305793452179133595690) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 92363808899083) (lf 581639) (lf 581639)) (node (lf 11342766217) (lf 1053962166686400540) (lf 11342766217) (lf 11342766217)) (node (lf 101553901283135817486237712) (lf 1117024657037197384) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2039929) (lf 6493974571253223391252) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 1117009265149542484) (lf 3288473613) (lf 3288473613)) (node (lf 483379) (lf 8634058103580927934504) (lf 483379) (lf 483379)) (node (lf 1777753) (lf 1144037459110969440) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 7674611229068567592982) (lf 3375389) (lf 3375389))) (node (node (lf 5972893719) (lf 123151745122328) (lf 5972893719) (lf 5972893719)) (node (lf 5033730115) (lf 1117024657037197356) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 7969687068957837836296) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391821) (lf 7305658340891777351716) (lf 3391821) (lf 3391821))) (node (node (lf 15100813457) (lf 1080987063388209176) (lf 15100813457) (lf 15100813457)) (node (lf 120410416455883) (lf 136347495497786) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129856929895) (lf 6272568601973985820684) (lf 62129856929895) (lf 62129856929895)) (node (lf 3416479) (lf 7674755358550294872112) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 286731) (lf 100064886702104) (lf 286731) (lf 286731)) (node (lf 6778331173) (lf 981877083783626780) (lf 6778331173) (lf 6778331173)) (node (lf 1495237412451287052) (lf 1117021358502264890) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1144046262788145326) (lf 7969714092754625363980) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 221195) (lf 100064886734902) (lf 221195) (lf 221195)) (node (lf 26941055131661) (lf 954855485616783400) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586627) (lf 9150666036628746534988) (lf 6107586627) (lf 6107586627)) (node (lf 140203773386943) (lf 7453232284685629177876) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1543675923) (lf 136348770959462) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322663) (lf 100060390408236) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 936830094608564244) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 7305631313796454940698) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897410068490) (lf 112155286781976) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55530505150469) (lf 8043699250522946633782) (lf 55530505150469) (lf 55530505150469)) (node (lf 15772459235) (lf 7969741112153366380552) (lf 15772459235) (lf 15772459235)) (node (lf 3277151) (lf 7674755351953225105444) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597579) (lf 128652189450264) (lf 1597579) (lf 1597579)) (node (lf 88858040197222780681601030) (lf 1080963973643681820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6375989323) (lf 1053958868151468104) (lf 6375989323) (lf 6375989323)) (node (lf 974899) (lf 7453376395475658784780) (lf 974899) (lf 974899))) (node (node (lf 112159649513604) (lf 112159514787898) (lf 112159649513604) (lf 112159649513604)) (node (lf 7449600047) (lf 819747498003709992) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522401300) (lf 1117009263874326612) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211529) (lf 7969876226739257507860) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 116553869918232) (lf 46731190542357) (lf 46731190542357)) (node (lf 1405189058061467672) (lf 125351037042732) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 69825498701915) (lf 5682263782215928414216) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277113) (lf 7969849208440028119066) (lf 3277113) (lf 3277113))) (node (node (lf 6375612447) (lf 128649974579224) (lf 6375612447) (lf 6375612447)) (node (lf 1630279) (lf 8855419040162426601526) (lf 1630279) (lf 1630279)) (node (lf 125909249589412) (lf 7969876220142187741192) (lf 125909249589412) (lf 125909249589412)) (node (lf 3457383) (lf 7674737338654227218470) (lf 3457383) (lf 3457383)))) (node (node (node (lf 11074084997) (lf 123154631229468) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 136347495497756) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 125351171489864) (lf 1712209) (lf 1712209)) (node (lf 8523817079) (lf 6272586620770541846548) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 9060532296) (lf 1433739) (lf 1433739)) (node (lf 11216124826914795126824) (lf 8412634124301227360296) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14967005383) (lf 1117012562409209946) (lf 14967005383) (lf 14967005383)) (node (lf 3195157) (lf 7453178242589612261398) (lf 3195157) (lf 3195157))) (node (node (lf 10256632915856606773254) (lf 1008898681950502936) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325175) (lf 1026940568519524396) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862815) (lf 6493929528659879837704) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227973) (lf 7453277327278972731424) (lf 3227973) (lf 3227973))) (node (node (lf 14966841503) (lf 1080980466318344216) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964745) (lf 9150639002936354357302) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355992209000575352874) (lf 6272559594774731063308) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 3473779) (lf 7453376411968333201450) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1630343) (lf 1008898684836642856) (lf 1630343) (lf 1630343)) (node (lf 11879653513) (lf 1117015860944044060) (lf 11879653513) (lf 11879653513)) (node (lf 132505178595533) (lf 954875278034370636) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712122584) (lf 7453205263087864905748) (lf 16712122584) (lf 16712122584))) (node (node (lf 5435957257) (lf 1053962168901124186) (lf 5435957257) (lf 5435957257)) (node (lf 100067571941522) (lf 8412724196293774934056) (lf 100067571941522) (lf 100067571941522)) (node (lf 66526426865737) (lf 9372063005305799114848) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 7453340372176197894166) (lf 3522845) (lf 3522845))) (node (node (lf 48929945329673) (lf 131948911886360) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 981884780365168694) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457250336) (lf 7453205256490795139080) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211601) (lf 8191102056431446442020) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 1053967664244621336) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 1008922871206674490) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324327) (lf 6125012663782550487052) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539325) (lf 7453367415764194721854) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548899) (lf 4832034827) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 1116985074618007580) (lf 125905424130211) (lf 125905424130211)) (node (lf 114362968260804) (lf 1144050653250650170) (lf 114362968260804) (lf 114362968260804)) (node (lf 202317723713616) (lf 7969732107153134878732) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1269899) (lf 981884783653765174) (lf 1269899) (lf 1269899)) (node (lf 1351104630041640972) (lf 92365822197800) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916739) (lf 8412724220483030745172) (lf 14295916739) (lf 14295916739)) (node (lf 140203706269886) (lf 7453250299084138692628) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 10134659219) (lf 1144042957541720170) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161190) (lf 1026920777309929516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765696389844702937114) (lf 909820591472197674) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522861) (lf 8191075029336124031002) (lf 3522861) (lf 3522861))) (node (node (lf 981871590588432522) (lf 125351036928024) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 8855355989767643299894) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442787) (lf 7453250292487068925960) (lf 15772442787) (lf 15772442787)) (node (lf 3440993) (lf 7231889380094826070054) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7158066364012550996100) (lf 136347495104523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 116553870163996) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449862223) (lf 1008926169741606984) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 8781559983183671934988) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 131950724382778) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 92363809046568) (lf 16040468655) (lf 16040468655)) (node (lf 118761551708308) (lf 9371999948313946046548) (lf 118761551708308) (lf 118761551708308)) (node (lf 3326217) (lf 7969885233938512265236) (lf 3326217) (lf 3326217))) (node (node (lf 10000416900) (lf 6845333528) (lf 10000416900) (lf 10000416900)) (node (lf 11585104751532957909018) (lf 136347495497772) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12913153249393756454942) (lf 6272559592575707807752) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473723) (lf 8191246166121964421146) (lf 3473723) (lf 3473723))) (node (node (lf 4228112407) (lf 954875276826345496) (lf 4228112407) (lf 4228112407)) (node (lf 56630151012419) (lf 8634085132875273601078) (lf 56630151012419) (lf 56630151012419)) (node (lf 16712081637) (lf 7969885227341442498568) (lf 16712081637) (lf 16712081637)) (node (lf 3457387) (lf 8781559997477323096102) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 131950724382748) (lf 13221601413) (lf 13221601413)) (node (lf 3288670245) (lf 981901273039798300) (lf 3288670245) (lf 3288670245)) (node (lf 62127843434569) (lf 1144039658134208584) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800631) (lf 7305604288900155785236) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 139647305891912) (lf 1695879) (lf 1695879)) (node (lf 16174686383) (lf 8412670153098246389800) (lf 16174686383) (lf 16174686383)) (node (lf 16577716375) (lf 9371999951612480929882) (lf 16577716375) (lf 16577716375)) (node (lf 3277079) (lf 6493992586751244533782) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 1080956277062172696) (lf 18143619768341) (lf 18143619768341)) (node (lf 1144019320927797406) (lf 1080987063388209196) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 140202699612367) (lf 7674521149379438624776) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260743) (lf 7453376406470775062560) (lf 3260743) (lf 3260743))) (node (node (lf 53328528777241) (lf 1026940568519524376) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933703852041) (lf 9372062982216054931510) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407411765419) (lf 7305577262904345001996) (lf 131407411765419) (lf 131407411765419)) (node (lf 3424633) (lf 8781559999676346351658) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79790579942186610048679940) (lf 1053934681110429736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438613270563) (lf 1080989262411497500) (lf 32438613270563) (lf 32438613270563)) (node (lf 132505178579089) (lf 9371900864724097204300) (lf 132505178579089) (lf 132505178579089)) (node (lf 1007675) (lf 8781370836397368541204) (lf 1007675) (lf 1007675))) (node (node (lf 9731940489) (lf 123154631278688) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 9371954888128416448552) (lf 1499191) (lf 1499191)) (node (lf 53332287234073) (lf 9150666049822886068324) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277089) (lf 7674728322658879438870) (lf 3277089) (lf 3277089))) (node (node (lf 5972959257) (lf 100060390408216) (lf 5972959257) (lf 5972959257)) (node (lf 14161600707) (lf 1144014369366425654) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 7231862342004387381256) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391829) (lf 7674611236765148987428) (lf 3391829) (lf 3391829))) (node (node (lf 12013838499) (lf 131948912361496) (lf 12013838499) (lf 12013838499)) (node (lf 8043708269824413548682) (lf 1026940568519524410) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110621361574202983892762670) (lf 7305604284502109274124) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3441023) (lf 8191264200311683235902) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204357) (lf 119856096296984) (lf 1204357) (lf 1204357)) (node (lf 1026913085091496068) (lf 116553870049308) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 112713499443340) (lf 112157031759944) (lf 112713499443340) (lf 112713499443340)) (node (lf 16175194321) (lf 7969759128750899150860) (lf 16175194321) (lf 16175194321))) (node (node (lf 42334217805837) (lf 1053942377423388726) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 1144006672784916520) (lf 3288719399) (lf 3288719399)) (node (lf 1728659) (lf 9371954912317672259668) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 7231916391796985692180) (lf 3227907) (lf 3227907))) (node (node (lf 10403111059) (lf 1144050653250650123) (lf 10403111059) (lf 10403111059)) (node (lf 450601) (lf 1144014369366392876) (lf 450601) (lf 450601)) (node (lf 122610245001371) (lf 5460866824533992112136) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 7453223280784909303834) (lf 3260721) (lf 3260721))) (node (node (lf 18143888187405) (lf 136347495383064) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 954863183406465078) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848542276) (lf 7453277314084833198088) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375461) (lf 7969786164642314584102) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483101701) (lf 9328492572) (lf 2483101701) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 112155286896668) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040730831) (lf 1080983764853276744) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 7305586274501646270484) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 112159514787912) (lf 647215) (lf 647215)) (node (lf 12819226791) (lf 918826688061177896) (lf 12819226791) (lf 12819226791)) (node (lf 14967054547) (lf 8412724223781565628506) (lf 14967054547) (lf 14967054547)) (node (lf 3260685) (lf 8191264177221939052564) (lf 3260685) (lf 3260685))) (node (node (lf 116558232961156) (lf 139646432673816) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705583) (lf 1144026463994478636) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321435) (lf 7305577260705321746440) (lf 15101321435) (lf 15101321435)) (node (lf 3211583) (lf 8781559990880253329434) (lf 3211583) (lf 3211583))) (node (node (lf 10805829783) (lf 1080976068271767576) (lf 10805829783) (lf 10805829783)) (node (lf 12027736546106405347334) (lf 1026920777444524086) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16644964580) (lf 8781559980984648679432) (lf 16644964580) (lf 16644964580)) (node (lf 3375473) (lf 7674638261661448142890) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7231862348606289805445) (lf 92368305225768) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 97318121824421) (lf 1080980466318344220) (lf 97318121824421) (lf 97318121824421)) (node (lf 62128917192781) (lf 139646433280072) (lf 62128917192781) (lf 62128917192781)) (node (lf 16712130743) (lf 8781343814799604269076) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842271574581133446) (lf 981901276328181844) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174686353) (lf 9371900844932887904296) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568621060246) (lf 8855464099248444571744) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3195163) (lf 7453232285785140805654) (lf 3195163) (lf 3195163))) (node (node (lf 2214797335) (lf 3892674584) (lf 2214797335) (lf 2214797335)) (node (lf 1450145) (lf 1117018059967332396) (lf 1450145) (lf 1450145)) (node (lf 9371954918371161129118) (lf 6272586614173472079880) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162443) (lf 8781559994178788212768) (lf 3162443) (lf 3162443))) (node (node (lf 10625756950164884652048) (lf 1144034160575987736) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99739700883462732043010058) (lf 123151745351738) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857655943338) (lf 8191020978444014092300) (lf 130857655943338) (lf 130857655943338)) (node (lf 3187075) (lf 7453367408067613327408) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79791760605869320014209030) (lf 1116985075893731368) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 90068884478223274941366282) (lf 139646433280028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080978823360118928) (lf 8855446073854818779212) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 69826438225983) (lf 7231862348601457147924) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715081) (lf 1117015862219309152) (lf 10805715081) (lf 10805715081)) (node (lf 3691307031) (lf 9371972902526925963304) (lf 3691307031) (lf 3691307031)) (node (lf 12691900407449987383320) (lf 1144046255204073574) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3211559) (lf 7969903249436533407766) (lf 3211559) (lf 3211559))) (node (node (lf 32437673631771) (lf 1008906378532012056) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 1008906378532159542) (lf 1613893) (lf 1613893)) (node (lf 123709957996704) (lf 7969732104954111623176) (lf 123709957996704) (lf 123709957996704)) (node (lf 3539285) (lf 7453277329477995986980) (lf 3539285) (lf 3539285))) (node (node (lf 15235080355) (lf 1117024657037197336) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 1026943867054456890) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735759) (lf 6051252709085342334988) (lf 140203907735759) (lf 140203907735759)) (node (lf 9059926040) (lf 7969930296323065118788) (lf 9059926040) (lf 9059926040)))))) (node (node (node (node (node (lf 286725) (lf 9060057112) (lf 286725) (lf 286725)) (node (lf 3020202019) (lf 92363808899100) (lf 3020202019) (lf 3020202019)) (node (lf 44535388872717) (lf 1117018059967332410) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374702) (lf 7305631306099873546252) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 92368171745412) (lf 131950724382764) (lf 92368171745412) (lf 92368171745412)) (node (lf 128654538793098) (lf 92362869407784) (lf 128654538793098) (lf 128654538793098)) (node (lf 6107603027) (lf 1080976068271980620) (lf 6107603027) (lf 6107603027)) (node (lf 115457101795695841518534718) (lf 8191093040436098662420) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14027202705) (lf 128652189450342) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 9150666016837537234984) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 909801899774525448) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162411) (lf 6272613645666841002010) (lf 3162411) (lf 3162411))) (node (node (lf 85231410240267290920763402) (lf 1116992771199516696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 42336097181701) (lf 1116992771199664182) (lf 42336097181701) (lf 42336097181701)) (node (lf 7181475939) (lf 7305658325498614562824) (lf 7181475939) (lf 7181475939)) (node (lf 3473755) (lf 7453367401470543560740) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597575) (lf 125353654517784) (lf 1597575) (lf 1597575)) (node (lf 56628003282983) (lf 954863182198259740) (lf 56628003282983) (lf 56628003282983)) (node (lf 6376005711) (lf 1008922871206674504) (lf 6376005711) (lf 6376005711)) (node (lf 1007735) (lf 7453340366678639755276) (lf 1007735) (lf 1007735))) (node (node (lf 79174300680324) (lf 1116992771199516683) (lf 79174300680324) (lf 79174300680324)) (node (lf 7449468971) (lf 8043600163634562908200) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522516036) (lf 9371972926716181774420) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3482023) (lf 7305793440084505690132) (lf 3482023) (lf 3482023))) (node (node (lf 7748434236364146507923) (lf 3892543512) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 335897) (lf 116553870278700) (lf 335897) (lf 335897)) (node (lf 999919527894007962) (lf 6493884492663606050824) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3506485) (lf 7453277323980437848090) (lf 3506485) (lf 3506485))) (node (node (lf 2214846491) (lf 123151745351704) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276495052932) (lf 8265123229802647207990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789637) (lf 8191210127429340741640) (lf 15369789637) (lf 15369789637)) (node (lf 3539301) (lf 7453367402570055188518) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 116557292929052) (lf 4630814725) (lf 4630814725)) (node (lf 1384489) (lf 6845693980) (lf 1384489) (lf 1384489)) (node (lf 16040714439) (lf 1080987063388209224) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 5903651739295679725588) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 123151745351691) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 1053934678895558696) (lf 26941055115281) (lf 26941055115281)) (node (lf 16577667271) (lf 8855464095949909688410) (lf 16577667271) (lf 16577667271)) (node (lf 3260687) (lf 6051225692985136201750) (lf 3260687) (lf 3260687))) (node (node (lf 10256524826167014998022) (lf 918826688060915736) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 96114251522628260181950494) (lf 1080980466318344236) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 17114603743) (lf 8781316786604770230280) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 8191102054232423186464) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 1026937269984591896) (lf 14966579355) (lf 14966579355)) (node (lf 40136939708425) (lf 1116992771199909942) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 5903624713299868942348) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506545) (lf 7453367404769078444074) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1122439) (lf 92368305455144) (lf 1122439) (lf 1122439)) (node (lf 97318121808009) (lf 1026943867054456860) (lf 97318121808009) (lf 97318121808009)) (node (lf 101553901350691461298487312) (lf 1144046255204073544) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147481) (lf 7010483405318030360596) (lf 8121147481) (lf 8121147481))) (node (node (lf 5435957261) (lf 1008926172627337306) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 8855419032465845207080) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 9150639026026098540640) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 7305703369191469744150) (lf 3391773) (lf 3391773))) (node (node (lf 18143619751945) (lf 125351036813336) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 1144050653250650156) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 8191047997842755108872) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457357) (lf 7453232293481722200100) (lf 3457357) (lf 3457357))) (node (node (lf 123156108132496) (lf 1117015860944044056) (lf 123156108132496) (lf 123156108132496)) (node (lf 129206509478091) (lf 139646433034298) (lf 129206509478091) (lf 129206509478091)) (node (lf 69826572574827) (lf 6493929530858903093260) (lf 69826572574827) (lf 69826572574827)) (node (lf 3441021) (lf 7969903263730184568880) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 548875) (lf 9328607256) (lf 548875) (lf 548875)) (node (lf 3020201989) (lf 1008898681950502940) (lf 3020201989) (lf 3020201989)) (node (lf 1495239061920055308) (lf 1144042956669141050) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1144045712696787118) (lf 7231862344203410636812) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 352267) (lf 100064618414134) (lf 352267) (lf 352267)) (node (lf 24741897609229) (lf 981877083783659560) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586579) (lf 9372026965513663807564) (lf 6107586579) (lf 6107586579)) (node (lf 140204243271902) (lf 8781397857995132813332) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1812111379) (lf 139647305891942) (lf 1812111379) (lf 1812111379)) (node (lf 135802505322647) (lf 918834384642424876) (lf 135802505322647) (lf 135802505322647)) (node (lf 50033349713947) (lf 909811795379175450) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 7453205266386399789082) (lf 3309867) (lf 3309867))) (node (node (lf 86871821664394) (lf 116553870163992) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926090784102505085681668) (lf 8265060179407863906358) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15369789635) (lf 8191102041038283653128) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 8191291207615796346916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 131950455947288) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 1116992771199516700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449731147) (lf 1080980466318344264) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 7674755338759085572108) (lf 1007715) (lf 1007715))) (node (node (lf 139275) (lf 116557561364538) (lf 139275) (lf 139275)) (node (lf 11879702699) (lf 8855256902879259574312) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530389) (lf 1144030862041202772) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227913) (lf 8191237155624174780436) (lf 3227913) (lf 3227913))) (node (node (lf 5704458261) (lf 119852807454744) (lf 5704458261) (lf 5704458261)) (node (lf 34638576050203) (lf 6845693996) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034719) (lf 5903624711100845686792) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309881) (lf 7453367395972985421850) (lf 3309881) (lf 3309881))) (node (node (lf 2080595991) (lf 131948912115736) (lf 2080595991) (lf 2080595991)) (node (lf 43435608825923) (lf 9150566945342316298294) (lf 43435608825923) (lf 43435608825923)) (node (lf 61029808136231) (lf 8781532959386884407304) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 7674755353052736733222) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221568645) (lf 125353654517788) (lf 13221568645) (lf 13221568645)) (node (lf 3288670247) (lf 1008918473160097820) (lf 3288670247) (lf 3288670247)) (node (lf 44535523156041) (lf 1053967664244621384) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147495) (lf 6493947549655459119124) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 128652189450312) (lf 1695883) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 9150503887250951602216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14967005335) (lf 1144034160576086106) (lf 14967005335) (lf 14967005335)) (node (lf 3162391) (lf 7969687076654419230742) (lf 3162391) (lf 3162391))) (node (node (lf 12282159251) (lf 1026913080728420376) (lf 12282159251) (lf 12282159251)) (node (lf 17114325167) (lf 1117012562409111596) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 7231799291609604079624) (lf 14967070927) (lf 14967070927)) (node (lf 3162439) (lf 7453340377673756033056) (lf 3162439) (lf 3162439))) (node (node (lf 1318945) (lf 1117009263874179096) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 9371999931821271629878) (lf 48933703852101) (lf 48933703852101)) (node (lf 13355992207350703931434) (lf 6493920523659648335884) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3252619) (lf 7674755355251759988778) (lf 3252619) (lf 3252619)))) (node (node (node (lf 22541666230281) (lf 1026913083346157608) (lf 22541666230281) (lf 22541666230281)) (node (lf 792726454291169416) (lf 1144037459110920220) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 132506252353743) (lf 8634031101774372962380) (lf 132506252353743) (lf 132506252353743)) (node (lf 1040507) (lf 7674566191972782178324) (lf 1040507) (lf 1040507))) (node (node (lf 3288604689) (lf 1080983766665396314) (lf 3288604689) (lf 3288604689)) (node (lf 417829) (lf 1008898682353614888) (lf 417829) (lf 417829)) (node (lf 48933972287513) (lf 1117018059967348836) (lf 48933972287513) (lf 48933972287513)) (node (lf 3178785) (lf 7674701301061115166742) (lf 3178785) (lf 3178785))) (node (node (lf 5972893717) (lf 136347495268376) (lf 5972893717) (lf 5972893717)) (node (lf 14161584323) (lf 1008906378532044854) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401054597152) (lf 6125057697579801018376) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244369) (lf 7231889378995314442276) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 1080989262411497496) (lf 2886000675) (lf 2886000675)) (node (lf 129206509461699) (lf 1053958868151468090) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826438291535) (lf 6272586616372495335436) (lf 69826438291535) (lf 69826438291535)) (node (lf 3359103) (lf 7453376422963449479230) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9328721944) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905424130181) (lf 1144006672784883740) (lf 125905424130181) (lf 125905424130181)) (node (lf 936861435992506508) (lf 954875276826345544) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 202317723713584) (lf 7453232280287582666764) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1400971) (lf 1008906381149601846) (lf 1400971) (lf 1400971)) (node (lf 1351106279510409228) (lf 1053934678895329320) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916691) (lf 1008922871609426004) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 7674611227969055965204) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 1117024658312331376) (lf 10403094675) (lf 10403094675)) (node (lf 1107989974220161174) (lf 1053942375476805676) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12765696388194831515674) (lf 909823890007081008) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178801) (lf 6125057707475405668378) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236565) (lf 6845579288) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 9150503894947532996662) (lf 125908377182403) (lf 125908377182403)) (node (lf 1053967672365564066) (lf 8191120055436793167880) (lf 1053967672365564066) (lf 1053967672365564066)) (node (lf 3473761) (lf 7453250308979743342630) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1089541) (lf 136348770959384) (lf 1089541) (lf 1089541)) (node (lf 96218610196643) (lf 125351036928028) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027448523) (lf 1026940568519524424) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 5682272796012252938260) (lf 811059) (lf 811059))) (node (node (lf 385035) (lf 136348770959418) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 981877083783774248) (lf 11745452199) (lf 11745452199)) (node (lf 972894631594852500) (lf 9150666041026793046100) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3178765) (lf 8191246162823429537812) (lf 3178765) (lf 3178765))) (node (node (lf 116558232961156) (lf 128649974218776) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104749883086422042) (lf 139646433034284) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105785658228184424664121374) (lf 6493920521460625080328) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506491) (lf 7674755346455666966554) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 1008918473160097816) (lf 6375596055) (lf 6375596055)) (node (lf 12027628456416746422278) (lf 8855446061760190873654) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175112361) (lf 7674755336560062316552) (lf 16175112361) (lf 16175112361)) (node (lf 3285391) (lf 7231916403891613597738) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 136348502523932) (lf 11074183301) (lf 11074183301)) (node (lf 26940786647049) (lf 1026937269984591900) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192783) (lf 128649974825032) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986798647) (lf 7453178241490100633620) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 1026932874555457612) (lf 1433759) (lf 1433759)) (node (lf 11879653521) (lf 954855486825070632) (lf 11879653521) (lf 11879653521)) (node (lf 16577519767) (lf 9150666044325327929434) (lf 16577519767) (lf 16577519767)) (node (lf 3293463) (lf 7231862349700968775702) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 1116985074618007576) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564849) (lf 1117015860944044076) (lf 1564849) (lf 1564849)) (node (lf 140202699612319) (lf 7969669054559328321544) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293511) (lf 7674755349754201849888) (lf 3293511) (lf 3293511))) (node (node (lf 53328528744465) (lf 119853613269016) (lf 53328528744465) (lf 53328528744465)) (node (lf 12101460473106039078920) (lf 112155286896698) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 129207851638955) (lf 7453151215494289850380) (lf 129207851638955) (lf 129207851638955)) (node (lf 3449251) (lf 8781587021274110623786) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 1080956278606266408) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 58827831877675) (lf 1117018059967332380) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353681) (lf 8412697194487219961932) (lf 132506252353681) (lf 132506252353681)) (node (lf 3113082) (lf 6272631656766815633428) (lf 3113082) (lf 3113082))) (node (node (lf 10805715085) (lf 1053965467436007520) (lf 10805715085) (lf 10805715085)) (node (lf 3691405351) (lf 1026913080863129640) (lf 3691405351) (lf 3691405351)) (node (lf 66526963769369) (lf 9372063007504822370404) (lf 66526963769369) (lf 66526963769369)) (node (lf 3293473) (lf 7453376400973216923670) (lf 3293473) (lf 3293473))) (node (node (lf 5972893705) (lf 918834384642424856) (lf 5972893705) (lf 5972893705)) (node (lf 15235342531) (lf 918834384642572342) (lf 15235342531) (lf 15235342531)) (node (lf 123709622460577) (lf 7305649318299359805448) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424597) (lf 7969759141945038684196) (lf 3424597) (lf 3424597))) (node (node (lf 15235063971) (lf 136347495743512) (lf 15235063971) (lf 15235063971)) (node (lf 8634004080183119200394) (lf 1053962166686400570) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 140203907735787) (lf 7453178237092054122508) (lf 140203907735787) (lf 140203907735787)) (node (lf 3506559) (lf 8781560010671462629438) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 123151744958471) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 125351036813340) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114362968211596) (lf 1053954470104891464) (lf 114362968211596) (lf 114362968211596)) (node (lf 16175194289) (lf 7453277316283856453644) (lf 16175194289) (lf 16175194289))) (node (node (lf 80999653353768227677749252) (lf 1053942377691824182) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 819747495050919976) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 1026937270118940756) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7453277320681902964756) (lf 3252619) (lf 3252619))) (node (node (lf 12013723795) (lf 1144050654123114616) (lf 12013723795) (lf 12013723795)) (node (lf 450585) (lf 4832313388) (lf 450585) (lf 450585)) (node (lf 122060489244874) (lf 5682227753418909384712) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309873) (lf 7969732114849716273178) (lf 3309873) (lf 3309873))) (node (node (lf 1279039888305635348) (lf 139646432919576) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125908377182341) (lf 8634031089679745056822) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848542244) (lf 7674638242969750470664) (lf 195719848542244) (lf 195719848542244)) (node (lf 3391845) (lf 8781442903887011250214) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630585349) (lf 100064886702108) (lf 4630585349) (lf 4630585349)) (node (lf 783718705347707014) (lf 116553870278684) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13893198023) (lf 1117012562409111624) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 7453160227091591118868) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 116553870278663) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 954855485617012776) (lf 16040452263) (lf 16040452263)) (node (lf 14564352199) (lf 1008926170144309338) (lf 14564352199) (lf 14564352199)) (node (lf 3293453) (lf 7969930269934786052116) (lf 3293453) (lf 3293453))) (node (node (lf 14228299908) (lf 92361929850904) (lf 14228299908) (lf 14228299908)) (node (lf 11732412989545260630046) (lf 1008922871206674476) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195727) (lf 7453151213295266594824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244351) (lf 6125057710773940551712) (lf 3244351) (lf 3244351))) (node (node (lf 12819112095) (lf 1117004865827602456) (lf 12819112095) (lf 12819112095)) (node (lf 12027736546106338197510) (lf 8855464076158700388406) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16107995304) (lf 7969930263337716285448) (lf 16107995304) (lf 16107995304)) (node (lf 3408241) (lf 7969786166841337839658) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 819747500218302504) (lf 73735) (lf 73735)) (node (lf 11342766245) (lf 1117009263874179100) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192777) (lf 1080992560946430024) (lf 62128917192777) (lf 62128917192777)) (node (lf 2089207) (lf 6051252713483388846100) (lf 2089207) (lf 2089207))) (node (node (lf 1187857) (lf 1026937272601968724) (lf 1187857) (lf 1187857)) (node (lf 1080961229026295952) (lf 8265123222106065813544) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1108004269683425430) (lf 9150612004428334268512) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3244315) (lf 7674593214670058078230) (lf 3244315) (lf 3244315))) (node (node (lf 48930482233367) (lf 4832198680) (lf 48930482233367) (lf 48930482233367)) (node (lf 12752126112) (lf 1144039658134208556) (lf 12752126112) (lf 12752126112)) (node (lf 1843297) (lf 6493947543058389352456) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 8191291205416773091360) (lf 3195211) (lf 3195211))) (node (node (lf 10625756950164884619280) (lf 1026943867054456856) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 99740291179273090748661770) (lf 125351037042746) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 129207784521898) (lf 8781316788803793485836) (lf 129207784521898) (lf 129207784521898)) (node (lf 3219847) (lf 7674728336952530599984) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92918464454789) (lf 1144006673658003496) (lf 92918464454789) (lf 92918464454789)) (node (lf 90068884532267570048622602) (lf 1117021358502264860) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8855446076609906966672) (lf 9150593979034708475980) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 14093884496544902529118) (lf 7305649324896429572116) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11879456905) (lf 1144037459983581280) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680295) (lf 1116985074618515496) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 1144050653250650214) (lf 15101272277) (lf 15101272277)) (node (lf 3227943) (lf 8191291199919214952470) (lf 3227943) (lf 3227943))) (node (node (lf 32437539397651) (lf 1026920777309929496) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412128323) (lf 1026920777310076982) (lf 46734412128323) (lf 46734412128323)) (node (lf 1013431976446263456) (lf 8191093033839028895752) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3227993) (lf 7674638258362913259556) (lf 3227993) (lf 3227993))) (node (node (lf 12013887651) (lf 1144050653250650136) (lf 12013887651) (lf 12013887651)) (node (lf 1679437) (lf 1117015860944044090) (lf 1679437) (lf 1679437)) (node (lf 140203907735727) (lf 6125039685380314759180) (lf 140203907735727) (lf 140203907735727)) (node (lf 1879244811) (lf 7969903275824812474438) (lf 1879244811) (lf 1879244811)))))) (node (node (node (node (node (lf 548869) (lf 9328492568) (lf 548869) (lf 548869)) (node (lf 3020234789) (lf 918826688060915740) (lf 3020234789) (lf 3020234789)) (node (lf 1495239061920104516) (lf 1144039658134208570) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1080995317913600174) (lf 7453205258689818394636) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 92368641532038) (lf 136348770959404) (lf 92368641532038) (lf 92368641532038)) (node (lf 128654337392778) (lf 92363808931880) (lf 128654337392778) (lf 128654337392778)) (node (lf 5704933443) (lf 1117004865827815500) (lf 5704933443) (lf 5704933443)) (node (lf 140204310388959) (lf 8781388850795878055956) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7674638256168252833928) (lf 131950455947366) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 100617327796375) (lf 9372026945722454507560) (lf 100617327796375) (lf 100617327796375)) (node (lf 1794139) (lf 666609718919331852) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 7010483408616565243930) (lf 3195179) (lf 3195179))) (node (node (lf 85232590831888008332066826) (lf 1144014369366392856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042054213) (lf 1144014369366540342) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181492323) (lf 7453232278088559411208) (lf 7181492323) (lf 7181492323)) (node (lf 3490139) (lf 7674728330355460833316) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1204363) (lf 9060532248) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 1008906378532012060) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449747535) (lf 1026937269984591944) (lf 7449747535) (lf 7449747535)) (node (lf 974947) (lf 7453367388276404027404) (lf 974947) (lf 974947))) (node (node (lf 918813498284261508) (lf 1116992772475125814) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 4228243495) (lf 8264961092519480180776) (lf 4228243495) (lf 4228243495)) (node (lf 1531272257522515988) (lf 1053958868151615572) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 7453367392674450538516) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 4832067608) (lf 1220629) (lf 1220629)) (node (lf 991273) (lf 119852807815212) (lf 991273) (lf 991273)) (node (lf 1826911) (lf 7453115184498247565320) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 7969786158045244817434) (lf 3522869) (lf 3522869))) (node (node (lf 2214846487) (lf 125351037042712) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172895966150788) (lf 981884781170737206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789605) (lf 7305793433487435923464) (lf 15369789605) (lf 15369789605)) (node (lf 3359079) (lf 7674728331454972461094) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9463472261) (lf 116557561364508) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663461) (lf 128649974579228) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 1117015860944044104) (lf 16040845519) (lf 16040845519)) (node (lf 135255098540210) (lf 6051225691885624573972) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695889) (lf 123154631229512) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 1116985074618269736) (lf 62125695672361) (lf 62125695672361)) (node (lf 14564253847) (lf 9150612001129799385178) (lf 14564253847) (lf 14564253847)) (node (lf 3293455) (lf 6272586621870053474326) (lf 3293455) (lf 3293455))) (node (node (lf 10256632912558071889926) (lf 954855485616750616) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819292335) (lf 1117009263874179116) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 5682272789415183171592) (lf 15101321375) (lf 15101321375)) (node (lf 3457347) (lf 7453250305681208459296) (lf 3457347) (lf 3457347))) (node (node (lf 12819095703) (lf 116555078336536) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852103) (lf 1144014369366786102) (lf 48933703852103) (lf 48933703852103)) (node (lf 13355992209000575549514) (lf 6051198665889813790732) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3359091) (lf 7674728333653995716650) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1237127) (lf 954855489308098600) (lf 1237127) (lf 1237127)) (node (lf 11879653541) (lf 123152148201500) (lf 11879653541) (lf 11879653541)) (node (lf 101553901350691461298454544) (lf 1144050653250650184) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 206716307161176) (lf 7231844334202947633172) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214731785) (lf 1026940571136852058) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 9150566937645734903848) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769429) (lf 9150666047623862812768) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 7453277321781414592534) (lf 3440925) (lf 3440925))) (node (node (lf 2214797333) (lf 6845464600) (lf 2214797333) (lf 2214797333)) (node (lf 97322144410151951708749891) (lf 100060390441014) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1585320401457315920) (lf 6051252706886319079432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490125) (lf 7674593222366639472676) (lf 3490125) (lf 3490125))) (node (node (lf 1335331) (lf 1144037459110920216) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 1026932871938015290) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826572574823) (lf 7453160222693544607756) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473789) (lf 8191264192615101841456) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286739) (lf 4832034823) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 1026913080728420380) (lf 6778363941) (lf 6778363941)) (node (lf 114912724082885) (lf 1117024657037197370) (lf 114912724082885) (lf 114912724082885)) (node (lf 1974385) (lf 7453223273088327909388) (lf 1974385) (lf 1974385))) (node (node (lf 614411) (lf 954863185621057590) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 1008898681950535720) (lf 26941055082509) (lf 26941055082509)) (node (lf 1745107) (lf 8634058127770183745620) (lf 1745107) (lf 1745107)) (node (lf 140204243271870) (lf 6494019607249497178132) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1812127763) (lf 1080992562758418538) (lf 1812127763) (lf 1812127763)) (node (lf 135801968320663) (lf 954863182198259756) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765696389844703002698) (lf 909815093914058784) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3375405) (lf 7674566195271317061658) (lf 3375405) (lf 3375405))) (node (node (lf 119857371897994) (lf 119852807700504) (lf 119857371897994) (lf 119857371897994)) (node (lf 97926681079912863791333380) (lf 918834386387435574) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789603) (lf 8781397851398063046664) (lf 15369789603) (lf 15369789603)) (node (lf 3375457) (lf 8781587017975575740452) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597587) (lf 136347495104519) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1144014369366392860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6375989319) (lf 1117009263874179144) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 7969903243938975268876) (lf 1007699) (lf 1007699))) (node (node (lf 253969) (lf 123154631229498) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 9150404808059149271080) (lf 11879702695) (lf 11879702695)) (node (lf 119311307415701) (lf 8855491114249139077204) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 7453376399873705295892) (lf 3260681) (lf 3260681))) (node (node (lf 5704491029) (lf 123151744991256) (lf 5704491029) (lf 5704491029)) (node (lf 32439015923739) (lf 128649974579244) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 6051198663690790535176) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359035) (lf 8191237158922709663770) (lf 3359035) (lf 3359035))) (node (node (lf 4228112411) (lf 136347495497752) (lf 4228112411) (lf 4228112411)) (node (lf 56629748359235) (lf 8412724203990356328502) (lf 56629748359235) (lf 56629748359235)) (node (lf 13208400242012121219142) (lf 7453376393276635529224) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391851) (lf 7969903258232626429990) (lf 3391851) (lf 3391851)))) (node (node (node (lf 10000375941) (lf 9328967708) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 1026932871938015260) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412365) (lf 1080989262411497544) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147447) (lf 7010456383720266088468) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302663) (lf 136348502523976) (lf 1302663) (lf 1302663)) (node (lf 11216124826914795094032) (lf 8043735271623384268840) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577716423) (lf 8855491117547673960538) (lf 16577716423) (lf 16577716423)) (node (lf 3211543) (lf 7453205264187376533526) (lf 3211543) (lf 3211543))) (node (node (lf 12282224791) (lf 92365822165016) (lf 12282224791) (lf 12282224791)) (node (lf 17114325151) (lf 1026943867054456876) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 7305586267904576503816) (lf 17114587355) (lf 17114587355)) (node (lf 3211591) (lf 8191210140623480274976) (lf 3211591) (lf 3211591))) (node (node (lf 53328528793629) (lf 1144030862041055256) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535120437257) (lf 9150666024534118629430) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411962059) (lf 7010429357724455305228) (lf 131407411962059) (lf 131407411962059)) (node (lf 3375481) (lf 7969903260431649685546) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40133852274697) (lf 92368037265448) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 125351171489820) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 8855392030659290234956) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007723) (lf 7969714097152671875092) (lf 1007723) (lf 1007723))) (node (node (lf 5436088337) (lf 1117012563684425818) (lf 5436088337) (lf 5436088337)) (node (lf 303125) (lf 8855446054063609479208) (lf 303125) (lf 303125)) (node (lf 66526426865689) (lf 1144039658134224996) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211553) (lf 7305793441184017317910) (lf 3211553) (lf 3211553))) (node (node (lf 2214797321) (lf 139646432804888) (lf 2214797321) (lf 2214797321)) (node (lf 15235326147) (lf 1080963973643714614) (lf 15235326147) (lf 15235326147)) (node (lf 123710025179345) (lf 6272631650169745866760) (lf 123710025179345) (lf 123710025179345)) (node (lf 3342673) (lf 7305676355290286866468) (lf 3342673) (lf 3342673))) (node (node (lf 11208532131) (lf 1117018059967332376) (lf 11208532131) (lf 11208532131)) (node (lf 129207314800843) (lf 1117009263874179130) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 7010456379322219577356) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3383707) (lf 7674755366246876266558) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 116557292929048) (lf 1106053) (lf 1106053)) (node (lf 92370051022980) (lf 4832198684) (lf 92370051022980) (lf 92370051022980)) (node (lf 936861435992506508) (lf 981896874993221704) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792661942320) (lf 7010528436916257636364) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1663115) (lf 1008906381418037302) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 1080956277062205480) (lf 1433647) (lf 1433647)) (node (lf 1794259) (lf 8855446078252865290324) (lf 1794259) (lf 1794259)) (node (lf 3187075) (lf 7969759133148945661972) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 1144046256076603504) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 1080963973643681836) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825607806998102042) (lf 909831586588475454) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211569) (lf 6272631660065350516762) (lf 3211569) (lf 3211569))) (node (node (lf 18143888236557) (lf 128649974464536) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 9371864823832450269238) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 7231916385199915925512) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 7305703377987562766374) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 139647037456408) (lf 872488965) (lf 872488965)) (node (lf 100616656707747) (lf 128649974464540) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027448519) (lf 119853613269064) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 5903633724897170210836) (lf 679987) (lf 679987))) (node (node (lf 385055) (lf 139647305891898) (lf 385055) (lf 385055)) (node (lf 12819226795) (lf 1116985074618155048) (lf 12819226795) (lf 12819226795)) (node (lf 117112082825364) (lf 9372026969911710318676) (lf 117112082825364) (lf 117112082825364)) (node (lf 3195149) (lf 7674755343157132083220) (lf 3195149) (lf 3195149))) (node (node (lf 14228299922) (lf 131948911755288) (lf 14228299922) (lf 14228299922)) (node (lf 1564735) (lf 112157031759916) (lf 1564735) (lf 1564735)) (node (lf 12913288357932668928030) (lf 7010429355525432049672) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522875) (lf 7969903251635556663322) (lf 3522875) (lf 3522875))) (node (node (lf 6375858207) (lf 1026932871938015256) (lf 6375858207) (lf 6375858207)) (node (lf 98531217785703672605851654) (lf 9150593966940080570422) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711983273) (lf 7969903241739952013320) (lf 16711983273) (lf 16711983273)) (node (lf 3309935) (lf 7305703380186586021930) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 136348770959388) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 116555078336540) (lf 2751766537) (lf 2751766537)) (node (lf 53331750395977) (lf 131948912361544) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114800375) (lf 7674539170375017906196) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695903) (lf 112159515000908) (lf 1695903) (lf 1695903)) (node (lf 16174686377) (lf 8855392010868080934952) (lf 16174686377) (lf 16174686377)) (node (lf 1108007568621060294) (lf 9372063002007264231514) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3408153) (lf 7453223278585886048278) (lf 3408153) (lf 3408153))) (node (node (lf 1677910037) (lf 1144006672784883736) (lf 1677910037) (lf 1677910037)) (node (lf 1564833) (lf 1144037459110920236) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 5903651732698609958920) (lf 17114587343) (lf 17114587343)) (node (lf 3342663) (lf 7969903254934091546656) (lf 3342663) (lf 3342663))) (node (node (lf 10625473221738958618640) (lf 1080983764853276696) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1663051) (lf 116553870278714) (lf 1663051) (lf 1663051)) (node (lf 130857656139978) (lf 7674512144379207122956) (lf 130857656139978) (lf 130857656139978)) (node (lf 3473785) (lf 7453340386469849055280) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605864921497911300) (lf 1080956278874701864) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 1144039658134208540) (lf 58827831894059) (lf 58827831894059)) (node (lf 1080987069898670284) (lf 9150566957436944203852) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2089087) (lf 6493992585651732906004) (lf 2089087) (lf 2089087))) (node (node (lf 11879456909) (lf 1117015860944044039) (lf 11879456909) (lf 11879456909)) (node (lf 4228309031) (lf 8634103139577201721384) (lf 4228309031) (lf 4228309031)) (node (lf 66526426767385) (lf 1117021358502264934) (lf 66526426767385) (lf 66526426767385)) (node (lf 3195173) (lf 7674737329858134196246) (lf 3195173) (lf 3195173))) (node (node (lf 84628054144109948558278664) (lf 954863182198259736) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 14161633475) (lf 954863182198407222) (lf 14161633475) (lf 14161633475)) (node (lf 123709958062288) (lf 7453223270889304653832) (lf 123709958062288) (lf 123709958062288)) (node (lf 3473749) (lf 7231916400593078714404) (lf 3473749) (lf 3473749))) (node (node (lf 11476983971) (lf 139646433280024) (lf 11476983971) (lf 11476983971)) (node (lf 8634058124478226456714) (lf 1117012562409111610) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 132507192090831) (lf 7674539165976971395084) (lf 132507192090831) (lf 132507192090831)) (node (lf 9060286475) (lf 7674737355146901635140) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 1597573) (lf 123154362794008) (lf 1597573) (lf 1597573)) (node (lf 125355399856260) (lf 100059450884124) (lf 125355399856260) (lf 125355399856260)) (node (lf 1695823) (lf 1080976068271767624) (lf 1695823) (lf 1695823)) (node (lf 132507191877809) (lf 7674638245168773726220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81000833945388945089052676) (lf 1080963975187660854) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 819747495990444072) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 8634103163766457532500) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 7674638249566820237332) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 92361661317144) (lf 14161207443) (lf 14161207443)) (node (lf 991287) (lf 112155286781996) (lf 991287) (lf 991287)) (node (lf 122060489244826) (lf 5903588682303826657288) (lf 122060489244826) (lf 122060489244826)) (node (lf 3375413) (lf 7453232287984164061210) (lf 3375413) (lf 3375413))) (node (node (lf 1279038238836817932) (lf 112155286896664) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276964839618) (lf 8855392018564662329398) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603336999258325028) (lf 7969786148149640167432) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424613) (lf 7453340380972290916390) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409392645) (lf 9060286492) (lf 1409392645) (lf 1409392645)) (node (lf 819747502366670982) (lf 119852807815196) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14966972619) (lf 1026943867054456904) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 7674521155976508391444) (lf 2023603) (lf 2023603))) (node (node (lf 1187979) (lf 116557292929096) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 981877083783888936) (lf 16040583343) (lf 16040583343)) (node (lf 14564352151) (lf 9150593986731289870426) (lf 14564352151) (lf 14564352151)) (node (lf 3162383) (lf 8191291198819703324692) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 819747494782369816) (lf 1237015) (lf 1237015)) (node (lf 11732696719070832541726) (lf 1026937269984591916) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 140202833862875) (lf 7674512142180183867400) (lf 140202833862875) (lf 140202833862875)) (node (lf 3277119) (lf 6493992592248802672672) (lf 3277119) (lf 3277119))) (node (node (lf 14966595743) (lf 1144026463994478616) (lf 14966595743) (lf 14966595743)) (node (lf 113263053914246) (lf 9150611981338590085174) (lf 113263053914246) (lf 113263053914246)) (node (lf 16644866216) (lf 8191291192222633558024) (lf 16644866216) (lf 16644866216)) (node (lf 3441009) (lf 7453340383171314171946) (lf 3441009) (lf 3441009)))) (node (node (node (lf 188423) (lf 92368305340456) (lf 188423) (lf 188423)) (node (lf 97318121824393) (lf 1144030862041055260) (lf 97318121824393) (lf 97318121824393)) (node (lf 62127843385361) (lf 1117021358502264904) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114783927) (lf 6125039689778361270292) (lf 17114783927) (lf 17114783927))) (node (node (lf 1140957193) (lf 116557561512020) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8412697174696010661928) (lf 1466419) (lf 1466419)) (node (lf 1108007568620961942) (lf 9371972933313251541088) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3277083) (lf 6494019608349008805910) (lf 3277083) (lf 3277083))) (node (node (lf 1677910025) (lf 116553870049304) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 136347495743532) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 7010456377123196321800) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244363) (lf 6494001601647080685604) (lf 3244363) (lf 3244363))) (node (node (lf 10625756950164750401552) (lf 123152148201496) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 99740291233317385855918090) (lf 6845694010) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1071985919098699946) (lf 5682272791614206427148) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375485) (lf 7453376415266868084784) (lf 3375485) (lf 3375485)))) (node (node (node (lf 756683911430455428) (lf 4832198663) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 90068884532267569981440010) (lf 1117024657037197340) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069898670224) (lf 1026932872072429644) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 14093884496544902529086) (lf 7453223277486374420500) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14026940553) (lf 1117018059967332359) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 1144006672785391656) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 9150666053121420951658) (lf 16711885013) (lf 16711885013)) (node (lf 3260711) (lf 8781587010278994346006) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 100062403674136) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505150531) (lf 100062403821622) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709555343520) (lf 6272640657369000624136) (lf 123709555343520) (lf 123709555343520)) (node (lf 3277145) (lf 7969786163542802956324) (lf 3277145) (lf 3277145))) (node (node (lf 15235113123) (lf 92361929850908) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921925) (lf 1144037459110920250) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773485263) (lf 6272613637970259607564) (lf 140203773485263) (lf 140203773485263)) (node (lf 9328361496) (lf 8191264204709729747014) (lf 9328361496) (lf 9328361496)))))))
set_option maxRecDepth 524288 in
private def p32015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10dc06d5191820a463e21c80da810709ac041408180ce02028c6c08d2215462e3a686a88d47017404786a322bd462608180daa30f12bc09a5185a27207728c1c36522ad435e86b80bca3030a8484f517f8e9e1d763ee875ca2fb025415680da87ef025c1fb517b85ee08ca8bcc10103c9436633d85388ea302f486c81448d8702f435f86c30fb61f34354875100ea001c1da517789fa0e821fdc09707f545d603482af01b545ce03d910f03b945b60d7808b22d945c617b909ea2df0bfc857516d821e45ae17f910aa2d309fc0078184a2cf178c6305165806e02828b1d10d0e11457e210805d06ca457a8b0c05d22bf0f241db515ba2b602f28aec76908c5456e361910d00ed1b2636480bca2b301740ac8144a2af17141f050318ac640c28aac6bf0179454e850822ca2a3057c857514f80ba092c01d8072a29b0cb419e514ba21a1c628a4c15901ce093c14d90af80ba43943c687010456003c00290aea1cb017435886d521c9435e86b82308e7f1ed439f51478c420b728a2c563228702f485ad0b503b9450608781ad011a0cb417f81852276436c36e50bf802a02f485f8698a27f1e34386474b8f9a1d2a3abc7430ead1b0636080bca06302f423390310d7d44f688781d6a277043c0a1509580d2425289cd0db0de144de3da870aa26b09ec899c09d22631c343c686bc94b3024407b90f88d3f1a7c3b74935926a04a40968a58926b27240978934a25f0abc11d512d8cea1f443f187e08d4f1a9c3bc5095855e4252240c4810ad11f4e3ea87d28d8f1b1c05e47738fc61dca82bc70520ae0b22895c329130144a6079903aa24f03d484b47ed8fde1fb484151258876036a891c4470ab544860248084a23f03cc869511d817a42fc383511b8fb61c1288cc04b20bd445e2b784dca22b07b42d68232a22702f486b909ea2231f3437e510f8de244363e686aca20f01841279106a217017c05e90d902951cbe3f7872ea2131c1c87082cca20f00e403951058fba1ada881d09b0599406631c867520321f1a340c681220319d480c87eca1ff40243cd50fd8b3a42a631c90a90f3543ee07c90f980a2029287bc7dd0e0d435e86b86fca1eb018487650d38122011c05246a38eae1a7e05e86a30d911a5e37c87010d2e1a7c354875521a543ce36180bca1a7434c03b50f18f9a1d42877c7010f1a1d52876c1ed045943ae1b283bca1d3057c86750e7809240f234ec05f01d209640af80bd0d7e1b0c34b869d0d521b44872c0730006050a819c04b2065438e04e82c90d6e43863ee8716a1bf025c21a80daa1bb436405e50d5a1aa02f286dc7cd0da1436636890d78f9a1b0a86ac6c5209a050a38ec69f0e39434e00383b6a12f024484b46cd8fb61b32868c05f0076039c0ac90cf80e6426605e90990d5143363da86dea197416416450aba1561be2864c1ad0285431e3ed86f8a18b019403f50c38fba1b6a3a6c7db0e99430605e86db217f1f7436050bd811a0a6485cc0ed217142ee030824d0456075c37c87db0dd942e60eb90b7817a42d684c86ec831f024c0c750b382260542858c6d30f6a1bfa857c14300e642b636690ab8fb61aa2365c7dd0d9542a63f787c6844302541105043812e410a853c69f0e01429615d8316a1471fc43d7c7e30f5d428638080bd0d3e1b1a110c2b70509086610c801d0441064e0498192a13f07b411541938236064a84ec2c9213702f438a90998fb61afa84bc04f014942560f7823a810b0194042509380d20aec0f7823c8f831854352c6a50f81402e325867f2016199a848c01f0062085a812c04d2049423e04981928f2713c422e87928e3f1c7c397508d89fe19aa845c1f903f6191a353c6a70fb142260e98568a10f1934333508582fe0672841c64b208942061738032a0fb19d42b5907d0fc141fe32d866aa0fb1f8c3c850458cda1a0238fc7ef0e3d1c8633a90450e411f263e48638a0f711cc31150798dce1dd63ea8774a0ef195c34747818fde1e0283ac5110c721e0c3ea87c8a0e71f54390507185b60b4c06d506f805a00bc2ca506d856e0a02835c2b505051d261cb8412871b1214246838d002a1d243ed8694a0d30fac20950678cda19f430987ed0fde1eea3c9c6670ace12063e987d50f2511de23b80c70901419600d802f0741418e0f88280a0c313442658124a0bf01941348084a0bb045c099502d86e240b282dc1130265416637c90578fb61c5239cc7db0e71415606380d703c9414e03583bea0a303ec040504f8ea641363da86d2a09703340698032a093168c823c6750f3e41163ea87e483eb07cc0fa864689b31364035843d077d410e21f83faa083111c06d44658842119281fc0fb0376079281ec0fb2077019404047898fb61e2281cc113026940de32b866aa06b15cc21c847e84cb019407e8265010540ce0328269010540c63ed8768a05f0acc305502d812e10f41f944df89be18f426c502ba052136280fc09706d6407a814c437204f01ac1b483bea04b019407f8082a04706fc2b984390ab5408603280ff0101407e207843507e5407633883d92037143c33a878120331fbc3ef501785720a1280ac1f70501404e3e8879d8fc61e72808c6710522403e33a87110f861f9a28bc6710a5e145c216867ca01b19c41ec8514a0171f3c804c7ef0fd9401e2498495006540160fb82b5048531f622c845d18f9) (ReplayFast.packedGroup 6 0x1fac33a47e18fd219d23efc7e10ce91f2e3ef86748f8f1f9c33a47478fca19d231cc7cb0c711a863e3863886cf1d1c1b340158d42005234dc69b00291a6634c80148d2b1a5400a46bf81ce017435f508d865a06bc151833c82cb01740d280e902ca093c01c81950d7d41b60309180a0d7043c02f90c8a0c706948e540f381e6011c862505d80d244ba828c659211940d604a906aa02b0254836500580aa417239ec09520c51c06081903487e7025c1f940ab812202aa11dc06904750fd604b83f487f3025c1fc424380d2090a11fc069047d08f6034823c848301a41204281812a0a02141c09505050a1604a82848df3025480a4287812a0a1a0a8c06702a1021e0328086814f024405340a9812202a20c6c0930319064604981908dbf03fc81946d9809a40f2369c06920091ade15f9124817b1b4c05e86b71f3d1ab612780ed034a07b4045829b00c204340b281950072441c35487db0d2a1b6437c80150d5a472a35bc35d1f7e07b4794808b1fae0a6c8598ea3237e3894071828b007e066489a44878262121c80c46ad830e43b484f858909160cbc32a9018817b1b4c38090fb239a0a7405e86ad1e3e35846fa8f211e1a093c044828b03da09ec828913a8d5b06bc35680610d6e364c70c8f4701d2093c01b819702de1afe89e80728d6f022c14e832d03da09fc35b824f22711af671784c71c551ade14e8d6b0d7a349a356c08b053a3e546c38f431c2a0cb40748197006e0a2c39e40bd8dbe3c8470c8d9321663a4c0b481991f2a364c12780e900c206bc0458039053a441c35486ab0d5a1f6c3ee87cd0d7e1adc38c80bd013e0b3c1fe841f0c1e11448d28fcc8dbf0a7404686df1e3e35846fa81ed01d2093c14590568dbf0234859829d035e0cb436f81ed04fe1c243e691c4a39f34f40cc8d268dbf023470a8e8b051604340cc827d0dbe0612859c1bb00ce42ca8e6cf251f321bf67dc808b065a0a9c0f686fca397022c0868195030945ce2b283d322e547062c880328e231f0c38850fba3820d7237ec27f0e121f3437e47058352093c07481ed00c2023414e809102ca441c35486ad0fb61f3435f87050de21c6405e827b03ba0b3c14484551e3643ec79a51c982ca06548e3c6db03ad471614e86fd8dfa018417b91a9213d470e0749106a3831b4c8dfc1bb236f019c0a880f5236d46f607a80a4a36f006c052c091014945c603381bb02a145361538707811607b4196827f0e0e1f7439d81af05ee4532380c6d30e020d7235ec0e30516065c35e51698212044c872870d8e1a065c0ca8dd48e1b381c0cc8e6a8d7b0234196827f0e1a1e3435e90e50006027289dc29d226544e638487cd0dfa018414e9170a26703b41645057a0ae09ea87cc2f72355439604681af065a46dc0c250e181f6434a36dc08d0de61bbc3da87dd0e161b6c8b45051a1c21c1a380c0670376054400d87008e7b44cc13e470180ce4142369c73d0e023e7c7eb8f291f7e3bac14d81ad03da1b4c7a680ed223e38940cb82fb02b642ea369c1ed021e06b4045829b00c21b4c712828b04f61c243e686fd05f64392369c29b00c20bec126909f0dfe1ed4369814302ae449c75147018e023c947cc8fb91dce022c0d7832d054e07b417f91bc8e030a7488f91bf21f23c847708e19035e043c17f80e30e023dc489d8f47032e056c0d790b52272075a89dc04b20791c0603081e9048e08ac380878d0daa052a87cc29d011a07b489d90f91d9544ee0f6808d00c20a7417f91c105fe07b40468061053a0cb489d827ea38337d4145827b227744ec38451bf853a3e5478f8edb1c2a02340d7832d021e0a2c13e870d0f1a1b840c2819703323d0c8d8d0e71d1546561348216a2771f3437e90e4a1f30cb413f87090f9a1bf4030829d234e4396126909ea16b06bc03082ff22751cf639e91b11e5142be018802f043e1d2409d4fb1a32a158c85a43bf804200bc1df473da1ca42bc7cc8f951b0e3c7c76d91a70da11b76046809104fe07ac87c8f648da3043c0d780e900ba0cb4046829d0dba062c8df8fb10da205647a180f523811b460d7805d053a44ec36887cd0e7a45328e0c16123763eba8dfd10b029614bc36a874106891b7602e86dd0f9a1b4489d815902aa3d0c8dcd1271d1542be87291a7054e46e46b08f251d9603a412781b3229242bc7868155224e39528dcc2a7011606bc8dc832d03da46f613f87070fba1cec8a651b9a3723ee28ddc1bf0ae207928dcc2a7035e3b846c99151849e45428dbc6df04fd46d62ad91b3892e148a89bc5f50d251b7e89b86dea34b040c23d50e5a34a46c40d791a723663e647ca8d871db60a7412c80e902be453487287418f1a1d028d9c1af054e46a48d98d9b1dce38740af80df215d46ce15381af23563b846c9915181d245428d5c2a700c206bc8a691ab213d46a612691a8a3633e7c7eb8da31dd60a6c074824f02be46be0d691ad85f642ba8d5c6fd0f9a1cf28d4c2511b35469e17b82f91db5469678f8f291ac23c9476582a7049e0bfc074815f036642ba3b0c7430ec101fe024807ea3471f6c36c51a1a13e09d4865519f8112038c14780410139467604981c5232109960258264a33706ec06d519983de086a88ed11d04fd405e04a9016a32f0134810450d8a1a40628bdc06122f54656078842501791b1636280bca28301848a05193820a)) (q (ReplayFast.packedGroup 6 0x1c7405281dd059e03e422a8fac9f5f06940ca80390d7d10462d48218814f10440534fa987a60f247d78fa921af12bc2d48369074942660f5803b04f6458c0395039807e3d0c076911f1faf38540cb8d1585160a6404690d7000a415a297c04103d60274898827a84fb02341448d14807f0a6405e852f1c2a0a2c071827d0da2091407d90051d16066401f809d0d6a446c13d81eb1eca3b6e02590c484fb3854071828b053209f47458199007e435a38bc329100d09f670a90e71b0e3f5c7b28055037a00dc02e80e305160a6404682c921ae1c6438b8715221a441487b807300ee028413e817502be05ec7d78edb0eb640e422684fd1f5a040c0f24fd781c60a2c0468d1583d6415a368c2591b0d0db61b7836d0c8d17b603990ad20d514be1d690eb1ec90eb617791b882d719742a2868c817b02f417986d100c20eb40b58fd71e4a3ee468a8e1d05460cb40d7808b03da09fc384870b21ee4444866873f04660d1432890991e96065c07081890d8214bc2f69115a20219f284ccfd703da345c74e82a3065a0bcc13f8709222208ac12291a9200b03ec02490c49a2f0664857416b82d60d7237ec7e10f2e159a108c29b048e038c020828f21ad05ae368824d017a1b4437e8f21075a38640718fbf035e022c689829b00c20bcc88a8d93006e05ac37d90a7218e084488286b10d8e1c547b8807700e6107c16787c302ea114c04f8fcf1f9a0ff468b86f7820611e20b5cfbf1c320c446c9829b05e608ac118800f03d23dc43e186f701c606bc045829b00c205a40b5909923851f0e0cc86f7a00a3a4a108c03701c6429c3588077218e1c5437d86f7220a0a6c0f4828f04221f0c166838308b2101c39dc7670fc111461c084a482d700dc071829b035e05ac35486ab0d62468c39c91050e3a061c1a1809f059e19442f6852f08a2419a0b5c07700e61cec0b58fcea22b03ec865d0cb20663dc2865c0e3053607a414790cb04551bf6368829b075a02f417981ed0dfa37d4145911504f51bf60f6829b0dfa44563849111049a08aa87dd11120d91bf613f827b065a0a2c71243ad8da2447c1d68fd70dfa3c92382c15920d50eb688f86d1017a1c147908d93075a3d1c0b290fb1d25441e07c80a4a1f705bc179824f0536441c11581e921f5441e07490a70d62453c87dd0051ee10eb61888fbf035e022c17991271d2604341d681e91ee243ae02891bc9a2f15c42ba8fd1084a3f3239dc3b11a2d0eb68938e93007203a4127829b00c208ac37d90a70d621b1c39d816b00ee1a647e783ad1a2f131c7e5473b81d2093c039803523791c16368829b223e02f417981ed21d61c146d18d171e523d3412786ad20da3a8c37d90f704f60a248028f808e0b07b414d82f30e0a093c6b0832d211a09fc87b873a8e0b07b414d82f320da1bec87b827f04f60cb41448d611e1a3c6c3828e55200b4014876c661062543ae17990ed1b46093c83690a70d62449c8758ea2a1db0bcc8d481ed053641b437d90a721ee1ac413f832d1ac2449c72a90eb82d2470a872d0eb04fd42be08687ee86230c4431f83188dbb43bc1db46d1817a0bcc78f8f9f1f2a3e6419682a30da23854145827d0e161cfc84646d19e3e3e7c0d78f9505460cb47cc80bd05e6024488f8d8701d21b4476d806721da3d0c19e90e50e763a2c87b804f022609fc0f381eb00663d9436e80ab01f242ba876cf1f035e0cb407a82a30dba43ae385873f06793ec60788fb0a1cb06948e450e380c2468285dc0ed2175436602e9172a0af0a6482b50af803e42ba86bc08921c543460309152a193018486b46818cda1a021c6c48b0719427e024903a8d4710a4351469780c61a5a805c1a721a11fbe15190e48fd70a7416747e9811e455a3f3c08f23051f9621990d88fc70a9c8b647df80c644523eec42b21d5020e03580828fb701ac8c947d5834e45623e6c1a722911f2621191608f8702248b247b98cda402a03bc05d00ed01ce02e807280f3017403c407580ba01d203dc05d00f5172e33785ca8b9b19bc2e645c98cde17222e3c66f0b8d144e33885128a1f19c4287418581160612115c0610455028604480a084f7023413d41878116061a0c5c08b03150ee603183b8876f018c1db409d811202721eec08f07b90ed603183b4877b018c1de43bb80c60eea0c4c08b031108be030822e84670184119422d80c208b2118c0610461052e02f814a828b017c0a2414780be051a0a4c05f0291050e02f814287b7023c1ed43df811e0f7a04fc089013d1ede22d840684ff023413f43e1811e0f8233ec66d0cf90cc633983308a2b19c428a45118ce2144219ac67306690cce33983328cff19b433f46858cda1a12341c66d0d0509f6046827c80ff019c03f47b58faa1f223d4c7d50f511e7e3ea879e8f331f8c3ef47638fc61d8a372c7e30dc91a6e3e6869a8efb1f343be47298f9a1ca23adc7db22a91a563ed86948e8b1f6c3ad47378e8a1cda393c7450e4d1c4e3a287128dd71d1437547978f321e5a3c3c7990f0d1de63cc87788ecf1e643b346e98f321ba21b3c7c306cd1ece3e187b28f571f0c3d547658f861d923d0c7c30f411a863f786a08f5b1fbc3d647a78fde1e9a3a1c7430f711dbe3a1876e8f1b1e343db472d8f1a1cb23c5c7b50f151dfe3da877e8e571ed439546f38f6a1bca34cc7dd0d311bde3ee86f68ceb) (ReplayFast.packedGroup 6 0x84686c8fcf09863f442129144830b3d1c79081a505360cdc40a91cb1dc2071c24386ad032e08447b881852176079c8ca41859e423d1c076881523963b840d2819703ae1bbc86182f305ea3c847a38197034a344c0a88109030a343e8df8330902b069407686cd0dda075c0cb8487a23e3862040c03f02ca0934790829b102a037407880e301d23f3470c8d93008e121c040906b0daa429c11581e90dbe3dc240ac0bd037a00fc0b28f211a1e3be470c8815017206c47198fd09e5b111c8e64e33849a364c01b80730d52431c3a6829b235e3b84719801b02a2130c26882f31f9e3f2c11583cb00260ed2719c24d1b2600dc03986a9218e0a6c8d78ee11c6608ac0f381e91ee2364c10b821f0b6a16a438091531f8a3f341e789aa902b018414d808b049a364c01b80730d521d6c8d78ee1083e019c6c981bd1e5a3f442128433085e3f347e98fcb20520afc2638fc51f9e0f4440a91889e5b107c2688fcb084610c47e68fd31df7186c8e64e3385e642cc74982ef1c663dc277cc1651de13bd618683050c8d0d9e1b386389de317a48de4eb9857e4102757c58b0bb938ce179831f230517a602780510bd1343e0b286ad2079342687783ba8d5b012402585e99d260bbc7b84487808e03ec17d808181023b820b2c03f03da059414580e3011a093482b4165807e05946fa824d0bd21ab4243816f223e3582356c0f5224e39540b490d31ac117a601f8165049a37d405e85e901da09f478d80510d5a069c765911f1ac2416c12681ed05360cdc72a91c30d52431c88d906d04fe0bd4199872f1a1a1f2a356c0ed049a09f478d8051011a447c6b086ad1caa425c07c8f351d5e4364039807b1e6e00f41e48f2d21ae3cc2356c0ed053601848e186a90d5e1ac43ad86f30e3a02940ee82cf01f2115479a45e982ca37d4786803f049a43846b0909921d63c6a0b2c08d007e0a6c03080bd225203b40d28165049a17a40b9815b02ce38bc6f38dd5038e044c0a884c305e6131c718906d1a1e38aa2f4c24d03da03b489e8d0922ae17a469386ad1baa015482d45e9849a455c0f680ed227a06940e6804b0bd2416c38645e9849a07b4076913d0536018485e81d7083e1bc437a91110e3a43d4167860f0bd238cc15f91530c0d0596894803f017a447c8e8816f049e0694076909902ca013c75c909701f23be486c8eaf1f6201cc03d803d07923bc477a84c3098e3ffa77ad00309a23ff2778ced71de23bd486b8efa9df3416c77c4ebb87a6159403d910f03b13ae612791349d5f03b4046829b00c244c20b2c24f21320694076808d053601840b28e7f00a2029407c8eb721b23ae47d88ebb22623aba7d8c08d053601847d851d1834a03b4046829b00c209348e8817302b6059c6db8d511a7a071c089815109860bcc2638db920da343c6d751d181da093413e8d7700a2069489a8d5100ce071c8e8819520b634f28e8c24d012203b414d8061217a075c20f86f10dea444438e90f5059e17a43078dbb057e464c06d868b01f236e42128db4a39b1a2c8c951cb85f641aa297c28d0a5d472630785bc807f3c7c01f8f949fb703e401a803d014e3f6a8e2c43708f146968d2842300d63f7a8dfc72f0f953abe06e807b0792130475751b78eb61b243548757236d461e8c386b0890f121c78651b987a601ea8dbc077000e0ed28d2c425234a072c7f351a5883e109c8d0c0db057e3fa28aec75b22b9464e15f860aa30f1c7416751538bba162c2c9821ea25300fc1268487807e07b414c80bd225203a424391531c0e0a2c01b827b0e1244347ab80728d7b01cc03d803722ae38b41e983c90d7946061d984251c561344718515386ae02f2243d12901d200fc14c80bd22a6121c7abc08d02d239ac030817502be3d5c76781c70226054426182f3098e3d648368f530362343e8539138890f454c89480e9007e02f484c8f41090e44d476781c71a1e03e47aa811300a20544179906d214e1ac4039807b007a0f4c7a891871ead343e84c8f4100a20292243d153225242647a080511a1e03a401f81ed00c20a6404680bd1cd604348e180390d521aac863911b0d2a1b2c11590f504fe16241798655065e4604243518382a200b410f82170b6e169c2ee89f8a30305ec052875b018a030c07c835322db3d5421384251eb61a2c7ac5153a25200fc05e9153224e05a48b6517383ea087a8b6c0e904fa43ac73f5165a21a01da8acc445204d454e8759099037a07b414c912722b239fc8e186a9218e08ac17991b6a13303a414c8289213144a601f81ed011a44a48a98e070516038c82b5153a2a603740718d272066383c17790e71ba9454e0f6808d22a6349c1459056a2c743ec38451618cba1a328acd1351dae0bbc71e515381f640cc8a95157a26a379a8aac44501b5454e0f6913d811a09f482b828b1c1d44a689e804f224e44a46b5513da27a447c6b551098532442413d5149a26a3b3a89ed11f1a7a0bbc8758d76a27310bc363513585f63f5e83690b120d51b460469056807f00fc7eb86d0a25f16a41d250398f02143a7ebc25322323d92294c7810a52143a01fc03f1e8603b481c8d871fae017407681a5053202340b7827d1eca01447d78e8b225e00f47d280a501f23eb47d4807b22631aa435786b10eb61bcc38e81dd08aa0b3a897c05d01da0a6404680730d521abc358875b0de6))) (q (q (ReplayFast.packedGroup 6 0xbdc83690a70d620d9e03980350149076632e85450d2104c6024808105420234030803f026203dc08081050d7e07647128f4d1fde00dc0cb8251226a3aec0398eeb1fe21aa4261875b084a3fca0ecc6bf054207b4196827f04a20ec2098c0490102094409841818d661dbc233417b9c1e345c73f41318092020415081ed011a018401f8de703b206bc35f83671c4a00dc03986a90d56431c88d91050d9641b413f827b05e605ec0c0828d2166027c34a8f811d460ff41af813109420df47f580590b520e9a1b3c1af0d7e449c75182ef21d63e020ecc03f010201246f382a103da023403083b3076209fc339832d065e389401b80730d521aac35790c70eb6441436586f320da43d420f82f30caa0d9c75190b31e9a065c04f81d907fa15742278fef0c4211f21b3d1a306cd0ec6150808d00c21c2487b910d22221b04039807b21ea107c01e80370762389c8138e2a876700fc04080491bce16241d98f4d1f5e425c75143b38122019c15081ed011a01840dd91271d46043401c80730d52431c3ad869521ea107c1d980db1fda0acc7fa84d108663fca2c4c2a103da0234030832d04fe1c2487b8a59221a4444360914f00e601ec87a841f007a0ec47c290271f110d9e08681990d2a061c04f81310b120ecc245837d06cd379e15081ed1f623bac196827f0e1244348a780731dae00dc6f34fb1854246ba6f3ca591bcd012601f835500913eb62ff868c9f3f0bec0a14f9586b23c3271ec60f0bdd1fbe00c90c48db7472c71e46bb8bea176a294c2491e8102f60d281ad1d9d0126040803f00923ca405e8d6083131bfc088d04d029102f615081ed223e37d41328f1b051a092413d82f722c5012604082a103da0234030803f017a3e5435f80490d7634146d18d6b065a1fbc36d827f0222076438590f7219a1b043e5852903111aee150852f1f5a0a8429782650d763d02024c099054207b40cb870d1ad63d34024832d04fe1c2486d90b51d9e45a40994f95854207b47d28f9f1b460cb468b8f9504fd3e7e150852f1f3e3eb61328f809f530acc30e82dc9f3f0a840f6832d0fde345c8a0827f02121c248888f9f22e209941798e7f20da09148024fa581320a840f681991f4a368c8e783ad865a09fc1d6870a9f4b45347518049200a091489a905b1dd53e7e71e9005048a469c8364f958e1634f41d6c73f07593dee0f682a104f61c2488882451e4b0bdc8364e3380ce466a05ec0bd01011afe0d781a51e9902f601f82a103da02f4712844d865a06bc17b90e4817b296488f8d771b46092487c4081807e3c7c7ca80bd1b0e020470a8e331f3e3d0c0d28f250562037c01b805d01161afc0eb82450de21bbc3798257221a44148618f6500ea027404f844d0d8a0a941388fb320c6187474582dd1ef604147d6444d87fa107c2268fad020a188423d4f9f807e0d647194f25832e0d647a14e33817a361c0408e1501be3e5478f8f9f05460cb47928f4b1c663d0a7bdc055079e3ea47d24f4b86b600fa792c0811e3e385401f819706b63d0a1d6d08d05e642cc8d34081817a361c040803f14b2095c7b24081807e02f46c38f1f075a3d0c7928f4b007602027a5c1a50d7d3c9607b8195212e3a2a1d6c03f14b20eb47b246bb85460cb4719416586b23e7a05ecf1f1f2a02f47a1911f1c2a00fc0b280e1032e0694020828d013a1aec37981d69df30ac40e591909dcf072c75c4e9da34e4232719c1a5238d38761b083b4817b00fc1ac80bc9a2717dc06d481581fa434a05ecf951e3e00fc7cf911f1c2a02f40b2c2651ec902f60f58d172361020652c8f64807f00fc7cc8f251f720184150808b010202f46cd91a902de05d40af81691e963f947738e9d224e42cc70e82f30986037c8368fe7098e429c0d891391fbd02f605e80dd02ca3d2c0b3909f1d39059606e8d12817b3e647dc82a1223e387405e8ef91e9502f67cc82a1102a40f2040c03f1e4a3ee47cc80bd1c66366c8d491351dce0d5c7a581a501020bd470e408181ce06940e3808b0542018404080f91fc63ebc74e811302a20bcc0b291128103024407381a5038e019c04582a100c202047ef8f7b0eb61aa4039807b1fb60f247f140818122039c0d2808b054201847d88fe31fb61adc0398fe90d5202043ad4fb181ce069404582a100c246943ad86a900f60f4c2638fe48d6f071c03386b69e6b012c0424e33807e38cc7a58fb91e6a037407090d31c39020621980809ef7107c21891a09e6b3e647928f4b0542447c70e8ef9832e2054297905f1ef538ce07d803f1a27439c81d8e9d00960bbc7bd48158092012c74e8f7b030b06642974165884610947ef808189a23f9a01fc0bd007e018414d81651e42022c1268081030a364c074816f02ea057c0b48f471f9e3b84749912721663864179830d060a130c01b84bf098e3f443238fcb036210bc363875b214e1aa4115807703d20f147b88fc500aa169c25786ad86da0e920c2c24d1e42022c14d8061030a3d1c07681a502ce05cc0ad8e931f9e3b8408981c702a2130c26382f31fa23f2c21786c7214e08ac0f491191ee106168708e1901f609340c28ee1219603ec1798211a2e2006c81d418582ae439c7494081807e05941268f21017a02047a381a5030a364c1088e1905eb00dc0cb86be8423018414d808b049a03b40d291af1dc208447e685e9220d) (ReplayFast.packedGroup 6 0x191c37d86ff0b0243dc3c5827f0a6614dc19785090cf240620c2c17b01ba427a023c41104ca037481d80470a520614070844c80f30eb40bd8049007e0bd403c8d6b01de36d217ac2f501ba434c20843ad889e0eb48738d60875b0eb4227c03f089e1af46b0444f82f60374027803f06b20a841d98265010e091422743ad809e00fc1ac90e7076505ee024817b1e960eb40b78f0c875b3d2c0bd804f00920eb4024804f02f63d2c0b781871e9914be2c991c0875b0a84128816f1ead076e0b4816f1cd5061e1288186814f0d6415080a702d23a8a0bdc04f054201840468049007e05ec1d68d611ad6069420881db020a0ecc0b9815b056236dc6a88113038e130c0a88db905e6131c6d7842f0d8e429c83687df048a36ec30f82dc83b7069415081ed00c202346da817302b636dc6a884c31b7210942b186c10eb61b1487b86ed0f1609fc299817f03b5121e17f908c882335ac0b38d3c875b00fc07e804f0092427c1d641878542061a1d6c3ad1e1a059c72a43ad84ca03f415090d30e1a06142978e7f02ce3d020c2cdd502ce381a0bdc04f054207b4024803f030a0eb40bd8d6106b20eca0bdc17b1caa055c0b68ecb1e6e15d481f4185807e013c15081ed030a0eb687383ad1ac10ece15081ed08210eb61ac83ad1b450dce2a28576830b00fc02781ed00c201241b981851ac234f40b68db7020246ec6dc8359036210940408da2830b00fc13281850d5639520c2c03f009e05ee132848706b20a8422783b302f638940c28f8082f707b4124817a890f040486943739b6a3adc13282ef1f15013e024804f1b0e3d2c0b78f4282cb0dd41b98646821b1d5c1da404f807e03f484f804e81030234151832d223901e607e909e809f0124745804f02ce3d0a027c03f04ca3d947458f1f03d6205470a8d1702c90126024804f00f2364c07380df1e8e3bc470c4079809e01247a58f4701c2121a027c049007e013c073807906b63c3203cc049009e037c07380b1010200fc03c810d1c0d0ebe128906c821b029c056c3591c49029e128818680f3012406e90970092013c040803f00f20944158809101d6039c0f680ad0162037403083591cd63d5408680392292071c35b87db1eb63d4c2d690f50df61a641b08f5100a6029a03cc049009e03ac073808103da02b40588061007e3d2c7a68e6b1eaa0cb4086803904fe1c2488691110d3629641af8f41049601e487a83af1ea61b2e21b9052809f0124040803f009e35843658f29223e37d40708f948d971af488f8df501c23c3480282651e360a347bd46bd9caa0994355c2ef1e35013e01f8355009d17a624784b0889b0bbc7a042f585ea03840778e2c85eb381c0728f54826309148a3407f84d64312027c049010204c417a804f0bd201fc69380e11ad5013e098808103da01240588411009e037481d407f83da02c406e832d04fe1c2438591110e7e3c94122807f1d390bd6098803f010207b402480b105ea10462268da285eb09ac8024131810207b402480b1007e04c417a87071d46099420845e99c4a03847a645299cd603846ea444f830e3a8c208c2ef1f01061e0f6818685eb368c8578d3c826304c417a870d14b20ecc0ca85288767092473f42f5826209140f68fa505ea349c71280850492012c0bd42f5848a296407982491aed04c617a81ed030e04c217ac2f51f4a447c87c8e2485eb07b46d18187865a0bdc8b1827e82633a8c0ca8f4c817b17ec3464049809200fc0408131017a3c8412881871c320d647a381a505e9061e07b85e9014902f609880491e42020401f82c11f7e0a9c0d7825105ee46bc1d88ee11ee202f4153825105ee0ec47b881af0582043401c80730d521aac8d1910514b238640cc8186817b3a4c05e8e19006e01cc35486ab2346431c882822b001e0ecc0c3c09d2022061a1d9c1971e8e1f0c85940bd854e094417b80bd076307a48a790ab04550d9e2229052826301246c9803f009204c407e82ef02fb427c749413184ca3dc205eca591ee10126040803f009204c405e817d1bea094401b8d0d066e0a840f680730d52431c88d906d04fe0b948df833282fb094405e817d076603dc04882b10542431c83690f506b20bec7868ecb03560df479c844708863cec2d68f3082fb03dc04882b107660a840468061218e1d6c836841f05f60df476540bd84a205f40d881a503460ac4150836706b202f47038f59006e01cc35490c720da43d417983530d163d6c2d684d11ea50d9e0be835901ee02440d881a50172068c15882a1017a3d64033837d1d723be42218f5b1eaa3d4c2d683c90d2e43d20bec25106ce0ac4150808d00c20d6420880c3020a113c0be80371c0e38b486c8e2f09861af471886a9084a1d6a0bec1ed05420ec413f808d00c201cc35486af218e1d6c379906d21ea0bcc1a9916d05ea075c716817d23021a52208c2a10562023403084110d52431c3ad906d083e0bcc22781c706fa1afe01381508b131c84178444f8542455c17a844e882301cc2c4803d006e389c13384108b13453c03980371c1d0d9e1ac82510562024407b82a100c202341b386a90eb6107c1be86cd089e16247d786da8b1303dc84b444fa35e3b3a1bec067038e036a1b3c25101ee0d9a098c049026200fc040837d1e5209446fa803700e61aa48638f2487671aa48a78a591e350df6794825101ee)) (q (ReplayFast.packedGroup 6 0x19642e1888320a2225c06480bf004e00640498feb107605fc0f28135100e40ec72282fb1fe53fae17282750a4e032405f80270032079409a8dff109614ac42c8691066e343a441c0c9017e009c00c888320a2079409a8fea9d8b11643094ec3812e024c2904e459d8605bc6a348a788ba37da44bc0cb0052090a449c45b0df9224604b80910056006476280cd017e025c04885b31fc910561d28414907b426445390ab107a3f7c449483d912220f22b4cf410ad1224644b80c9017e009c00c809302fe4144448880b03ca04d40e9812b1c8942ae84c88a7213f140473f5099863e0ca4405467fa01219fa84bc097012a3abc048802b00323b12786c3391e19420e6ef82fb1bd53fd617c8d0e9e0b1de42524ec78bc20cdc3474ec5874a106a700cdff1c020cb47fa4e4b8f421c8a426c4fd1b75054e04b809501262134757885104ea3b1c72581531e09213600c80290126087c426820f1c8e3c040a98ec4a0c739740cb8dc69a13342433a4ff58122024c7fa8e00a0bf066c7615057840e083c436504184ea3fc281ec097012211bc20c50118b0a16727f5c84911d609d46ff4e61812e024c29f85209bff02547f58dff032e06647304dff9fd6024404a8dcb032a37fa802c4e9200712142534847812e024c7fe4819908e04a40978818908f1ffc09688469fff1c9c3bd4f17812202540498de91e2e0a2c78c4ffd8922148a7facff305fe38d4761819b1bbd3fce04880931e0639240cd8dea9bef1f1c352861288fb245447d80cd017e024404988d908fa37da7f8c673237e0cd27f7c275066a17243d987328f831f043e34df788b6026c6fb4fed8f8e1e842cd4feb812202540498ded1e0a066c7254fe98f6617227f3c6c10b913f2e880867e9c9f025c04a86ba9a1f19cc6874e018122024c7008e4e9e0f44b48434e019f9639940cc8e009c9f393c7834fe588fe10627f1c52b0a213f7e04b809323651a9e35384a69fb7066c0ca8df69fa7025c04884189fa335dc2524fcf8a8a15e27e6c6670fa21e743cc862d0b391afe06486be9c9f393c0cd8dee9f9706540cb8dce9c1706647054fc5856a07dc11e4fc1a15a050a7dfc2af03de096c11e4ad395a62b241c18abc9f7319b42f587990fe23dea687c2751a1d07f60fe81ff0c8d3ece04682990d8d3ec60f7825d04793ebe2148365077a45fc1f0469580c207a434a4fa5885a0d942d683bc9f2b043c3a84f8b9d720fea7c4c08f08561d6a7c2c2a7036e43ca0b0c16102913e062af85369ef7194433f4f7182023d960de80da9eb704040df80da9eb3188421b847a9eaf0ab439e47ed8fda1f3a7aac5850b41100620083ff1ba106160c283b49ea737640b08dc09ea31d8400a4f4d888a1a327a5c10301ea375a0edc4230792076c1dd4f4786ea414a7a1c3c907753d063cb87e09e7717142f84f39812a0adc06d410b8216043c6e1475180be1d4279bc0c7018a1a2c304427b853207ac144827a9e6303640638f29847a00748624f218c220b3a749c43d1d253c7e0d390dd02913c6e157825f05b91fd63c387f50f0a1ecc2f285c70c4e19f2786c2750bca3f02778c5830b393bae2d88ed78f4e1e6a767c58321f93b2e2b48ebb8f2e1fd275cc4970a3d04f608a818c826f04f400d81369d471b943c84e9d892212c2749c37120a50ea62cd879f0f610e7e1cf801f07513a2e3e386a50c3139fe32c866a9cd7138c6dd4e558a5615a2718c491096538be1f5806c9c5b1dcc3ce8e2b8b3618cc2524e27892212da712c4911c3f0e5c25b45cb8f961eb42e54e158cc21382707c6610629381e24784b49beb403c1494de78f8e1ecc2e64dbb891e12ca6dcc64b0ccd36de1f585229b6b149c8414daf872e16aa6d1c46f0afd364e2538d778ef21f826b5c58b0bad35861f5851c9aa31ba43f04d3d8f22159a693c0c30319345e29585129a1b1dec684c6eb033d341624288158f061dd4253458d8b1e163401947dd892214723e1c1c303191d3e23a857a8e4317f406d470d86ae15ea385c2bf0c0d1c1e097819e8db70dec20946c18f661f1a35ec12103191aae15b873c8d3719cc3e582e30e5e0cd234cd12d0ccd19e617183348a53116c2044515887211d406d4509890a1452227c0610eaa43c485390f3001608b2226c08f085a1d6a208c09101ea036a1d9c01b042d0d161968344875b0fdc1fd836b08390cbe882874e81bf03ac06f80e91c3d0bd61db81dba31601da0eac1bf0206463a0c3c05f0fba413c0a54185a31601d20bec2b30c3e10ec303417b823645c2098c54d01cb125c28e40ad8382046c0c640a78cba1a3a03fc267228d01e617c814280df03f4026807e80db125c29d851c809f06e40c6404381ca010c20280a0809306340c781230a39011e14481eb221100fe01f8049008e013c6c9835b02de3d1a027c0fd06b63d1c0b3817c808f012401f804f02f60374059804700da01bc07380eb01be01e47868f551c0e02440ed815f030e3b3c7a6811305621adc1be81c71eb610dc0a88f5305e616b4684906c80f301e46fa912702d2395203cc0a7224e061c056404782f603741d680471ac23c3407090d31be9011e1d6817b016602bc06e804f054207b4024803f00f2011c0c28d051ad60ecc07081d5056205cc0ad8d27026236dc6a8809100ce044c0e386b71df205446dd8db905e60c1418684bf20da) (q (ReplayFast.packedGroup 6 0x218444f83a50b66207a430c86f102120fe4378319117e218441f831900d601a4012801707920f3c7d183a50b520bbc7b14861807203ac331806b00ce009400b825100e61abc395832b05e60bec43083a5107e0f241e78eee917f352441fc8bf025e20fa6a4c86f063201ac0348065004a005c40b881f0b7216cc4008827074a208c1c38da71b0609342d68d970c3a36b2437c021002e414409c886f10d1227e035889f120f0f241e78ea4913f01ac032888f9a760f0469c486980ce01946a448618b6e223c4308868912b1aa43a683b4911b0c744464875825a12aa40fc81f08ba20b2430c5b310c2117443a488f8b66223c44a845d113e089c4834edd9ec609547cb4ed98cb223c26cfc2470496367a478c06b00ce123c26e4895912a089c47843199cfe019c032831909fe21bc09a8d49919635240b38e3782b634a26a4c06711960194477cd4902ae34b209ac021002e04d2465c16f02d2057c71b4899846642c40a5486f819e03040f2478f86a60d7218cc8270cd221bc271806900ce009400b84ff103e20dc40888170ca2159c3c79009208a19f419b85e7063220b440485b90b66200441183a5044e0e1c17c8ed8908b2114477486fa0a2138c437488f911a089c465486f90de417c42ec85d063a0c6c400485d90120c9442e486f81a60304034806700ca009400b85b90b6e11fc1d28fa120be21bc6a98d891b520bec446888f070e2262437c06b00d2019c0af8efd1dba3bdc77983c5111a21bc3458eec9f43204440f88231a7a205a77fc0691dfe096412b8f5e9dff01a40328d8104a635b269ec8971a7921be035806700ca009400b82fb1aa63bdc77f82510b5a21bc1d28ef3078a232a437c5b710dd3bb60348eed05f20bec7d04eed80d2019c76e82f71dd9417e034806706960c42825c26b010d4106357875307920ed40038074a0330a6c8684ff582be46b27f9c69704593fc61b083c307693fae0f48fdf855208b27e4d1650ed93f1e02680848e971d2c3af4fc3a096414a7cec36b07e53e4e32f868e9ec3142c0c54f17835a043c0a54f0d89320de43234ee38a3640b2770c2a104653b5602b83a29c8b06cc0a54e3587c604c2714c39d00aa16aa52ac1e314a9388e1a581d89c2f11042e7837907e938062a284fd0aee123c26b9029096137be3e387b30b8d1e163d98784875b0eb420c4ddf82fe3fba52ac4710af5244647d8931025a295247dc129025e2712477c7fb025e205a422c129025a2112476c069047a00a406d48eb8fa21e742cd48e78ce20b940bf907491cb123c471c6610c8d236e1c388d98b0a166a45bc65f06961a42457c4970a3a3a4c27048ad8706166a455c1bd1e711fd629587f50c6618a42e390a30cf91fd629587f51079225e27283871c5922463b387a29117026c441c7c70eca1032425c66109ad210e2f283a98b0a0ea42e3483d8a56143a41dc73b0f6d206e2f185870b8d201e0b781750ad91ffe02980aa8d7f165c2de43a78cda19bc45b8e4f1161054e0a983a7116a0c7c44546098b8a3e721d3c153213e22bc44b888b0d7e033405f802b0032414445688a9112222ac1d084790ffd054e0a9909f02a620f484c80cd0196032404a888710ae0e9c81e8915100e23bc4238e61212e0d4c48e86091e1a2442403c88710ae0b940bf880720822442403d03d08fb025c04a8eaf0b750e9e35f80cb012e024404a80290126236404d847d04ea244475783a711de05fc1219082874f240c46c80cb019202440158019108e398447183a706a624741c483391c4511f635f80cb0192024404a80931bda378c0bf82f911de385c730835282a720f417290990d7e025c04a8153110e201c42388ef1036236423e891104ea0f647fa8ee088fb42640a9883d05ca201c40d884711de221c42b88d90d7e032c06480910126026c0bf8ddf08fa0be472783531bdd206e42388ef110e033405f80970122006404a80291036244475785db1206106423f861f10ae087c0bf820f1e2d206e4438275108e23bc7f8817f10ad201e84c8153110e20f417286730d7e238c42188071076244448a88fb019a02fc23f80951036117446848498b0e406241dc097012a17742c090190caa242a403d09902a6201c41e8097012220ec20c4843812e024c24184850a4623ba41dc8870196025c04a80290c42186c2ed891104ea090c46888e3019a00ac00c8095107616d4485905312060e941c38fc91f8616b47c9483b817e006404a887b218a242c1138f9104b235fa403d09902a6221c41e86bf100d206e17282751a1e0be4771480791b2238c47d80cd019602fc048802b0032025401488d1074211e422b83810ffe3f1c714823b05160a347ee825b1f0d1ffe22b83811f4e0bec77944159daa0bec7b04153a0a2054c33980cd017e1ffc4258e7f09c610544488478882b1bf44208097012200ac00c845d08ae214c42185b308291ffe44b883d0d7e033406580c9017e009c00c8fdf03ca04d471a8e0102fe0d4c472888311b6206c4618e4f03a604ac476847f08ba39b20a9c0970126149c290883d0d7e032405f80970056009c00c8095100e054c472884911d6414475788db03ca04d440d88c3074a239c0e9812b070e399a0a9c897012e024c04a803f019202fc01380190a1641440f281351c6a20ec0a987fe9c6b024c04890831fe60bec82f8e34900f) (ReplayFast.packedGroup 6 0x2fc0668fe4a52b11cc20c5293863e25625e3c64b0c9e19345e352918b0e178c2e4528f866e0d72946c1cd25170b041ae5289891e4822943c45911054816902841aa01b1f2c3c0900ca50b228c18e8830a5070c7c8955281872e49fe1b583f4a4fb0c745db527b8bca347293cc31f24d51fd61ec87f4a4ef115c2035275865225ba898c329226126fe19489bea0cf192c2f39066a4e710ec23f52718bce184a937c32912f149b60fa8216a4d70ca44bd4cd38cda19c4669526989e2471a920c6712481499e1079048a4cb074c2b443f986d60fe2931c1d3033918c631882f0a49f083c9275261a08e236292fc20f04162a3a92ed07324b718d4178525981ee188a92bc32912f9495622b8566a4a7083c546524f8e8e41cc3cf82f1249e168276ac4911da9494618f8b8c9dab12c4718836b1da9493e1bd8127096d4936248805900aa12da925c20f168d3c1678287a2a4930e241c38c1ca48f04b4253524589ca0e1c2525243824e0bc2920c4851fa14886107920c9eab04bc9108f54a43f487c3d1523f8cb60c4a91ece9309ad48ee24b884aa47304b4493523785ae188a91ac46f0af5224632b868c8817102c44885a0a4671a342f085c6a4630c7c5d1522f8f3e1672916c05101554896018801f244948ae04d840aa4531c9c178522781361d9e3f08767081548961bc836b0b5616d410b5223874216aa910c7a30f4a1c9c3bc82f10c6e12a290fc779095548762258576a43714144254e739cb639cc0cb8ddca3af10d48eb5219863e2e4290bc7250e4e1de433a862f095135de6bb84aaa42b04bc6c9521386e210f41fa52118c961944676520f8a5615a2906c66f0b0a482e823859c9bdf19bc2c28deea41319743235207886a15da902c3fb086a1072901c1d31e81468604b803302664682900c4f109ea269a8ffc5eb198147f601280d307f52ea618f8ba8a3f709242d851f98ef21e8a8fbc44105720a0c01883faa3eb0c7c5cf4c4989ce13ac6244c4589ce13ac62251f38bce1ee20c9c1c1032547c6081847ea3df160c7f651e189ca34148f051ed88ba3d028f5c7bd0c2547a632885e70cf932be65785e7194d479e2f285eb18ad47961538ff4995317942f58ca8a3c704bc096893aa3c3121441e51df8936191a8eec49b029a38528edd0730f05476623591d78882188a8eac329064e25428e9c5e3195945368a68c5ca3a3138c33551cf8bce3dea78fc05f1e3d4736096812f125d379e3378de6a38f19b48e1c7990fa236e28e0c6250f3146fe27284e7149546ce27284e718a146c63e88666a35f0c7c1948327127d46b60e6835ca34f195c3484d09825e3422040c1af0101436607590d8a133194484c504181d641027fac2511fe946960788f209f0b01847c24f81884a3e020edc0eb03b5061e0da8186868b0a8c1a24d1581c634528a8c29b22a11a8e07586a2a147010485147f58bca1fd27b0c1b11ec13d660828f589ee30ac47b8407f820a01fa03cc1b300f11fae07687ea8fd310b43f447e788521f9a3f2c1b70fc91f7e15287de8437016410d43db88420f6a893c1c5224d43760e290dc90c321344304e018cba380278dc0fd1e35020e07e80829db313fc76c43a78ce60e9a37cc2b50df1468e1fb83f5092246861b584b6a33716b47f9519588b6159a8c5c6730f8d46261078292a3070d2c7c951818f7a18528bfc2af04811b0e3618001001a06128b8c1ef047d45b617d9164a12b191418b425b84b642528b4c0f9015144ee144913aa2cf110415c85d30c0d3fce17a8ff2a2cb07a4124822aa2c7111c0e5868b0ab53b860f68ee09e23153c75c4e0b80aa04ea495c92b124e13ac49c4df99bf2382c7885157919635540ab8d40a2a7232c0b1816d82da34a262dd14d22ce316a8a6c5e70bca31528a4cc27025e290a8a2c389070e2aea644cc5b070632228a0c8370f7220c20c4c189045544f60f482a70455286650c8a1d0712286a10dc2670b5207c410d51398922147a89ac1c5027944c64c3831f13f90f6e1b183ff07b540d60fb9034a1970a9c17b90c89dbb3b7412790caa25f03ec043512982de039c0395127887e146c2ad4a0f8b220fa42eb46058c0a081c1058a1c8c0b27fc1078a0e8c07180c06c86049dd7160c77885e71dd5447631d864104c2422c880c2af047943f602980a49c8335040af8e40a1eb013481d50e58e3a0b22825c0fd20953f7e2d68fdea15f019c85783c507923bca870c48509493e560f48f949e833d042b650dd8a36423a86bc1a701da1d426fcc19b032a37e2430c06700d6137c06980cf1c6221842ad50d3836a0512865c24b1ef142f60678021031942ee32084b6a15f019c0328d4d0782354a855c2ff0f99428e14780a0a133179c2d750838c8a18fc270507581d2093c14d875b0ea21aa40018072a03307b48684fa19c96168a7cbc2a121e90ec612583b09f2b091c80c4f6382ba069c0ee4f0b85160a3c6b74efd851a3642776c75321e241348798009028938162c1859a9be70a9c8b74dad9b8a069c6e04d57804a005c8974d499a923c2c0cc8e049a93066c0ca8df29a3f123c70f4d1d8c9619f2478c3eb0bad22fe1b283da90df06b47ca48618cba23c241fc83f1a5a346c0cb8d2a907f20fc68f81991aad20fe0cd81951a39207e10785a285eb004c00282f4863339fc27f8135107e21bc18c8025002e))))) (q (q (q (ReplayFast.packedGroup 6 0x4e0e01783a2a30b069c8c28142a13b023414c828921394e0614c82cea6ff0e5c2dd537d81fe021a9bdc1f7056a08ea9bcc44f076e4346006801321a14dde88e8fbf0b554ac61b592b0a6eb10cc2138566a6e714fc28f5371857a0902903c53d240e14729b7c42108c54db602c821e9f9b3f34313862524154dae320851f0a460de49585369887e0fca8f5c5e523d64042775ceeb05ee43fa9b3c66d1f95462e77890998f42462a2fbc5f70bb1299e1a4835c941b28345338a6b065224ba534c45924e1299e53385b714c9299e53385b914d1299e533866d0f8e179c2c187a10f561a942cd90990c260f0452053658936137287fd1cf21fe3bc29b1c0591c354d862a780e4a40719cc901515b80ba456a1d7c2fb075d463e07f80650396463a9afc095056a036a9aec42906ca0ed20ffc285050207fc2eb50dd823643729adc1b502954d662c585d8a6ab01a4032801700464d529abc5f50bb14d5616b826d0b6a087a9a9c0e900ed4d4618e88a2a69f10c40f486dca69b0f5c2eb534b80d2019c1885349841e3bc29a3c2e30665443e8878074890313c42409086a67b04bc25551f7863e0ca440451a58c8618ec18b46a78d4e199a8a8c2b903fa0a0a775c6511dd544ae14f91a4868b06bc1a250ef85f64542871c5d323ed428e07190a297f319b45fc4c0d8cda3032286c6710a19435602f90d48b9719bc2e5427784ee438a776c05f1dd9410617b913c913b16b47d290ef04611b762d686dd1fbd226e1e7803d00e906160ac9041079241343ea8011000606123dfc08b10dd1146895850108a24cf42bf44718cae1a3415f91a688a344ac32b8451172211c4234889d11364cec9a491a688a3112c5c093471792114484f8bca88a305ac2f0898109ee184c3de87bf0ee61f4c3338e010c5211445ce5347913a4d1c0ec889b08ea4cea9a4c56f0cd54d1e21d816aa68b41c4311534389c615fa9a0c10322494cf699e934106ae1a429a0d12b0ae24cf4335533f83c64cea99ec657225744ac5e547218bf61c8283cc4850256129c83c90849eb70acc7ad533b869e0d3406d47ed8fda36e299cc329064e251a99bc091012e106a99ace930d96104a999c14d09ba3f8426d5331a606477a761c093012e03248da8ec2a65f1914707532d8c7a18fc092531d8c8618ec18a52ab890a12a28abc017004a0e825dbd157176d488e2c792228933198424c429184ea0a427dec53b1d713036339866f18192fe6338867317f13dd61ca8493096d101e22b92ab080e18bc39d4e2188ae3d0270dc0972639384e7098fbd1c420a347bf4e139c260a241478e1a9c27384c1458f74a6574c0c47153298a4e3ae2993c2ad0509238e24b88e2a64b0ab415985d8a6470ab4140433184ea0cc2720ce4102d2055c6aa53218382046c0a8531f8386423a1d9c02d07654c761b58032a6370dac8eb83f2a6234c445ed84eb17d54c462739310a44700740189222a62b0c9c194895686ef0ddc1f95157a2ae13c498a5319857608f298bc2bf0c193f8622190529fbb138c26f4d9d9b3a3f741e28fe0a62b2ddc5bd84e7170917263d685c8a6271834311531189e22f5a8efc66123bd4c3e2ee85f905014c0e1739302a61b4c1c3115081a3ba4204472530b96662d542728b46a613132425f8646a60f0314063860ca60b272494b530385d200ca95fc2bd0479309695f89a109ea309295fc4ef09ce269283ac06120e94a660a884dea52f4a6494b92bf1931326e330849b05d2191a624d2ff1892326a980c6610c8a0c4a5dbcbb717414bfe6338cb909ca33aa97ecbc70ccd4bee17586468d87018c36152f9829e385297bc65b25ed045e08b81190c8d4bde17483129de707b404049c9939213ac277895c93932c9427b895e9357272427584ef1355272661584f713913bbe24292b69a9b3bcc6a683c91ddd4bd618d92f3863a2552978c31f16e94bbe325864f17a14bb61078b5ea5d716142e352e98cda19bc65952e787124b9a8f5c79d23d54ade95b87caa5cf0e1c61052e587120e1c60b52d58bc64b52971c47108d2036a970c32913b9495e18f92568f0b171c3c28512a01b19bc80652df872212da96ec12725b94a4e1949292a55b149c95652dd86f612e296dc7810a254b662f292d4a5af155c34652d58f321f2c90687bd0f5a185414492caa027199c8099010a0730e241c38c1e8f7740e43cd467f8cfe1eea299c6c50f1614ca969cbc1063a27c2929c20b24a5275e18e89d69a7b139469e4ecb9d964112968c38718e54b3e3148510a59b116c7a052cb8b0a1722930c66f24c1333e338866f199d34f622e8d3c9fd31f1c2c28fe8a59341dc22391a6a58f1e142e352c587124384961d1f90b454b0622c8406a57f13cc61752bd8572029a95dc43f07ed126624c8646a5730f5c36d52b78f02144295ac7970f894ace1c08fd0a56310fc1fa52af8896149c2b352ad8bc21a32802c12d20094aae272838108ae129420387650eed4aa62f28612a54f007401883a0a54b133432352a38c523f42669c66f19a53f8e2428fe2a5334a6494b52a189ce13ac27789a4991f19c43378c8ea53f193c3268b9aa53b163c10985aaa5370c7c5bb529989d213b462350b388ba0b1c7454c9b993613c46184bb7976e13945c2502ba16640aa8abcb9909d62dea8a9d15322ad4a5e4f289af09ca27327f2c091012e) (ReplayFast.packedGroup 6 0x131425e86468997132c267908a9bc3378414682891bc937866f0828b1da54e9e8f189ce91d323a47478dcb051e39d2474cd4911d237340749384a74b135432353a3a606383a50dd3a3025204b450d53a392be04bc4904bf58ce219cc5fa536f88023aa275bd36f1d6e100c6eb536f880a0ffc6ea4fc981d63f249b753a182b205229cfc1a702914e762118565078e119a9c7c01f20a54e26219875aa70f0ffc9b785c50ed61d741ee537f84a201ea02bc05702754dbe1ff936ea58f251c097891ea0c701348624f3b854a3cea008c7511dda00441da4f01926604b452b48159622083c5d7450f890a20542874be58ab6363c06d48ef8cda19cc5f248cb919638dc4774ddf85c6161c6ef4ec38ce619bc4584e1988b615b26ffc09b025e06826fcc4850256129a442c853110a37fa6f6c275012e024404a8093013638646f683d902fe22c2377cdf90ddd237e43991b110d920a641484ef11bd39761cb93369bfb149c45b4dfb87b24b1c2874d8f819a3b0a6a4c28d051639da2e4c29104ea17243874d2581361032691d0631c8d34866fd8f0103323972484c1991bf9241600c8029042d13e66a484f891e7348c474c8e91a420a2469248e985160a346b848d7921223cc482890d11d21fd446b4d7f817e1fba6b7c097012a1772487cd7f0b8a363a459c87310b609d442f4885910a243c13a88b29a47348c6b7828f1b214db6018802f05d542ee1cb90bb1b5d4cc63378798a59f00bc24e925f8a464e3c28e51b1812a025c757519f89c640da8cdc54f22c1452e7e2911d0bb144d617d9184a21f158c0d581dca20b279422d89bca15325dc0978922a137497c5a7820715d5419e19389429f9f42a42cd4a6d83b205ac1b98fcf069a0d3c9a04a0d941a29b282dc12f14953ede2ab80bc9f67328c8d98cdc9ef313ac7bc4fa1987e46cc6134f7989e2324a7b7c20f13dd3d8e0968a5c9eb703c484d478587b21e12795c2e304ea0cd2793c6530cda0ce47e54f238a4a02b42704f1d8a9e1a42785c49109663c2629191350a3938b671691b09dfb0e5c2584ee9a66200ca772c4471eb53b7632e85590d213b2624b83768e97022412a8d5e871f0d8c1ee874b071d1eee24285850712166c1ec87ba9cbf213427e8e5980ae12c216cc2d90479394e30e91668233045408c851e9c93025415c93409bd7066c0ca8dea9c0710c48cd4df18c06181c22386909b370ae4141467d8a5640243c092cf0cf9357699d86909aab15dc08185789a97352c0cc81951c05352e6f8819b1e1113e627c8dd2895f12bc6e4484f90ae21644299067109d2c4e12f938a8ff7429c7d946ef9bb239640cb8e6e8d2b39440cb8e6689f339a40cb8e52895f39240cb8e5e83bf37446e48dd3086207a41b083c30db9044e10582071625043e481820f110d027e2e288cc811300ec7644041a712213425781130082056c0b781731aa901060e680e1271213e442681130aba077c37886ef220a1fec78e8f23095e15fc2bc84390dda443489a80410112015c04f8133124200b46b180991c26043c6b883cb1ef1043e1458f0b07963dba04fc1cd01c24e2427c884d022615740ef86f10dde44143fd8f1d1e4612bc2bf857908721bb488691350082022402b835d026602760169014811312bc2bf81050af210e4093837b011211ec1cb892512620b8c7d082f0811318842bf40418082027404f83fd0112041423d82d7040e247a044c041013a467c0448d4b1dba3bf46ae8d9b1b321be408783650d2a360276ec28d0406026476e86f91c260f2c7db4d4b9dd2352c1e58ee49e47073442684af205215fa78ec4f9124d1fee27c81cd109a12bc2bc857f00ae025c207901f06d64e5c2a0853f0ff60e8c21c8133005a3c741ae901526b23b9c23a91929e3b162c78e4edd80824e7c039914f1dba0f2c7cd41138226213278ed3252321044e089805702653bf6020919f1dfa0272766c1fd0501351e21f8f9c89f313e4426436f86de0e8a27cd38709f24e2488781cd095e15e41aa80570aba416c6a34d638b524db26adc1fd2029351e89a843900ae065c0708ecd026600b408490151a8e00dc6ad8f271e460964145829900e6357e8a582c89ab700bc7668d5b20a6357a6adc10901c2069c78e8f629a8f3b340708d471ac635746ad91851ec63cac14c86f50e3a0c6c1644ecda73a358c0ac8ecca21f4e1c0e6835d109a12bc2bc8439213e0414310937f08f53c7637890db02893b2612a80729abf351c76683cb1d911df637981dc89f3073442684af0af2015c9c4855d226a13e40cb813302264e7488744f981c24e240e6884d095e15e489a855d09421df49cf86af0efe13e40cb8f1c8efb03849c48197039a21342578579226a15742508d631abe06a40ee86f10efa13e28d6c3372359357e6af83551aba2574795c28b051e356c3558d589e3b03846b1803700ea1abc35886f30e3a077405b81a91e560d54793825905920a2c1478f230d563c729cfc03700e94e760b8815d1a8d443e0708d631d9a00dc0d38159221e07729cdc20f1f994e6606180d708f54e5e21a927ea70f07349c35395813625b271dc3c91c754e4e0c6938380364e0a9c8c2e506654e3e0e2818c9c6f059c0e688cb1c6d4e3602c8033072a4db29c5c30906b94e260e690f501fe4e1e27e857ea1370a7c84d912aa70b37346e3827d1b95)) (q (ReplayFast.packedGroup 6 0x3ec8198dc7225e09142328dcf2082444438c826b1b9a44ac6eb843704234e3c81d40f1a7ba3724078912e8097012c6ee8f311b9244bc134826b1b8e3734108843b048e375aa02d1651b8d3cc607d8f3127b7098c8624f3184c6007498c446588ca0842724d05306d2374236cc3671bb90b2e39e8dc681e303ec8198dc7048a410488887190dfe41341358dcd05ee0a9c0258ddd01e2372c16581b9037650146e142cb8572025407d80651c92375c12380da81e3012c07d90331b8e341c14482cb059203c46fb421181f601940de82111ba6012c6ee82bf01b6006481d421180ca03ec4558dcb2066371c897826b1b9a0a840f48245044606f4108822b0df643dc13d94131bba1714296ce931ba911962328dc904c63cc2232c43d086e110c20f806501f606f4a098ddd08ca4f6c6e64465855203ec8198dc703d2088c0308dd5011e376c6eb824d01e2184436c8dd10802084411586fb0e0644443ae876f21e60f6c2968464a8270afc1b384450056036a108c2f301f6372417d82111b8150469dd847aa81f0cb40c553cf8366017c17f889921e6442c888800f04652266004800b1131416630880f1052e0aec15b8dc91b964f049e38dc71f2e41649e7540d852e0abc1588dc91b9e07b417f823321623c5aa05c28904aa2a1aa04c60f0c2211fc6eb53df834e06a49d0cdc10612373a125c1eb0542092c11651df81fa346c01d81011b8a04146eb80dd018a069c0ac91df1b924f7c9c0823d048609141798073215a4e829efc0dd01fa346c0808dc523be37240ac81a700760314a048dd327be08f4121824505e601cc35486cd029150260808dc501fa346c0828dd701ba06129c0c423084a374c2658ddaa3bf069c1508ff4a2ab056479bc1511b8105ee0da81b1035637046e1817b1b89051e15d802d0242051c8ef8242828f0424017802d027e070c04982bb00d218ec11e8243048a0bcca048dcb1e6e051c36a871d06ce47747738f2d01ba183c16c93811b993cde6e0816302b6057c6ec8dc51a363cdc07d915509c150260e18303057607dc14185d111c6477c84754078d9a1b4c17983091b82057c0a454059e2e3702818c4252061500e7fa8dc8a80313046ec516d8b860a0a7fdc2a91ff61b7c8b68dc69ff71bfc82682fb02913b6e12280ff1db63fea9ffcf3120a54ff603280fd01b54fee1e483cb1bae15bc6ec53f980b246662d49198a7ef06a414e875aa7eb06a404682a30d8a1cfc84693f3831a370a9f8c5d305054fbe30d8106a797023415190f2a73b170c9c252a180d202240398dc7006a07bc01e803306da37428c3c17525413cde07d91ba8327018c210808f01de064c1e083c727ce37446ec8ddb00de37349f58abb21e61d6c8789111230d2aee0d393ca832703bc1b280630842023c0328abb1b9a4fac9f6875f0eda43cc0d481ab034e06946e78ddb1b82370c0c9939d2541064e04984210c1e18446ee8ee71e6e170c1f0850703252aee22583d700de105c20080fd04d640cc8628abb1b8e007412491011b914fb6878935ca30f1c5488c8dc70982374c8c38fc71ba20f049ae5187a7d6091413191871b92377482082cf1b9e183c79653e7811e0f046e8806f1b9a4fac9d68dc501de108c03181ab0d8e1d6c85393e7018e43d29f5c29705320a6c6e58dc903ee4fa6131823ca7cf4eb46e285630356023c1e08dd100de373402680ef0846018c38a80852232091413191871b8e37246ee904105360b3c6e786c50c1e464c3c586770a6d091e12381e90536108c03180f1018e111c2208ddb1baa023c9f38dc5035643cc878935d078243d46e853e7811e108c03193ad26ba1d5487890a721e608ac0da81b105e637040bd8dc2a7cb4eb46e680f104aa00ec03b86a90e9a4f9c6e493bf27c94f9e9d68dcd01e2095401d80770d621c74354874d27c64f966ee844126ba37529f1cdcd04aa03c414f93af0c223f1416693e18512372a9efc0c70062414a8c7c42f231e376a9eec04b1bba03ec15e82631e51012e9ed804b1b994f6e135912e809703ec0259021218a461c6eb404b81f643d46e8804b1b8e4f646e48263010d4f661238dbd0b5a1d548538feaa7af412c6e653d581d601da9e9c3591b9d4eb61e483c11a361b646e85187a75a461c68d53d18ba640d29e7c289048e0b329e6c36320c6374280cc08d20314f2e2618dc0a79302340478dcb1baa10d479c53c7848e093c6e38d1b278b4f0436f8dd6a7871c6489553c1a77e446468d53bf81e20aa412793bd8792380a9cbc40f272d3bee21c8efaa31f10a42118dd51bae025c8c753bb881e37429dcc1b7035e376c28d8dc2a76f37042688ddaa1df43bc6e0516f9b823d4c8b750dd834e069486e515d86ae373c0d781b321bb370c86e8dc08ecf003414f861101e2108c031876722b94ed613d93b38df2372a9d8c2551b8d1d9e1b283611a0e1d9a9d7cdcd230f0a7c07882450792380c6e4861104ba371c01d918700ed4eb614f8611048a03c413182691b92371c2d68feb22221c6416753ab838e0544261801b1bb20f1c1e58dd72042346a9d4c3cb2543130c6ec529784ca3fee1248dc69b7b16b41b08431077902f606d8721017a10e43114dab9b7a36ac1e48ffa9b7b0f041e28dbc97eb19bc5fa4fe9a52e30966128ed3a54213dc27889c29bcb09d47f444cf9cf63a441448e9a898b) (ReplayFast.packedGroup 6 0x1da40e48ddb0ac606e468d83c908c20ff4818860f0d8a1e2c06b80d50c1619dc8d385350b82141c28582451baa456c7ce803d1ba106e60a28dc900c21fac6eb81111b8206ec6e280ef084607046e1808b0346071c6e782a721e643c4061903b009a37440c4c3c11c3904463f58dd70372371407784230312373c0e18dc30222056c3df4111828a372414d8dcd0312373c3f58dd70372371421180ef030a346c0a28dc904ca371c12482fb022106263f58dd70372371421180ef030a346c06190330312371a0dcc7eb1bae108c0a28dc9009606e40de8d1b1b86373c07587e28efb1df437f47eb8fd6346c0258dc5028a37247cf8dcd053603b468e4f9f8186035413591469a3b1fac68d86df1b8e012c6e281451b9234740ad8dc1038e07040e490d31b9e370c6ed911101164ed47c24d1d828a372485a8ddb276a3e7c04580091b8607040e18dc11b9e347417f9388a16b42d40e48dc0a16b07146e181cb1b9e05146e482ff216a4e2685881451b921fac68d86df28093e7e3f58d1b0dbe371c0a28dc900c2068c36286c7209a429c8698f9f1b81434e0a28dc9038e373c17b91649f3f1fac68d86df1b8e05146e480610346347408581c308ca373a68ec1451b92068c7cf47eb828a37243f58dcf038e070c7948dc11b86347482691ca9a3b1fac6e781cb1bb63ca40e181bd1b8a039c68e8dd302c2370c04581451b9201840d186af229e371c86986c4a27b37749c48dd4a1a705146e480d50536506268ec7eb1b9e070c6e1808b037a371407381cb1bb6071c6e0810b1e5205146e481a301aa10bc8699075209a3734357914f00fe371a3f5c1451b92068c06b80c3054e34746e081c1039206ec6e18ddb1b8a022c073913d0fd6373431094130dda07742ae847ea82705146e480610346504a9c4c37106cd1fae89e8d1d1b8206ec6e280e70382370c04581c91bb605146e481a301ae030c127941b03ba157423f81451b920a9c03081a30c1e186c3f58ddd27121c52a0dcd1d1b8206ec6e280e70382370c04581c91bb605146e482a700c2068c37694138eb64ed621781611ba544f69da8d1da82605146e482ff054e068c89e8d1d1b8a039c7fa513d828a372436a90a704a205146e482ff034603546f9913d01d2371ca0cc07f1b994f76856807a9e5306f40e38dc502b2370212fd3f11ba90586215852c828b05140b08dc5009606ec9ee8d1a82c305140b081cd1e52346c12f815b1b82071c1ae4f2982de05160b081451e5144ee06b80c308fd41ae07680e91e6337140258d1a828b41ac79886cd02c205146e7825d1a36187c6e341458346071c0e181451b813cc63548f3120d6346a899c299051244ca835c26302c13cc60b0826104ba37346e380e901113ca61308dcc9e3737448148dd29a3b06ec0dc8dc120d6370a33cc1bd038e070c6e28d1d1b81187e074829d0e960a249d9416182c2346c061808682c305840dd8dc502de3c6c0b081bb1b8a039c02e81c91bb6071c6e786790346030c06a80730d62443438e8f2904764dec0f78dcb1b8e44ec9e58dcd0866109416e8ddd0c3e375a794c14f02c13c6e06a803b1b8e341e0f7823c82c33ca47988dc10cf2068c06a8d1b2826341c0738f1b1bb2058482686af00e6459e01d8fc19f62371a7abc15f1a35341ea0c8dc5037a373c0dc8dc30cf2341c0fb8dcb065a280c6a881a09e37346c33c80e702b23d5c6ee941903de07dc6e38dcb007601cc35486b10d9a1c747e08f1b1b9d3f060d181c3028b042c0a24f579a36056407381a322ce3cc47e08001000600ec86a8dc7053e0a946e68f571b953f060ac86791e62039c0d1941b00e600247e0541ba826017433c81a301ce3cc42f690cf1b860aac0e18dce8cf319e41228f2981860354794467981aa346c7d88678a833035411e4f1ba2763c6c6e65417837605cc6e254158f161d4aa09c16f1b8a06ec9eec15f1b814ed66e081bb273f05bc6e25167886210cc887cdd30982376a7ebc6a90d9a01e2798c2f301aa090278dc0c31f51394e78f808d1f8a372a68ec7051b8521be0e6825b06b91d168628d1a8e5b3efc33cc2571b8d08be0808e3283af03ac33c40df848a112c131826104ba346c6e680df1b8e00ec0eb8dd307924f5435486af22361bcc11793e5088e37146ed867982de443a117cdcd057a181c2e193b483af00ec2258445204e075c6e885c3079e4f54354911b0e8a09ec6e591671baa3adc210836307b9075e15e84450c0d04460258dc501de056c03281d70b5a37740c98dd5045e03f46e6829b02224592117c441012e0afc06d81c31b86022c7eb886f1b960a6c7298dcc83af07a4117811182221bfa0c4c04b1b8a056c0d380630312375c21180ef08ca37240eb824504a6373407e82af1e510cfe00e823c83af018c0258dc5034e056c21180ef08ca372417c81111e361b5486d87410e5a1bc49e5832b03ba075c6e5856303ee0cfc04586c5053a0aac6e68ddd04be4afa19fc19f0dc640243978679067a0cfc1558d1c9e37012c9cf8dc48223012c6e2815b034e0442232c2f903d20924153822b0dfe444482690f30012050a0c4c2f9009637140ad81a708ca37240f48249054e0622232c04b066e0d743108f1a81e30be46e0404b88ca374c02580f11b9d119607d84651b92098c9ff801f2189119607d84651bba0d9c00f903a88cb))) (q (q (ReplayFast.packedGroup 6 0x191c0c5830105fa160428644d380c2170c26986470ba23bca26ac7e51df6046c6e1808b016206bc3f58dc900c200bc08e811f004e008405a80db1e621b243b0871b219a04240168ddb1f3e37542858f61065a372c14185d10b86191c1f0836509aa374a7cfcdc31e863e2e28f83fa9e8701842e185d31de73bcc6e54f319e62376c217842b1ba6375434fc69f27493cc62688dd30846375c79884291ba93cc67a184731c2e134c323471b8fca3bec08d8dc3035e1fac6e48061011602c401786c51e62376c38d84231f0b13446e9471b805e047408f87e50236370c0d7808b01621fac6e480611df61b140138021016a107c06d8f311bb61c6c6eb919101fe373468d824f059e183c1b38dd308523d0c6ea4f81a7e2372a7a1c6070c16173c34386469e6310bc1b38dd29df7008401380b501ba03ac06d843b1bad1f9608d8dc30fd637240108027016a377477d80dd01d6036c6eb8437087210d46e98ddb1baa142c3f24f298b860a0c6e547e59f4a50543f24efb9bba046c6e181af0fd63724030808b01623bec36386c521e6429c3c590f11e52374c2d683bd002645ea794c11b1b8606bc01784d1098e376c6ec867b1f021b2c6eb426584ca346a77dc11d023610cc2188ddb20c2374a76dc6c70e82423270ec261275d1fae0a687ea9aff45b41f047eb805a090a151c25d1b8d02c614b802d0fd6090c17482f31afe377415187eb01620a5c016823d048a09846e68299053a372c6e785d106120c2c3238dc10246370c70e82631a3538760af91670bd935fe3f58297005a0a7c68ecdcd061f098411e42d982be17b2151c7eb0546377415290351b950a8e3f58297021200b416c843b088a111c2208dd71ba6376c6ea824305e622e41518dc126b6413c9ae42a3805a1fac14b8243023e0c3c1848dcf22a20a8a45cc3c927ce346a16cc7eb052e0084013802d016a036c1418dcb0532373416c86068fd737241538dcf054202746e5469f8882173c7c545318996376c0fc81fb098a37640fb8031003a414c6ee8dcb054a023407580c7087a37542ef85c50a624f6c68d45318abe109c02e83d3188605ac0368c5b18c230e423385310d3d1df62138431085a375c6e98dd5012e1f6a3b5cdc501ba37340ac81a705e60af405a86790286413435780891f8119e6084818d02150a8e1518dca8a6b03ac03a83c907a6374c6ec911d09890aae21382ab21e50f6e030808d01d6094417b906d22223e149e58ddb03663704261918723723762114c2ad00fd0846127935283bf0acc89241c78862018c152808d038e06dc0e4c1c11b9d071e1e480eb0862018c152808d0eb61aa40e385ad1b923efc6e3803b0e5a01da0e3c08d054a10c403180eb0d921d5c7a141c181d60d646e281ab216e075a040c0811b9206a6157826105b902060d48d1b084603ac03180b50b5a377422382b30c0e3cb42e18dcf038245f406d8dcb012607b40408dc283830a9c0338dc103663fd20d4c0b5009609ac6e28d7f0326375421f917527fa372415985ad1bb9068e0a28dd30096371421c80ff0346376455d856f08fe1b7c3108dc71b9a094c0258dc50c423734076861b1bba0a7c21886df1b8e183c07f806300ca02d40d48dc926be372c0468289220506a63108dcd0c36377414f86df1b8e03fc0e041a381fe10e40a28dd300ca02d436f8dc703463734135806f1afe374406d917506c20f0c1598dc91bba3b6c9a741a38dbe371c07f8439028a374c0258dc501da4fac0d19025048a098c6e481c11bba3bec30d8dcf08fe06a4820855d0ef907060258dc503d203b403280b51fbe1bfc88886f30e3244cc1678dcb28123ce42ae8dcf035207720d1c2c10dbe371c07f8439028a012c03280b50346375404b80db04a607046ee81df05760d720e0c04b05823bec1ae41b99dda0ed20d1c1451ba637441e193eb0096371407686df1b8e03fc21c8065016a094c0d1935f04c6372c1448a868347374c214808f00c6012c6e28dc903be377477d8dcf0352428482041459fc2007c810801f010637349f5804b1b8a03b41b88dd5011e0da46e8802f1bae105c75b8421098237642b283cd08c222e43b587690eba1d6c9fb83db034a373c283931f1b8504468538ee081df012c6e28dc1034e3fea05ac211016a1fac6eb81111ba6035c1e78e48816b1fac6eb80b5084a376c0888dd3280205146e487eb1bae02d42128ddb0396373c0e48dc105fe06fc6e281c5021603ac2b2815d230902d63f58dd701d603bc6e280b51b9e071c6e0815b0396376c2b181c30216051489a8dc8816b1fac6eb80eb037202d40778dc50222374c0a28dc900c2068c15386c50de607046e081c91bb6158c0ee84c7282e37620e0c1451b921fac6eb80eb054e4f3a05ac7eb1bae03ac0a28dc9011602d46e181c1038637049e78dce844b131c6e040ef8fd6375c07581451b92068c02581bb037a346c6e091e51b9d03ae07580ef1e6106e60dc82119a3604446e980d7018608420dcc1111ba605146e481a301ae06e48298e9306d237546e8808f007a09448ad41b9828a37241538229044a373c79493dd0cf104460a28dc9022237040e38dcf054e1fac6eb81bb1b8a03bc0dc8d1b0792108c3df85ad0a6a37723dfc2511fe514d63f58dd7022237040dd8dc501de108c0e08dc30116068c0a28dc900c2071c6e782a70eb6) (ReplayFast.packedGroup 6 0x3722286cdcf1e72372a285c06f1b82008401380b50a150d06017834120a5142e77c81051b9e45d417f8dc889a7183c3088f2d1bb9121e01e80eb1f92118c6ea83fd1dc50d061a082f300de370401680d904860efe17d8dc886830efc2218ddb00de370420f81b5086e375c0758109016210f46ea808f21aa031c00d903b1ead0c06835889b1c9106960d2807685fb093c10881a5800a08aa08fd0b11dc103c603780f08237090c1798f1681d31b843a0848680df02c4084802f0236047408f8dc3011601bc07481a51bba0acc15f82b9057a37346e78dcb1b9241ac196806105fa374c2688ddb0d3e37547b0842b21810bf603781a51bba0acc6e682bd1b92093415f8dcf0572372c792806f034a377415e8dc900c2046c6e182bf1b9e0ae46e5832d03da0acc6e6906b01d2036404580b1021200bc37d911121ee430c879827f031610a42e18300834b0d0437d806f034a37341578dc90562373c1568dcb05fa374c17b87de8683046c6e1806f034a37341588dcf055a372c19682af1b9207b407480d90162042401790f7218609fc0c585c30b8a0c0628383fb1ba906960d282fd1ba50696084811b1b8601bc0d28dc90576373c15a8dcb065a03a4835808b01620c0468d805d08621b14866818b0a0e1cfc12c82c106823d6c33b867b1bae0d748118dda860301bc0d28dc90576012c94541a580de031400d81a5048a093c3a241a5a0d606946ed843306010f7e83585ad1f2a4f146e3430181d2018408d8dc3011602c487990f10d8e429c17e8dd30b5a3f7c00983bc85fb01bc06c83be83a3456c01e8e48834b06942188f84834b018483580e900de046c6e1808b01621b1c85381a51b9e03a408d8dc3011613446e985ad2195069615b8dcb03da3f7c7c240e980de0364062811b1b8602c40108027015e06c40d281af1bb637146e78ee700963dc415d8ddd1a3637346e4824f09a2374c9d48e0280df01bc07483bf1ba503a60e88dd5060237740748027004202d403780db01ba0bf46e787eb1b92018408d8dc30116047c058802f0b5a10c42858dc5034a1b1c1ef90c90f1a3e2c17985c30be619dc1a941d1860237740748027004202d403780db01ba1fac6e480610236370c04580b1005a10b4269867703a2374c2d6850b1b8a069436390190f1a372c8b685f28a1703740258f4b09ab4eb47018d1a83a3134c33b83011bba10b40138021016a01bc06d80dd0fd63724030811b1b86022c08e80b120c2376c0d881d089a702d417e84d31b9d0c0605a82fd1b9e0c04269c14d06a50f7e04590c926f20bcc9d54301804e008405a806f01b6037417e8dcf0fd63724030811b1b86022c08f811d016200bc33b86890d16191c6ed81b1061a375421581d18a161b143c5853881d301bc01780e920a6374a074c027016a01bc3f58dc901d237749e38dcd27fa0d12074c02f0236047408f806f004e008405a80db0fd6372479880dd05fa373c0308dc3011602c40e8864706021a2c6ed81b10d8a1b243c5876101d23754186c5cf1f150c06305861d049a37320e8c689061a0d4a074c1b106ca142c1f085c3262e19dc29c406f85fa373c3f58dc900c2046c6e1808b0162009c063841f01d207440378dd30602377435b8447088213546eb406f83a209143f58dc901d201bc6e5841f018e018408d8dc3011602c4221843d088a376c6ea8ddd0362142c36487610fd24f341a2c2511a3507463f58dc901d201bc6e5841f00c2046c6e1808b023e02c40e88dd3088610f42228ddb0a4a37546ee81b10a16171436386c907be429c3b08ae320da0d142db831f19a107460e88dd70fd63724074806f1b96107c030811b1b86022c05884d31bba111c22084d59bb637540d888b927da43ca269c1ed083e046c6e180b100363f7c2d6870320321d5c0d884d51bb60d9421f8dd483a303a40378dcb083e031c17e8dcf0fd6372408d8dc30162009c21b86b70872374c6ee8ddb0b5a06c480c40e985fa373c3f5811b023e03ac77d8dd7087210d429281d11a3603a40738dcd06b237120e8cdc301d6375c21a8dd50872376c2858ddd009637146e480eb1bae10dc6e985ad14c207444ea4301a78e373412892971a3501be20f87eb1b92046c6e180b100de06c40d28ddb1b8a111c2218439009637746e98dd71a3616b49d687be80df107c17e8dcf0fd63724030811b1b86022c058801b0d8e43cc36490a721e21d841808ddd09a610f421f84351ba6376c6eb85ad09aa004c1b08fdf1ba24f1c6e6806f0382346a26ac0c70f9240ec68d44d38236370c04580b1083e1fac6e480610d921d84180802d05060f7e6ea8ddd083e022c05880610d921d8487990f10d8e1e342e18d6b068a142c6ed84430872374c6eb85ad06ca17bc1db845907b90d1620f802f00360f841ef836307fa0e8c6e84301883e00b422284470882374c6ed8dd50a160d946bf42fd8fd63724030811b1b86022c0588109005a06bc3f28efb0e36433417e841f088a111c22086c91ba6376c6ea87610a163d841b2832d1e520f8217ec027004202d406d871b219a1f9477d811b1b8606bc3f58dc9023e0474084802f005a3cc426a82fd1baa3d0c14190431b96141ca0742fd805e1f9426a8efb0236370c0d787eb1b92047408f8027004202d406d8f310e361cfc8668109005a134c141860d1b9619dc343832d068a)) (q (ReplayFast.packedGroup 6 0x9c010802f00de37041a08dd300e2370c0908123015e107c218842f0852108c6ee8ddb1baa375c28d83fb07e6173c32386872046449c6e2856f25c6376415e82b3057e05746e48dcd1b9e068c8558d1a815f01c46e1806f1b8202c40848021004e02d40788ddb015e04446ee825f088e036c08f8dd71e96467407f8dc51b9a346c0ac90d6823f02bc0788ddb0222377412f811f00de37040588109028e37140d383de828f052c05781111bba097c0788ddb023e051c6e483411ba601bc6e0805f01620084013804b1dca4eb468d8dcd236e06143aa8757214e1acc17e814100f506161a08dd3275a04446ee80f11bb6052c0258d1b00de3704058805f015e047c12f91b726ba45746ea414b822237740a38dc901e2376c0108027048a052c6e2804b1dca346c1278dcc829702bc0788ddb023e0d046e9806f1b82006c0c28186822303c46ed80af023e01c46e183411ba601bc6e0801b004204446e6919d1bae052c12282651b8a061468d80fd2189099605780f11bb604446e6806f1b82051c6e4811f01620d046e985ad279e4f4a0a5c0af01e2376c01080711b8604446e6919d1bae0d046e981471b9216b408f806f1b8202c407481a71b8a012c26a41118682374c0a38dc90b5a03c46ed80af023e01bc6e080b10042009c9e380e9034e371402581d51a364efc6eb40af828e37241a08dd300de37040588265015e0c3c6ee85ad279e373c15882b71b9a372c9e390591f2e375c38187571f4a36f46ea901f1ba102be06c81471b9203c46ed83411ba601bc6e08109015e03ac8358dd71b9a142c15982ad029637746e586d50b5a0442187c1471b9201bc6e080b102120afc15c8dcf1b9606cc17f918c84cb051c6e480f11bb601c46e1806f1b8202c4084851b1baa023c132830f1bba0afc6e781b322d50c3e13280711b8603c46ed851b1baa141c0a38dc90682374c0378dc1016216b49e78faf1b9e171415b8dca84cb03640788ddb00de370408480af01d641ac6eb8dcd0a160acc156814b1bba372c367875d04c9061e0428d1a828f051c15a8dcb011a02c41578dcd20d601bc6e082bb1b9e06cc084818707be3712132c0711b860d046e985070a361f9c6ea41878096346c0a382af1b9a41ac0378dc10576373c0d982b51b96023406280f11bb602c4084875123763d4a0a3c0f11bb601c46e1812300de37040588109005a047c0c38ddd04be090c179910b0366051c6e74187830e099468d83411ba600b470e823c84cb00b49f4418781e2376c08f806f1b82008401380b51bae075421c8dc501b6069c07f8d1b02b203c46ed80711b860d046e9806f1b8202c408487510d86023c1e28dd51ba2146c80f411f8042009c05a80dd01d6036c21c8dd681e303c40c382f3005a047c6e482338576090a0c3c11f1b9203c415d806f1b8206d40388dc3024604840588109005a061c885808d011e372c6ea9035048617541858646830f00b48358d1c81e3047c6e4802d061e373c084806f1b8203c49ad90db023e37240da80711b86048402f802d2796372c15a8e0f0485047e2e882331b9a0d046e982651bba16b408f806f1b8206d40588109030e2264885411f80de370408482ad0562372c6e782ff023e4d6a132c2331b9a01bc6e081b5016204241598efb04be442c13282ff076f4f4c6e2425f805a0234047825f1b9509961198dcd05663bec0378dc1036a02c408483de846701bc6e081b50162042483582331a36012c6e282651bba0edc1efc15b0ea10ede016808d011e372c6ea85d31b350996835806f1b8206d41a08dd3016216b49e380e8846741ac0378dc10162062e0da8ff481d3113c86883bc80e303a40388ddd0d3e37240378dc1035a02c401380b505663bec0c593fd1fea346a0c5c0711bba01bc6e081ad01160d046e9805f0162107c220844708761b246ea8ddb1bae1d5c1b288b9076903a60378dc10d3e372417d8dcd01d21a7c6e483411ba601bc6e08021004e02d40c58dcf0466107c211918f01b63d2c68d87cd1b8908ce6e6906b00de1a246e0418b81d241ac34f8dc900de37043f183411ba601bc6e08021004e02d420f842301b6375c07f8f4b1a3642ac6e240e9a0d601c46ee869f1b9201bc0bc932d1b8206b41a08dd3021200bc05a80d9057e0ae46e78dcb05fe0cb407485f3031610bc21484230a0e376c6ea8dd707f61804891849b222d01c634f8dc900de37040d6808b0682374c05885ad086208cc1328dcd20d60f7c0388d1b05fe14e46e7426584660d046e9869f1b9216b40378dc1055a50346e542338682374c34f8dc90b5a01bc6e0823305f6061a119c06f1b821a7c6e482fb00e30d046e9843100de37040d680b10116017c36487570d8e429c34f8dc90b5a042486a90c904664f1c00981e91b9a0edc6e3807104c9061e1a08dd300de37040848021004e02d406e80eb01b6375c21c84351bb6061c6ea469f805a1a7c187d06b1b9a0abc187469f8d3e01bc6e086b7056a0aec6e58dcf05f217ca35bc08b00de37040d680b10d3e0424016824305e6442a34fc3411ba601bc6e08021004e00b405a841f086210bc2118ddd1bb6375c15e93412322090c06d80ff0ed6346a344c1ad0162022c084910a8be701bc6e0808b035a02c402f8eda8bdf10dc6eb45d180de0bec6e0453985620adc6e68dcb20d6093c80c452584a2) (q (ReplayFast.packedGroup 6 0x2d483593eb032603bc1318dc905f6459423291111b9e4f2487940ef815e37740418dc10096371407f815b218a007c9ff80ee83274fac83580af1bba020c6e0804b1b8a056c0d18ddb0866069c6e99021003a01347768dd11b7a37241318e5305e608fa041c1931bae1b7c0578dc71bba020c6ec84c720964df48cb8dd31b9a098c6e893d91b91020e0c98dd7015e377407f81df1bb610cc15586df1b8e012c6e28065016a05cc2b08301086e020c6e6825303ba1bd4376871d0f1244cc29b8dcb0cf63ce46e74083886e4e3c0414301809637140c98dd703be376c2b08173015e377421982ab1ba640840268dd11fe20f0c3a986f30efe077427d8dcd0cc609ac31085c083bb41ac0ee41df809637140d184c303bd0aae0258dc50356376c55d81a303bf05cc6ec4193809637140ef81ab1bb613446e9819321ba37520efd3d703be4fac02582ab1ba63714075844b098e13446ec8ddb0afa05cc2128821103a450a155c04b1b8a064c6ea806f06023744032804d1c36108c03180eb05560f1c6ec91191f8e371c12284c9097e42740fe8dca8557012c6e281931baa0c046e8836b009a025c211806303be4fac03280eb00de02d4155800d0ece1d6c6ee8769088211841fe81511c2e4cac1f941df809637142b1856503bd0aae0258dc5032637541808dd1009a0dac211806327d60aac07586f10eda43cc0ee8461118a05cc1fe91771bb10c06211806327d6012c075806f016a0f041b0911902a2371c17983b50eaa43c485390f304a645944318b131b910b266e982471b924f042d68dc705923faa123c263010e0214062833e834b374c6e481a51b8e07a41238ddd1fbe0b2688893c2834b0a6c03180eb083e4f046ee8441088e37546ed808f06ca22e4164806f016a06ac0da8dc51b82012c68d935d0eaa1d5c85386b3030a0692123c29b058211046ea84471bb622e404780eb083e091c68d803b27ca456c165c1ab1b8907de6ee84411baa111c6ed88b906ca023c03180eb083e07dc6e5829902f60b2687982aba1e20ed20bdc17b029306d40db93a0823f047c22282610a6208f208fc25f016a047a08dc0b50886046c157825f023d046e2608dd907a6110c02e8dcd09a2132c6e08f5306021aa4359910d0d9a1dbc16482450556090c08d82f31b86052405c81b31b9e134c2438e48855703ac15d82b5057a373c6e58ddd0366023415542c9847e08f417982bb029206cc6e740e782de4f7c07382f300ba01bc05a82c91b9a4fd41658dd70e5a43642118425221e3762165c105016a107c058917485930b048d642659b9a09640b793df05e641ac03780b5012a46b46e7830906160c0c6e092a10d521b3433c814284bf04046e2816f04be09848bf425f9f7e371c01d81011b8a04146eb805d01ba03149ef825700e60984886823d1f8a4e046e593cb23be4e820efcdd90986376a0c3c24f053641ac03780b5221a444403d82fd1ea60616179815082fb0da483584670c221b620aecdd1007a0f4c12784d31f9214b20a5cdc1036645ba0a3c3cb07a23c6a077c0ef1b9104462c585aa821700ec14f906b1c0601dc6e486a900d2446c05a829f04f6380c6e5935f1b91042615e88ec815f02bc6e6861b0876112c08480c51e9603fc6e28d1b022237240858dcb028e0a6c0b7906b05e60ec416541479b9a371468d8dc9028e3704090c06f016a0542085c0af1b9a112c0848f4b1b8a03fc68d843b0c3604446e481471b82042c14d825900ba41ac090414785f61f32090c08d00de02d426181511bb60bcc9da81ab2225042e21d861b0212112c7a580ff1a3604446e48dcd04b201bc05a8dd90242372c085906d075e0bcc79b4121889604247a580ff0876186c68d8111018a182c81b85c10b7609b410982808223373412c8dc502de03148358fb10c0e371c2e193850da61dac30f93a08213373430d843b016a04246ec81110242036c3058607206e11f2090cdd900ca019c0358d1b1ea6374c1e588108217093414d906b021504468358297057e0ae415e8dcf1b96372417b824d20da042e88890c70e321aa416482891b8e1b7c68d817500f60f441e58dd122b2374a084c61b087611fc23d8dcd20d602d42b785751bb637149da81ab02123724030824d0216044415f82b91b9e372c17b90fb27950446303812101b5042e032806721de346a084cdcd20d602d403482bd11da4d7c12e8607048a4e72057c0b508760414159811f1b9205f430d810908f611fc2b785751bb637140d581111a36042c6e08067015e04868d890970a0616ea08fc26111d904469fe826b0fdd042e0ad80e704a237cc1aa8dce821310ec30d902f0212019403380691a3637047a98dc905f6417c40441098876186c817903702fa02d423e80ae81e31f0c6e140bba11e370a059c74d26b902be08281de80e3346c05980b9017602bc05880b500e20acc8c840b180de00a400c802b012e37542148fc31ba502be034940280e3371468d8dcd00e2107c05a80db015e3724058876b1a36056405980bb10de371c3a586d327c102c66e28d1b015e372420f80710d1602c48b180f1224e37542148dd30982132c11e91931bb238c42dc8fe881e302d4345807102b202cc037810b0faa0d4c826830306161abc12c92a0816302d428a8f2c815f02cc05c80bb1fe901c615e82bf1b9242ac6e7406f816a) (ReplayFast.packedGroup 6 0x23c83580111a36017487990f1077a0a7c835808f0022346c02e86c90ec2113438a86a91f62371c044939f013f0a7c2ba82cf0c1e178c23b83fd07b9020e214808f00fe375c02f906b0022346c0578ddd053e05ec8b3915a810305240da8f3680ff01fc6e9805f0582004468d80b51f62371c01d825503461ac438e93e3010208f40fb88ec810301fc6e9805f05823ec46e380111a36095401d81a30d621c749f18ddd20d6037c30780831b960204369408385320512040c06900be0b040088d1b016a4d7c13293e51b8901fe02f906b0022346c7d8811b1b8e376c01d8255084a01fc6ee8531053e1844121818105e605246ec8e931baa023c34e822480ff02d422281b880bf004468d8dcd00fe017c6eb80811b920abc08f40818022346c128805f1bae373403f806b0102004468d80b50106371c0758dcb1f2e431c3548109013e375404b80db05660ac46ee8dcf084e0f6a04fc0831b8e03ac6e58dcd01023e5c86386a90212027c02f8dd700fe01ac0088d1b016a10841ed8dcf056221c406d41098542023402f8dd71b9a01fc0088d1b00ba107c22183db0392376a075c09f00be375c6e6807f00d6004468d80b522fa070410d843d0c1e37446ea803d079e3f22041c05f1bae373403f806b0102004468d80b50105027e02f8dd71b9a01fc03580810022346c05a824504ce09846e38dc90107020c35490c704963fac6e58ddd088a45f2041c0111a3600ec07593d5229e0f4c0af82251bb1017e6e680b500fe10dc0eb8dc90c4201fc21b80af1bba02d4035917d1b960a94040808300be0b72041c1ed0022346c05a824504ce0b441168dc70fb6431c01d80930d52370c89490f9076d01fe04080111a36374c041809f015e18846ee81db1b920aa40ef805f00fe0b746e38245007607a40d4822d0212431c6e286a92251017e1568dcb0562373c0088d1b00de02d40c6825100bd077e1b28361282237520edc083016a075e13082af11d9071e207847a835310c436e934f03da371c1148dca8213004468d83cb08fe15d46ec409f8106374c04080b51bae06a46ea809f1b9602548be91751b92019c6e080111a36457c3ab86b3079203ac08486a3054e373c1ac886926fd04260d381b3076d027e13781a91baa374c0088d1b1bae0f2404180b5038e3724130911d021245d42ef809f1bb9071e04080111a36457c3aa90a704a23e5a0d4cdd7010602d404b91751b92374c04081a91bba0acc06d80231f02108c0088d1b079203ac15087be83830ab416e41a98022346c15482510022346c07593bc831700441a240838022346c041825704a2371c7df8dc8810702046e980111a36062c6eb80eb0792020c2208dd522be1d5c359807b06b64e7a041c41f1ba6004468d80810316375c07583c90d2e0bd46ee8fdf1b92020c6ea843f1bb6071c9d94083883e374c04080111a36062c6eb83c901d60bd434b8ddd1fbe3724041915f21e21d5c0d4876d0d66183c0d18463006a00ec20091991b8d062e040808301b2451a041c0111a36091413382611b8e372401d818b1bba3fac38190c70eae1aa40d180831bad068e1e493d48317004468d803b015e076c6eb4081831602046e9418b8316375c7ac90291d26106a0c5c0111a3607041338dc7007609140d18dc901d6075c20f8443087a11146ed8dd51bba0aa409881df07a63764263818b1b81077e04780eb0022346c03780b522b602ee0d880ba83af004468d81c104ce371c01d81a31b92091405a90271ba20f3c9ea86a9218e41046e782b1037102060d18dc903820b440ef8dd705ae004468d82671b8e00ec12283c901024f546ed86a90d5e431c379904103ae0eda120d1551b8906061e9855f03024f5211fc5c5089610b401e83cf1d6e0d8c1c793870b2e47220e0c1a31b9208fc307861d0c420b4c6ee8dd7055216b46e980eb016a1df40088d1b00ba06e474984431baa376c04781c11b9e19ec0db86c90e8617c479d85c3264e372a11fc1a31b923ea416e8ddd01b20ac415685ad1b96374c8138dd10b8216f48298e9320ee3abc1af8dd5047e375c20d8f58847f10b40088d1b01d60f3c62d9386837301ac0dc80da83bf02d40578ddd0b5a374c21b87db037300ac82941a384c20abc0d191471bad068e1308fc51b9602d40dc8ddd055e23b40d18dd30022346c88e83c9038e376c21f85dd1baa17140088d1b1f7e371c1308257158906e61308fa883470abc0088d1b023e17ba0c9d08b0479051614482cc81df0a7c8794083886a3e946ea405fa1f2370a025cf5b1bb900460258dc50106370402f81a701de375c0758011048a09ac13182691b9a37246e3815b27d60bec8b286ff2222429c82686f30e32050c0ee82cf001211543634011828a37740088dd306ce007c0424011809637140418dc102b6012c6e280831b8203bc6eb80eb032637349f58423034e068c0088f1f07820bcc6e89063018a09041df41a3832637349f580831b8203bc6eb8423009637140d380eb001a06e41e08fc71ba105160c98dcd028a374c0778dd7048e37249e382c8828b03bc6eb8427032637349f580eb009637140418dc1034e017c0ad81451bb6158c0ee86f50dda1c743ad912b011a00241268dcb230a3724179937a832703f404340efa7ae02bc6ee80831b82012c6e280ff02b6068c6ed84330dbe371c0d3805f00ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x130c0068dda800f01bc05a81510022346c6e6804b1b92093c00580dd05e6001c6ed84c31bb20f2c058807a800f0a6c0088d1b049e002c2178059035637147a593ad03460bf4003810d0e05016600580dd0022346c02e80e90102375c1e4805e8097373400580dd017e004468d805d00de02d40a8866106120c1c6e7829d04b2012c6e980590d524a848c3816f1bb6371421781491e964eb402fd1b70002068a02cc04b1ba6373439c80111a3602d4037815104b20c246e7829d05e6002c06e80c500ba3ec46e380591bb2130c6ed842f029242747c483431b96375433d93d11bb901660088d1b02ea187a025c0b500de054418386610016031c0b29052808f097411d400d885e1d3400580dd0022346c02e83bb077a0f240068f4b05961d6a005c00b00b2374c02384431bb606d403f8dc0808f012c6e7800b0106375c02c8dd30022346c02f80471b9201fc6e081b51bb613046ec902702b901fe0418dd700fe01646e980471b92017c83580111a36131c2688dd91bb60f4c2af8e93030e37543b6846102fa1002025c00b00b2039c6e9400b8106375c03f80591ba601ac02f80471b920a6c0088d1b049e41ac05a804b1b9602bc6e8803d079e027c8ad86a9011e002c8638dd5045610f479c82f71b9d02be02c8dd306d201646e990530022346c02e805f20d6011c6e4829b00b2374c21e8dd5049e110c6ed8f890e2a020c6eb84451e423772025c0831bae01fc02c8dd300be011c6e4829b0022346c127906b00ba0234879910d013e37441b483670095027e01e83cf27a9020e05780591ba610dc03580111a36017c0238dc9049e41ac05a809f01d63ce46e590291ba200f405d875f221a4444039808320d902ee02c8dd3086e414c1af80df1baa377405a806b013e03ac79c8dcb0b8a01fc03787e907ba141c1fe91c5021202ec6ed410989a215cc6d6409f81be375404780591ba610dc03f806b00be011c6e4829b0022346c127906b016a027c80c81090a19027e02f80471b920a6c83580df1baa023c0088d1b00ba01fc36487611bba113438a80591ba610dc12781d12052414c0a38dd106be376401e84c7219e37040ac809f1b89042603f805f008e372414d80111a36093c835806f016a432417982ff1e6d03ae6e780e7836606dc9db40df80b202ce7498dd2816300440ba8d1a80ff01646e9807f1bba10b4296407f81be376c02f80471b920a6c83580111a36093c03f80b30296373c02c8dd300d602c477340df80be011c6e4829b20d6004468d824f00fe02cc0a58dcf00b2374c03580b5084a10cc2158dd71bba375415f90de816701646e980b302c2376a059c0590982374a03fc0591ba613449da8dda80b301fc03780b500b20bcc79b8059008e0efa041c2f300de02d40a08f3680b301646eb80111a36017c83580471b920a6c1278081015e37747f983c51ba208c43818743113a375421a9397038e170c71e40818b5a01da03fc429085e37546ed80591bae10e40088d1b00fe0f149fd93bb08f101fe02c8dd700be011c6e4829b0022346c127906b1c0601de0578ddc80b30eac02f80471b920a6c0088d1b049e41ac05a93bf034a0f242118ddd00b2372c04a82b901b6019c6e0807f0fee01da03fc1b30102373a02cc0471b92004468d805f049e0a6c21183c9277e37741d581a503da01646e782bf00fe02046e0837d0126025c6e18dd503620d946ed868b09864c5c0c385c30e121d7c13f818307c1020615f80b5035a370c04990bd01b501fe0238dc9011a108c0088d1b0792017c14d824f20d601de02e91b680b3011c6e481ed0846004468d83c900be011c6e4829b049e01641158703218e1aa410880070219016602382f71b91011e0088d1b00be41ac0238297057a377415a8dcb00b2375c0408dd3079201dc6e382c1275e4fe46e8803d04b2004403f8d1a810301646eb8047056a372c15e8ddd052e036402f906b0022346c8138dd11d2600f41e78dd5010608fa03fc1a30d621c748954077807609541448d5f00ed016602382b51b96023415d8dcf057a377414b805f0022346c02c8dd30d963a4c1ba8dd5085a171403f825d22e20bcc24c83071b8206cc34e407f9b9641ac0088d1b1b8e095413e4059808e0ad46e5808d0576373c15e8ddd052e017c83580111a360174218808100fe37549cb836b081e407c2e1935907464ee402c86c71b8e44fc13d407f808e0ad46e582bd1bba017c83582c10b8a01fc122825d270901fe02382b51b960af46ee85c50102017c83582c100fe4fe49c24081808e0ad46e5829700be41ac0088d1b1ba200f41e280830102375405986a904b201da041d06b0022346c122825d00ee371c358828921c902060088d1b1ba20f1402382b51b96017c04091712816371a040c0111a3637441e2803d008e0af46ee8431056a372c04682bb1b9e0a5c02f80e71b8a096483580111a36456c0a493b91bb6460c811407f8022096468d404780d2017c0088d1b016a01fc6eb90df1baa02046e98259008d020603f8dd700d202d421b80db00561b2a023c07f1bae01a402f80b507ae02046ed843926be036c6e580af1bba171402380af1bba10e402f80111a3611fc9fd810b05462192023c0af1b9641ac30780470bb6371c12e8872810301fc6eb805f0022346c03780b501060f2c0578dd91bba020414f83650852) (ReplayFast.packedGroup 6 0xa5208ec11d05d5061e2ee85d70572182a0c2c67f0c25060e2ba86f6828f051c6f08de2830302b426c417d8766382a0bdc577205615e20bac2e305e105c681b84c3234d05b618a83170576064a0b2c54f092e35820b1c55f23d1058692d859c82bb13a4096815d025a16220aec6371b25056681c8c2d070631ba0a5c49107d63c2425b4149a6763b743904145831a06440e2851c828305040a28aca828f02646f08ed1051e3b7a0a2cad302820e045604143851e0a2c7b64141a28a2b4a090cf01025e04a44e3411f81ea02a208dc0530d5904363398798821717d48c1410981f622aa080c1a308462252078c275252103be6a8908481d717d405340e980620a0414382b9141d039e273869881bf116c30940bb999247fc66140b98bea1a3a05bc5f91a2502d61c4859a816718a43128d9281130224325864d199902c619489da815f112c2be409f88b237da044c64d0c9e0222046c12b1b2502265d38e231979020e017801f02650206096812914b501fe096812914a501ee03d828b051a3ddc2028f7c80f701ec1478fb5080a3eea03dcf6d080a3dca03cc0791c7e05a46a9407982ae057c69f40779b560f3c6d940759ad60dbc2eb407385c6083c7958275231206641784071891e3bf2037c09b1be9017e2f1861280bb18d42c083971b5e12dc101924280b30fac2ee404ba20e106a023c6711ddd00f6321863b062500462f185870b91003e720816302ea05b2006c425036e1d6a005c2bf1ec9002607680ee800f12fc264908a8007180c30584410bb9000600880030002002c0038dcd020e0a7c03b4007800e3724005801104be346a003c00100de0a9c6e780f1000e370417d80010542372c005829b1b9a00240088d1b000637140ac80dd0bda00f401d8dd10436371a004c0111a36149400880091a35000e000800b0022346c0808dcd05363724001800b02023734000829d1b9e0a646e5829b1b9202dc0038dc10016037405f80111a3601bc36983030616057c95094070d5100060038dc1001603740088d1b000202e400680471e95003600080110096002c083800d1baa003c059400d800e3704008842d08560032001c0032761012e00080b9000e370400580dd0022346c0828dd7008f500c0078dd30022346c212811b1bb5003e0038dc1001600442118431085e375c7a5800d9bba01c46ed4003801603140f78245047900060088d1b000237240018009848a096412b8dcd1b8e07bc8804003800e37040088d1b02be000c0038dc1035a370c004806f0f85000e00480011b9200340038dc1001603740088d1b00ba433c001803b21aa371c1798046801b01bc04580f08003004468d80071b82057c004800100961aa2000c18b001603740088d1b00e6003c000800c80971b340038dc100de472c078400f8016001c6e081a71b8a3d2c0da8ddb01ba004468d807b275a0f4ca008dd2801b00346e680071b82004483a8d1a801b001c6e0800b01ba004468d81011b8a069c7fa4009800e370400580dd018e004468d805d1b9e06cc0078dcd020a04046eb8dc502b200246e482ff076200346e34009800e37040088d1b0016003c6e681011b8a05640258dcf01ba096c6e3803b00b2402c03980091fad01660088d1b04b6371c01d800b000e37040808dc502b204146eb81b301ba0174122905d26f607e46e593cb221a14d2007c04b0022346c0078255049e01d46e381ef1b91003e00580dd0022346c02e80071b82373c0d9805921e6444486d805f1b920bfc03f800f1c89017e02580111a36017c01d8dc7008f07bc00580c5008d017e0038dc11b9e06cc0088d1b00ba002c06e90e900b3012c6e780071b82002c06080111a3601bc046808f000200246e58dd500b2371c0f893631ba201d402f86a90d9a057c03c407f85fe08aa03ac00b018a004468d8245049e08ec6e4405f801603740088d1b00de02d404f80731e96090202ccdcf0022346c0038dc102be004468d8009000e37040d9800b01ba0be402c404b8096373a02cc143215a0222025c04b0116370c03780b50319012e0038dc10366004468d82f300961a746e6404b801603740088d1b00ba001c6e081b321e6436c179806f016a04046e2870527e50036006875b21aa1aa4001889b00ea37441e490271ba5003600581051bae001c6e080dd0022346c04680091b96050c10d904d1ba21abc44d40078016004468d8007020237140b7804b1b92004468d82510096372400690c702420bcc8368dcb0cc2002c00381011b8a04146eb80c50022346c9918ecd03ce12fc1158dd9016e4362025c0111a36002c12f8006801b002c00380111a36003412f8dc8801b1aa40088d1b04a2002c00381011b8a04146eb80dd0022346c0068dd9098e374c1e4816f00f500361e9817100f5001e0038dd3098e37640088d1b001a0f4c0a38dd6801b001c6e984d11bb6131c6ec80111a3637340258dc9001603740c386f10eda00346eb84250abe1184233817d0802184489e400d800e374c2688ddb098e37646e680111a36002c0818dc502e206ac2b081dc800f37340258dc90536004468d824f000e1aa43a690c7001a0164040822d00260ee202cc0070d521d340068dcd0096372414d80111a36093c863806f016a375c21183b500260614115400d800e1aa46e6804b1b920a6c0088d1b07920f2c6eb8dd90102)) (q (ReplayFast.packedGroup 6 0x47ba20ac39d1c5212da202c0ab0ffe014408843df825e1a9a1eec3eb1e5a176a113c2271a210e4661792e718a10c6632b84911122469c89c87dd0b9e096c32341ed841e269a0abc20f148504ee62b87b7183504d6007852e81a7003c29f8e6100160302068d05b185d030629f868c80d316449b440679d724c844574065863e2d9a012d2b501bd008e47786730ce208fc5ec40218ce2406a00bc3910961003e00b909f001d005e09a800f0632149c01180d3018201a403380250042005c06885b908fe3b641ef8139074a0194214840502ae205c4048823070e0bbc20a4135801e16dc068c00f0632149c20f4065911a2042011c00f002e008c032842680d70f147d340658b6e087a007c017004204cc068806b00d2019c19491f720be07b4330800f09c61372007c06900ce01941888337001e0b5c21840d19062003c034806710d20d641889350819f189431786a680cb0f74032400f826a003c0678017004204cc27183dd10d20d744188801066e47dc9aa905f0861033e06780c10aea0792032c13b10f1003e03380650042005c0688133001e20c2068c3dd01a20304034806700ca008400b8133086e04ec422800f04da0294402881710221cf42758340886f008400b813310c110d60e6856a826b0f740348065026a10d421e887904da01a40339285086e07b425b443d80ca01a4033813b04da10dc25b81ed23ed10de0118d62886b008400b8132880b01ac0338065215e35342028ef682770ca44004135826a04ec1ee806b00d2019c0328505001e2004408826d1aae01da09dc13b00ce019421a881110d2003c2b883df23ed10d61ee806b00d2019c032843500ee003c21b8800886b0344060806900ca009401080170046138c4228429074a455c1238301050247f49ac85e1086a15c41ef885d086f355c136443586ba15ec43483370a8a450209dc85511c20194467806907ba21e41368d570042005c09d812f085301ac032889f1d623aa41e28d3e87bb0c9c122842706360f7421488a28867465495680de886320c4416883723e6209a215c25704a23daa214c3552695109e00b8023042d108e277812b01691086242808c87bb0f741288efe883f0f7c42e4405879e353a200d1f90b350f9e29d88ae87c319c43a343df80d601a403381ed1c290f760328eff04920f6e1268d7087a723c43208d6084ab09546c543d18f361e9439787130e4e01ca1e5c64d0c9e2aaa1e3c5d70bba0ae4766414982924cec053419b8336348a0ccc3c70332065c73643c78002065470443c3863e2e0a0cdcd21033606546f443bf884e3d6a148c71305210d0e1a1930a877b339c6228c968777026c00043538d1a0d4a1dcd33d025e09921dbc519087e0dda1d8c85110a6179442c43af89323ba21d5c49f093a00ca1c7c25722510df6271852723290dd62bf81bf0aed0dbe280857686d7162c0c3400b8d2215e4005857680af382c02b85aa86d305d45fe432f88ea188a0c4c66d0ce6304a021c189065e010a1b1cc1b18d60e1c63f435f9ee638441458f7c868b41a49578d60868713ac2738b288627125c26d407b82420004187807b062632121a0c0011d2e0a2c750433f810204bc49b43139d1e3a643088e94861f3524000430b96320c744b64105820a11fa0d2c1a7034902d61c4921f01690c0620c90fd08250bfe30e935885fb160c45642fb8cbe14fc34842f99dfa19046d742f58b260802167c6510a564112166c77509c6400a165cfff20050b260e984e920f1011e242817f0ce6011c6c9856101dd0aee22e9202856b13a42728926856307443148698837b06f476e41238322048c017818f01ae071482992f8855f4c0c019859311c90ab61778fcc8557478c9d3812914bd04960a6812485533a4c2ed42a581964c0c15242a7943e04bc5b442a58cc242949d1407f80fe04bc4e042a3854604a47b142a3939a04bc49c42a18f321e441c0845709ca35dc2b6819b11050a6e8048f7a8533447c7e3937d0839097e24b854f23363c4412f851d088202b47a38e14852f0a5c519812d12490a5e097812913190606115806d0a76060214ac49703021472146d38324bd060624b81811d7109fe3698243057a4d6213ece170a3909ee2558fff02e909967ff82f084bf125c2a78f110cba1a44904825b83861af2125c241115d091e7de853b009e15ea120c4c3015a3ae211fc54f1e22197411dc0ad115d08c62fa919a845b155c7a6400b8206002a0d1c651034508ae1f392ce845310a445f410980ca04220c4c423031108962ae8088843719747db4211891e397a0fcc66d25b107de33792d483e30d3495e41ef863e4bd20f6c63d212901de03b8dab07960f1c1e18da880ef01dc0f683d1079a36c20f6cff707a6369a03bc0771ff1079e1c484e71c59077e3a386990f3e189c45641dda546039a0edc79908ba1e446fb92ad0acd06162f3818483af1a64333862d11d507460bf92b6839304ac353400b8876002a0bdc17b0961071e1cf8eaa8383160c82388ac80a7106402991bc83730d6c31141b582f23ef20d9c49301064b7a0d8c54b0a9241c4345872103c60d7203bc077200106b66aa847b0aed06a62ce8e4b02e9069e0d38cf90bd633fa0d3c5e50bce33da0d2ccfd1a06178c68041a38b0e17ac2d84049809214820c9c19301b615546ae41938aa63eb20c5c09b201e) (ReplayFast.packedGroup 6 0xeba157c00f055d0a9600782a48327003c0c940b7801e02da0a4c00f0291115600790de889f003c9d140bd801e02f2226c00f0b1911160078be48887003c9c64437801e4cea218c00f267d10a600793448847003c390441f801e386a208c00f26550ede007908086ff003c9814373801e46821a1c00f0821075600781d48643003c77342e5801e41c206dc00f01b500ce0078032856f003c80342ad89c635da0d0c1cd034109961c4899e83db0e2451d4015847e00520f4d16924b202a20f3c1650a9e38d48cd84710c0d06b610781a881a71d1c3cf87751c55034629f80d3035a18f490340218712079c31386291e0a166a00ac015004203442dc81bd05ca07a400a802101a207b40dec00f037907b62dc81ed16f20c6c55f41ed84ca07b418d85b9063a250a0f6c1ed1441099681e82b483db2dec164897283d3003c01080d10b720054559831b16ce06f6085834b23064b242fe861b0c3a0eb41ae81bd082106c6242812d04ca491a068c0d1185e0ca44d040d1801e005401080d103d20ab41a181b104360adc27391bf187a23440bf814908e60b6c31185e10bea07b462f42b7801e07a410d8c33118e29040a4817f08e60b6c31185e10bea310c0f6c58505c63fba0f4c00f09c640f453641b1a6222f8a068c02301a230f43a387d3210e30da068c37f01a200841bf81b1090a0e2c0f6831f03d107b60118a171482083c0ae81ec83d3008c3cc81e903a21f442fa8527210e0c820d8c01500420dfc23781b1186a2c9c51f820f025e0b8c1dc817506f61c9420e86e9013206840e68545246906c61bf81b101a3314459980d1041e0ada0d8c015004206c418f802306e628821dac33703b106c6007903d116e06c48c1438b8652269a1bfc02317b228c41b9c485242907a601181e91bfa07420f4c0230e8e1f4c8438b7f18aa16140f4432386520c7c4b943218d1a197c5bf42ada36630fa148cdf9025634320b0c0230e8e1f4c8438bde8043008421b8c26804300840b082ad05222c9c4d182e3025a083c17887230f423bc461b4291804205841568485206e138c84f81ed05220b246fc812b16521dec171820f245107b64ae892703da04bc15bc2cb02e90ad6007850114d90ab661a89a7090a290c0bf903709c6491c3b8831d0f022df46fe851082c32f745ec8b1d090a2624107812d206e138c92387770ef61e8439381608523008c52082b5124e04b46c9405385224042010c02118462f5c6138c2f2536008c45b8527164a083c51e874703a21e7c319859c80430adc1568021187a12141718b33041e0dcc19080530d210c862428321170a083c19b832286e7008c3248ecf18b10c8e52580d102fe05d438f93908643083c45b80538a4e292c068817f00a5008600a82b7055a008461d8485063e2e0c45b852716622924107817f025e014e28891db02e900860118021164e083c51f8747025e41cc0ba4021804612143e386a506420d2c45b91830a4e17840108df70c2a0f5c22582c106ba014c2094321804619d439387c70f420c7c585820f103e3f342518174855b008c5ec8be3090a0c843278b670696076498882ad1b250c8600788a90046039c34c8bdb09c629b215bcc51189e0c7c5be91830bc20adc3268c4a859b4ae497542b78046039c34c8df7187e138c2258372802b107c00a82b7059a30745ea8c151832161421442cd859a0052172cabd16ee0c844d042b78cae17d405c8891056e01a2148c2910f490ade15b81ff06ee356a034c6bb00d24d5a00ac41f002a305c5ea8c1505c6121460c8c211836160c32682e5183a0c8c2f0918325e10c8e01187b50f624b2c13a8b2285cb308460d864d1832160c242810b16ea0b9429388e714750b962fa9160802b107c00a83b683d30b9432787b4802b0c8c00a8c23187a30dc2c18a3f0846268a00ac3230862110c6158c2f1852193400a918316ee0b9405383371a1e2c9200acc2b0b0a0f6445e88c10bc21134975837f07161ec43cf87a91de216bc2d881e9088a123400a8757076a10bc3c2817f1479111601184451bf5110e2278c5f0b0a12141c4802311b2110c3cd86490cbe1a841728b84889f1214227865d0885113e1c4802318aa160c3268fcf03ce0b946218e23170110c60858431253630ba218c10b00460e24242843118b22e142c182e50caa3f3a218c10b0bea12142188b7f0c9e079c0b58c4088630e2401185830c9a3f3c0f382e502d62dea191cc35184e0c8c6268c4b07b2121462880230b0e193421885e123062df417286390f66173413a8b2a88630f640118dfb0b8e149c3d888b70f6a0b945be4323986a31440858b7d0c9e309c011832301ce30fa191c10b16fa309c2fa843118a2113c1918ac0889f003c2fa8c2711920b5c91b832f08da4cec05c91370c76149c2eb83d72292143a226c3d9075110c68d9816b187d0ede20f8bdd17c62f645eb838908622f841ec9241076e37ba218cbd917ae17d421844458f6a149c17288b716ed110e1ec83890f764ab41d443b78bc20eda21ec5e102d510c692083b782d64c421bbc63d06ee0edc7d64429964628ec107812f0351107e2dd82cd1646306c2188c18859b008c20f82cd085210de5928c290863008c21344298712467c92042cd9656309c5ee86572292290c04d817f0e0e19ac16686e6884f1f1c3d09348883f30d46118c3725ca))) (q (q (ReplayFast.packedGroup 6 0x65e27c883f078a352c00086cb032e394236fce9306ce35aa36ecf9d030d1b664838ea9078a3ac236ac3cf07923f62367c88f1a7d1b3675b936f1d4d1b2e73383c51cd11b264e48b4709da25b2362c6c512aa13c44a546bb8d762542362c4f709e62bc2361cc631842116c62346b7935a267c22d89a48bef1adc4f18459136909362fb83f280d74dec9b89358807300e4126806b1b3236741e08d968d77252c4a2895312921fd44ab46798d520d72308c6790c211ade22b845d13751ace088841f1d5d1ac600185d885730ae414046878bb2176c04b813484ab1a1c49e424f84aa367c6bd824f1efd09567cd82551ed11ab63778e1312411a1e5488a9513fe1a1c545442383c6108a350c9a71342267c96289a28d3b233445d88a9110221046f688c281c303848a145c5849a09442e246098d3a0964304403980721a82354c0c501aa0792353c25904ae09447af46a39aea35e41e08d728d4336246c183c11b0917168d48da10b8a3642035c251007300e41e783c91f4500e60358faa806f00e401b80008c133e443048f988d3f365c1e08d988cf3316c33c469d921e361a34bc16902be38ea344c275080d1a1e095867f870e487c46d4679a3ce3192321c275168d18f622b8c8a8c730acc30346378f8e1e841c3859b0c663f4230fd21f1c0918468a68c60877b31141de8c2c8bfb19bc2f7444d889a17d61bf88e48be742ec1cb8f75240a014405280c701f20fec3a442cd8f3a1ebc16688d88be308ac1bf45ef81661a6215ec2bd0d1d0a7e22d80df1c32465430c9375053e06ac85c45ed8f7a179476245e9886e26b2206c9df08b626e219fc09b08190bf66538c6d05fa30aa040c33f0102272a206c4590819177e22e805e8ab30f5c9b044878ab2121a2c9c01518610c1e31f830680171974005402189ce0082186c64106190e3e31f8592807700ec1c7422d8cba08b221fc01518a5074633981d0880f19bc7f341dd89ce0772077c67301dd0de61c0840682030f24080430d86f20c321fac261229504f628783f501ae04f421f45938c8a164c9b945d5870e0e0c4d9451181ae14422abc4eb09ee273a1dec663077910de27584f71395072633986250c5e19bc51b8bed0392265a053c0a70aae10da2e9c32912e917461bd8d768b930c7c228443983a615b21a9c43908760d4a2e3c1d90e1605aa2d7c5e519dd16b61708b6e895f12bc6f589091e0514d60f085348b4319b43378bcc817b14ec05e40c18c7603022cec3811aed0d3e4268083069d164e29f825b0d21163627b84f113c5162618f8329130513ee247851d0a4613ec2a886bc8afb04dc000456b83b2151452a84368acb19bc1504561863e2e4a13ec62f09490306320853f04fa03022afd3591d5e17fc1f945538c8605b22a0c49b08e50d461a885fd1f25125624a853888c701b490984628a73085410980328a6f11a42bd40c381aa030c16e43bd89e20ef229ac5410af514c62c58c9a8397072c2ad452f9f8a4afc2ec452d8ce62fc2239c661266511ae239846b01b5149649889b701362592290d06f1935146e19b8db48a330ca44fb434d8ce60d3228ac329129d144e24784e0887f44e421f850e83ff07fc2ed45119c4e4e4c89c450f89223c22286c4970aa24be2285ca7716ba026c64145078186031c2ad44fb8922191a259c17f20190c1e322830709c1046e209811b08310d3e108834e87473964259434f874617a20c8c491069d045608a819089d30ca44f944d3916e111c8c1400b8a8a002a231c53b2475100e16a835c871b0ca44e2434fa49a45ca1a6c66f18050c4e19b8eca85270c7c5db40af8a4e02ba13cc5e501bd072627781c880cb0c8c0328b84833b213427e85e9024e01020cacbb7238d05ee29380bd891e02f20abc4fd0bd102f642684fd02f502e67f18e55032a400a020c19d0082067a022c53b0625005600a9051008901a605c834d069e17d40758355017901160228c5109a600545f18b331496118c034815718be05862c283d10b39055e46885f5029203ae16d907a80d32f8c5258b33184203ac62f8069047e30f2034c50700d103ae171809b0b0a09d414980eb0e1e0cd43d6817902fe173461e83d71ff903ae2c287310e661e7c38887b30b42462420185cc80cb0c744d740458716134c01184e9008a03ac08588b702ae1f2c3e387470e5e1c44839806502c2153c0398c3882c322dc2a78b2682af134c0858a47142e29140ab864d093e404a032cbdb131213d40b040458716134c011806501d6042c45b91830a4e178427d817f0f961f1c0e887810e5e1e8431986370a260cd404780451fde4d2462a40458c6621fc5978b2d04f21e14702838d008a167227dc4d3230617840858023142e379452340eb89d20c7c27d40698bea197424780eb0d1a356c03444fb80462dec4b984f50f321f448438b7e80cb0e2c269806502162f849108b1c89d3380400a44dd824e381a26dc65d1e39136613a92ca89ab0f5c29144d3802a41442dd44d1841e05d2265c17f16cd132616a82d101b512c66f8868e8017002c346449f9496249c27a8a40893b31449008c3e8933008c3cc44878aae036a23ec31d153d11e61a58153086d11c6281903688cf083c543413b82763102232d0f504d9118e1078b3288c304bc91c4149843605221d5c0f70151003e00783aa8017003c00543af801e) (ReplayFast.packedGroup 6 0x28ac58b8b831756046404d83d9079a102209ec08901620f840bd827f0112138c05883e102f608d47188e9d072a04f20bdc4e30876334c20692190f320c7c3f8817b172d10ee2488e31240e3a74940850e881b334c21d831f0f321fc4206817b170d103622c831f0f8e37dc3b285e5145e103458d443b863e2e0422c831f0f8e2c545148765081905ee0bd927a881b055c1bd8d2487c302240588e01047e08d413fd25109e24bc211ac2350cde1f1c3d9827f07b2206c18f8bb109e22dfa13fc31f174a13c45bc4235863e2ecc2788b80811302240588151a5fa1f443cc80bd863e1682044c089017a199c843864f178502f604480b1047e1f4466787988113022405e8667210e193c5c740bd8fa202c43cc810d0cde2fa2044c23f017a02c40a886670c4a18a4324864f0f320cd40448bb3144e12cc5b6415181621f4c3e8933107c22ea208cd22b07b2275c5d540bd9c0202c405e81188277020c09e4119978e334c34c40b18cc610ec05882930b6a10ec2c5811101624a9c83281190f760dec97e87d10ee604ec3cc91c70c5e129465b413b8b16044405892a720ca10ec08c87bb25fa1f441bd87730ec61e648e3862f004612945a48a5f067e31ca08cc11106f6198c140829325fa1f443b987990c5e129438d40b1887604441bd85b50b16198c0588131047e061c1eb815102321e143ae858d0046489c24f4119887616d4058823f02a2138c7188111073a04cc08c85270b6a08d45e384df0cda1a0409d833704d6439c1ae41518262162c11f818707ae04441bd92fd0fa21d8c0a891c7191a33a493b849882a34bf43e8811106f6471c0a842358b161b4c13f82350d6105463b18499258226fa058c5b50b1604441ca863f02aa02c42718151005a1da209dc5b502220dec3cc87c70f7a1d9413682c10c2a18642f08d6b07ae137c2f3813b09ee103226fc663226105462c586dd01ae05443c684df088e35aa058c111072a18fc5e38699238e19c4058463f8b1618fc944443b8b6a044421d90650f6e091e7de8247273206323dbc1110b6a10ec3df92a70f6d1efe0889065254e162c14087bb85d61c6221dce01017a10ea007c705001e0b44026826c8f6f162c3b447af83fa356c991835c88770e542c586dd09fa10ec6b5901f26d215da21dc43b088e15da007d065254e003c1d047a594164384504463f8c8a18fc2c583c70abe0fcc06c8ecc8f3b13ac0114785983e13c463d475d96a613c459846b388760c0213ec27d0f310a06088858b254e41943c286010eba0a0435945e987ae17846b544378bd210dc2778c2c8f1b1b746a380d7253101d6953807483d302a498381e88aaf155c61884ef13611e2e4a8893d129e254c078894085ff4c8c17f478998e2026c5a34785a6b235ac14080d91f391dfe6bc8d7d0ac6359a3bec0ab0152006c693477b93b20f644de477195122a5c06f8a8e84530d947a882288bff18042ff80da8a1309d4219cd0f1d8e101a19ac7910f7a10ca15fc165045b197424b854f23361a4415f8607045a1104791426f866a142413783d71d5d1dbe104920a853f24dc3fe829f125117ce71285f28edb026c63b4025804a38620f8c1f10e791b563bc90028d3f367436a869e8ed719c4339898e8e33125c90442bb89e60aea1c8c71907210936126870e8ed31c1406c86dc8ecf08dc11c870486f3322c65a8c6306f2339a22ac45519e11a5622e845914990af62ee85d70c021cf2121cd4b0d2a0002119c24304660af23b0c6730cde302a3afd01704421a3a3aec01f003a18042ff828107e6177235bc5d90bb616441f941c3831e070c0e286908bef17dc35b475b8aee1d5e293871e81d304d407480328b2b16544714755a38e1d1c34c87750c9a33344fb8cad1bf229ea11dc6610a7608ec7de42b98b020ae22d8c5830b611d4e22381868ea3149c90e474d9daa3c2a3a5d307065d1c46336867119ad127624e84f70e211d1671a83eb030d1d0e29385e107a5055674991590bad051e0a3815511e50fe64fc89fb0bca27f2146c3f9051909a67498367006209a239fc73f1a6e05bc732473f82d2059c6b441ed947a07b45214265934209944d347398b02482a288d021083e10620ebc62503ad1156602827516b5106e20e841b227603fc22a43f987f24ac428891a28e5b27d42f389fc8e4b32c465585eb1971190e658864317dd1c863908ca9195d0fa62c880e981d20fa2134c5910e1d01de13480768e473e847bc8fb28e4332dc8e98cb28e3f19b488a471b8cda19c464847198e321c6c65142fd8e8e4834824879f24920bf238ec7470f3e41247788c88801f0fc4007925e8573177415c85d68e370e041c38c808e330e0c1c38c708d8731f4361415f91e6057c0a347158b7214121b3d05306ce3a4c06c81fe8e2327bc90089dc8e1f4c3c2eb4075883e4c3c03a4703805e1c0a385c65d0bfe4b5a384c6710ce62fda383c6710ce62fca382c2810d611c0e1f8925e8dff0b4433c41858ca206121d7cd6f075d0fa61f485dc8df74cdc09a45af8bc616ba1f7cca120063312098c3ef02611bd63398c068de711745c946f195b62ae4579895715d20b2450a460995a214ac56745c58b8a18222a8c5510529041637081048dcf1b9c12b82511ecd1bb641f8251095d1b9e6bc82491b111b8606c80c705b91b2e49584ed09ee2972190c3210c45)) (q (ReplayFast.packedGroup 6 0x83c9058583183510c601080bd086100860ef8329092613c4010895c892702f4336802116a2070459440218cda1f1c3d086750e4e077c2718021041e207c905837b0c6a137417841dfa38e077c9cd8b3a83bf471c7e6820f166a075e0ef838303ad10c619489b4879b16041e64021817a003c33180210e4610c2010c0bd0cc60084624866d017a003c9888663260a19d43e3820f0e4e1e848248ef102ea128c1b18479870630a2149c6630525008605e91c71f9a083c0104431a38e320c21f83c3194902f605e8e23086111ce171924e88c7078c2014431801e0d3c09b843112220ca429289f10002471c08f9169268510c6007834f0652099421882ab0aae273c0678d76886319b48e39267139109962ea8264869f13f41a74423a42e18c4824400b89c6002a197c31f12ed02f600780bd0cc616ea05ec32f086246bc16b8153017a108c1ae44318862003c26f91c709c60d3a218cbc7065e1784007866309be495c33691c709c61c7c29384310aed0cbe1978451801e10ea226c249028110ee33185be865f0b5c21d832f0d260d742b98622887b19cc38e443b801e137c8e384e3069e0b5c336800f0876495a036c53b1d7201b49908e931fb910ee33186230863019422584eb09ee198c36486cb0baa222c4d944238bf61a2c0a9847908621d3a197c32f0c4611b423c43e78b2e0f9a20fc4910e0500be0178540861b110418640178926005a03dc13700f501a6727806886d703641b5428d87123d52123ccc3200a327a09dc49102760a34123440d821a304213cca6514e609e4538402196ae2cec0108b4887cf0e241c1859287c313c492a43df952e2a4c2f3877087b34db478643c389d60e041e143cd9d8a4b042f0934c850f46c40888531050d0f0e13e87d10cce1894951427d8ee609f21d1c6730cde2fb203fc4ab21c204b403f892c873b1c842758610872b03c4581438f8c82154a1bac4b10c7219e214fc7f9053d0bfe2f580e38b0e1a22044c4e30105003e007808901c6138c17dc66301063fa2007c0891c46003a159c48f072a11cc143c39d072a113213fc5e50f81003e00780e309c6020c04441e983c2299a007c00f01c6198c60681e91fd216d407184e3001e26ac2ab84370c961794127cdf70ea21c7a0f4c27f01c5015e08b805681c7038c0078089049e07a41a5865f23060acc258424f81c60224127861d23050a064238241089d093e12780e284ef16ac9bb803c849f0b5c17d424b8a464ac428f42478276389a108c57b097615fa071c0e3001e02240f4834b0cbe22dc1ae81550d5212c42da80830986383c0f5c31105ce08f20f4c00f181a064a0e4c661091e09042a984fa8107123c6dd83a30105068e35490550dee4c4a0aac84d0422123c27e8083810611cc09940e38112003c0aa866101c616d40e481930696460c37f8df0832744b403a40e38cc617043318089001e055491182870a0a038c1a8834b04be08f41ae8311039a047c81f8e13049e4ce449e89ff150a41e454640e3826e003c91182870c1e022417981e9262a384c6dc8a1b0fae00047418e971d421eac07181eb04a644245428a9304ee068a0aac089001e05545fa8e230ea905560aa800f0b5618ec9b580ad07cd055600781550112388c8328c0d048e1d520aac00f0112388c0aa8cd30b6a470c98a41558cc2118c29d824a801f02248d881110b16003c1ca839d0be901d66dc90870a31003e08880750b164a9c2da91b101120554007932505aa0a0432f81928503162c992870482ab16d408892a70b160a043b4400f8cc601d400780890222162c2da815520ca4a9c24b921b0a9a153c0c3841f009a1d9c13640758cc6003c7f4807485f7471c98a40758222003c83292a706f6162c04486630b8214bc085807505fe0134282824f26724c546dc87d10ee60ca499e891e84ff4ce411ac4ef09d6419a112c661254a383a0eec32712a5003e00781110112162c1ce91b1072a17d2007c58b022246c404481dd0b6a003a0eec0890cc61704202858b022246c491190650e1e0bfc03a91d7263601340a8834706ae40541a4935927de036a0a8c35d009e3ef2007c00f06960bec140400fa54e1d9c0078768827b19c43398b6a8233281c50283810f49034633185c081830c9c18f8aa709e22a7a05ec1e1084502c6311857f06ea02be0f180b6811346bc2da80890cc602f414980bd011202bc8fa84eb078502be05e80b10112030427180d100460c7c3cc8675170e2e045108b7516ee2c2c3f886eb0bca37fc93d8df7039a02ba068c4eb25d20c7c3cc8ba3171217b45ce40c189c60344060831f171213ac5ba40c181820c7c2288b7916ee288424284cb201903062758459191e10f46fb40bd8162022406080bd0786158418f8bc9173e2ed42b28a2a817b04648e380bd0d320c7c3148ba3242a28ba08cc119063e288c5c48b91025e17f208cc13d00460c7c08c8a20827b04f418f8a27144a28a41c0866f03b904f618f81190cde2e7409780ce82331a643cc86290c920cd490a8b98818302c40a88089016204641c780c10e31046609e831f0d3204643148b89242a288a09ec6710c4a18bc3378c8f07be298a08cc6990f8e172431386290c9208943d9901d07b2149c91940898b6a022409e8119063e05ee5da84f11705046609e808909c602c421d8561199e1f1c18f87651792) (q (ReplayFast.packedGroup 6 0xee01d81d502de36946c68d95235635920eacf4f1e8a3c4c8d58f48807711dc01d41699d0a05a46be40d582de059c6a1403b865617dc3958f5d1f1a36fc357803a811303540228597028a0b5c04482810696134c45b835106ba06fc0ea8343047e0eb2140c2d702a20d1c1a4834482a3123c0d982d706ba1aa482a834520a606fc97c40898ec20222098d1830696134c1ba40d5808a0544098834901aa0b5c5338269037706fc0dd932f25f10356098834901aa1984247814f05ea4c7476e8704833b2d541078368826304c40a282d702160fa4134819d068e0d5c23580b7014a141c8ee82ae833b0fa4085835d0d5241540f283430206156c0759295083a173c1cc83b6828b165c2dd4131892235846db81c507d6067420f814502ca143c056801b03120a04152841102620d5c222858108ca4a5488f88cb133611cc4b64465a32607fa1f9c60b03fe0fcc01885910e0902de06d80b723ae07fa0a8c04502a21c24044446387ae0f1a1f1c555116d054611f804503120222052c07d0146041a024c4630092036c264823906ba0c449808151015a00b400d851f014a087c2b984650839012629e83e3009114b65b28d01150205846094469818e0f94234830085a30b441aa8261007a1c1217ac2e7046e07d40fe82f4835b332c5fb8b4d0b0606b2291c6730cde265a28cc597073e11dc2fb82651a3247ba28bc4ed0647117419145158cda47ba27dc4ed10e913de2f3871e89eb05fc84481291d46498a26ec38324c10586107816085f732ac5a382fb17dd12e633a8727059b052c1c382cc82972f8c599814b149512ce22e8478896319b429644a988ba159c95a8612894719cc0ed449f968a32dc107866d241511e633685e71bed10f61f583c687cf18b43178023080249121c4cf831f0e0f24351436386c619b401183e725a10d8e1b1858302b21e6490587f1239e0f9c1078b3a86c7165c1b1838908f110ee22e91ea868b11ac1a2930708790d1623580db23b20c02176c6c319ce18f46314089859a02243e387a1059a3bc41078b3907062cca166d26723de2d7a059cd6107d60b32044cc590706321a022c329011202cc1a280451c46199421d866d0fc21d1c3bc849f12c2286c4af848503c212a417685990f69127e3e387a1041e499c0f08ef10946271a21dd2750556276c107867103c10116059808909c619847de80ad008902ce059834582aa0222067cdb90fb21e5c2588345033a0cdc1cc828081130224612808901670ca49cd895f143602cc0674089811210ec25988b70a4e0ca43b5939b0d3224844b0895b0c52074221dc49f09660ca425c832909c6083c26e866d0875137610784e313b619c421dc43b24cd132e8e389e68973258c278895c8967097c044849fa38e4e6c93a443ba5ba0782092c49b02490f561938514872b0b9c18b41dd8652077210ec02900320872199c32910710c8e40383d4819f1a647e682ef019d013602683a4859b1d4c2eb422d95fe0e5455c41e18e8e497490541df840200ca036c31f00d906761f58f0a8303197403440bd945e2dcc5d18673025e17ba036c06d24d606040ef406d80da02f4194880b03c102f6036819d017a04f434c862906520cbc90a892283c3002c26f419d9c02137a05ec06d03c202f426f853f1cc229540a4822c80db0c7c036926b238e060627884f512e501b618f818100da49bc33686750dd60ca4491897102fe0672070c66d0fc21e1c33a87370dd61e643f8817f03a203bc1998517033e06dc19d80e081732b5c5728aef017228420c0c31f030106560bf8fe283030ca433686750e4e25dc4b889591246052e171820f025e0bc2058c2d708de188c05885e1015e138c94787b880db060418f806d029606548e384e31e163a74191817b07ae0dec27888431765052e0a580bc832b198c0ca4181817a471c271818083c338bc05e406d863e10ec03683230b2e192c33687c70d321e842788bb3102a4042036c0bd08de07842f0806d1b721f4416692828877127c2cb843a893f0c7c24f44b18f721d0c3f6449f817a19dc16b849f0297192c33686630f8e1a643d0814b176d127e0a9846f03c214d405785f90f1d0ae6385856a829712441f5814b24be0dec01682b90b3510f691b85be83c311bc29a903d01d6188c18083e305c902be0f080ae85373bc414d879a87a30f4477840bd887a02f41018329063e3f3427189710ce60b8c3a3904920e60dec1c48383093d129617185ac893f0bc409384b916ed127633686f482c71fc43de816324e1114633687468863160c3cf87a923f63bc21a6c327063e2a8205ec0bd08a1075e0e68568817b02f400781d70cc6127401084a5116e149c05e800f03ae0d34970849f065227b42188992869b008445b8527069602f400781d705ae042c1ae834d039a15a497044a583ae003c92b449f865226da24cc31f12e1124e5d8918b16d90bee2c1820f0ce6482a0ebc1d709c602f417d81d70042003c24980bd24f1124e2788014887b0c7c2e941d78042003c7e6820f03ae2cdc84387d1021a2c7a0ebc1d7002910c6339889283bf3f341079292804302f4007802103be337c21884f1087d10c600786f50d32193467741df817a003c01091c70cc61272010c021017a077c21884f509e2008c4ae820f0e3910c65ab820f087a2ffa010c1df004210c4278866d1646) (ReplayFast.packedGroup 6 0x4774111828b03be0a6407980850336007480a81c48517186c23581ff0d6e3b243d741df800a042c5fc86f114ce031c2ad822306ba0cdc2cb82190c46041c2f0828b06f6050420983e90146438c2e7837f03bd088e2cb909b0c0a043c92981d3241d00b61ae833720a204dc83f84e30cb600147e280452716078400e802d0976125c04286870de2232c2f0810f128e250c1c3828a806f0274134803722f20d640dd4037800a44bc2cb8219006e067404e907f04d21aa482a8183006e088c1ab829584820c420c1c18308d60d5c0dd4223800a414404e810b0de22fe401b907f039a09a4271822306ae0a52145c28b0c6a18ac2cf879b0f4640243bc868500fe182214ad05520fe001489786a920a2138c2cb8311247e06ec26182df06860a2c1bd841d02810a2e09b8597043209fc0b48609258601fa13fc9470772247a111c5972136483c9294037a0fe00148979051026e0274134810b0b2e086432d82231f8a01140f0801d005a00c400384bb092e46f41d28687089e178430d8337006e09fc021812105563bc43288ed70b6109fe09b82ef043f094c12b8d34806f04dc2cb82190de200dc021829b024100de09b859721360bbc929852b006d07de2158d7c83c3422c02241ad864a17da0cec19d0359071e2cb839f04ca0e2435041c5873e05047b68e0d1a2a3dda0dfcf3d04a2359a0d6c6a707b635b20cec2530492095c6c0410f841e043a021c0011cea39f47408e7b061e010a0adc39f0c0a090c22684ae828b12fc77a410f841624f204ec0050d7d01ce1aa85d907ea00f2022c23d263219e2002c0450b2e001400c802700e620d445a8857026604a40488019012a00a4049810f110e087c0cd8e751c8e0c3c19683591cf101ce84f807280f3396c72182d91a8901ce00280cb0b7203340398607230602fc23f80190052165c10f8079122e23f4486888911a6244c22e85e3041e3e3a03cc597000a0064014821f0b7201cc76180bf0192009c09981e5110a01e4160827f011320ac47a88b1119a0aec4284079800a02fc06481e5004e006409980cb0b7203340398607230640ec1ae826d06123f946c788cb11ae414428c4073800a025c04a8073069605c498e85dc80e700142dc80cd0196025c04a860b0bb500160398045000a01e4093884d054501e60398045000a388c03c8189008a1d1c83982cd013901e60aa800480e7427c002c089008a01cc2dc82a3026e00142cb8079020102765f784d1168d01e62dc82a305ae04dc2cb8fe90a0a01e432f91830696134c45b875f06a200542f0835d037e3a5c23583430c8610641a0838707ae0ea45b040798b720a8c28287610a5a078403c92ed045612e432882950e4a1d5a039c0050112051483f865b026201cc0408a1b024207dc49a4073981a165c2718073092e1484120925f115e0f5c29387e10f9602743bc87ad02b60e1c25386110c524bac38f8c6080e72fd43f087470f9619d43bc90730e5e1c4c04e815b0c6e400c5ec8c39164e01cc51f415b8f321ef40f08599041e127c5a18b251682177c59e409d9aee49848f78ca6800b022402280050b72165c09b82a3013a04067f48505038d02762dc8505005e027424b822b0aa202860c68db6813b16e415185b90216062403cc1e1035a492a002c089008a01e400282a3092e04dc330819d07d63584009925f013a0f72009cdb71ac202b40e286bd062900162cb8079092e198417a80a101120e7c83f825f026e09140a583370692356c1b1800505561454090400588ee3aa42fb80051cce0d940ad816f141a38e469c80ad223e090a002ce9108ee3aa42e19055023e0d640f2919300023a6c06e80fb05520a2c3688d391d4a004c00281008297125c33082f520fe097c16886a90e0a090498e40a1a0fe125c12f8d610e8a090498e901507b901e62cb85bb02960d2c76e91830bfe100c08180f501f6037445b852709a6132430085e10cc2070c0448137048a01142cb82f320fe005427184c10976130c76682f51c1e0c44174825d014201e41cf81cb8db21b3a03cc5c307fa03a401a80788143020450d84a9028e47344e14079800223a405086b921b61ca419580790d2e34a478b8d2a8297022402281cb029506767f4850505da11dc75e414b8e220a8c09b819d1fd2141473782a50e8e35dc8398387029506b63f0877903c206b4801820f2609067682a86a90546182c0ce415d841e05720cec7110e8e41cc3f087870ef206b417d819d03fe121480183d7107a4bfa0e5c089026e09142cb907f06ea2fe40e5839f07320eac168833706920d8c0c783688733165c1cf8bf9026e09141ae8a67066e0d1c0c783f306c6031c0548369848628341b4836588ee399c75485630bee3ab40ad84c31c710d867528ea91a720d9408041cb85a20d241a383550396031c1f286b303fd072e1f4836717f204dc2cb860b01b6072c0ff91dd014a0e441b085810df6028c02d820324150e4688f841a814b0e9480f80a485a30d74168826105ce48fa1bac6a920aa0fcc1ab837486c31ac43b3873d04d900de75f8eb51a863ab41b0803702010dd682a86a90c16283c829808903762fe435490550c16283c8f88597068610741bd83a5003a1c142c08fec86d347bc09042afa3060d2c1f184030bfd0a964e68c9903a629720e3c391038d0226828808883ab3ccc79783c51ac9))))) (q (q (q (ReplayFast.packedGroup 6 0x6c27f89110062052c3cc87e10f7a1de40238241115e149c37e85f724ca293c13c8a76808f06ec02383ef048e16bc06f404d800a138c24e814b039a0d5c027856926520014271849d02960e7c23b8137048a0bcc09181bb008e01341ae836504c209ac1d593271d6e1cfc00092bb029a142c33d80d4809b415408f83f70d99011e5278be718d2011c63a4031a0fe13fc09b85b70a42001432d8079068e0d241ab8355009a00c4457822b1c6a1114052826d062e01f42f840a5846e0c0c2ca4031837602944658031003e447c2888390809b196c182830904da0e441b6804c80f341fc27f8137000a16dc301849d048a138c32d82f3017608ac1208e3520a6113c7078311115e143401a86bd0472098c130844506ba037407a810300f210742e88720817704dc3018005048a0bcc09181bb01160d74130826b264e0c4439f84c301aa0534390867b017629dc60382c919bd05367468e992356396a06ac0d51ce1022e82a91f100b7016c1d6401b800a16dc24e907f09c6196c00d84ff122204dc0458337068e0d5c0a587990fc21fc43bc814d092e090417a88af0e0a149c8d286fd04c6232c2fb414d87e6031c05480010a160fbc8e78a6f180232740238cc08297324c63c859d187d022e168814b0d5241541f9401b800a16dc122907f07d20d9c27f8911026e0534168814b00361aa482a91f106b6048c73b8e471cfa39e43058e81011606bc03183bf1d0d053683f84ff026e0fa42db865b000a0d1c1ab8355029a02944578f2d038d02960dd88cb223e0e448cb90f5014a10620ddc9c513ba24c44c9804713a505361aa834720fe05341828309261209b409a839100fa43d200dd07f09fe04dc2db80051222170c12282d102960734354905506b606ec00d80db068603ec13686f911d22cfc50e896516420b245a5401b94ca32ec5fd82ef01dd001600d80050b2e16fa0e3c8f107d6190431d87af0bb507166078a7f03a233520dfc127109906f633686711612097c573419b821a46020c1c32513f505a619289ae813b0c944f2401b8036006482881690b2e001410e80bf218a032c04b8095005202741d3823d033a187431085db0416025c2cb801900560e94048841705f905a600d80051006217c83f84e30b2e4144433812d10ca0e1c13d905710b5056633680d282870c944e5401ba13e006a056c7590f22145a016c1751569006e016800520fe006c8258147013a18748c19051015a0c942cb907f013a00b400d8005028e414482582190c3a18848c180ad03060b4c0a1815906aa011632d804482b3130c00381f70dce158c0df4143925e277c4b1899107a22782003c007047902b609b85970432138c0a18159119602b426181691d7230343788609241a18dc5624183826e165c84d8605021e082412b81d3143634b20acc91f128224f40b08950828f196c354905506b208bc022c1eb0629006e01680050b2e086483f865b028e299c1ae834b068e006c0439051026e05640e3819d03be01149c5830303c238dc00e803103f6131425d83a504460714235826482b304dc606800509c6050c0c181bd1195050e2cb820f0499021e043937d2619006e0a3802d20a2050c00281c7026e165c1ae834b181a0884533821903f20a64079808526fa006c0c6819b209205640f68a190d2a0d7a0fcc597000a071c09b835d069608640ce938b119607fc12a8081055607e449a41ff92d225ac4b7895d0876258a0e3c1370b2e426c302810f0412094c0e98a1b1cc5050e1ae834b20fe001409b859704420864271824d041e060c0e388cb053203cc0a141c7800a138c6068597049a083c0dec7390289060e4a3891f12862544097867e828f00b40028597043241fc27186a9225e4154142809d20a204dc14d8183033a07fc022801d00620b9c0fd8007074a113c82988e306960d2430681e5020603ac02181c7028e286a0c1c0050d52415404e907f005a414414d82850b2e0864271824d04fe060c0a1860d04be06f214dd1bd0686007411e80368307165c002907f09c600b404e9051049a1aa414290550432196c13f814301d6188c0f28183006e12f40f04143873e05047bb81431c1909fe09b82ef00020c3c1478e8e84ab39dc12c8d2e849b095454341ff826e08241298257143634d202dd1bd023e03d400f83fb060100b604e80050b2e08648288137005a0b4c30e904b07ea07fc01b82e507ca0fb41d5839f00b60d541bf923e806f0d240a78310805b00dc8288137013a09a408580050b2e086483f865b14ce0d7419b8347005a093424b82411d9a07848d2816d1c2a06742ec80590d7a149c0798fc726fa17840ad804302420aac32884310fe61a12126c02d006e299c04e835d068e02dc0639051026e09a408580050b2e086432d8bf90246156c1458223033a0a64079808502b6007400f90150e720932111c137000a165c10c8045271600740188085074a232c087827f04b21a7c111892684ff1a8c3bf89a484471a7c73b812f1341077e6b382591e7d07167bb82591ae500b601b835d068e299c8288137013a042c2e180050b2e086483f84e30cb600b40ef849704823b348d2816d00b20b7c35e81410446232c079815b03360712111c10f04fd077e04e810b006e00b4533835d068e02dc0639051026e09a42e180050b2e086483f84e30cb62fe437881230ab6) (ReplayFast.packedGroup 6 0x260028009006a13c401c926900622bfa01cd1c715f500d6004845d000606f43cc87bd006a460c1a588b70bc2149c30b928d20f900d658484b315f900b61f480330a720e6c0884009801222dc29391830bc21174001802d0f2618946fb402d88ba22dc29391830bc2184c6fb87c50ec21c243cb8435055d00260168009065249a44fb803189e2117432690870f261a643eb87d90a4e1a943cb86130c3215b42f082c1039a0d741a380308013000c0c4845d001213cc3968df68013000c016818908ba0bcc01a891b12321bf43cc8f41007637dc745879103560cac9ba8729001100d622e8003007200d201dc45d0c1e1e647a08df71d161d643c881cd0bc20694160832326b20d741bd929d202900e6293852b0cda11743a38f410cea41cc39b84b316be27d46658167092e14747498c091d72486c0ba817904063cac1438cf6806b19b437e4031981a2fe49ac83d30e7a003a00bc01705f2125477e402d805a460c2f0845d000a097c3838df6805b000c002802508ba49a423c8cec804b27c41948cf48037159c75d91e8800f10541bf4003800e000c2dc85b30431000e0128007000608642d383b3212241fc88c865b00f600c409b801b066e1aac849834706920514358818d062e232c1bf803f00a21bb449b892f124e24ec499845d0309006e10c907f0b4e16a4018813700f6446410184e306ba013c04580c314b23efc0828c0d0d7a0c4420e813f0986090400d86ed0f321e443de8325053e24ba00dcc0d0d761bc400d874702ce035430490730eea400c016403189fe41fa012c0070006073410c85a90b4e424483f911909c601ec1ab90eb06b61aa482a803109fe1cf4683804523e2182c8298295027e10741fb801b007217143088c5d1886009460e401b981a00ec05286f10f321d1c36b87910f7a1dd403c81190256010a001d07f000e446432d800505e609142db825d04ce000c1ae833706961aac1a384ff026e006c12091a5062e232c35882df1326259468789ea8037244427181bb003600d4465816f01da130c2638d431a6234ec69981ab00c210bc3fd906c8007000c003401b893a006a001c25d0b6e41fc002835721d61aa482a92f7007a0c4439e91f109fe0a540b886b1000624441d6804c8087400c0bb8add157e0f3c403403b981a1aec3cc87cb0e8e1ef43d68775007621d403c403f929e255c7dc8950806b244409b849d09c606ec46584c301aa00d46498a65084232ea01ac9110376127400d856303a63a2c539401b8e8e1f2c3ba900900363d0401a845d13da0fbc0968ca0806b10fc61a82cf1895006e66f8cdb239e3362003d07f003616e4003834b116e0d442618044800f006c2d985b920fe001427f8137008e001c0a3835505a6188430e904b008a130c0a78241098e0b9401f83d70891001e002801b0b6641fc00384ff122204dc2dc808700860cdc01a821f04a9011e575832513b900fe2618911007e03541928afb0a562b7a01fc9f1007e2712021c5b906ba1aa482a81a3008a18340758e32806b2bec57b8fb915e9001e32d801b0b6616e483f800504d213fc09b8911000e0d5c1aa8035092e09046ad81e1071e05b42ec805904b6186c1cf8043119606744a64035803616cc002907f09fe2444003835506920d1c05b80c706ae04dc32d85b90246141c14580350c82191425f83171f8a14bc2ee801d07ae021446589f1138a277401fc9a723c2274a01ac01b0b66001483f84ff1222001c1aa86230cb609a48ee8357026e170c2dc8d5b03c2138477a8305026a0c3401a811b007e0e7c023804381e6056c0214047873e06740a08360800f41fc27f81370b8616cc2dc865b000e051c30e8046800f41fc32d800506ba1aa482a912f0536011400384bf033a3b344748a908037006c039807b8696460c32d81310c0205c40224073a0fe006c45b85b7002a09141a5918309c6196c00281310b861804828825f090e12ec261813712221c1c16a840301ea03ec766807311d2076c5a7407396b2057c4f6403b953608b4583401b803641fc32d80730b7a01f401d834900f6125c120816d071e22bc12d85ab0a9a46d403f927e80f70d5419b907f09fe04dc2de8c0d09c6196c03d838f0b560dec7e388cb014a06740f0848301720aac4b7820704a902e63e58fd12012050c8e789c6814b3034360878a80f7088419b8c0d09c60c2426384c3028a169405280f326fa0a6403d80b90102048415586510bce3f2a05cc0430492094c744407b8c06303437887990f961f843c887bd0fe21e043bc80b907be473c03d40a5981a067437887cb0fc240243c087ad0ef21e5c3c580b9239e04845768ae10a56035201dd07f003601cc2de84ff00fa138c331835d04ee030c370904b204e169464d818d0116191403f824b0075022e32d9309062900ee37080c30ab60dec082932705823034179830700fe00ec15580810242179c3e0403b807606b4373403b8de200ec6bb860880ff0e4c1cd837e80fb006c03985bd181a41fc27181470d520d5c897804509fe001c120803d033a022c37885ab06f61e643f087bd0ef201fc03ccabd15ae2b245348ad480e7006c83f865b0b7a162c018804f068e051435887050df20e52027c65b06ba1b84817804787ea01cc98087ae806341fc32d86a906ae01143588705097e07f200dc0050b6e127483f84e30cb6)) (q (ReplayFast.packedGroup 6 0xec01b8a7914722a0452e8a7d0ca20b8c2428848807706946688ccb169a038c5fb403782fe2f8c4cd8bef0fc213b436a402d9c4619842c5853108d21d9c1f4802d030e00dc29c82e7253a0bd410084c904da43b42078109042100e60028003213e055401c82d703d230141718c5114ea328c0978b5b13de04dc276823b198e063c0d8817f1c9a0a3c1484039a13e00147118cf50cda29d40aa8ca3025e1e643de87f1213e00147118cf50cda33cc3f087791946314447f89010aba33b42f391cf23d211e430a89ef053a06dc212845f09da400c299403592da26f409b82a301520eec49c40338cea1c9c018c1751335002601f8a98800f00d457c40038012001c001801f8652419a001c003000e0024009c169158d00260098009000e0ca44d24013803e16d4009401f800e004c00180310cbe0d2c45b84d304be3b7429381310992162c298835d044a008c0e6864505ce0f1c0169369003e0dcc7f485688063004c2da8009000e00c419489b08063004c0048007065226b401891c709ce4c44614810d02c500c601d89a880270014003838b0013001c0018c47001216d400940098006001c00489af04be2f8c5258c3d0252074c0774009800e000c6338c631666002462c803118be2f8c2c385e70d1100c62c58c6718b2194463185e70e3e11e429582ed0e8a30f2009c003000e00260028c50800f001c0098009005f0c9c01e4009801216d40098039000d0026009800700120ca44f14013805e004c00384f10062042c8ea83d50cde3c1a018c02f000e00240ee402f805e004c0038009069622dc26985b50a4e3b74264835d039a1204274402f8026001c2788005069622dc269852704be3b7438384c903ae0d72009c02f00264c540034013802616d400384f1001200bc67d9087081a1f42009c013000a1274003802f19de329432680e6805f49a40034013800a004c16b8661000e13c400180750f9e1f648048797004a00c40108191005d00c6002802500ea1f643cb87cf2012123c16b8661010606cc01780cf1c6a09040a890530a36144a017c32913a627a472a91ad059d004e0038009000a0ca44f640078006001c0048ce70006004c04e8af08027000c00285b519b9001e003825f0006004c1228047009a001c19280311fd2062424b8661007e24e428282a3026e2734103802f1d060a848488f3503ea26f46a080331ac60964028841d0c423a82018c661000609140218031007e27f40e489f5050e266c1eb89f904ea17ac2e540078012004c0038045064a000c8c1810b007e276449c89f50bc2266c6ef89f8808b000c0c140078006001c7f480130006001c19289d9139a27f449c80451335001e0098325000601341228007064a1c4401f89d913fa24e44178833133626f4103852b02fe115c037818b0f96074483e888b04e609c416287810cfa122c24681cf070a345c21690be800f123c330839700e206cc68f89d913fa24e44cd933522420454295817f03aa130c1c7800702d901360028003006a004a022c12f0089011e00180090306004a022cd050329004e022825f008a000c002801315f22c243368a13008e2b642728661092e0a845668a99156e013458082750f96485434d87ad0c6605e426a85cc809b162c21e404780062c240028af9153201143308031050e2bf458082ff156d004e0228013009a16d4001801300122d8c6818cf9008e125c330858b0166118c1bc404d808a004c02785b50012000c0268d02809f1984248858b050e14c41e383f10a71013667c8b63008f33fc0d385870d12303a009c003000a004c27989ee8027000c0028cf50026000c002800919e6000c0028ced009a000c0028ca313de04b4023404d88aa33c42c385eb080d011e282802f092e09a409b850d01420402009c00900060014679800513de198467a9211092219b453a808303a6090471088af1902149c1408313002501160048003008a011c5828a9915ce2bf48c1810b0bc22adc5098ddf1601011e02280090006011c2da80030012011c66a865f181e29fc4fd81310592162c2988cb52512123c173841506e60f1a023c00516b6331c67980052306042c60285e114ea33b46ef8cf0808b000c0228a1316122b9c29586c512aa42240e981290f221b948428ab6808b000c0048045008e13cc2da89fa808f011c2da8d02808f1c4402385b519a9011e3cc87f10f2214ac72a86fd039a112c02382d713f6422453f404786ba0cdc34086830c52178491b81c4808b001466389ef19ea13cc2958c0509ea29d2021c2b31d3900fe192896c8063124401840098012091430780030b8100d619289ee80130024001803515e200f6194894a806b002401a8039065200f401f88b704be149c4978c2513a21dac1588990807f3094265403d93be00ec4f388b704be149c041892f13a21dac4c884e3056100ee30791c708f2138c00b85f68073001497040358012000c0028cdd0c1e198401a834b116e134c12f8edd0a4e2ff453589e5026232fc264817f0252162c1ae8225039a191484283c70dc60f5c96d403596aa23e447b860f05e6062467587990f9633843de87f10f5a11e42f3861523d2473c176845f08a60b0c2938337036e1b1c3a0833d01e233942c5853107d21d9c29c86df26020a1c90d4031a49a49b2004c45d006a13c400488b70a4e159c3c991c10f21) (ReplayFast.packedGroup 6 0x252c0528023129e160c91787310f62023c0348950814b19cc32b903709c6076c00f40a390060ad2050c66d00522554026c051009a19d43938001127e0b841789051258d00a60288029129901460168051129e016c01188030142112c15a836f12ae149c32884f6814301444a7805b004611e44ab823f02d625242f086711bed01464a5802d0142251c02884e3014619a400f894f08ba02944a2838108f209f419a8956814b00b402880a31296007c33484e308ba253c307847912ae076c0f386711291028e051802c80a300b402880a38b66008a028c02d013a252c016801f0142251c272801f08ba19644a7801b0a4e14ac4a4849700a10286016894b003e028c4ab85b30141028e01684ff206e00b2050c0230966253a04fc383003d027681b8956812f000426f409381ae024a00bce5d002d024e06c83528047254c18e80011559007e00f8ac3006e16cc04985830046119c9054013806e025c12283270b66004a04bc0370002025c2da8a9e812f0c744a185b5006d02562dc8036812700045be831d134d024635287650f4222b41c183cc811f13647638330811b013c1c384fa81172644000831d16d90226000830a80f701ec58c40879b5e003a042c5a902ad020e3bd89f880b716d42d9802d805a016a03fc9bd272a24e203ec1131506083c554404d821e013203dc20f177d01e6000927913c901de0008325153d01d6000806d80da495a039c00109be2f4a037c4570de50196151857c805b0c9400091af0059018e000817516e1018618e8001065228b202dc001235e07bc4c240598f061cc4137405380021622028d23d01c9013e59e800117320144027831b15a232542db8427192501463398bea809f0c7c64c404d92ca081c4a6404b814e4582021c64d00850126163820900a5011e031808f045101160008bc5063a27d2021c6550ca22f4a01bc037007f00040324037800200dc011909f20a200f42db8015007e0c744d489a7007626c201fc02312e62df45bd8b7702ba2c2a01ec001007a0c9423e403d800225cc18d894280771f2c2f3865320121e9c8e782f70b6100de4d68001063a2e0a00fc01f002500b69798aae805707cc08e4029800201b2013c96d04ea266a010c00124f900668d390770a9617fa001c83f00060f2427c40059ede25b2000c001004200140138327064a20d2002c001017e006401090c5019a032c01691b1000a16cc84f8607230602fc066847f0196181c06488ed00320254014802b11be21c443b887d10d6219445985eb08ba3f52015c2dd042e0672013c803065221ea010c001012600b42db80370b6a00ec7de81551032009c00c81332362033405f802b005240ec7e1802108f61a741d081ca804320640138019026646c404880951fa6112c01f80430af20d6c01e871706660d044148021086d00f601e89148087112c06680cb0c1a024404985270e02213c4428e730dde0e7401e403f8896009c00c813309c615d4442803d238e0cca01ec90b08f2247201dc001004e00640998037005a16dc00085b523620334065860d00763fa428280c9017e024404981e510321bbc1d88ec080770064013802b00523f0c8d880cd01923974423848f0ab6212c27188d71d86032405f81e5110a1e6404487bd0fa2017c03a82ec806f000401691b1019a032c8c185b50c0d00b60028001104a033405f8097012200ac013801906520c94481886d0b72427c828847f11ba04e41d28417025a1b3446a4025809611da004d10513f5001e12184f90782000e0cc8f0f03323f6c72b40018006388c0008007262a192c33680090d310086336864b0d32138c3cc87f108f21d448f4400989c6001c000823501064ce2000c003000e002401085b500010086001800905ae07a40038663000a11bc2da802501620d1406c83470092016c1ae4009800608ec5fc80070006055400480010042064c27186650aae10dc3cc83290fe200b41ce824e805b198410982150b1614c41d787690e0a14e432280c501b20dac1b8847b09ae01dc29391e913510006010922d0cc6001401291c7069e0e3409b891109de14940004009801208ec001400980121284003800317f215740c9866509d6155c27784611026268c40789271312121417180e0801300240038003005a00e419489ca805b000c0048bf9000e055401687211bee1e6422587d100ea138c332875b0aad00260038003000a05541c640078006388c0018037000e055409b8045007600fc330803d0476010c09b82a3001200d4054804680870b6c23a874b042215ec2c583c7244a4da201fc66108de368c91a82110476151c2a184c3031e0b94214838f00860a641ae8647068e00fc98b82e7020e028c074403b8006055409b803d054600dc004800703c600ec08f8035008f000419280468077078c237803b060208ec91283fb06b6475a023ca1301362b32022c037007a1702021c2e9024900fe06d846d064215ea01ed09f0005001e01b8003000a427c003403b88de02bc0dc403989fa01c201bc003007216d484f8e2302aa0a8c09b803d031200ec11d80368077292c53c8a7f150229442f3809e806f00fc00084050efa0694301803b006e396a01fc789007e12143b68b4c807f010c04d8c21007e26f2021c96d166600fe276808c807b055409b909f0546388c0c4823b005a069430181231cb6))) (q (q (ReplayFast.packedGroup 6 0x7601b801d064a000418d8983130e19b48598958803b0c6c1928001213e25ea00cc00106360c944c2401185c61422005c0010181000e016800d000241dc9b880030b6618741ae8219225e0132001d03709c6469c32b84db001a0004014805f0ed6002c18d880b130625fc260803712b2248c0e18207058e076c0088069130211c42b880190ade04dc1ae80f701fa000a005c65720ee00049b892c909b60034014805f063625e4405898312fa082c4ac82191246070c02482c702fe260478a8f190c02094406193fd1ab10026500831f142500160068005008627ec00e800900a227e433787990f7a002c95489fc801700842ac800a804300144f2804313f600744de805113f219bc04187c70eca01fc294401d80a227e400e89fd008a161c2f58027080d007600e805113f219bc4b680210be601c4256806b004e1d1c32e82e320e601742194021807e27ba00ec05113f225b400e83fd127204dc151800b000a273433786750e8e1c9c3ba8031040a08342828fe9242a400c99e848913b2011c1bd822b266a3aca00ec96d137a04dc15189390016014404d803500ca031407b87ff22d248b4055801d0506133c1ff8e811d3e0a2474a400b80a227e4013805113f2379c2c38044800b002c03f80510042020c4de89f90cde001402d89fb007a116439d8408800b0144005802100fe020c4de89f913de00142c280590815008601089fb00b6001401089fb00b627bc49c800b137a01444fc828d02762732010c1b5001601fc4b689bd127201444fc866f0cea1bac3e387651a12067c4e68127092212dc1bd833f0079002e047806112da002c11f8020801701844b6800b036624e402889f913b205fc79587350dd2067c02080992409002e49c805113f220d44e68021047e27640bf8f2b0e621dd40059002804301444fe803313de016c1fc8020806701444fc866f041e00ca030c93900a227e409382a30be627bc035816112d901661c189ae80a301ac028820300c20a8c02c817480c30144101803f13de20d403090730062049c016821504260adc2d484b680c301ac339874680b31c9c03586730ce9014601f89ef02220dec0358673008627ec0288397007a26f403f928680a301444f2803f13de04441bd893900d60b8c4e682a300c2016471789d880b305fc955877500b1018601f89ef00fe10140324051807e27bc088837b00d619cc2c5804313f6157402889bd1b5e3fa44e682a31aed014622d811106f620ec2f48df680433c9c0104043805a00fc2da89ee807f25b40358673084e0112010c0011309006e3cc879d04f9003618e8001064a006c0068aaa80370084006803f003600042dc85b717862eec5d8804320a22e6a021c897070e02b201fd09f0043003419480448037010c01f400d801a4144006909f001a010c0108137000239fc03085b90b6e006c0278baf0b060e1c200808c803719a4028812903a6019c00d813d23da2dbc5cf82c91755019e03784771a163d0200dc1e700ce149c00d80730962027200dcbbd00362f02039c3871a7a2dbc58b820f04f501860068e7f0cd2010c028802102520c940008a9d15462a9c0e9809100c216cc554838700fa09ea030ca9d0ce6008c03092cd15620afc55040638a0639fa030c01b0a4e019a021c09500ed0086006909f001a000402185b700422ebc40a84928043003402180210b7200dc0008a2b096628ba021c32500022802010c32500022804006903709c6195c00085b9006e287c51384a3145500360308001065200b403d85b5179e004c006802105762dc2006c00d065200b403d808900022dc40008329047e2eb42da8bcf02fe010c1da9346808705fc094832900021cc4399873520e61dd43d986e900c603c4842819f04062f2c0b9809b022237e45ca8397174100360008329005a01ec2da8bcf002622944508073008619b42f38b7100c204a4050833706761f84228847903361c7c374907308be116400682c100c61ad41ae90a3034102862f3936680f70ca40008bbf0b060184194812900022efc03d81a916e1027e8548129025a289201dc66d007502762138b0e8123280454e8aa305922a92035c08f132a01ac4cc809d0122138c02f899d0cda023c27f803d0c6e263204ec5b3132501ae035808b00be2674259803c8037117400d40919cfe023a035d09f011d017e02f808b011e203415a405f807a01ac291809d1332265c3e386a508ba017c4ca406b811e195c335806b131600f427181650ed602744cc808f0cae076a035c09d1332023c0488993007a11742db8029132a15741fe84770142027c000897100d6089a050d037011d027e492808f007a0a8427f898c812302744cc808f0cae00f4048898b013e47440ed409f82ca1daa048c03d013a26642cb808f07fa0e0c04887950f8e1dac1f3898d06320df43a6409d811e02744c5809f0b6600f44ca8993038208c43b5409f932e02744c5808f0b66264c26e803c813b023c2dc808f132a06044cb85870a4600a42d989930ede256a047c99b00021262034c97b063616dc014403d807a025401f405189e613b4027404d833a00a6016802909c60134336809c80530144014894505de01a484c894080a300b4014894500a225344a78583016a41444a3406980a2253404f85a2805324f44a08051129a083c01489550142255c32b82e30146) (ReplayFast.packedGroup 5 0x5601e84eb24610046006803d238e13ac197400b863e002c010806d007a004427184f11da6005c5c6800308b22ee423c8bb08023471c00180968017000c18f92ef02f6199c3e9831f08a22f42004c5e71e4d001e1c3803c80070004001815300160024060800302a6002c0048007047e2fd400983cb0d31002e2b5854503b20d5c29b4009801201d4001823f0cba001c00580c7004e1d245fa82930db60042005c0090006054c11f80070cba012c00583008023006c951929e80171104013400980ea054c2da800924e6012a004c009047e197403a8007018e009c2da82150b520092004c0750cba000c003800b0012015c07f810301f20b5406380c50b6a1d7c11f81c30c0e1a3413682332116133425d9153184a1ab2005c0ff05aa01d432e858f046609b42d380748013021c2f980170426045c25692fa800f000403a805b2362162c0018007010e00dc00484f109d60ae4027400980ea016c0018037001a19748d8823f0cc60ae43b5805303b601e2003c075000e016c10980d0800f01d4001800707d2016c8d88663093614e42e0400780060fa403a91b10b161974331864705d600ac08b86df1c3e0ae428293648007197403a823f001e0004001858b057a0ddc1ec902d0c8e4da401590828007000c000865d000e152401480930e19001e03a800300b6171a001c00100ea000c2d3800e8007197403a800f0006084c10a8009000e054c15b864705d6045c02d823f17ea00dc73586990016076c029400b8c9e189c0458b1100222eca004c23f00ea003c0f8865d0b160af42af800107b1001e11f8075001e080c32e8bf5000e000401b87990f2200242f0868d0a4e002c02784f107c2076c637400b89d60f0c34c862b0c9e2e2c00a8a2280132fd400486990c4e18a4327800b1b264acc1538b0d00222e42005c019173d00261de84eb0031001e00185b500e9000e03a800f245a197411f81c30cc62414848801d02fa002c00085a90436052482980130006002400f8357000e03fc0cb400b847e01d400781f12122157c5fa865d000200bc1a681dd001600b200ec23f00ea003c0f890910abe2fd432e805b00020074017834d03ba00b63cc8334803b0ecc48284e3091e07d400e8443096900a634884470d1d009e1ec83fa8037199c3e8869900360e8a010c00d002600a200ec05524d90066453804e802b04bc16582f08027004c19380188027007400a801306360c9484f800112e219cc2d98983206e138c32b81db12f5005618d8325000225f4105801d002a0c6c1929051000225c4171903709c625dc1c383b91245007600e831b064a00044c3897f0b6619b44be842712b1)) (q (ReplayFast.packedGroup 4 0x138c3cc84790f22271c21c8a5680270084001800b19c60054677400f800e0562005c0050016007c004800f1cfe138c0008013001a129401185b712d627b44e58007041e0ee2005c00d0016004400b867300d5007e0058013001a0094008801f004e280a00fc0050016003401280110b6e007c00a8a35004f19cc00b4025801e24da00fc009146619cc0058011002f001432b8e7f09c6005a005c005001600240458673009e00842db800d003e009400389dc804b0014004804f025e0ab473f401f800a002c497401d800e187a00dc00d13b9006600689ca802f37dc95686fc802b001c1f38015000e034a004d0510009000e002800d00c616dc00085b90016000c00b80090032001c21140198002272c4e389cf1dd625da00bc00d0b6e16e40058001002e00264f689e913e225f4004806a802f0004107895912d625bc01d8966800706fc14b81bf0006000404f800b0556005c19c81bf0042002c1558121001a16e417785b7126e43fc49840178006000401081bf00160aac090812f025225dc19c85b905de16dc4e590ff11f5000e0df8002802b139401e401188ba00f2007c0050b720082001c0030545001600280038002000a005c501206d000e010806d0b6a01b40058011001e02140014011801601b401c80038006004400a831f0179) (q (ReplayFast.packedGroup 2 0xc38a80010102138c00384ab0eee1e8440f800d12d500060028e7f09c60054000800f000a00842db8011001600344f44011800a008400185b70022006a005c4790003001400a8021001216dc73f80010016138c1558013003a4b4a00ac0090016005400689ce802b001433680210006002402780111cfe) (ReplayFast.packedGroup 1 0x140008021000600242db8e7f0e2a001c00689ec800f001400480211cfe000c38a80010032001400480211cfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32015 : (runProg 6 (evenMask 217) (s32015,get4 s32015 0) p32015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h46 h54 h64 h76 h94 h96 h100 h107 h115 h116
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s32015 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3978 u76 76),Z7823,(R u1 Z4 1)⟩,⟨Z859,(R Z4906 u78 78),Z859,Z859⟩,⟨Z1928,(R (R Z5572 u93 93) u115 115),Z1928,Z1928⟩,⟨Z2866,Z6937,Z2866,Z2866⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4208 u86 86) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5056 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z2082 u100 100),Z5741,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R Z3234 u64 64),Z7090,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4687,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1359,Z5188,Z1359,Z1359⟩,⟨(R u107 Z2274 107),Z5871,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3505,Z7293,Z3505,Z3505⟩⟩,⟨⟨Z611,(R Z4809 u76 76),Z611,Z611⟩,⟨Z1723,(R Z5450 u100 100),Z1723,Z1723⟩,⟨Z2507,Z6807,Z2507,Z2507⟩,⟨Z3733,Z7533,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4023 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z916 u86 86) u90 90),(R (R Z4954 u78 78) u100 100),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u7 Z1981 7),(R Z5661 u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z2923 116),Z6988,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z270,Z4361,Z270,Z270⟩,⟨(R u7 Z1141 7),Z5091,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2136,Z5776,Z2136,Z2136⟩,⟨Z3327,Z7124,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4734 u76 76) u78 78) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1402 28),(R (R Z5229 u86 86) u93 93),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6717,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3566,Z7337,Z3566,Z3566⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4839 u76 76) u100 100),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1760 u100 100),Z5471,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6838,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3780,Z7600,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4076 u78 78) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z968 u115 115),(R (R Z4995 u78 78) u100 100),(R Z968 u115 115),(R Z968 u115 115)⟩,⟨(R u71 Z2019 71),(R (R Z5688 u100 100) u115 115),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),Z7049,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4475 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R Z5132 u100 100),Z1182,Z1182⟩,⟨(R u107 Z2220 107),(R Z5823 u115 115),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3384,Z7169,Z3384,Z3384⟩⟩,⟨⟨Z499,(R (R Z4754 u76 76) u93 93),Z499,Z499⟩,⟨(R Z1577 u32 32),(R (R Z5272 u86 86) u115 115),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2431,Z6744,Z2431,Z2431⟩,⟨Z3611,Z7405,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z742 71),(R Z4860 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,Z5498,Z1819,Z1819⟩,⟨(R u116 (R (R Z2717 u100 100) u115 115) 116),Z6884,(R u116 (R (R Z2717 u100 100) u115 115) 116),(R u116 (R (R Z2717 u100 100) u115 115) 116)⟩,⟨Z3829,Z7659,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4142 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 Z1003 116),(R (R Z5031 u78 78) u115 115),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z2052,(R Z5704 u100 100),Z2052,Z2052⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7070,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4582,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5167 u115 115),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u107 Z2241 107),(R Z5845 u115 115),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3447,Z7232,Z3447,Z3447⟩⟩,⟨⟨Z555,(R (R Z4776 u76 76) u86 86),Z555,Z555⟩,⟨(R u1 Z1663 1),(R Z5308 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6773,Z2461,Z2461⟩,⟨Z3670,Z7493,Z3670,Z3670⟩⟩,⟨⟨(R u96 Z794 96),(R Z4885 u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1897,(R (R Z5528 u93 93) u100 100),Z1897,Z1897⟩,⟨Z2825,Z6903,Z2825,Z2825⟩,⟨Z3874,Z7713,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3990 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R Z4911 u78 78),Z877,Z877⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5579 u93 93) u115 115),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2875,Z6941,Z2875,Z2875⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4252 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5062 u86 86),Z1077,Z1077⟩,⟨(R u57 Z2093 57),(R Z5746 u115 115),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3255,Z7096,Z3255,Z3255⟩⟩,⟨⟨Z387,(R Z4700 u115 115),Z387,Z387⟩,⟨Z1384,Z5192,Z1384,Z1384⟩,⟨Z2308,Z6079,Z2308,Z2308⟩,⟨Z3521,Z7299,Z3521,Z3521⟩⟩,⟨⟨Z623,(R (R (R Z4814 u76 76) u93 93) u100 100),Z623,Z623⟩,⟨Z1729,Z5454,Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6813,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3750,Z7546,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4032 u76 76) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z935,(R Z4962 u78 78),Z935,Z935⟩,⟨(R u7 Z1990 7),(R (R Z5667 u100 100) u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2940 57),Z7011,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4376 u93 93) u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u7 Z1148 7),Z5096,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5780 u115 115),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,Z7147,Z3351,Z3351⟩⟩,⟨⟨(R u26 Z452 26),(R (R Z4740 u76 76) u78 78),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u28 (R u26 Z1410 26) 28),(R (R Z5251 u86 86) u100 100),(R u28 (R u26 Z1410 26) 28),(R u28 (R u26 Z1410 26) 28)⟩,⟨Z2403,Z6731,Z2403,Z2403⟩,⟨Z3583,Z7364,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4844 u76 76) u100 100) u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1764 u100 100),Z5484,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2602 116),Z6858,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3787,Z7612,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4092 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z972 28),(R (R Z4999 u78 78) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2024,(R Z5692 u100 100),Z2024,Z2024⟩,⟨Z3018,Z7055,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),(R Z4492 u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1203 u32 32),Z5138,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u107 Z2225 107),Z5827,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3390,Z7181,Z3390,Z3390⟩⟩,⟨⟨(R Z518 u43 43),(R Z4760 u76 76),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u96 Z1585 96),(R Z5276 u86 86),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2435,Z6749,Z2435,Z2435⟩,⟨Z3632,Z7431,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),(R Z4864 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,Z5503,Z1825,Z1825⟩,⟨(R Z2741 u54 54),Z6888,(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3837,Z7666,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4162,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 Z1012 116),(R Z5039 u78 78),(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z2058,Z5711,Z2058,Z2058⟩,⟨(R u116 Z3105 116),Z7075,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4632 u115 115),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5171,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2255,Z5851,Z2255,Z2255⟩,⟨Z3456,Z7244,Z3456,Z3456⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4780 u76 76) u86 86),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u65 Z1689 65),(R Z5421 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6784,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3689,Z7497,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4889 u76 76) u115 115),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,(R Z5538 u93 93),Z1903,Z1903⟩,⟨Z2831,Z6918,Z2831,Z2831⟩,⟨Z3878,Z7722,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4002 u76 76) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R Z4918 u78 78),Z887,Z887⟩,⟨Z1963,(R Z5585 u93 93),Z1963,Z1963⟩,⟨Z2888,Z6954,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4332,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5067 u86 86),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),Z5767,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7110,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),Z4716,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1388 u92 92),(R Z5215 u86 86),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2318 u46 46),Z6431,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3531,Z7303,Z3531,Z3531⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z4819 u76 76) u93 93),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1743,Z5460,Z1743,Z1743⟩,⟨(R u121 Z2550 121),Z6818,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3759,Z7567,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4042 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z942,(R (R (R Z4967 u78 78) u93 93) u100 100),Z942,Z942⟩,⟨(R u7 Z1996 7),(R Z5671 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z7024,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4408 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),Z5101,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5784,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3357,Z7153,Z3357,Z3357⟩⟩,⟨⟨Z462,(R (R Z4745 u76 76) u78 78),Z462,Z462⟩,⟨(R Z1469 u30 30),(R (R Z5255 u86 86) u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2417,Z6735,Z2417,Z2417⟩,⟨Z3593,Z7377,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4848 u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,(R Z5489 u115 115),Z1771,Z1771⟩,⟨(R Z2635 u52 52),Z6864,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3805,Z7620,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4108 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z978 28),(R Z5010 u78 78),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2033,(R Z5696 u100 100),Z2033,Z2033⟩,⟨(R u57 Z3029 57),Z7060,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4508 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u96 Z1213 96),Z5150,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u107 Z2233 107),Z5833,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3425,Z7203,Z3425,Z3425⟩⟩,⟨⟨(R Z540 u76 76),(R Z4764 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1597,(R (R Z5293 u86 86) u115 115),Z1597,Z1597⟩,⟨(R u107 Z2440 107),Z6758,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3645,Z7462,Z3645,Z3645⟩⟩,⟨⟨Z769,(R Z4876 u76 76),Z769,Z769⟩,⟨Z1833,Z5507,Z1833,Z1833⟩,⟨Z2758,Z6893,Z2758,Z2758⟩,⟨Z3859,Z7675,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z161,(R Z4172 u115 115),Z161,Z161⟩,⟨Z1025,(R Z5043 u78 78),Z1025,Z1025⟩,⟨Z2071,Z5715,Z2071,Z2071⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7079,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4654 u115 115),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),Z5176,(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩,⟨Z2259,Z5858,Z2259,Z2259⟩,⟨Z3471,Z7266,Z3471,Z3471⟩⟩,⟨⟨Z564,(R (R Z4799 u76 76) u93 93),Z564,Z564⟩,⟨(R u65 Z1698 65),(R Z5429 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2487,Z6795,Z2487,Z2487⟩,⟨Z3707,Z7506,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z843 65),(R Z4893 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,(R Z5550 u93 93),Z1914,Z1914⟩,⟨Z2849,Z6924,Z2849,Z2849⟩,⟨Z3882,Z7783,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4012 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z912 u86 86) u90 90),(R (R Z4926 u78 78) u86 86),(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5657 u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6976,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,Z4346,Z247,Z247⟩,⟨(R u7 Z1132 7),(R Z5071 u86 86),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5772,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3319,Z7117,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z4729,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1392 u92 92),(R Z5220 u86 86),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2332,Z6611,Z2332,Z2332⟩,⟨Z3547,Z7309,Z3547,Z3547⟩⟩,⟨⟨Z657,(R (R Z4823 u76 76) u93 93),Z657,Z657⟩,⟨Z1756,Z5466,Z1756,Z1756⟩,⟨Z2570,Z6832,Z2570,Z2570⟩,⟨Z3763,Z7582,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4048 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z948,(R (R Z4977 u78 78) u93 93),Z948,Z948⟩,⟨(R u71 Z2012 71),(R Z5683 u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7045,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4469 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1171 71),(R Z5114 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5788,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3375,Z7159,Z3375,Z3375⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4749 u76 76) u78 78),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1566,(R Z5266 u86 86),Z1566,Z1566⟩,⟨(R Z2427 u43 43),Z6740,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3606,Z7385,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4854 u76 76) u115 115),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1789 u43 43),Z5493,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2710 116),Z6871,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨Z3825,Z7637,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4120 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z987 28),(R Z5017 u78 78),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2042,(R (R Z5700 u100 100) u115 115),Z2042,Z2042⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7064,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4548,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1227,Z5155,Z1227,Z1227⟩,⟨(R u107 Z2237 107),(R Z5838 u115 115),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3441,Z7219,Z3441,Z3441⟩⟩,⟨⟨Z551,(R (R Z4769 u76 76) u86 86),Z551,Z551⟩,⟨(R u96 Z1640 96),(R Z5300 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u107 Z2446 107),Z6765,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3653,Z7476,Z3653,Z3653⟩⟩,⟨⟨Z780,(R Z4881 u76 76),Z780,Z780⟩,⟨Z1879,(R (R Z5524 u93 93) u100 100),Z1879,Z1879⟩,⟨(R (R Z2767 u118 118) u125 125),Z6897,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3863,Z7705,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z165,Z4182,Z165,Z165⟩,⟨Z1041,(R (R Z5049 u78 78) u115 115),Z1041,Z1041⟩,⟨(R Z2078 u100 100),Z5732,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3228,Z7086,Z3228,Z3228⟩⟩,⟨⟨(R u71 Z364 71),Z4667,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1347 28),Z5181,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2264 u43 43),(R Z5866 u115 115),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3498,Z7278,Z3498,Z3498⟩⟩,⟨⟨Z599,(R Z4805 u76 76),Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5446 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6801,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3713,Z7515,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z851 65),(R Z4899 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1922,(R Z5565 u93 93),Z1922,Z1922⟩,⟨Z2855,Z6928,Z2855,Z2855⟩,⟨(R (R Z3973 u76 76) u78 78),Z7799,(R (R Z3973 u76 76) u78 78),(R (R Z3973 u76 76) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3980 u76 76),Z7837,(R u1 Z5 1)⟩,⟨Z864,(R (R Z4907 u78 78) u93 93),Z864,Z864⟩,⟨Z1931,(R Z5573 u93 93),Z1931,Z1931⟩,⟨(R Z2872 u115 115),Z6938,(R Z2872 u115 115),(R Z2872 u115 115)⟩⟩,⟨⟨(R Z190 u100 100),(R Z4224 u86 86),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1072 u86 86),(R Z5058 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2083,Z5742,Z2083,Z2083⟩,⟨(R Z3235 u64 64),Z7091,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4688,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1378,Z5189,Z1378,Z1378⟩,⟨Z2280,Z5872,Z2280,Z2280⟩,⟨Z3506,Z7294,Z3506,Z3506⟩⟩,⟨⟨Z615,(R Z4810 u76 76),Z615,Z615⟩,⟨Z1724,(R Z5451 u100 100),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z6810,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3737,Z7539,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4026 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z917,(R Z4955 u78 78),Z917,Z917⟩,⟨(R u7 Z1984 7),(R Z5664 u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7001,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z286,Z4362,Z286,Z286⟩,⟨(R u7 Z1143 7),Z5092,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,Z5777,Z2151,Z2151⟩,⟨Z3328,Z7139,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4736 u76 76) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1403 28),(R (R Z5247 u86 86) u100 100),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6719,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3568,Z7339,Z3568,Z3568⟩⟩,⟨⟨Z705,(R (R Z4841 u76 76) u100 100),Z705,Z705⟩,⟨(R Z1761 u100 100),Z5472,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6850,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3782,Z7605,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4080 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u115 115),(R (R Z4996 u78 78) u100 100),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u71 Z2021 71),(R Z5689 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z7052,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4484 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1186,(R (R Z5133 u100 100) u115 115),Z1186,Z1186⟩,⟨(R u107 Z2222 107),Z5824,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3385,Z7173,Z3385,Z3385⟩⟩,⟨⟨Z514,(R (R Z4756 u76 76) u100 100),Z514,Z514⟩,⟨(R Z1578 u32 32),(R Z5273 u86 86),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u107 Z2432 107),Z6745,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3613,Z7417,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z745 71),(R Z4861 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R Z5500 u115 115),Z1820,Z1820⟩,⟨Z2719,Z6885,Z2719,Z2719⟩,⟨Z3830,Z7660,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4143 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 Z1006 116),(R Z5032 u78 78),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2053,(R Z5705 u100 100),Z2053,Z2053⟩,⟨Z3071,Z7071,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),Z4584,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5168,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2242,(R Z5846 u115 115),Z2242,Z2242⟩,⟨Z3451,Z7233,Z3451,Z3451⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4777 u76 76) u86 86),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u1 Z1666 1),(R Z5310 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6775,Z2463,Z2463⟩,⟨Z3672,Z7494,Z3672,Z3672⟩⟩,⟨⟨(R u96 Z804 96),(R Z4886 u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1899,(R (R Z5530 u93 93) u100 100),Z1899,Z1899⟩,⟨Z2826,Z6905,Z2826,Z2826⟩,⟨Z3875,Z7718,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3992 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z879 26),(R Z4913 u78 78),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5582 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2876 u115 115),Z6942,(R Z2876 u115 115),(R Z2876 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,(R Z5063 u86 86),Z1079,Z1079⟩,⟨(R u57 Z2100 57),Z5750,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3257,Z7101,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z389 1),(R Z4704 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1385,(R (R Z5210 u86 86) u100 100),Z1385,Z1385⟩,⟨Z2310,Z6151,Z2310,Z2310⟩,⟨Z3522,Z7300,Z3522,Z3522⟩⟩,⟨⟨Z625,(R (R Z4815 u76 76) u93 93),Z625,Z625⟩,⟨Z1731,Z5456,Z1731,Z1731⟩,⟨(R u121 Z2538 121),Z6814,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3754,Z7552,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4036 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z938,(R Z4963 u78 78),Z938,Z938⟩,⟨(R u7 Z1992 7),(R Z5668 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2941 57),Z7016,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4380 u93 93),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u7 Z1149 7),(R Z5097 u115 115),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5781 u115 115),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3352,Z7148,Z3352,Z3352⟩⟩,⟨⟨Z453,(R (R Z4741 u76 76) u78 78),Z453,Z453⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5252 u86 86) u100 100),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2404,Z6732,Z2404,Z2404⟩,⟨Z3585,Z7366,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4845 u76 76) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1765,Z5485,Z1765,Z1765⟩,⟨(R (R Z2611 u118 118) u122 122),Z6859,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3789,Z7613,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4096 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R (R Z5000 u78 78) u100 100),Z973,Z973⟩,⟨Z2030,(R (R Z5693 u100 100) u115 115),Z2030,Z2030⟩,⟨(R u57 Z3019 57),Z7056,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4494 u100 100) u115 115),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1204 u32 32),Z5142,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R u107 Z2226 107),(R Z5830 u115 115),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3413,Z7182,Z3413,Z3413⟩⟩,⟨⟨(R Z519 u43 43),(R Z4761 u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u96 Z1586 96),(R Z5286 u86 86),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2437,Z6753,Z2437,Z2437⟩,⟨Z3635,Z7438,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z751 71),(R Z4865 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1827,Z5504,Z1827,Z1827⟩,⟨(R Z2743 u54 54),Z6889,(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨Z3839,Z7667,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4164,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 Z1015 116),(R Z5040 u78 78),(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z2059,(R Z5712 u115 115),Z2059,Z2059⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7076,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4636,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5172,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2256,Z5852,Z2256,Z2256⟩,⟨Z3458,Z7259,Z3458,Z3458⟩⟩,⟨⟨Z561,(R (R Z4781 u76 76) u86 86),Z561,Z561⟩,⟨(R u65 Z1692 65),(R Z5423 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6787,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3690,Z7498,Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),(R Z4890 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,(R Z5544 u93 93),Z1905,Z1905⟩,⟨Z2836,Z6919,Z2836,Z2836⟩,⟨Z3879,Z7770,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4003 u76 76) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z894,(R Z4919 u78 78),Z894,Z894⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5586 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6955,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4340,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5068 u86 86) u115 115),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),Z5768,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7112,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4720,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1389 u92 92),(R Z5216 u86 86),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2319 u46 46),Z6471,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3534,Z7304,Z3534,Z3534⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4820 u76 76) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1744,Z5461,Z1744,Z1744⟩,⟨(R u121 Z2551 121),Z6823,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3760,Z7570,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4043 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,(R (R Z4969 u78 78) u93 93),Z943,Z943⟩,⟨(R u7 Z1997 7),(R Z5680 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z7026,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4412 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5103 u93 93) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5785,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3359,Z7154,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z4746 u76 76) u78 78) u115 115),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1470 u30 30),(R (R Z5256 u86 86) u100 100),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2423 u43 43),Z6736,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3594,Z7380,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z722 7),(R Z4849 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1777,Z5490,Z1777,Z1777⟩,⟨(R u116 Z2703 116),Z6865,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3806,Z7622,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4112 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z981 28),(R Z5013 u78 78),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2036,(R Z5697 u100 100),Z2036,Z2036⟩,⟨(R u57 Z3031 57),Z7061,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4512 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 Z1217 96),Z5151,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2234 107),Z5834,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3427,Z7204,Z3427,Z3427⟩⟩,⟨⟨Z547,(R Z4765 u76 76),Z547,Z547⟩,⟨(R Z1605 u93 93),(R Z5295 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2441,Z6759,Z2441,Z2441⟩,⟨Z3647,Z7468,Z3647,Z3647⟩⟩,⟨⟨Z771,(R Z4877 u76 76),Z771,Z771⟩,⟨Z1836,Z5508,Z1836,Z1836⟩,⟨Z2761,Z6894,Z2761,Z2761⟩,⟨Z3860,Z7677,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z162,Z4176,Z162,Z162⟩,⟨Z1028,(R Z5044 u78 78),Z1028,Z1028⟩,⟨Z2072,Z5716,Z2072,Z2072⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7081,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4656 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,Z5177,Z1341,Z1341⟩,⟨Z2260,Z5860,Z2260,Z2260⟩,⟨Z3472,Z7267,Z3472,Z3472⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4801 u76 76) u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u65 Z1700 65),(R Z5430 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z6798,Z2489,Z2489⟩,⟨Z3708,Z7507,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4895 u76 76) u115 115),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1919,(R Z5560 u93 93),Z1919,Z1919⟩,⟨Z2851,Z6925,Z2851,Z2851⟩,⟨Z3883,Z7784,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4020 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u86 86),(R (R Z4927 u78 78) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5658 u100 100) u115 115),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u116 Z2910 116),Z6978,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z267,Z4354,Z267,Z267⟩,⟨(R u7 Z1135 7),(R Z5072 u86 86),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5773,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3321,Z7120,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z424 65),Z4731,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 (R u26 Z1396 26) 28),(R Z5221 u86 86),(R u28 (R u26 Z1396 26) 28),(R u28 (R u26 Z1396 26) 28)⟩,⟨Z2336,Z6713,Z2336,Z2336⟩,⟨Z3548,Z7314,Z3548,Z3548⟩⟩,⟨⟨Z663,(R (R Z4824 u76 76) u93 93),Z663,Z663⟩,⟨Z1757,(R Z5468 u115 115),Z1757,Z1757⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6833,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3775,Z7584,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4056 u78 78) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z964,(R (R Z4991 u78 78) u100 100),Z964,Z964⟩,⟨(R u71 Z2013 71),(R Z5684 u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),Z7046,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4472 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R Z5127 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2216 107),Z5817,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3376,Z7160,Z3376,Z3376⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4750 u76 76) u78 78),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1568,(R Z5267 u86 86),Z1568,Z1568⟩,⟨(R u107 Z2428 107),Z6741,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3608,Z7387,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z736 71),(R Z4856 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1790 u43 43),(R Z5494 u115 115),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 (R (R Z2713 u100 100) u115 115) 116),Z6873,(R u116 (R (R Z2713 u100 100) u115 115) 116),(R u116 (R (R Z2713 u100 100) u115 115) 116)⟩,⟨Z3826,Z7638,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z87,(R Z4124 u86 86),Z87,Z87⟩,⟨Z997,(R Z5018 u78 78),Z997,Z997⟩,⟨Z2044,(R (R Z5701 u100 100) u115 115),Z2044,Z2044⟩,⟨(R u121 Z3048 121),Z7067,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4560,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u96 Z1228 96),Z5156,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2238 107),Z5840,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3443,Z7221,Z3443,Z3443⟩⟩,⟨⟨(R u28 Z552 28),(R (R (R Z4770 u76 76) u86 86) u93 93),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5301 u86 86),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2451,Z6767,Z2451,Z2451⟩,⟨Z3661,Z7478,Z3661,Z3661⟩⟩,⟨⟨(R Z782 u32 32),(R Z4882 u76 76),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1893,(R (R Z5525 u93 93) u100 100),Z1893,Z1893⟩,⟨(R (R Z2769 u118 118) u125 125),Z6898,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3866,Z7706,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z166,Z4184,Z166,Z166⟩,⟨Z1046,(R (R Z5050 u78 78) u115 115),Z1046,Z1046⟩,⟨(R Z2079 u100 100),Z5735,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3231,Z7087,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z365 71),Z4668,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u28 Z1349 28),Z5182,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2267 u43 43),(R Z5867 u115 115),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3500,Z7279,Z3500,Z3500⟩⟩,⟨⟨Z602,(R Z4806 u76 76),Z602,Z602⟩,⟨Z1712,(R Z5447 u100 100),Z1712,Z1712⟩,⟨(R (R Z2504 u110 110) u128 128),Z6802,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3715,Z7516,Z3715,Z3715⟩⟩,⟨⟨(R u65 Z853 65),(R Z4901 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,(R Z5566 u93 93),Z1923,Z1923⟩,⟨Z2859,Z6932,Z2859,Z2859⟩,⟨(R (R Z3974 u76 76) u78 78),Z7808,(R (R Z3974 u76 76) u78 78),(R (R Z3974 u76 76) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3982 u76 76) u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z869 26),(R (R Z4909 u78 78) u100 100),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1937,(R Z5575 u93 93),Z1937,Z1937⟩,⟨(R Z2873 u115 115),Z6939,(R Z2873 u115 115),(R Z2873 u115 115)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z4244 u86 86),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z5059 u86 86) u93 93),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2089 57),(R Z5744 u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3237,Z7092,Z3237,Z3237⟩⟩,⟨⟨(R u71 Z370 71),(R Z4696 u115 115),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,Z5190,Z1379,Z1379⟩,⟨(R (R Z2294 u76 76) u100 100),Z6007,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3517,Z7295,Z3517,Z3517⟩⟩,⟨⟨Z620,(R Z4811 u76 76),Z620,Z620⟩,⟨Z1725,(R Z5452 u100 100),Z1725,Z1725⟩,⟨(R u57 Z2512 57),Z6811,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3738,Z7540,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4028 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,(R Z4956 u78 78),Z924,Z924⟩,⟨(R u7 Z1986 7),(R Z5665 u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2938 57),Z7003,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4363,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1145 7),Z5094,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5778,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3335,Z7145,Z3335,Z3335⟩⟩,⟨⟨Z436,(R (R (R Z4737 u76 76) u78 78) u93 93),Z436,Z436⟩,⟨(R u28 (R u26 Z1408 26) 28),(R (R Z5248 u86 86) u100 100),(R u28 (R u26 Z1408 26) 28),(R u28 (R u26 Z1408 26) 28)⟩,⟨(R Z2347 u125 125),Z6720,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3569,Z7347,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4842 u76 76) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1762 u100 100),Z5481,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2589 116),Z6853,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3783,Z7606,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4082 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z970,(R (R (R Z4997 u78 78) u100 100) u115 115),Z970,Z970⟩,⟨(R u71 Z2022 71),(R Z5690 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z7053,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4487 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,(R Z5134 u100 100),Z1194,Z1194⟩,⟨(R u107 Z2223 107),Z5825,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3386,Z7174,Z3386,Z3386⟩⟩,⟨⟨(R Z515 u43 43),(R Z4757 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1579,(R Z5274 u86 86),Z1579,Z1579⟩,⟨(R u107 Z2433 107),Z6747,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3620,Z7420,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z746 71),(R Z4862 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1822,(R Z5501 u115 115),Z1822,Z1822⟩,⟨Z2735,Z6886,Z2735,Z2735⟩,⟨Z3831,Z7661,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4144 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1008,(R Z5036 u78 78),Z1008,Z1008⟩,⟨Z2054,(R Z5706 u100 100),Z2054,Z2054⟩,⟨(R u28 Z3081 28),Z7073,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z338 7),Z4624,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),Z5169,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,Z5848,Z2253,Z2253⟩,⟨Z3452,Z7241,Z3452,Z3452⟩⟩,⟨⟨Z557,(R (R Z4778 u76 76) u86 86),Z557,Z557⟩,⟨(R u1 Z1672 1),(R Z5312 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,Z6776,Z2472,Z2472⟩,⟨Z3675,Z7495,Z3675,Z3675⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4887 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1900,(R (R Z5531 u93 93) u100 100),Z1900,Z1900⟩,⟨Z2827,Z6906,Z2827,Z2827⟩,⟨Z3876,Z7719,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3996 u76 76) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z881 26),(R Z4914 u78 78),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5583 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2877 u115 115),Z6951,(R Z2877 u115 115),(R Z2877 u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1082,(R Z5065 u86 86),Z1082,Z1082⟩,⟨(R u57 Z2102 57),Z5751,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7106,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4708 u115 115),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1386,(R Z5211 u86 86),Z1386,Z1386⟩,⟨Z2313,Z6271,Z2313,Z2313⟩,⟨Z3524,Z7301,Z3524,Z3524⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4816 u76 76) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1734,Z5457,Z1734,Z1734⟩,⟨(R u121 Z2541 121),Z6815,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,Z7558,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4038 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R Z4964 u78 78),Z940,Z940⟩,⟨(R u7 Z1993 7),(R Z5669 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),Z7022,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4384 u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1158 71),Z5099,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2166,(R Z5782 u115 115),Z2166,Z2166⟩,⟨Z3353,Z7149,Z3353,Z3353⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4743 u76 76) u78 78),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1461,(R (R (R Z5253 u86 86) u100 100) u115 115),Z1461,Z1461⟩,⟨Z2405,Z6733,Z2405,Z2405⟩,⟨Z3586,Z7371,Z3586,Z3586⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4846 u76 76) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1766,Z5486,Z1766,Z1766⟩,⟨Z2632,Z6862,Z2632,Z2632⟩,⟨Z3801,Z7618,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4100 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z975 28),(R Z5005 u78 78),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2031,(R Z5694 u100 100),Z2031,Z2031⟩,⟨(R u57 Z3020 57),Z7057,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4500 u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1205,Z5146,Z1205,Z1205⟩,⟨(R u107 Z2228 107),(R Z5831 u115 115),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3422,Z7184,Z3422,Z3422⟩⟩,⟨⟨(R u107 Z535 107),(R Z4762 u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u96 Z1588 96),(R Z5290 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u107 Z2438 107),Z6756,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3642,Z7455,Z3642,Z3642⟩⟩,⟨⟨Z758,(R Z4866 u76 76),Z758,Z758⟩,⟨Z1829,Z5505,Z1829,Z1829⟩,⟨(R Z2744 u54 54),Z6890,(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3854,Z7673,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z158,Z4168,Z158,Z158⟩,⟨(R Z1017 u92 92),(R Z5041 u78 78),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2064,Z5713,Z2064,Z2064⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7077,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4640,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 (R u26 Z1290 26) 28),(R Z5173 u115 115),(R u28 (R u26 Z1290 26) 28),(R u28 (R u26 Z1290 26) 28)⟩,⟨Z2257,(R Z5855 u115 115),Z2257,Z2257⟩,⟨Z3469,Z7260,Z3469,Z3469⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4782 u76 76) u86 86),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u65 Z1694 65),(R Z5424 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6793,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3691,Z7504,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R Z4891 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1909,(R Z5547 u93 93),Z1909,Z1909⟩,⟨Z2842,Z6920,Z2842,Z2842⟩,⟨Z3880,Z7776,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4004 u76 76) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z906,(R Z4920 u78 78),Z906,Z906⟩,⟨(R Z1972 u110 110),(R Z5653 u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6965,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4342,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5069 u86 86),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R Z5769 u115 115),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z7113,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),Z4724,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1390 u92 92),(R Z5218 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2320 u46 46),Z6511,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3545,Z7307,Z3545,Z3545⟩⟩,⟨⟨Z653,(R (R (R Z4821 u76 76) u93 93) u115 115),Z653,Z653⟩,⟨Z1746,Z5462,Z1746,Z1746⟩,⟨(R Z2556 u115 115),Z6826,(R Z2556 u115 115),(R Z2556 u115 115)⟩,⟨Z3761,Z7572,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z35,(R Z4044 u76 76),Z35,Z35⟩,⟨Z944,(R (R Z4973 u78 78) u93 93),Z944,Z944⟩,⟨(R u71 Z2007 71),(R Z5681 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z7037,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4416 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),(R Z5107 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u122 122),Z5786,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3372,Z7155,Z3372,Z3372⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R (R Z4747 u76 76) u78 78),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1472 u30 30),(R (R Z5257 u86 86) u100 100),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2425,Z6737,Z2425,Z2425⟩,⟨Z3595,Z7383,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),(R Z4852 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1787 u43 43),Z5491,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2705 116),Z6869,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨Z3823,Z7635,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4114 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z982,(R Z5015 u78 78),Z982,Z982⟩,⟨Z2038,(R (R Z5698 u100 100) u115 115),Z2038,Z2038⟩,⟨(R u57 Z3033 57),Z7062,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4532,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u96 Z1225 96),(R Z5152 u115 115),(R u96 Z1225 96),(R u96 Z1225 96)⟩,⟨(R u107 Z2235 107),Z5835,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3428,Z7207,Z3428,Z3428⟩⟩,⟨⟨Z548,(R Z4766 u76 76),Z548,Z548⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5296 u86 86),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2443,Z6760,Z2443,Z2443⟩,⟨Z3649,Z7474,Z3649,Z3649⟩⟩,⟨⟨Z776,(R (R Z4878 u76 76) u115 115),Z776,Z776⟩,⟨(R Z1844 u52 52),(R (R Z5521 u93 93) u100 100),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2764,Z6895,Z2764,Z2764⟩,⟨Z3861,Z7681,Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z163,Z4178,Z163,Z163⟩,⟨Z1032,(R Z5045 u78 78),Z1032,Z1032⟩,⟨Z2076,Z5726,Z2076,Z2076⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),Z7083,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),Z4660,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u28 Z1343 28),(R Z5178 u115 115),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2261,Z5862,Z2261,Z2261⟩,⟨Z3473,Z7272,Z3473,Z3473⟩⟩,⟨⟨(R u28 Z566 28),(R Z4802 u76 76),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u65 Z1701 65),(R Z5443 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2498,Z6799,Z2498,Z2498⟩,⟨Z3710,Z7508,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4896 u76 76) u115 115),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1920,(R Z5562 u93 93),Z1920,Z1920⟩,⟨Z2853,Z6926,Z2853,Z2853⟩,⟨Z3885,Z7786,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4021 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z914 u90 90),(R (R Z4931 u78 78) u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5659 u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u116 Z2911 116),Z6986,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z268,Z4356,Z268,Z268⟩,⟨(R u7 Z1137 7),(R Z5088 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z5774 u115 115),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z7122,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z427 65),Z4732,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R u26 Z1397 26) 28),(R (R (R Z5223 u86 86) u93 93) u100 100),(R u28 (R u26 Z1397 26) 28),(R u28 (R u26 Z1397 26) 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6715,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3550,Z7316,Z3550,Z3550⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4825 u76 76) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1758,Z5469,Z1758,Z1758⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6834,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3776,Z7587,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4064 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u115 115),(R (R Z4992 u78 78) u100 100),(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u71 Z2016 71),(R Z5685 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),Z7047,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4473 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R Z5128 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2217 107),(R Z5818 u115 115),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3378,Z7163,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4751 u76 76) u86 86),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R Z1574 u32 32),(R Z5270 u86 86),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2429,Z6742,Z2429,Z2429⟩,⟨Z3609,Z7398,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z739 71),(R Z4857 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1791 u43 43),Z5496,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 (R (R Z2715 u100 100) u115 115) 116),Z6874,(R u116 (R (R Z2715 u100 100) u115 115) 116),(R u116 (R (R Z2715 u100 100) u115 115) 116)⟩,⟨Z3827,Z7639,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4130,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 Z1000 116),(R Z5019 u78 78),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2047,(R Z5702 u100 100),Z2047,Z2047⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7068,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z334,Z4568,Z334,Z334⟩,⟨(R Z1231 u86 86),Z5165,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u107 Z2239 107),Z5841,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3445,Z7222,Z3445,Z3445⟩⟩,⟨⟨Z553,(R (R (R Z4772 u76 76) u86 86) u100 100),Z553,Z553⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z5302 u86 86),(R (R u96 (R Z1657 u92 92) 96) u128 128),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩,⟨Z2454,Z6768,Z2454,Z2454⟩,⟨Z3663,Z7480,Z3663,Z3663⟩⟩,⟨⟨(R Z783 u32 32),(R Z4883 u76 76),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1894,(R (R Z5526 u93 93) u100 100),Z1894,Z1894⟩,⟨(R (R Z2770 u118 118) u125 125),Z6900,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3868,Z7707,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z179,Z4188,Z179,Z179⟩,⟨Z1047,(R Z5052 u78 78),Z1047,Z1047⟩,⟨Z2080,Z5736,Z2080,Z2080⟩,⟨(R Z3232 u64 64),Z7088,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4672,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1352,(R Z5185 u115 115),Z1352,Z1352⟩,⟨(R u107 Z2269 107),(R Z5868 u115 115),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3501,Z7284,Z3501,Z3501⟩⟩,⟨⟨Z605,(R Z4807 u76 76),Z605,Z605⟩,⟨Z1717,(R Z5448 u100 100),Z1717,Z1717⟩,⟨(R Z2505 u128 128),Z6803,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3727,Z7517,Z3727,Z3727⟩⟩,⟨⟨(R u65 Z854 65),(R Z4903 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1924,(R Z5570 u93 93),Z1924,Z1924⟩,⟨Z2860,Z6933,Z2860,Z2860⟩,⟨(R (R Z3975 u76 76) u78 78),Z7819,(R (R Z3975 u76 76) u78 78),(R (R Z3975 u76 76) u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3984 u76 76) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z875 26),(R Z4910 u78 78),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5576 u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2874 u115 115),Z6940,(R Z2874 u115 115),(R Z2874 u115 115)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z4248 u86 86),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z5061 u86 86) u100 100),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u57 Z2091 57),(R Z5745 u115 115),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3254,Z7094,Z3254,Z3254⟩⟩,⟨⟨Z386,(R Z4698 u115 115),Z386,Z386⟩,⟨Z1381,Z5191,Z1381,Z1381⟩,⟨Z2295,Z6031,Z2295,Z2295⟩,⟨Z3519,Z7298,Z3519,Z3519⟩⟩,⟨⟨Z621,(R Z4812 u76 76),Z621,Z621⟩,⟨Z1726,(R Z5453 u100 100),Z1726,Z1726⟩,⟨(R u57 Z2518 57),Z6812,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3739,Z7541,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4030 u76 76) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z4959 u78 78),Z926,Z926⟩,⟨(R u7 Z1987 7),(R Z5666 u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2939 57),Z7010,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4364,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1146 7),Z5095,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5779 u115 115),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,Z7146,Z3337,Z3337⟩⟩,⟨⟨Z440,(R (R (R Z4739 u76 76) u78 78) u100 100),Z440,Z440⟩,⟨(R u28 (R u26 Z1409 26) 28),(R (R Z5250 u86 86) u100 100),(R u28 (R u26 Z1409 26) 28),(R u28 (R u26 Z1409 26) 28)⟩,⟨Z2401,Z6725,Z2401,Z2401⟩,⟨Z3570,Z7349,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4843 u76 76) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1763,(R Z5483 u115 115),Z1763,Z1763⟩,⟨(R u116 Z2590 116),Z6856,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3784,Z7607,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4084 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z971,(R (R Z4998 u78 78) u100 100),Z971,Z971⟩,⟨(R u71 Z2023 71),(R Z5691 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7054,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4488 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,(R Z5136 u100 100),Z1195,Z1195⟩,⟨(R u107 Z2224 107),Z5826,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3388,Z7176,Z3388,Z3388⟩⟩,⟨⟨(R Z517 u43 43),(R Z4758 u76 76),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u96 Z1584 96),(R Z5275 u86 86),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u107 Z2434 107),Z6748,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3627,Z7428,Z3627,Z3627⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4863 u76 76) u115 115),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1823,(R Z5502 u115 115),Z1823,Z1823⟩,⟨(R Z2740 u54 54),Z6887,(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3833,Z7662,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4152,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 Z1009 116),(R (R Z5037 u78 78) u115 115),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z2055,(R Z5707 u100 100),Z2055,Z2055⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7074,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4628,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z5170,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2254,Z5850,Z2254,Z2254⟩,⟨Z3454,Z7242,Z3454,Z3454⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4779 u76 76) u86 86) u115 115),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1680,(R (R Z5419 u93 93) u100 100),Z1680,Z1680⟩,⟨(R (R Z2475 u46 46) u64 64),Z6779,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3677,Z7496,Z3677,Z3677⟩⟩,⟨⟨Z811,(R Z4888 u76 76),Z811,Z811⟩,⟨Z1902,(R Z5536 u93 93),Z1902,Z1902⟩,⟨Z2830,Z6911,Z2830,Z2830⟩,⟨Z3877,Z7720,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4001 u76 76) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z882 26),(R Z4915 u78 78),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1951,(R Z5584 u93 93),Z1951,Z1951⟩,⟨Z2878,Z6953,Z2878,Z2878⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4330,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5066 u86 86),Z1088,Z1088⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5764,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7107,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4712,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1387,(R Z5212 u86 86),Z1387,Z1387⟩,⟨(R Z2316 u46 46),Z6327,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3527,Z7302,Z3527,Z3527⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z4818 u76 76) u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1735,(R Z5459 u115 115),Z1735,Z1735⟩,⟨(R u121 Z2542 121),Z6817,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3758,Z7560,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4041 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,(R Z4965 u78 78),Z941,Z941⟩,⟨(R u7 Z1995 7),(R Z5670 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z7023,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4396 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),Z5100,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2177,Z5783,Z2177,Z2177⟩,⟨Z3355,Z7152,Z3355,Z3355⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4744 u76 76) u78 78),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1464,(R (R Z5254 u86 86) u100 100),Z1464,Z1464⟩,⟨Z2415,Z6734,Z2415,Z2415⟩,⟨Z3589,Z7374,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4847 u76 76) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1768,Z5488,Z1768,Z1768⟩,⟨(R Z2634 u52 52),Z6863,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3803,Z7619,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4104 u78 78) u115 115),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z976,(R Z5006 u78 78),Z976,Z976⟩,⟨Z2032,(R Z5695 u100 100),Z2032,Z2032⟩,⟨(R u57 Z3022 57),Z7059,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4506 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u32 32),Z5149,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u107 Z2232 107),Z5832,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3424,Z7196,Z3424,Z3424⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4763 u76 76) u115 115),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u96 Z1589 96),(R Z5292 u86 86),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u107 Z2439 107),Z6757,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3644,Z7458,Z3644,Z3644⟩⟩,⟨⟨Z762,(R Z4867 u76 76),Z762,Z762⟩,⟨Z1831,Z5506,Z1831,Z1831⟩,⟨Z2757,Z6892,Z2757,Z2757⟩,⟨Z3858,Z7674,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z159,(R Z4170 u115 115),Z159,Z159⟩,⟨Z1023,(R (R Z5042 u78 78) u115 115),Z1023,Z1023⟩,⟨Z2070,Z5714,Z2070,Z2070⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7078,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),Z4644,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 (R u26 Z1302 26) 28),Z5175,(R u28 (R u26 Z1302 26) 28),(R u28 (R u26 Z1302 26) 28)⟩,⟨Z2258,(R Z5856 u115 115),Z2258,Z2258⟩,⟨Z3470,Z7265,Z3470,Z3470⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4783 u76 76) u86 86),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u65 Z1695 65),(R Z5428 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2485,Z6794,Z2485,Z2485⟩,⟨Z3696,Z7505,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z840 65),(R Z4892 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1911,(R Z5549 u93 93),Z1911,Z1911⟩,⟨Z2848,Z6923,Z2848,Z2848⟩,⟨Z3881,Z7782,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4010 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R (R Z4925 u78 78) u86 86) u100 100),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1973 u118 118),(R Z5655 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6973,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4344,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z5070 u86 86),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5771,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3318,Z7114,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),Z4728,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1391 u92 92),(R Z5219 u86 86),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2321,Z6579,Z2321,Z2321⟩,⟨Z3546,Z7308,Z3546,Z3546⟩⟩,⟨⟨Z654,(R (R Z4822 u76 76) u93 93),Z654,Z654⟩,⟨Z1755,Z5463,Z1755,Z1755⟩,⟨Z2560,Z6831,Z2560,Z2560⟩,⟨Z3762,Z7581,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4046 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,(R (R Z4975 u78 78) u93 93),Z945,Z945⟩,⟨(R u71 Z2010 71),(R (R Z5682 u100 100) u115 115),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),Z7038,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4420 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1169 71),(R Z5113 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5787,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3373,Z7158,Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z4748 u76 76) u78 78),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1553,(R (R Z5263 u86 86) u115 115),Z1553,Z1553⟩,⟨(R Z2426 u43 43),Z6739,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3596,Z7384,Z3596,Z3596⟩⟩,⟨⟨(R u7 Z725 7),(R Z4853 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨(R u116 Z2707 116),Z6870,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨Z3824,Z7636,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4116 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z984 28),(R (R Z5016 u78 78) u115 115),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2041,(R (R Z5699 u100 100) u115 115),Z2041,Z2041⟩,⟨(R u121 Z3045 121),Z7063,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4536 u115 115),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1226 96),Z5154,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u107 Z2236 107),Z5837,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3433,Z7209,Z3433,Z3433⟩⟩,⟨⟨(R u28 Z549 28),(R Z4767 u76 76),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5297 u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u107 Z2444 107),Z6764,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3651,Z7475,Z3651,Z3651⟩⟩,⟨⟨(R Z779 u32 32),(R Z4880 u76 76),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1871,(R (R Z5522 u93 93) u100 100),Z1871,Z1871⟩,⟨(R (R Z2766 u118 118) u125 125),Z6896,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3862,Z7699,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z164,Z4180,Z164,Z164⟩,⟨Z1038,(R Z5046 u78 78),Z1038,Z1038⟩,⟨(R Z2077 u100 100),Z5730,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3211,Z7084,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z363 71),Z4665,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1346 28),Z5179,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2262,(R Z5864 u115 115),Z2262,Z2262⟩,⟨Z3489,Z7273,Z3489,Z3489⟩⟩,⟨⟨Z568,(R Z4803 u76 76),Z568,Z568⟩,⟨(R u65 Z1703 65),(R Z5444 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6800,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3712,Z7514,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4897 u76 76) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1921,(R Z5564 u93 93),Z1921,Z1921⟩,⟨Z2854,Z6927,Z2854,Z2854⟩,⟨(R Z3927 u100 100),Z7798,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4022 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4952 u78 78) u93 93),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1977,(R Z5660 u100 100),Z1977,Z1977⟩,⟨Z2914,Z6987,Z2914,Z2914⟩⟩,⟨⟨Z269,Z4358,Z269,Z269⟩,⟨(R u7 Z1139 7),(R Z5090 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z5775,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z7123,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4733 u76 76) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R u26 Z1398 26) 28),(R (R Z5224 u86 86) u93 93),(R u28 (R u26 Z1398 26) 28),(R u28 (R u26 Z1398 26) 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6716,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3563,Z7326,Z3563,Z3563⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4838 u76 76) u100 100),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1759 u100 100),Z5470,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6835,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3778,Z7599,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4074 u78 78) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z967 u115 115),(R (R Z4994 u78 78) u100 100),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨(R u71 Z2018 71),(R Z5687 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),Z7048,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4474 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5130 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2219 107),Z5821,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3382,Z7164,Z3382,Z3382⟩⟩,⟨⟨Z493,(R Z4753 u76 76),Z493,Z493⟩,⟨(R Z1576 u32 32),(R Z5271 u86 86),(R Z1576 u32 32),(R Z1576 u32 32)⟩,⟨Z2430,Z6743,Z2430,Z2430⟩,⟨Z3610,Z7400,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z740 71),(R Z4858 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1814 u100 100) u115 115),Z5497,(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨(R u116 (R (R Z2716 u100 100) u115 115) 116),Z6875,(R u116 (R (R Z2716 u100 100) u115 115) 116),(R u116 (R (R Z2716 u100 100) u115 115) 116)⟩,⟨Z3828,Z7654,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4136 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1002,(R Z5020 u78 78),Z1002,Z1002⟩,⟨Z2049,(R Z5703 u100 100),Z2049,Z2049⟩,⟨(R u121 Z3057 121),Z7069,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4572 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5166,Z1235,Z1235⟩,⟨(R u107 Z2240 107),Z5842,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3446,Z7227,Z3446,Z3446⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4774 u76 76) u86 86),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1659,(R (R Z5305 u86 86) u115 115),Z1659,Z1659⟩,⟨Z2459,Z6770,Z2459,Z2459⟩,⟨Z3665,Z7490,Z3665,Z3665⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4884 u76 76) u115 115),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1895,(R (R (R Z5527 u93 93) u100 100) u115 115),Z1895,Z1895⟩,⟨(R Z2771 u125 125),Z6901,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3873,Z7712,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4205 u86 86) u100 100),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1049,(R Z5054 u78 78),Z1049,Z1049⟩,⟨(R Z2081 u100 100),(R Z5738 u115 115),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z3233 u64 64),Z7089,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4685,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,(R Z5186 u115 115),Z1358,Z1358⟩,⟨(R u107 Z2271 107),Z5869,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3503,Z7286,Z3503,Z3503⟩⟩,⟨⟨Z609,(R (R Z4808 u76 76) u115 115),Z609,Z609⟩,⟨Z1718,(R (R Z5449 u100 100) u115 115),Z1718,Z1718⟩,⟨(R (R Z2506 u110 110) u128 128),Z6806,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3729,Z7518,Z3729,Z3729⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4904 u78 78) u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1925,(R Z5571 u93 93),Z1925,Z1925⟩,⟨Z2865,Z6934,Z2865,Z2865⟩,⟨(R (R Z3976 u76 76) u78 78),Z7820,(R (R Z3976 u76 76) u78 78),(R (R Z3976 u76 76) u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32015 ok32015)
