import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def s11044 : Store4 := (node (node (node (node (node (lf 155653) (lf 112713499443340) (lf 3490145) (lf 8191102041038283653128)) (node (lf 1695879) (lf 122060489179290) (lf 136353670029396) (lf 1695879)) (node (lf 4228112411) (lf 130857656139946) (lf 1144034162321113178) (lf 4228112411)) (node (lf 16040583343) (lf 17114783927) (lf 1144040761404145766) (lf 16040583343))) (node (node (lf 7158066364012550996100) (lf 15101206733) (lf 3457393) (lf 8191093040436098662420)) (node (lf 7674638256168252833928) (lf 1144036915530023070) (lf 136354743804004) (lf 7674638256168252833928)) (node (lf 1008894837821472912) (lf 69826572574823) (lf 131953610063900) (lf 1008894837821472912)) (node (lf 34638576050203) (lf 3195139) (lf 1117015866581188684) (lf 34638576050203))) (node (node (lf 188423) (lf 1531272257522515988) (lf 3383707) (lf 188423)) (node (lf 117108257235077) (lf 7181492323) (lf 139648178307100) (lf 117108257235077)) (node (lf 15302172834) (lf 9372026984762366017710) (lf 136353132675116) (lf 15302172834)) (node (lf 13624729795) (lf 3457325) (lf 136355548889174) (lf 13624729795))) (node (node (lf 1663115) (lf 189121973370964) (lf 16644243595) (lf 1663115)) (node (lf 972865490711134344) (lf 61029808136231) (lf 125354526933050) (lf 972865490711134344)) (node (lf 95668988559498) (lf 679987) (lf 136353133543500) (lf 95668988559498)) (node (lf 1035941177349128326) (lf 3490125) (lf 1144050660095803492) (lf 1035941177349128326)))) (node (node (node (lf 1106053) (lf 14966989007) (lf 3424613) (lf 8781316788803793485836)) (node (lf 7600842271574581133446) (lf 69825498701915) (lf 126452897726550) (lf 7600842271574581133446)) (node (lf 10671579287) (lf 7315742821) (lf 1080989265095950436) (lf 10671579287)) (node (lf 16174686353) (lf 1007723) (lf 136353669611578) (lf 16174686353))) (node (node (lf 4630618117) (lf 15101206673) (lf 3252619) (lf 6051252716781923729434)) (node (lf 10403094675) (lf 1585320401457315872) (lf 136355146457194) (lf 10403094675)) (node (lf 11476983971) (lf 132507192090855) (lf 136354475016220) (lf 11476983971)) (node (lf 1564735) (lf 3227913) (lf 136353669627988) (lf 1564735))) (node (node (lf 1237127) (lf 118761551708308) (lf 10201653259) (lf 1237127)) (node (lf 116558232961156) (lf 15772475619) (lf 125354526933036) (lf 116558232961156)) (node (lf 100617059360931) (lf 62129856716849) (lf 136354475016236) (lf 100617059360931)) (node (lf 11953940561512599404548) (lf 3473717) (lf 1117021365078933594) (lf 11953940561512599404548))) (node (node (lf 112159850864778) (lf 14564368537) (lf 16644137004) (lf 112159850864778)) (node (lf 85231410240267290920763402) (lf 16040911015) (lf 1035944472729141332) (lf 85231410240267290920763402)) (node (lf 11068532857727317475340) (lf 2023603) (lf 136353670414420) (lf 11068532857727317475340)) (node (lf 1777873) (lf 3490133) (lf 1117024664687607914) (lf 1777873)))) (node (node (node (lf 1597573) (lf 16040714443) (lf 3359079) (lf 6051207677487115059220)) (node (lf 5436088337) (lf 123710025195679) (lf 139647037456470) (lf 5436088337)) (node (lf 1318945) (lf 7584194637) (lf 136355549216880) (lf 1318945)) (node (lf 12282388627) (lf 2089087) (lf 136354743484474) (lf 12282388627))) (node (node (lf 10000343173) (lf 6107619411) (lf 3375485) (lf 6494001601647080685604)) (node (lf 12013756563) (lf 123709957996704) (lf 139654620831870) (lf 12013756563)) (node (lf 15235113123) (lf 140203907735759) (lf 136355548889116) (lf 15235113123)) (node (lf 17114325175) (lf 3260687) (lf 1117021364676280404) (lf 17114325175))) (node (node (lf 10268844169) (lf 52232775721031) (lf 116558434197588) (lf 10268844169)) (node (lf 711652314142883974) (lf 1876069) (lf 12215058490) (lf 711652314142883974)) (node (lf 319497) (lf 16175194289) (lf 136354877718572) (lf 319497)) (node (lf 14295867589) (lf 3309887) (lf 1117019166458298464) (lf 14295867589))) (node (node (lf 1302673) (lf 136904298930329) (lf 139650191646846) (lf 1302673)) (node (lf 18143888236565) (lf 2040039) (lf 119856968712278) (lf 18143888236565)) (node (lf 7449600047) (lf 135255098540210) (lf 136354073067610) (lf 7449600047)) (node (lf 1663051) (lf 3424599) (lf 6051198663690790535176) (lf 1663051)))) (node (node (node (lf 1335435) (lf 62128917192783) (lf 3457387) (lf 8781370836397368541204)) (node (lf 14026940557) (lf 1144037465621479630) (lf 136354475335776) (lf 14026940557)) (node (lf 10805780625) (lf 7315497005) (lf 12214517788) (lf 10805780625)) (node (lf 1107989974220161190) (lf 140204243271902) (lf 136355548889146) (lf 1107989974220161190))) (node (node (lf 13221666949) (lf 1744981) (lf 3473789) (lf 8781650069469870669862)) (node (lf 1946329093) (lf 6913040483) (lf 125354526933020) (lf 1946329093)) (node (lf 6778363941) (lf 140203773485231) (lf 126456051843116) (lf 6778363941)) (node (lf 12819243169) (lf 3490077) (lf 136354475016278) (lf 12819243169))) (node (node (lf 221195) (lf 103367511432038939215151126) (lf 125354527252580) (lf 221195)) (node (lf 88520954912905) (lf 1603340847750348836) (lf 126456052252774) (lf 88520954912905)) (node (lf 1333091880531165192) (lf 1007699) (lf 139654620758060) (lf 1333091880531165192)) (node (lf 117111747289221) (lf 3195205) (lf 1117019166726733924) (lf 117111747289221))) (node (node (lf 1433739) (lf 12765696389844703002650) (lf 1053954472319729740) (lf 1433739)) (node (lf 1279039888305635348) (lf 136355549855972) (lf 139648178307158) (lf 1279039888305635348)) (node (lf 11745452199) (lf 7986798679) (lf 1080989267109216356) (lf 11745452199)) (node (lf 8634004080183119200394) (lf 3440987) (lf 6125057697579801018376) (lf 8634004080183119200394))))) (node (node (node (node (lf 548869) (lf 114362968211596) (lf 3514795) (lf 8191246156226359771144)) (node (lf 1433759) (lf 120410617757850) (lf 136353669611531) (lf 1433759)) (node (lf 4228112407) (lf 130857655943338) (lf 1026943870544150624) (lf 4228112407)) (node (lf 1450033) (lf 16577781943) (lf 136355146809450) (lf 1450033))) (node (node (lf 872488965) (lf 16174948557) (lf 3482023) (lf 8191237155624174780436)) (node (lf 1543675923) (lf 53332690018337) (lf 136354877988966) (lf 1543675923)) (node (lf 2886000675) (lf 62129856897071) (lf 16644489244) (lf 2886000675)) (node (lf 11585104751532957909034) (lf 3326211) (lf 1117018065604477004) (lf 11585104751532957909034))) (node (node (lf 319495) (lf 1531270608053633044) (lf 3408255) (lf 319495)) (node (lf 83572884127876) (lf 6913024067) (lf 116558433779756) (lf 83572884127876)) (node (lf 125355399856260) (lf 8855513644349823500462) (lf 136353669611564) (lf 125355399856260)) (node (lf 1613893) (lf 3522861) (lf 139654620758102) (lf 1613893))) (node (node (lf 42334217805837) (lf 15101272277) (lf 139648178380926) (lf 42334217805837)) (node (lf 972865490711117960) (lf 13208400242012121219142) (lf 16644243514) (lf 972865490711117960)) (node (lf 1053937981793255562) (lf 13651140118577370775602) (lf 1144026467752984652) (lf 1053937981793255562)) (node (lf 1777863) (lf 3391829) (lf 1117021365884239974) (lf 1777863)))) (node (node (node (lf 1138821) (lf 16040730831) (lf 3457381) (lf 6051225687487578062860)) (node (lf 5435957261) (lf 69825498701911) (lf 131950455947350) (lf 5435957261)) (node (lf 14966579355) (lf 7315742797) (lf 136354743910500) (lf 14966579355)) (node (lf 131953275027600) (lf 1007707) (lf 16643702842) (lf 131953275027600))) (node (node (lf 4630683653) (lf 8855446076609906966672) (lf 3449251) (lf 8191093043734633545754)) (node (lf 10403111059) (lf 1585320401457250336) (lf 136355549077616) (lf 10403111059)) (node (lf 12013854883) (lf 140203907735787) (lf 136354743484444) (lf 12013854883)) (node (lf 1432179320012783646) (lf 3260681) (lf 1117015867118059604) (lf 1432179320012783646))) (node (node (lf 1368199) (lf 972894631594852500) (lf 16644136967) (lf 1368199)) (node (lf 116558434312324) (lf 15772442819) (lf 131951596797996) (lf 116558434312324)) (node (lf 1035923583015338118) (lf 1657386792662171728) (lf 1053967664244621356) (lf 1035923583015338118)) (node (lf 14295802051) (lf 3522869) (lf 1117024663613866074) (lf 14295802051))) (node (node (lf 112159649513604) (lf 136903762026649) (lf 12214919254) (lf 112159649513604)) (node (lf 86871821664394) (lf 1892581) (lf 1080980469002928212) (lf 86871821664394)) (node (lf 11068532859376786243596) (lf 1859795) (lf 1144030865799495764) (lf 11068532859376786243596)) (node (lf 1712265) (lf 3539285) (lf 1144050660498456682) (lf 1712265)))) (node (node (node (lf 1204359) (lf 14966972615) (lf 3408231) (lf 6051225691885624573972)) (node (lf 9731940489) (lf 140202833862815) (lf 136354072682586) (lf 9731940489)) (node (lf 1297054836638056464) (lf 7584194605) (lf 139654620971134) (lf 1297054836638056464)) (node (lf 417813) (lf 14093884496544902529118) (lf 1144039658134208570) (lf 417813))) (node (node (lf 10000375941) (lf 14698586323) (lf 3391869) (lf 8191120070829955956772)) (node (lf 1220629) (lf 1013431976446263456) (lf 139654620758027) (lf 1220629)) (node (lf 8338730055520019054755) (lf 140203907735727) (lf 139654620758044) (lf 8338730055520019054755)) (node (lf 140200551833759) (lf 3211543) (lf 1117024663211212884) (lf 140200551833759))) (node (node (lf 684626317392527492) (lf 48934106488855) (lf 10201653334) (lf 684626317392527492)) (node (lf 84122774184073) (lf 1603340847750594628) (lf 116560447602772) (lf 84122774184073)) (node (lf 401445) (lf 132507124760752) (lf 1080992560946429996) (lf 401445)) (node (lf 15369609413) (lf 3350935) (lf 1117021365481586784) (lf 15369609413))) (node (node (lf 1433745) (lf 16711884953) (lf 16644104250) (lf 1433745)) (node (lf 18143888236557) (lf 1974501) (lf 123155503644758) (lf 18143888236557)) (node (lf 11879702699) (lf 2023543) (lf 136354475720800) (lf 11879702699)) (node (lf 120410416455883) (lf 3490135) (lf 6124985639985762959368) (lf 120410416455883)))) (node (node (node (lf 1335443) (lf 62128917192781) (lf 3285391) (lf 6493992585651732906004)) (node (lf 10805715081) (lf 1008928926708908190) (lf 136354475368544) (lf 10805715081)) (node (lf 123705863905425) (lf 1957999) (lf 123157516910620) (lf 123705863905425)) (node (lf 1107989974220161174) (lf 140204243271870) (lf 139654620758074) (lf 1107989974220161174))) (node (node (lf 7231862348606289805445) (lf 46734814781461) (lf 3506557) (lf 8191327255104513048646)) (node (lf 5704491029) (lf 7181475939) (lf 126454038577180) (lf 5704491029)) (node (lf 827429) (lf 140203773452495) (lf 131953610063916) (lf 827429)) (node (lf 1450145) (lf 3277089) (lf 136354743484502) (lf 1450145))) (node (node (lf 1155211) (lf 103367511432038389123694614) (lf 126454038847590) (lf 1155211)) (node (lf 720660063086346376) (lf 125909249589412) (lf 131953610391664) (lf 720660063086346376)) (node (lf 1400875) (lf 1007667) (lf 131953610063930) (lf 1400875)) (node (lf 56630687883331) (lf 3162439) (lf 8855491123045232099428) (lf 56630687883331))) (node (node (lf 1695883) (lf 122610245066955) (lf 1080976070084001868) (lf 1695883)) (node (lf 1279039888305586188) (lf 109412288176133265261609002) (lf 1008926173499752538) (lf 1279039888305586188)) (node (lf 16040452267) (lf 17114800375) (lf 136354744156260) (lf 16040452267)) (node (lf 44535388872717) (lf 3490139) (lf 6493992579054663139336) (lf 44535388872717))))) (node (node (node (node (lf 548883) (lf 5436465223) (lf 3375461) (lf 8191327221019652587528)) (node (lf 1695903) (lf 1826911) (lf 136353670062164) (lf 1695903)) (node (lf 10805829783) (lf 129207784521898) (lf 136354475475040) (lf 10805829783)) (node (lf 7583703085) (lf 16712122584) (lf 136355549462640) (lf 7583703085))) (node (node (lf 1409359877) (lf 14027432081) (lf 3506545) (lf 8191048005539336503318)) (node (lf 1812111379) (lf 53332287299617) (lf 136354878021734) (lf 1812111379)) (node (lf 11208532131) (lf 69826572574799) (lf 139650191573020) (lf 11208532131)) (node (lf 11585104751532957909018) (lf 3482023) (lf 1117021364139409484) (lf 11585104751532957909018))) (node (node (lf 581639) (lf 1531272257522401300) (lf 3441023) (lf 581639)) (node (lf 116558434312338) (lf 6913024035) (lf 10201251884) (lf 116558434312338)) (node (lf 15302172804) (lf 9372026984762097385646) (lf 16643702828) (lf 15302172804)) (node (lf 55531042086981) (lf 3375413) (lf 1117015867520712794) (lf 55531042086981))) (node (node (lf 81000833945388945089052676) (lf 123709622493337) (lf 16644104220) (lf 81000833945388945089052676)) (node (lf 1269787) (lf 13208400242012121219110) (lf 136353133297740) (lf 1269787)) (node (lf 128654538793098) (lf 2023651) (lf 1026937275487649876) (lf 128654538793098)) (node (lf 1712325) (lf 3424597) (lf 1117024664419172454) (lf 1712325)))) (node (node (node (lf 1204357) (lf 13893198023) (lf 3506533) (lf 6051252709085342334988)) (node (lf 2214731785) (lf 69825498701903) (lf 16644104278) (lf 2214731785)) (node (lf 12819095703) (lf 7315742765) (lf 136354878128230) (lf 12819095703)) (node (lf 483379) (lf 1007675) (lf 1144034160575987770) (lf 483379))) (node (node (lf 4630814725) (lf 5839167571) (lf 3187075) (lf 8191327230915257237530)) (node (lf 12013723795) (lf 123709958062288) (lf 136355549110384) (lf 12013723795)) (node (lf 15235080355) (lf 132507192090831) (lf 136354877718556) (lf 15235080355)) (node (lf 12819292335) (lf 3244301) (lf 1117018066141347924) (lf 12819292335))) (node (node (lf 1630343) (lf 117112082825364) (lf 16644104203) (lf 1630343)) (node (lf 1252017190627065862) (lf 15772442787) (lf 16644243500) (lf 1252017190627065862)) (node (lf 319525) (lf 1657386792662171696) (lf 1080989262411497516) (lf 319525)) (node (lf 15369543875) (lf 3359035) (lf 1144050659424714842) (lf 15369543875))) (node (node (lf 81605370723245044590002182) (lf 16711950553) (lf 123157517230176) (lf 81605370723245044590002182)) (node (lf 119857371897994) (lf 16712081639) (lf 136353670168660) (lf 119857371897994)) (node (lf 3154468903) (lf 1859763) (lf 16644489302) (lf 3154468903)) (node (lf 1777801) (lf 3359063) (lf 1144050660901109872) (lf 1777801)))) (node (node (node (lf 1335431) (lf 16040845519) (lf 3424615) (lf 8781343814799604269076)) (node (lf 10805715085) (lf 140202699612367) (lf 136354072715354) (lf 10805715085)) (node (lf 10805829785) (lf 7315693645) (lf 16643358748) (lf 10805829785)) (node (lf 169328146415636) (lf 14093884496544902529086) (lf 136355146186810) (lf 169328146415636))) (node (node (lf 11074117765) (lf 14295916739) (lf 3416479) (lf 8191246172719034187814)) (node (lf 1946329107) (lf 123709555343520) (lf 139654620864638) (lf 1946329107)) (node (lf 1351717) (lf 140203773485287) (lf 116560447045676) (lf 1351717)) (node (lf 1564849) (lf 3277079) (lf 1144050659022061652) (lf 1564849))) (node (node (lf 1138699) (lf 52232641372183) (lf 123155503964256) (lf 1138699)) (node (lf 88520954929289) (lf 1603340847750594596) (lf 12215058518) (lf 88520954929289)) (node (lf 303113) (lf 974947) (lf 136355146186796) (lf 303113)) (node (lf 15369674949) (lf 3547567) (lf 1117024664016519264) (lf 15369674949))) (node (node (lf 1695889) (lf 1117015867454554264) (lf 16644137018) (lf 1695889)) (node (lf 15944730714125) (lf 2040037) (lf 125354526933078) (lf 15944730714125)) (node (lf 11879702695) (lf 8523800679) (lf 1144037462869262432) (lf 11879702695)) (node (lf 129207314784459) (lf 3277145) (lf 8191020976244990836744) (lf 129207314784459)))) (node (node (node (lf 1597587) (lf 14027448525) (lf 3408241) (lf 7305649324896429572116)) (node (lf 11879587985) (lf 1144037465621479582) (lf 1144037459715145824) (lf 11879587985)) (node (lf 15100813465) (lf 62129856929895) (lf 125356540198940) (lf 15100813465)) (node (lf 1107986125593821334) (lf 140204243140798) (lf 136353132757068) (lf 1107986125593821334))) (node (node (lf 1105927) (lf 48933972254741) (lf 3539325) (lf 8781650092559614853200)) (node (lf 5704425477) (lf 6778806339) (lf 131951596797980) (lf 5704425477)) (node (lf 6778363941) (lf 140203773452463) (lf 16644489260) (lf 6778363941)) (node (lf 12752126112) (lf 3227943) (lf 136354877718614) (lf 12752126112))) (node (node (lf 1269899) (lf 1777753) (lf 131951596986480) (lf 1269899)) (node (lf 972865490711134356) (lf 1892455) (lf 16644489368) (lf 972865490711134356)) (node (lf 58827831877675) (lf 811091) (lf 16644489274) (lf 58827831877675)) (node (lf 12027664488512300269574) (lf 3260743) (lf 1117021365750022244) (lf 12027664488512300269574))) (node (node (lf 1302663) (lf 122060489244874) (lf 136353133158476) (lf 1302663)) (node (lf 2214846487) (lf 109412288176133265261412394) (lf 1026940572009267290) (lf 2214846487)) (node (lf 12819226791) (lf 16712130791) (lf 1144039661892517988) (lf 12819226791)) (node (lf 12249124497688531337228) (lf 3318163) (lf 8191093033839028895752) (lf 12249124497688531337228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7449747535) (lf 3391845) (lf 6051198665889813790732)) (node (lf 1695919) (lf 53332690034775) (lf 119855827861590) (lf 1695919)) (node (lf 14966595743) (lf 7584194667) (lf 1144037460855996512) (lf 14966595743)) (node (lf 16174686383) (lf 1040507) (lf 136353132675130) (lf 16174686383))) (node (node (lf 4630585349) (lf 16175079633) (lf 3359091) (lf 8191102048734865047574)) (node (lf 10134659219) (lf 1585320401457315920) (lf 1080992562758418538) (lf 10134659219)) (node (lf 11476967587) (lf 69826438324327) (lf 136353132675100) (lf 11476967587)) (node (lf 11585104749883086422042) (lf 3178761) (lf 1117024662674341964) (lf 11585104749883086422042))) (node (node (lf 1122439) (lf 118761551708356) (lf 3506559) (lf 1122439)) (node (lf 954846693886673028) (lf 15772459235) (lf 123155503644716) (lf 954846693886673028)) (node (lf 10847144907794593103878) (lf 9372022478413690945710) (lf 136354072313900) (lf 10847144907794593103878)) (node (lf 11953868503918561476612) (lf 3424565) (lf 1117018066544001114) (lf 11953868503918561476612))) (node (node (lf 79174300680324) (lf 16711885013) (lf 16644136988) (lf 79174300680324)) (node (lf 50031738724379) (lf 15504007335) (lf 1026937273474383956) (lf 50031738724379)) (node (lf 11068532859376786292772) (lf 2023635) (lf 1035944474742407252) (lf 11068532859376786292772)) (node (lf 1777861) (lf 3473749) (lf 1144050660230021222) (lf 1777861)))) (node (node (node (lf 1335429) (lf 14966972619) (lf 3539301) (lf 7969732107153134878732)) (node (lf 5435957257) (lf 69825364451415) (lf 16644137046) (lf 5435957257)) (node (lf 14966579351) (lf 7584194661) (lf 136355146563690) (lf 14966579351)) (node (lf 12282388643) (lf 25502367852) (lf 136354475016250) (lf 12282388643))) (node (node (lf 9463472261) (lf 6107603027) (lf 3219847) (lf 8191093047033168429088)) (node (lf 14161207443) (lf 123709958062240) (lf 139654620758023) (lf 14161207443)) (node (lf 12013887651) (lf 132507192090799) (lf 136355146186780) (lf 12013887651)) (node (lf 12819292319) (lf 3162383) (lf 1117019165652992084) (lf 12819292319))) (node (node (lf 1188959098322862084) (lf 118761551593620) (lf 12215058567) (lf 1188959098322862084)) (node (lf 10256777031044682629126) (lf 8634112179769926238370) (lf 139648178307116) (lf 10256777031044682629126)) (node (lf 401447) (lf 1657386792527724592) (lf 136354743484460) (lf 401447)) (node (lf 117111747289283) (lf 3391803) (lf 1117018066946654304) (lf 117111747289283))) (node (node (lf 1187979) (lf 15101272217) (lf 16644489351) (lf 1187979)) (node (lf 981871590588432522) (lf 1974503) (lf 1144030863786229844) (lf 981871590588432522)) (node (lf 4228243499) (lf 1728691) (lf 139650191573078) (lf 4228243499)) (node (lf 972891882010476680) (lf 3408215) (lf 738671711003901972) (lf 972891882010476680)))) (node (node (node (lf 1204363) (lf 1712209) (lf 3359083) (lf 6051252713483388846100)) (node (lf 11879456909) (lf 140202699612319) (lf 1144034161180262490) (lf 11879456909)) (node (lf 15100813471) (lf 7315693613) (lf 112162400469020) (lf 15100813471)) (node (lf 855784546461073558) (lf 14093884496544902398014) (lf 1144042956669141050) (lf 855784546461073558))) (node (node (lf 13221601413) (lf 14295916691) (lf 3441021) (lf 8191327237512327004198)) (node (lf 5704425491) (lf 1859683) (lf 12215058460) (lf 5704425491)) (node (lf 368677) (lf 140203773485263) (lf 125356540198956) (lf 368677)) (node (lf 1564833) (lf 3293467) (lf 136354072313942) (lf 1564833))) (node (node (lf 106507) (lf 103367511432038939215151174) (lf 125354527219812) (lf 106507)) (node (lf 119307817394327) (lf 13134568224772871192612) (lf 125356540624996) (lf 119307817394327)) (node (lf 401417) (lf 1007715) (lf 136355548889132) (lf 401417)) (node (lf 15369543813) (lf 3178821) (lf 1144050659827368032) (lf 15369543813))) (node (node (lf 1302667) (lf 12765696389844703002698) (lf 1026932874555457612) (lf 1302667)) (node (lf 18143888187405) (lf 2040049) (lf 16644243542) (lf 18143888187405)) (node (lf 16040468655) (lf 8523800663) (lf 1035953270835429476) (lf 16040468655)) (node (lf 129207314768067) (lf 3359067) (lf 8191029983444245594120) (lf 129207314768067)))) (node (node (node (lf 1597603) (lf 15101206735) (lf 3441009) (lf 7674584206371291693076)) (node (lf 14027202705) (lf 1144037465621381278) (lf 136354743771236) (lf 14027202705)) (node (lf 15100813457) (lf 69826572574827) (lf 126456051843100) (lf 15100813457)) (node (lf 1107989974220062870) (lf 3162371) (lf 1117012568046256204) (lf 1107989974220062870))) (node (node (lf 73735) (lf 1531272257522516036) (lf 3359103) (lf 73735)) (node (lf 117108257235091) (lf 6778806307) (lf 16644243484) (lf 117108257235091)) (node (lf 11074289796) (lf 9372026984762366017742) (lf 16643473452) (lf 11074289796)) (node (lf 13624713411) (lf 3408169) (lf 136355146186838) (lf 13624713411))) (node (node (lf 1400971) (lf 53332287348821) (lf 16644243591) (lf 1400971)) (node (lf 972861642219094152) (lf 61029808365639) (lf 139650191786110) (lf 972861642219094152)) (node (lf 129204361715875) (lf 811059) (lf 139650191573050) (lf 129204361715875)) (node (lf 12027736546106338197510) (lf 3342663) (lf 1117024664284954724) (lf 12027736546106338197510))) (node (node (lf 1433735) (lf 122060489244826) (lf 136353669611527) (lf 1433735)) (node (lf 4228128799) (lf 130857656139978) (lf 136354072821850) (lf 4228128799)) (node (lf 16040452263) (lf 16712130743) (lf 136354878373990) (lf 16040452263)) (node (lf 114362968260804) (lf 3408225) (lf 6494001586253917896712) (lf 114362968260804))))))
set_option maxRecDepth 524288 in
private def p11044 : Prog := (q (q (ReplayFast.packedGroup 6 0xc5416940db80fa004c07540c786420b8a03fc2bb06120b52016c2b905a500962008649055202cc08880da802b08e41338239002a004c0048273018d005611c825d0096011c012827305ee0bd4178845308a2116c22e8457045a0ae4187824107ce102c33382d3005a01fc00a85f2804b08e41be802504e601fe0a8845108aa08e403f8449011e097401e82f705ea0bc4080845308ba115c22d83a7045a055410c82b906f2199c202840d07da1044200825905ca0aa419180fd021d0df611c808100fa012c023827305ea005430083ab053d0056040807d008e002400a844f029a033414f837c84730f7411c4261845a08fa11cc2390096011c30281510c6d08e61ee807f009a012c02480470026002416e80df019208e41fa86010c6a189c047820504c10fd60238009002a0bd40a8814d06fb050c2fe42dd8cc2113a130c25304c20fd4001407f85ba0134024804707ba01fc30285f70c06094c330846a80ff0b741c282dd07ba0dec1be8049009a020403f804b05ee0d140a886370c6a189c31c825309121244190848a87bb020403e838506f60a7a16ec3dd010201fc03e868105ba0bdc0f48273068a117414f8463064218f2340c27305e2116a1eec27307570334227428185720c3c1b140cd809601240d880a480070eac1ee8003019905b61c0839a808705b402140e581ca07c4140467f897202ec273467d85760b4a33dc38103620e7211dc35d04760b5a0ebc1f50401051e1448146839b07340eb80208cf3099421c4037806e01aa135c26b0709065e10d81968cef09b41c2467584420ad2339c3e9047d0f2620583c88c0f185c07986068ce30aec16a466f80c2017433743eb87960faa337c233050511e6214840b05a50f1e1e381dc88ef018402f830706220c3c23c81a308ed0d46030805f06a119b614482788cd70e942144669884608fa098c40707aa0d5c16a412982f204a40a5412f825e04c41b8439586ea0e52333c30f0cc505160a280cc8ccb09bc157466385720b52324c22d04be0902323c2e508221012065c22d01950f9620084468197097c105824107ca1112054c0a901d50316065800d018911060e8824e887f08cc096443d8466091a21dc429074a0d3a21cc233049110d608e82b4886708cc126442f83aa093a216c263048d10ae120842387d210da20dc1f504f910561dc843687f308bc1fc83e504810f7e119827c86670ccc04443c7883210a21d8c263055902c605880ea827f003409f43a985920bfa0a2c14502010ace08480ab01d5040e13782b280cb040c0324399859a0f7a1b4c10d01a107ee198839880af0f1c0ca4023804607ec08083a900ad0d461958302865b05dc1a8818a85fb01241d842fb865a02220c0c10d009206020d1c2c70609067e0c681a281b307ec02b409b8ca60b5a018c09b01b200c40294197886e100415340a7814e0342052c19706d2067a02cc0a500b109de1c3843e814703f405140cf81fa033a0efc38905f907761c482fa828f0e2c13b4045808a077a066c04503b9010e021814680cb0104066405780ae01921c9c3870725068e1c681a284f30e2c13c41a7871a069a0d2c38d03490e561c38394881310ac20a43f188560fc2201c42b08110f5621a8432821f10b4087439f885a0e7a1e5c3d507950f0e1ea83c28803100c20043fb88060fea1f9c40307e50fa620183e887c3100c1f043b988060ee220cc4230831102e211840a882f110420b4411888210421fac41b07e90eee20d83ba874310bc1d043d9885e0f621c7c43d071d10de21d838e886710cc1c7443188620e3a214c439071d0e8e21b838e800f0e8c00343a18742001a1cfc39f000d109e1c5842684170e1c105406b80b601aa0fcc06103f1052e025814a82c3017c0b0416380be058a0b2c05f02c90ff602f864680d3016c03440d180920342075c05d01d506060c0809287bf0b2c01043c188460f02033c05b00cd078602681e08147028c06643b1820a0222036c3b100d90f4e13782b487a3089c15a4145828a0e9a1dbc05f02e602221d7c09d0241025e04b804f809605d4044403f84120a82001c03f0006013a067c03f019d043e1d7806c820300fc0274027807e009c02740e98092043c06840598202016407441ab87a60f7a074c1ab01d20f441fe83b687530ea41d6442784620a1c13c43cf886a0f3a1f1c3f30806111a1cbc43507c5082e1bb828b072d024e1058088805f024c01743bd88520ef21d4c42907510f3622083cc86c70d8c1c78649084d10fe1cb8421871e192421f43db8c7e1012017c05b005e019a029c04700a5051621683da81db017407641418282003c0a243a5874a108200fc011003e04fa077c05d01dd084e10982a0825b0744123412b825604b41b840f981ce03e232fc38f0556197c219466186fe0e1232fc43507fd19461c38396878f0e3c32883c687cb10ac1f243f788820fda1f6c44107d919761678370831310ac1e341878312061c04442cf8036007416741c7838e001c1eb842d073d196e0fa81fe8cb301d40428120876b106c1da4657861e195616c8653871e1024328c42b086d193e083829a8c9b0dec1c2429d82ee0d1214cc29d010a0a62325c277071e0fdc324c4410861191e0948160880f10d4203464582ce190e1c783c1084610e2320c21f0452022231fc441087d08de11a82370041) (q (ReplayFast.packedGroup 6 0x63c075849685ab0b541e480c6840b08142f283270bd1081618f83210bc5075e2f385ed063a17aa0cec0630c8605aa0bec30505fe05ec1a240c7831a065204cc0e9018d019e0cd819d02fa0b22000c205000100d61638099013e075c093803500cd025625d80bb09d101a604a806886570e341ea432986560cfa07cc41501f10c9622485d685fb086c1a542fb865e0bea07ec1c501f9040e08d810285d30884101416986ce0dbc0cd40f5831a0c2409e81a702ba05a407a8194847f0c6c00a4163845a071411f409983ea0c12033c06700e6026432d816285c30e2c30a421988920e4a108c219068a084418242db81ae0342021c3bd00850b26095814a813f0b1c16d4093813e05dc049409d813a0bf2057c2e9093902b605680ae85770e54277428d823a06f2079c0bb01e509f613183d084f3098c21741fd80c607f2135c6070c25094e306862901ea185a106c23104f108060e98200834701e4037818a81570a0c055827c80bf017c03081a2820304a40808300840f0c242fb41e5857613e428341a7831a05740d341dd85920c020e0c13900fd04360cc819d021a0dc406841a5836206620b8c233049204be141823904f904b6019806a82270cd419f410f809606c40b681bd02320cc201cc039048d03fe19483a881df0d9c27940df84320d0c10a839c81b7079415a40cd825e0582055c10b01d5022e055808a812308340e081e0810306fc1eb407d83ea0a0a026c325051a0e4a025c115007b06bc0de402586820f6c3334015858e0c02004c009002a03342374015802617cc004401387560026009848d001209cc2294013810201f414f802508aa012c0248013002a12c423780a5033a06a41b7820b08e6110c06d83cf04fe013423280e70925004e009800908aa09cc24c401380261152004c4550092011c00480df0027117c24f8014801311b40048025096209ac231400980260024064803d08d60054246803d08d60054040807d053e1154009849308ca03bc23880ff04a6024431640ff80921894048c0e708e500f6119808100fa0a7c01e406d81ce109a026c18d034900f606d827e804f08b412b402586f611f422a812d06f612c424c808100fa0a7c240848d03ba013402580270c6e18ec01e802508bd00f61b9839305c211bc1c184a2804f1154096837b09621264040807d053e123424081dd089a0dcc023803d0026002413a81e7004a19441c9802707fe0e5c32480bb08c9009e0b882a70552081c04880ff00da043c1dd83a7022602ec06485f5004e188a012c049008e110c223839700490dee22a837b002911ae22a849105160a24243437b86f611aa24fc4630516114a096c12d06f611f61c0846e825b0d9c22a804b0092163400a84b108de02940d4849f08fa04b4134845e893f0dcc13b8311062a12ac179849e8b1b1264235c37f08d51266258828b091911c6145804d0096011c30181510c6911ae235828b08e109c6134827086cb0db41b2819c88db004c00480c884c30e5c1304455893211b422a83b584e61982138c1d508790776240825f093105d61ba8174828b0c240ee40cf870e1632002c3870b2d000e1bf82708003000c1da80cf000a00040a2433384ca0922198c33106650d8613283608403016c0308200892f17f414144498892125c2e24597871a0e242cb458d87160e342c645fd80c217f20b9c209053d05960b98164821305cc0b0408b82120342014c029011504fe00d813e8bfb06fc0104369833a0da40cc45b780e217f2280c31b060105be171860880b305bc02c445d82fa052a0d0c45d050501660d0805889f713ec2ac4371833a02be057837089f717ac0ae859a893b05fc0a54497851616da248c49d092e0a1c24844f386de066215dc2bb09f60a3c27944f98a020a1c27c462786fe18660c881988c2b08bc2a9460986ea16f2302c26f07a1154e2a9843084b30ddc12c83928c0309b433a45fd80ea0a82138c27107091086210834087a708841e943e38166092212cc3e304b1153605981c3049d13c618b83090aa90d7e18f839307b619c2183c35f060e0c34184854c85770a2414584f083bb0aec0ee45f78712194c33e45f384e61932212c425054d176e0c2834c8b7307c40ff455387ee09e2212c4010849152e190834c8983074c0ff448b87aa110c1c94489870e0e242f543d7841e07e21cfc39f07ae072223cc22f0cd9059e0c2816683e708240f981fe88bb083c14f445b81a2029222bc07505351146228830d060e155a228c5e906261552227c13d0ca90d7e1af8313061e152a1afc5db062e154a0c4c18906be0652224c28f051216e21b1c6730819064e0c98362884704f41fe441185160e4a1b0c11d055d090e206840f07960fa40ca8361048503ce30a861901e61822122c42304890ff61c482bb06120fd632982d485cb053417243ed87d210321f3c2b9061e11e21eec37506420e4a1cac0bb09810df629880bb0b650d06190839485cf02ec29740d9822206f2063c37b0739023e1ba80c68007023c00140a3861e0d02045c08b01b1008e045802280830104051410185ce04020bcc17907f905a609e8168868304ec16a433f836205b2191c41d0699048e1b7819c8087048c02142e386f20ddc2f342d3846609fa11cc10b0151086619f8087068105d615c86670642191a080c36506d604ac0ba814a81fb) (ReplayFast.packedGroup 6 0xa4c14e8109012e03441b2830081970dfc148836906da020a046c08d012b021c149829d036a0404112408d811a058c041c37f0106063c0bc836881070a440b0808304a102360c8837f00360a4408683650566189c0d781a9040e198413381a1019e0934065808d012a108415d40cb83220dfc08683650566198413380c501950a460a5845d05b9032e16881410c4e081c0d481af0342032c14c81e5027a188203fc50f00fe12fa141c48905a20a1c0ba42658a8e0dec28a85590a7e0a3c2a24251835a0892127c0c709c5093616882e8847702b416780d0837f0cfc0d88215037d0896313845a8117022c0d0421d85b6066a103c37f06d60dbc08641f5861e078203fc13d00fd073e0e7834083c30de419081e0832708b40c9804683e708ec1ab835906c60b5a0f0c28b03ed06962ce85a10b0e149c036859e830f0b4410382b1021505f61348172829f0e1c0ba410f830e01c60d882150cf6193c14d814f067e19ec0878071065905d609e815e8257063c1c0812b034905ce09e810b0a9a057a085c317089d01f60fa865b043a05f41b5807d0836042c0b9407580ea08940f0402585760234012809481a7091c069824e828700640058142811f104c221808e82bf0e8c0c483f4829f0a4c0de4139862e04e20a4c0e708f1051e0a7817481eb07d411981d107be01f408581f280ff03d403f413383e2051a01cc38705fd007615c840308120b94331400984ca08cc3378679087a05c4148801d050600e4126800903f205240af8132811f0f74128808e848306340ca401d84660072072c30d01c906ee0c2819c820f06ec0834229830a0d2a050c22900a2028211fc47708f5083e13181f880cf0dac03341bf81be05dc16e41038346062c120810282e305c421c843d037e083a082c105014907ee0c7814a807f09941b0823502e200fa074c61901d20292094c12901dd05e60bc814903f5036e0f380da820f0d4c15a8107023e08fa161c43d0541045608a8119058505b60d4816c834b0e040d242c380be09fa038c07108ad05160a2807e84ff0ce419b8088827304e41fa41f980d60ad2097c2c30a820c442ab4085825e07e41eb8085015209fa192c3250bb90c662de85af04be174217dc381033603a41ce42b1871a0e242ca42078aaa081c2a742af856207a415742c386320c4c2d341ff858607fa174c2e905f5072e11181ca850f0a1c2ab830f0a9d0ba6174830f09910c962c8815d0a9d0b4e28683210a2509162d882d30b1108ee21482450cd2102c11d41f7870e122a065c4cf0986131c06584c4803b00740fb80aa83c307840f743058bd20ff42ef430382de08620b0c16103f506860d0827e85ff0e342c942fb85d2132a143c313062e177a05fc449064a02fc14385c285d30c4c18b8508810f021c03a818a85bb04840de425586020c0c030816280030954000412180e6020c090415182ae05540a8863085a705742a142cb884a0d3a0bbc17706850b16116838d0855088613782eb03a60b1411082e9012200bc0f742c3812207ba046c37309d500060468000805b0c3c01642a5871a0a92156c389078d09360c8824c841f083c0fc808501520762147c231051e0a9214bc26f0869080e08e83d283970744101402184d2092413481cb0041077e134843c834f047413e419982fe0662033c36d00cd03960ae81a701ca077a14ac11d01c5034e06981228527020c038818a845701cc043822a85070084199426d8252127418041f383e60a7a0d9c38103660a4c1ce4261823a181211cc169059107660ec82d2846b099421a420f846604ba0ecc20f046608e414141cf84c2110a01bc0370492091c0e78020806f08d401b802103b2093a009c013007300e4124426b80d60cbc04442158cf6085419f419d86320672120c2b5055e0a4403541038b6e040a108c33d067602220cac22d0176065412041fb84220c020c3c3810cf607ec14b8187021d024e0d8833f012606f206fc0df0735051620284170289094e094830480130024165402180120082126c009064d08fe00482fa81270024049410f8012043a0e6c009039908de00483b6830f00240c3408980120222035c0090c8100de0048236806701ac01b80330499058e004839881fb03f41f6816281c3056c11f40c38716192a056c0ad01a1004e061824880130024070801305b90386004845e808f08b42154009808e0022024c26d0cc1011e1378049008e0474070401384e609b400941c9829e17ea0bdc2c3052903d6202840f079a0f0c1e580f4819b0bfc182817b019903de135825301ee03c4305411b87660f640e44107856a041c15640a1823602821bdc387071a166a166c5d50b82097c2d942cb85960b340104373817612f20ebc20503ad0dc61b885a30632153a1b8c317062a15021afc4f10a9e0c342ee42e184d21102151c269087d03e611780e7071a0b8421582a301f10d2e10d834e8023007400880c881d713b405d84be816302c432e80ea868b074c01a419587d6065205fc4490b99008605f80c100410d061bb8410820708a408142db820a0b6a04bc05b012d05be1c8816e866b06441b8430986120d7a091c36702450b1611084c0852b0ae4162839e83f70a540fd4331878205aa0cbc311032d0bf618882fc8397072c12342a581ce154a07dc2a501f50cbe08f82b482cf0c4c0b3432786de))) (q (ReplayFast.packedGroup 6 0x1562f584fb0bce0b0415640538b6614c41be83f9029101162eb8387030a0c4c2eb864507aa056c20e85db06360c7c00a85d2807b0a140724029800214aa012c193008e19a421d80b7017a086c0bd4023862619ac2ed401b854e0f941ee4013824a09b2002c2f1000900361ea838f0cd20f0c0114007830a152a002c2f7000a19841398006801303bc13d8252800f06c419f837f037e0ce400680990036052c30c40058cc209cc00382f5000a198412e8001060e099c33f84e7008e13d2003c2f50cc20dfc0008267001202540de803d035a001c0098067004a020a009c0ad06d6022a003c67f000d002633081210119001e27385030972138417480f909f9000600082d100120174005801700b6050c09d846108ea001c08e846701ee02cc06480c70cde0d841e28495050a0fdc073820d091d001e000800908ea118409d800708d2004c1a88044800f0004004849b08ea0e3409d844b00aa12b41878467000e0cfc098815f07ea195c18d841d017602d405c82bd057e0bf40e3400780020024256830f08ea0e34230813b08ce001c098815f07ea195c20e844301660d541ae81c30051011603284a88027126c022806e8013004c029809d0011031609680e2813b06cc08e8093052d016612182d88013004c02982610026012c00082d1050e04ec0298141023a0dec1378009071e0f540af83f50caa01641e180b306fa0ae406e80e3056600bc07b80228013080c08e823506c2087c00482a080970a4c0254065838205742028145079a0c6c0b6819e80a7014c0098001021e01942eb8549070e027418b85290b56030e05d8174813b152418b85d7070e05f2032c10f00ca01be1bd813b00de0c5c03fc5150a7e15142a1818d013901be09d815f07ea0ae417785af017614b2032c10f008b0dec09d8269008a156418b83f505de0ae42f3404582760ff41bd82d1008a0d7c0c385950a5e16fc0af81c3051e02cc21985c8808b04ec1688045009b0dc411181cb05de074401781fe808b057c1fa81310caa02cc15b83550886070c21c824b0892086413b831b03520bbc0948300800f0004214840b07aa110c09d80a302be198c1aa835d057a0afc05d80b9016a16ac23f84830b6a001c1d0804d03560ecc2d4844307de0a2c1058065008a096a014c433017e01bc21980bf086e0fec021807f00520d2c17081a480ff163c15285c48087166c15285cc8053060c10c8277069206a406c865e804710741df818502ce0d3c0b5802900460eb4021815880a7000409d805305a20a1c03f833f063604c420e80590bb616641be80c280b314fc02c80c3871a057a03fc00100fd02c61c3835b0bae170c2da8533013b097c0ca407f82760b44143837b02be0ff421483f507820adc02c837d02ce01fc173824480ff10a41d283c102ce06140ad8501069901662a180bb0a29014e02c80010026014c03f826900e20a8c0b8407f82760ac4168828707fa0a0c09883050166107403f82e10b49016600082d1050e004c029805902260dec0be406f80de166203fc18504520674294406f8a620a942e5405985a20be2029c13b05a20a1c29f838d02be195405981c3086601c413240138002004c09d84cd062e016402980eb00de138a029c0530026089c131810704f9016602c84cc80df0b5415c82ef0a19014e029800100261334075801900dd014e009800102761414266805300df144c194805980fe138a029c317070e006421b842302160fd405983fb0a1e070c1ae82b90866143427f813301fd006618b814e80270004288830f02760b440a08013018a03ac05840138002133402985110032004c04e8513070206cc10a833f0362066413540538002144402984ed00de1334187813b030a04c420e834d06360cfc289838700b2042a029c0010a22006400084cd061e02740298512813b0e1c04e40b18bde057a04ec30f02e5006600c800104ba04ec27684f709c6090425f401984c6000400c827480df0004282851109da133409d830f030a108c0f981310a1e070c0e2841d09ca0d341a7831b042e0cfc32d851305a613fc1d4822f051207c4061401980021444000830f0032014e19f831b099a138c01dc18506560c8a00cc505061e097409d84f70a260e1c1458377032e0c24272850f03a203d427f8231018607a42dc4001876a000400582d1028601bc029807900320bdc178814b034600ea000c37f0cee000200ec30f06ea0c8400e841f069a054c0a3409786f208b41c6818d0501016611e815e80270dbc0c88012800319841398000804b0dfc00d814b0669000617b8000801b0dfc11c80a48003025c04e866103da00340b282d102820dfc0438293019e031409d82f103d2078c0df823b053e016405881a9004a184430b86210be2187c000861c81630dfc0b480b10341016606280ed03ca18bc31586330c4200940788058813b0dfc0908659075e06e404e82930336029417681fa812f0bdc06581bd036206a416881410cc2033c062813b05e207b404b40cf84ce1982065c1210cc20bc4046c1b70119025e012861b02ae17c2006c2f7001902361bf808d02960414112408d8036063c10e403b807605440e485f88077054c0a681550bfd0036178800d067e06c4007849d0c4e0264052400f8036063c17d400d8cc20b4413380c503ce07b40a0808d001e003401d80cb010e) (q (ReplayFast.packedGroup 6 0xbcc2bd40078002004c2b98007001e1574291801b086e0fec0368016800f00040098573000213740058569026e148c00b825f001a0042002c00100360c4c0c281370c8a056c1d1840300460c6c002830100120adc051857a800b008c2c18019000e0012009c0010a46007c00984dd0036080c2b083110a7a10a40318137030a0cc200fc00109ba007c0d38568803f0004179857b0a7a0c5c291801b0185002e000800b00370e34008400b854609c400581df0ac215ec21c81c302760c54059809b03120e8a00cc31d0b05005617b82f105ea09cc13384d109aa134c26c84db012e135a006c001031a06542b4400587fa15ea001c27305ee000c002866105ea15e2001c005001a000c33082b905ee14ec18b813d05aa156a002c2f5000a00640e1800d06420e1c33083e70029006617a864d0cc215f400682b9061e1934330800302760b542af4005801a000c1c283670c9a198400c856f05ea15f415c830f0276028c20683e9000a15d432482470ad5001612385250ad600140e284df0406158a00cc661001a0bd41908387003a00560118536801b0bd400182f10c9a19840068581003215da006c2f10cc214e2001c66100360bdc012801501761464290800d0006146a006c01b05ee198400a80bb0a42146425b8025023a003417a801e801b00343008516802b0094010801b070e198401380150a69009e17a8564804b008417886610ace02ec28f4021870a0d9c1f1401b8c9a0e14059866106ce149405d82490ad5000e145825f0642006c10d81f50005007e05d851c802f00042b64015857204e2009c0010b090046000855c801f00042b8400b84ce09a4005400d838a0ae401680fd080e023a003c2eb000d002e00084dc80130c4c09b802301c21912003c0010afd001605d8058800708b41ba828b04be0d040e7825908861114223839707e210043248257055200ac02081db02350006003800105d6001c00182f30001000e00280070002017c03d807900ee01841a1833f0012000c08e803f0015002600280070002017c03c807b06860cfc006805f001e0804004400f894a123c25684b503c2126a006c3b5000d00060028001076a1282005c0170016032403d8079068e016c02e84b5090a08140798466800f00140038460801311dc11f830b094d001e17a800108b200160028007067e06c433d809d0702003c05780e8800f001c175800c800f00240028261000a002408e800d0096004c00f826f000e00840128087053a062c0278237035a03bc00a82970cca0a8401380110109009e13781eb05290096137811d051a06b40fc402184de01cc08180a0803f001400682210011004e025823506c2082413882a080130034009801f05e603ac2898387099a019409b8008803f001400f827d003e001401081ad035e083a010c1bd0526021c06d82af04c60b0a00fc005023e045c006801f035a02240ea827904c601ac01880a903b20ec410981ee803f045c0ea8279085a029c0b4401380920012006c00500020034178854f0a1604dc101809d0a56168c01c81bb04c2177a006c00500020124285826105f100261c783cb049d001e01780690189001600382f3000e002400280010282153c2e781370b7600342d6825f000214ac0ca818d0b21003600085cf0b76043c2f0828b070e09a4026802904d200042a7843707720f8400682a30466077c21c85a3038602cc03181fd006603ec307400d8002171c11882a50b210026003800500020bcc285400780aa0014000800700e2003400485cf0a92163c2948271026e0e340c685ab0176015a006c287025e0d142284009800e01540d8833f0096001400080090226084408c81bd03060bac158854f026e0c943224009800e0cfc18d8055000a000400680710026007c138804b001216cc2e082cd06fa0b142cc401f8702085433d81b1067e037c0bb817f045606f430c80ef014a035405580d7012202040f740098cf60a1419f831b070206c41638115067209fc0048093037a0b24028812b019a060c30c8091039a07bc1a6825d083a0b2c195821b0b0d004e33d8285067e0e0410a81b103a600d415880df02ee0f540bf81bd07fe029408880d501ae0aac10b81fe801b153c2ef803b0b21001e0028001000e173c2a485d5026e0112003c00500aa001c143812f08a20bac0e9807d058e027c00f813f0026003401085ed06261562010c28708a2027c09a8021059a172c029859880430c4c03f400d84d20b8412380370182034c0778123024e095403a818103fd001e002800100ce0bac000800500aa019c01080070bda12cc2ac84af0b86179c2da8137030a0b8c12f822d01620092003c16f070e10dc21883f30c7e001c2f285b30b820b340c9828b06820b7c0134007870e10a41d2800d0a8a001c2de400d870e07842a885af063204dc116804701760032010c1d503be02fc01085c30a6617341188042804305bc0ea81df017e00f40fb8277058e027c18d81a90026005407781270041019e2a781370bc2177c2dd8185070e0ddc14581e10c8a07dc2ec815b06360c7c0ee85dc80ab0004002850b0a0a019c032805480cf0e0419f81b10cf6003c07482eb09390196288831309990156000850b05d6144c28884f703c2143201ec48908a210c41e6842908320f5422181d700aa05bc1a08393060615142df803d0b15) (ReplayFast.packedGroup 1 0x14001864d00020052001c00100060bc426f84d905ee0bd426d801d09ad0016000853d000200142c28007062e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11044 : (runProg 5 (evenMask 217) (s11044,get4 s11044 0) p11044).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h46 h64 h94 h96 h100 h107 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u90 := (R u26 Z1288 26)
  have u92 := (R u28 Z1394 28)
  have u27 := (R u28 (R u26 (R u20 Z1396 20) 26) 28)
  have u32 := (R u28 (R u26 (R u20 Z1405 20) 26) 28)
  have u12 := (R u28 (R u26 (R u20 Z1408 20) 26) 28)
  have u60 := (R u28 (R u26 (R u20 Z1409 20) 26) 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s11044 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1975 u110 110) u118 118),Z3762,Z6815⟩,⟨(R u71 Z329 71),(R (R Z2345 u110 110) u125 125),(R Z4582 u60 60),(R u71 Z329 71)⟩,⟨(R u7 Z719 7),(R (R Z2767 u118 118) u125 125),(R Z4882 u12 12),(R u7 Z719 7)⟩,⟨(R u71 Z1175 71),(R u121 Z3057 121),(R Z5502 u27 27),(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z34 65),(R u100 Z2067 100),Z3829,Z7092⟩,⟨Z386,(R Z2453 u107 107),(R Z4688 u60 60),Z386⟩,⟨(R Z806 u78 78),Z2830,(R (R Z4963 u27 27) u78 78),(R Z806 u78 78)⟩,⟨Z1461,Z3319,(R Z5736 u60 60),Z1461⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2159 u46 46) u58 58),Z3881,(R u7 (R u1 Z99 1) 7)⟩,⟨Z481,(R u57 Z2518 57),(R (R Z4750 u12 12) u78 78),Z481⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),Z2873,(R (R Z5266 u60 60) u86 86),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R u65 Z1698 65),Z3531,(R (R Z5814 u60 60) u107 107),(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R Z4044 u12 12) u60 60),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z597 u92 92),Z2632,(R (R Z4820 u12 12) u93 93),(R Z597 u92 92)⟩,⟨(R (R Z1070 u86 86) u93 93),(R u57 Z2947 57),(R (R Z5462 u27 27) u60 60),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z1817 u107 107),Z3677,(R Z5862 u60 60),(R Z1817 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u71 Z2012 71),Z3778,Z6900⟩,⟨(R u71 Z333 71),Z2404,(R Z4602 u107 107),(R u71 Z333 71)⟩,⟨(R u71 Z742 71),(R u62 Z2777 62),(R Z4891 u12 12),(R u71 Z742 71)⟩,⟨(R u96 Z1228 96),(R u62 (R u57 Z3129 57) 62),(R (R Z5549 u60 60) u93 93),(R u96 Z1228 96)⟩⟩,⟨⟨(R u1 Z42 1),(R u100 Z2074 100),Z3854,Z7293⟩,⟨(R u65 Z418 65),(R (R Z2477 u46 46) u64 64),(R Z4716 u60 60),(R u65 Z418 65)⟩,⟨(R u65 Z849 65),Z2852,(R (R Z5040 u60 60) u78 78),(R u65 Z849 65)⟩,⟨Z1553,Z3353,(R (R Z5759 u60 60) u107 107),Z1553⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2185 u110 110) u122 122),(R Z3895 u12 12),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z491 u78 78) u90 90),(R u121 Z2544 121),(R (R Z4778 u12 12) u86 86),(R (R Z491 u78 78) u90 90)⟩,⟨Z954,Z2888,(R (R Z5296 u60 60) u86 86),Z954⟩,⟨(R Z1735 u36 36),Z3568,(R Z5833 u60 60),(R Z1735 u36 36)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R u100 Z2283 100),(R (R Z4248 u60 60) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z620,(R u116 Z2646 116),(R Z4863 u12 12),Z620⟩,⟨(R Z1101 u30 30),(R u121 Z2957 121),(R (R Z5471 u27 27) u60 60),(R Z1101 u30 30)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z3713,(R Z5869 u60 60),(R u116 (R u100 Z1861 100) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z2019 71),Z3784,Z7039⟩,⟨(R u7 Z343 7),Z2431,(R Z4618 u107 107),(R u7 Z343 7)⟩,⟨Z758,(R u62 Z2786 62),(R (R Z4901 u12 12) u60 60),Z758⟩,⟨(R u121 Z1277 121),Z3211,(R (R Z5575 u60 60) u93 93),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z2095 57),Z3873,Z7490⟩,⟨(R u65 Z430 65),(R (R Z2504 u110 110) u128 128),(R Z4730 u60 60),(R u65 Z430 65)⟩,⟨(R u65 Z856 65),Z2859,(R (R Z5054 u60 60) u78 78),(R u65 Z856 65)⟩,⟨(R u96 Z1586 96),Z3386,(R Z5784 u60 60),(R u96 Z1586 96)⟩⟩,⟨⟨(R u100 Z185 100),Z2194,(R Z4010 u12 12),(R u100 Z185 100)⟩,⟨(R Z541 u107 107),Z2560,(R (R (R Z4799 u12 12) u27 27) u93 93),(R Z541 u107 107)⟩,⟨(R u28 (R u20 Z978 20) 28),(R u116 Z2911 116),(R (R Z5305 u60 60) u86 86),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u100 Z1749 100),Z3611,(R Z5845 u60 60),(R u100 Z1749 100)⟩⟩,⟨⟨(R u71 Z320 71),Z2287,(R Z4366 u27 27),(R u71 Z320 71)⟩,⟨Z653,(R u116 (R u100 Z2700 100) 116),(R (R Z4868 u12 12) u107 107),Z653⟩,⟨(R u7 Z1149 7),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5486 u27 27) u60 60),(R u7 Z1149 7)⟩,⟨Z1871,Z3719,Z6734,Z1871⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2038,Z3806,Z7081⟩,⟨(R u71 Z364 71),(R Z2448 u107 107),(R Z4666 u60 60),(R u71 Z364 71)⟩,⟨(R u96 Z801 96),(R u62 Z2792 62),(R (R (R Z4957 u27 27) u78 78) u107 107),(R u96 Z801 96)⟩,⟨(R Z1389 u92 92),(R (R Z3258 u125 125) u128 128),(R (R Z5584 u60 60) u93 93),(R Z1389 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),Z2136,Z3877,Z7631⟩,⟨(R u26 Z457 26),(R u57 Z2509 57),(R (R Z4745 u12 12) u78 78),(R u26 Z457 26)⟩,⟨(R u20 Z877 20),Z2866,(R (R Z5217 u27 27) u86 86),(R u20 Z877 20)⟩,⟨(R u96 Z1640 96),Z3456,(R (R Z5800 u60 60) u107 107),(R u96 Z1640 96)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2212,(R Z4028 u12 12),(R u7 (R u1 Z205 1) 7)⟩,⟨Z583,(R (R Z2586 u52 52) u58 58),(R (R Z4808 u12 12) u27 27),Z583⟩,⟨(R (R u20 Z993 20) u52 52),(R u57 Z2943 57),(R (R Z5312 u60 60) u86 86),(R (R u20 Z993 20) u52 52)⟩,⟨Z1756,Z3633,(R Z5855 u60 60),Z1756⟩⟩,⟨⟨(R u71 Z325 71),(R Z2318 u46 46),Z4540,(R u71 Z325 71)⟩,⟨(R (R Z675 u30 30) u46 46),(R u116 (R Z2714 u84 84) 116),(R (R Z4875 u12 12) u107 107),(R (R Z675 u30 30) u46 46)⟩,⟨(R u71 Z1167 71),(R u57 Z3032 57),(R Z5496 u27 27),(R u71 Z1167 71)⟩,⟨Z1920,Z3737,Z6793,Z1920⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1976 u110 110) u118 118),Z3763,Z6866⟩,⟨(R u71 Z330 71),(R (R Z2346 u110 110) u125 125),(R Z4583 u60 60),(R u71 Z330 71)⟩,⟨(R u7 Z722 7),(R (R Z2769 u118 118) u125 125),(R Z4883 u12 12),(R u7 Z722 7)⟩,⟨Z1182,(R u121 Z3059 121),(R (R Z5504 u27 27) u60 60),Z1182⟩⟩,⟨⟨(R u1 Z36 1),(R u100 Z2068 100),Z3830,Z7149⟩,⟨(R u1 Z389 1),Z2461,(R Z4702 u60 60),(R u1 Z389 1)⟩,⟨(R u1 Z823 1),Z2832,(R (R (R Z4964 u27 27) u60 60) u78 78),(R u1 Z823 1)⟩,⟨(R Z1469 u30 30),Z3327,(R Z5741 u60 60),(R Z1469 u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2161 u46 46) u58 58),Z3882,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z487 u78 78) u90 90),(R u57 Z2521 57),(R (R Z4774 u12 12) u86 86),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z914 u84 84) u90 90),Z2874,(R (R Z5275 u60 60) u86 86),(R (R Z914 u84 84) u90 90)⟩,⟨Z1712,Z3534,(R (R Z5816 u60 60) u107 107),Z1712⟩⟩,⟨⟨Z267,(R u100 Z2279 100),(R Z4046 u12 12),Z267⟩,⟨(R Z598 u92 92),(R Z2634 u52 52),(R (R (R Z4824 u12 12) u60 60) u93 93),(R Z598 u92 92)⟩,⟨(R Z1072 u86 86),(R (R u57 Z2948 57) u58 58),(R Z5463 u27 27),(R Z1072 u86 86)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z3708,(R Z5864 u60 60),(R u116 (R u100 Z1852 100) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u71 Z2013 71),Z3780,Z6918⟩,⟨(R u7 Z338 7),Z2407,(R Z4610 u107 107),(R u7 Z338 7)⟩,⟨(R u71 Z746 71),(R u62 Z2780 62),(R (R Z4892 u12 12) u60 60),(R u71 Z746 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5557 u60 60) u93 93) u107 107),(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z44 1),Z2080,Z3861,Z7317⟩,⟨(R u65 Z424 65),(R (R Z2478 u46 46) u64 64),(R Z4722 u60 60),(R u65 Z424 65)⟩,⟨(R u65 Z851 65),Z2853,(R (R Z5045 u60 60) u78 78),(R u65 Z851 65)⟩,⟨(R (R Z1574 u27 27) u32 32),Z3355,(R Z5772 u60 60),(R (R Z1574 u27 27) u32 32)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2186 u122 122),(R Z3966 u60 60),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z492 u78 78) u90 90),(R u121 Z2550 121),(R (R Z4781 u12 12) u86 86),(R (R Z492 u78 78) u90 90)⟩,⟨(R Z966 u84 84),(R (R Z2899 u52 52) u64 64),(R Z5299 u86 86),(R Z966 u84 84)⟩,⟨(R u100 Z1740 100),Z3570,(R Z5835 u60 60),(R u100 Z1740 100)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z2284,(R (R Z4334 u27 27) u107 107),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z646 u78 78) u93 93),(R u116 (R u100 Z2695 100) 116),(R Z4865 u12 12),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1102 u30 30),(R u121 Z2961 121),(R Z5472 u27 27),(R Z1102 u30 30)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z3715,(R Z5871 u60 60),(R u116 (R u100 Z1863 100) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z2021 71),Z3786,Z7054⟩,⟨(R u71 Z361 71),Z2437,(R Z4642 u60 60),(R u71 Z361 71)⟩,⟨(R (R Z779 u12 12) u32 32),(R u62 Z2787 62),(R (R Z4903 u12 12) u60 60),(R (R Z779 u12 12) u32 32)⟩,⟨(R u28 (R u26 Z1291 26) 28),(R Z3232 u64 64),(R Z5576 u93 93),(R u28 (R u26 Z1291 26) 28)⟩⟩,⟨⟨(R u65 Z66 65),(R u121 Z2115 121),Z3874,Z7509⟩,⟨Z440,(R Z2505 u128 128),(R Z4731 u60 60),Z440⟩,⟨Z859,Z2860,(R (R Z5056 u60 60) u78 78),Z859⟩,⟨Z1598,Z3424,(R Z5786 u60 60),Z1598⟩⟩,⟨⟨(R Z188 u84 84),Z2198,(R (R Z4014 u12 12) u107 107),(R Z188 u84 84)⟩,⟨Z574,(R (R Z2581 u52 52) u58 58),(R (R Z4803 u12 12) u27 27),Z574⟩,⟨(R u28 (R u20 Z981 20) 28),(R (R Z2928 u118 118) u128 128),(R Z5307 u86 86),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u100 Z1750 100),Z3613,(R Z5848 u60 60),(R u100 Z1750 100)⟩⟩,⟨⟨(R u71 Z321 71),(R u100 Z2288 100),(R (R Z4414 u60 60) u93 93),(R u71 Z321 71)⟩,⟨Z654,(R u116 (R u100 Z2704 100) 116),(R (R Z4869 u12 12) u107 107),Z654⟩,⟨(R u71 Z1158 71),Z3018,(R (R Z5492 u27 27) u60 60),(R u71 Z1158 71)⟩,⟨Z1899,Z3722,Z6735,Z1899⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2044,Z3823,Z7084⟩,⟨(R u71 Z365 71),(R Z2449 u107 107),(R Z4668 u60 60),(R u71 Z365 71)⟩,⟨Z802,Z2825,(R (R Z4959 u27 27) u78 78),Z802⟩,⟨(R Z1390 u92 92),(R (R Z3259 u125 125) u128 128),(R (R Z5586 u60 60) u93 93),(R Z1390 u92 92)⟩⟩,⟨⟨Z87,Z2145,Z3878,Z7827⟩,⟨(R u26 Z459 26),(R u57 Z2512 57),(R (R Z4746 u12 12) u78 78),(R u26 Z459 26)⟩,⟨(R u26 (R u20 Z879 20) 26),Z2868,(R (R Z5219 u27 27) u86 86),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z3472,(R (R Z5805 u60 60) u107 107),(R u96 (R u94 Z1646 94) 96)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2215,(R Z4030 u12 12),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z593 u92 92),(R (R Z2611 u118 118) u122 122),(R (R Z4810 u12 12) u27 27),(R Z593 u92 92)⟩,⟨Z1023,(R u57 Z2944 57),(R (R Z5428 u27 27) u93 93),Z1023⟩,⟨Z1779,Z3642,Z5857,Z1779⟩⟩,⟨⟨(R u71 Z326 71),Z2332,Z4544,(R u71 Z326 71)⟩,⟨(R (R Z678 u30 30) u46 46),Z2741,(R Z4876 u12 12),(R (R Z678 u30 30) u46 46)⟩,⟨(R u71 Z1171 71),(R u121 Z3045 121),(R (R Z5497 u27 27) u60 60),(R u71 Z1171 71)⟩,⟨Z1937,Z3739,Z6795,Z1937⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u7 Z1984 7),Z3775,Z6878⟩,⟨(R u71 Z331 71),Z2401,(R Z4584 u60 60),(R u71 Z331 71)⟩,⟨(R u71 Z736 71),(R (R Z2770 u118 118) u125 125),(R (R Z4887 u12 12) u60 60),(R u71 Z736 71)⟩,⟨(R u20 Z1195 20),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R Z5506 u27 27) u60 60),(R u20 Z1195 20)⟩⟩,⟨⟨(R u1 Z37 1),(R u100 Z2069 100),Z3831,Z7185⟩,⟨(R u1 Z392 1),Z2472,(R Z4704 u60 60),(R u1 Z392 1)⟩,⟨(R u65 Z840 65),Z2833,(R (R Z4965 u27 27) u78 78),(R u65 Z840 65)⟩,⟨(R Z1470 u30 30),Z3335,(R Z5748 u60 60),(R Z1470 u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z2162 u46 46) u58 58),Z3883,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z489 u78 78) u90 90),(R u57 Z2522 57),(R (R (R Z4775 u12 12) u86 86) u107 107),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),Z2876,(R (R (R Z5283 u60 60) u86 86) u107 107),(R (R (R Z916 u84 84) u86 86) u90 90)⟩,⟨Z1729,Z3563,(R Z5821 u60 60),Z1729⟩⟩,⟨⟨Z269,Z2281,(R (R Z4114 u60 60) u78 78),Z269⟩,⟨Z599,(R Z2635 u52 52),(R (R Z4857 u12 12) u60 60),Z599⟩,⟨(R (R Z1073 u86 86) u93 93),(R u121 Z2955 121),(R Z5467 u27 27),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z3710,(R Z5866 u60 60),(R u116 (R u100 Z1856 100) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u71 Z2016 71),Z3782,Z6932⟩,⟨(R u7 Z339 7),Z2409,(R (R Z4614 u60 60) u107 107),(R u7 Z339 7)⟩,⟨(R u71 Z748 71),(R u62 Z2781 62),(R (R Z4896 u12 12) u60 60),(R u71 Z748 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u62 (R u57 Z3131 57) 62),(R Z5565 u93 93),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z2086 57),Z3866,Z7392⟩,⟨(R u65 Z427 65),(R (R Z2501 u110 110) u128 128),(R Z4724 u60 60),(R u65 Z427 65)⟩,⟨(R u65 Z853 65),Z2854,(R (R Z5049 u60 60) u78 78),(R u65 Z853 65)⟩,⟨(R u96 Z1584 96),Z3375,(R Z5777 u60 60),(R u96 Z1584 96)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2187 u110 110) u122 122),(R Z3967 u60 60),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z514 u12 12) u27 27),(R u121 Z2551 121),(R (R (R Z4782 u12 12) u60 60) u86 86),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 (R u20 Z972 20) 28),(R (R Z2900 u52 52) u64 64),(R Z5300 u86 86),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u100 Z1741 100),Z3589,(R Z5837 u60 60),(R u100 Z1741 100)⟩⟩,⟨⟨(R u7 Z317 7),(R u100 Z2285 100),(R Z4342 u27 27),(R u7 Z317 7)⟩,⟨(R (R Z649 u78 78) u93 93),(R u116 Z2697 116),(R (R Z4866 u12 12) u60 60),(R (R Z649 u78 78) u93 93)⟩,⟨(R u7 Z1141 7),(R u121 Z2962 121),(R (R (R Z5479 u27 27) u60 60) u107 107),(R u7 Z1141 7)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z3716,(R Z5872 u60 60),(R u116 (R u100 Z1864 100) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z2023 71),Z3787,Z7067⟩,⟨(R u71 Z362 71),Z2441,(R Z4644 u60 60),(R u71 Z362 71)⟩,⟨(R u96 Z790 96),(R u62 Z2789 62),(R (R (R Z4935 u60 60) u78 78) u86 86),(R u96 Z790 96)⟩,⟨(R (R (R u26 Z1313 26) u30 30) u58 58),(R Z3233 u64 64),(R (R Z5582 u60 60) u93 93),(R (R (R u26 Z1313 26) u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z2117 121),Z3875,Z7615⟩,⟨(R u26 Z446 26),(R (R Z2506 u110 110) u128 128),(R Z4732 u60 60),(R u26 Z446 26)⟩,⟨Z864,Z2862,(R (R Z5212 u27 27) u86 86),Z864⟩,⟨(R u96 (R u94 Z1634 94) 96),Z3427,(R Z5788 u60 60),(R u96 (R u94 Z1634 94) 96)⟩⟩,⟨⟨Z194,Z2207,(R Z4022 u12 12),Z194⟩,⟨Z577,(R (R Z2582 u52 52) u58 58),(R (R (R Z4804 u12 12) u27 27) u107 107),Z577⟩,⟨(R u28 (R u20 Z984 20) 28),(R u57 Z2939 57),(R (R Z5308 u60 60) u86 86),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u100 Z1752 100),Z3620,(R Z5850 u60 60),(R u100 Z1752 100)⟩⟩,⟨⟨(R u71 Z322 71),(R Z2291 u107 107),(R (R Z4416 u60 60) u93 93),(R u71 Z322 71)⟩,⟨Z657,(R u116 (R u100 Z2706 100) 116),(R (R Z4870 u12 12) u107 107),Z657⟩,⟨(R u71 Z1161 71),(R u57 Z3029 57),(R Z5493 u27 27),(R u71 Z1161 71)⟩,⟨Z1905,Z3729,Z6745,Z1905⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z2057 100),Z3827,Z7088⟩,⟨(R u71 Z368 71),(R Z2450 u107 107),Z4670,(R u71 Z368 71)⟩,⟨(R u96 Z803 96),Z2826,(R (R Z4960 u27 27) u78 78),(R u96 Z803 96)⟩,⟨(R Z1391 u92 92),(R (R Z3260 u125 125) u128 128),(R (R Z5723 u60 60) u107 107),(R Z1391 u92 92)⟩⟩,⟨⟨Z88,Z2151,Z3879,Z7847⟩,⟨(R u26 Z460 26),(R u57 Z2515 57),(R (R Z4748 u12 12) u78 78),(R u26 Z460 26)⟩,⟨(R u26 Z882 26),Z2869,(R (R (R Z5220 u27 27) u60 60) u86 86),(R u26 Z882 26)⟩,⟨(R (R u96 (R Z1657 u92 92) 96) u128 128),Z3501,(R (R Z5809 u60 60) u107 107),(R (R u96 (R Z1657 u92 92) 96) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2242,(R Z4038 u12 12),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z595 u92 92),Z2613,(R (R (R Z4811 u12 12) u27 27) u60 60),(R Z595 u92 92)⟩,⟨Z1032,(R u57 Z2945 57),(R (R (R Z5429 u27 27) u60 60) u93 93),Z1032⟩,⟨(R Z1787 u36 36),Z3647,(R Z5858 u60 60),(R Z1787 u36 36)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z2342 u110 110) u125 125),(R Z4546 u60 60),(R u71 Z327 71)⟩,⟨(R u7 Z710 7),Z2743,(R Z4877 u12 12),(R u7 Z710 7)⟩,⟨(R u71 Z1172 71),(R u121 Z3046 121),(R Z5498 u27 27),(R u71 Z1172 71)⟩,⟨(R Z1950 u46 46),Z3756,Z6803,(R Z1950 u46 46)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u7 Z1987 7),Z3776,Z6887⟩,⟨(R u71 Z332 71),Z2402,(R Z4590 u107 107),(R u71 Z332 71)⟩,⟨(R u71 Z740 71),(R u62 Z2774 62),(R Z4888 u12 12),(R u71 Z740 71)⟩,⟨(R u96 Z1217 96),(R u62 (R u57 Z3125 57) 62),(R (R Z5540 u60 60) u93 93),(R u96 Z1217 96)⟩⟩,⟨⟨(R u1 Z39 1),(R u100 Z2073 100),Z3833,Z7224⟩,⟨(R u65 Z415 65),(R (R Z2475 u46 46) u64 64),Z4712,(R u65 Z415 65)⟩,⟨(R u65 Z843 65),Z2836,(R (R Z5010 u60 60) u78 78),(R u65 Z843 65)⟩,⟨(R Z1472 u30 30),Z3351,(R Z5750 u60 60),(R Z1472 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2183 u110 110) u122 122),Z3885,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z490 u90 90),(R u121 Z2538 121),(R (R Z4777 u12 12) u86 86),(R Z490 u90 90)⟩,⟨(R Z943 u27 27),Z2877,(R (R Z5290 u60 60) u86 86),(R Z943 u27 27)⟩,⟨(R Z1734 u36 36),Z3566,(R Z5826 u60 60),(R Z1734 u36 36)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R u100 Z2282 100),(R (R Z4116 u60 60) u78 78),(R (R Z294 u78 78) u86 86)⟩,⟨Z609,(R u116 Z2643 116),(R Z4862 u12 12),Z609⟩,⟨(R Z1098 u30 30),(R u121 Z2956 121),(R Z5468 u27 27),(R Z1098 u30 30)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z3712,(R Z5868 u60 60),(R u116 (R u100 Z1858 100) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z2018 71),Z3783,Z6955⟩,⟨(R u7 Z341 7),Z2413,(R (R Z4616 u60 60) u107 107),(R u7 Z341 7)⟩,⟨(R u71 Z749 71),(R u62 Z2783 62),(R (R Z4899 u12 12) u60 60),(R u71 Z749 71)⟩,⟨(R u121 Z1276 121),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R Z5570 u60 60) u93 93),(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z2089 57),Z3868,Z7408⟩,⟨(R u65 Z428 65),(R (R Z2503 u110 110) u128 128),(R Z4729 u60 60),(R u65 Z428 65)⟩,⟨(R u65 Z854 65),Z2855,(R (R Z5052 u60 60) u78 78),(R u65 Z854 65)⟩,⟨(R u96 Z1585 96),Z3382,(R Z5781 u60 60),(R u96 Z1585 96)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z2188 u110 110) u122 122),(R (R Z3990 u12 12) u27 27),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z515 u12 12),Z2556,(R (R Z4783 u12 12) u86 86),(R Z515 u12 12)⟩,⟨(R u28 (R u20 Z975 20) 28),(R (R Z2904 u52 52) u64 64),(R (R Z5301 u60 60) u86 86),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1743,Z3591,(R Z5841 u60 60),Z1743⟩⟩,⟨⟨(R u71 Z318 71),(R u100 Z2286 100),(R (R Z4362 u27 27) u60 60),(R u71 Z318 71)⟩,⟨(R Z651 u93 93),(R u116 (R u100 Z2698 100) 116),(R Z4867 u12 12),(R Z651 u93 93)⟩,⟨(R u7 Z1143 7),(R u121 Z2963 121),(R (R Z5480 u27 27) u107 107),(R u7 Z1143 7)⟩,⟨(R u100 Z1866 100),Z3718,Z6115,(R u100 Z1866 100)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2030,Z3801,Z7068⟩,⟨(R u71 Z363 71),Z2443,Z4646,(R u71 Z363 71)⟩,⟨(R u96 Z794 96),(R u62 Z2790 62),(R (R Z4955 u27 27) u78 78),(R u96 Z794 96)⟩,⟨(R Z1388 u92 92),(R Z3234 u64 64),(R Z5583 u93 93),(R Z1388 u92 92)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z2119 121),Z3876,Z7627⟩,⟨(R u26 Z450 26),Z2507,(R (R (R Z4736 u12 12) u27 27) u78 78),(R u26 Z450 26)⟩,⟨(R u26 (R u20 Z875 20) 26),Z2865,(R (R Z5216 u27 27) u86 86),(R u26 (R u20 Z875 20) 26)⟩,⟨(R u96 (R u94 Z1635 94) 96),Z3447,(R (R Z5794 u60 60) u107 107),(R u96 (R u94 Z1635 94) 96)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2210,(R Z4026 u12 12),(R u7 (R u1 Z195 1) 7)⟩,⟨Z579,(R Z2585 u58 58),(R (R Z4807 u12 12) u27 27),Z579⟩,⟨(R u28 (R u20 Z987 20) 28),(R u57 Z2942 57),(R (R Z5310 u60 60) u86 86),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u100 Z1754 100),Z3632,(R Z5852 u60 60),(R u100 Z1754 100)⟩⟩,⟨⟨(R u71 Z324 71),(R Z2316 u46 46),Z4532,(R u71 Z324 71)⟩,⟨Z663,(R u116 (R u100 Z2709 100) 116),(R (R (R Z4874 u12 12) u60 60) u107 107),Z663⟩,⟨(R u71 Z1165 71),(R u57 Z3030 57),(R Z5494 u27 27),(R u71 Z1165 71)⟩,⟨Z1914,Z3733,Z6761,Z1914⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u100 Z2061 100),Z3828,Z7090⟩,⟨(R u71 Z370 71),(R Z2452 u107 107),(R Z4686 u60 60),(R u71 Z370 71)⟩,⟨(R u96 Z804 96),Z2827,(R (R Z4961 u27 27) u78 78),(R u96 Z804 96)⟩,⟨(R Z1392 u92 92),Z3317,(R Z5730 u60 60),(R Z1392 u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z2157 u46 46) u58 58),Z3880,(R u7 (R u1 Z89 1) 7)⟩,⟨Z470,(R u57 Z2516 57),(R (R (R Z4749 u12 12) u60 60) u78 78),Z470⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z2872,(R (R (R Z5233 u60 60) u86 86) u93 93),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨(R u65 Z1692 65),Z3509,(R (R Z5812 u60 60) u107 107),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2243,(R (R Z4042 u12 12) u60 60),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z596 u92 92),Z2625,(R (R Z4812 u12 12) u27 27),(R Z596 u92 92)⟩,⟨Z1062,(R u57 Z2946 57),(R (R Z5430 u27 27) u93 93),Z1062⟩,⟨(R Z1788 u36 36),Z3651,(R Z5860 u60 60),(R Z1788 u36 36)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z2344 u110 110) u125 125),(R Z4581 u60 60),(R u71 Z328 71)⟩,⟨(R u7 Z713 7),(R (R Z2766 u118 118) u125 125),(R (R Z4881 u12 12) u60 60),(R u7 Z713 7)⟩,⟨(R u71 Z1174 71),(R u121 Z3048 121),(R (R Z5501 u27 27) u60 60),(R u71 Z1174 71)⟩,⟨(R (R Z1971 u110 110) u118 118),Z3759,Z6807,(R (R Z1971 u110 110) u118 118)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11044 ok11044)
