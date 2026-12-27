import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s21622 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8634085118581622439964) (lf 155653) (lf 155653)) (node (lf 4094074909) (lf 8265123246295321624660) (lf 4094074909) (lf 4094074909)) (node (lf 57731273482311) (lf 1071931485487054856) (lf 57731273482311) (lf 57731273482311)) (lf 3293515)) (node (node (lf 2214764553) (lf 8855392013067104190508) (lf 2214764553) (lf 2214764553)) (node (lf 42336231399437) (lf 9372026976508780085344) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 90162369609740) (lf 1957999) (lf 1957999)) (lf 94568469331996)) (node (node (lf 10847144907794660253730) (lf 8265123229802647207990) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 135804250415255) (lf 137998776221718) (lf 135804250415255) (lf 135804250415255)) (node (lf 2007221) (lf 882786895791685652) (lf 2007221) (lf 2007221)) (lf 1523770)) (node (node (lf 62125695672361) (lf 126458065109076) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832803997) (lf 999903578733396030) (lf 14832803997) (lf 14832803997)) (node (lf 140204310388959) (lf 792724797103882278) (lf 140204310388959) (lf 140204310388959)) (lf 131956831289446))) (node (node (node (lf 42333143932933) (lf 116559507521576) (lf 42333143932933) (lf 42333143932933)) (node (lf 17047216310) (lf 8855491114249139077204) (lf 17047216310) (lf 17047216310)) (node (lf 62129454243941) (lf 7305658325498614562824) (lf 62129454243941) (lf 62129454243941)) (lf 3473755)) (node (node (lf 10404369013426501148690) (lf 9150620983040286703660) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 6375989319) (lf 9372063008604333998182) (lf 6375989319) (lf 6375989319)) (node (lf 139654084813030) (lf 90164919828492) (lf 139654084813030) (lf 139654084813030)) (lf 94569274638376)) (node (node (lf 57727112241161) (lf 119859250413626) (lf 57727112241161) (lf 57727112241161)) (node (lf 8120901719) (lf 16845176858) (lf 8120901719) (lf 8120901719)) (node (lf 17114783927) (lf 8191210135125922136086) (lf 17114783927) (lf 17114783927)) (lf 1867876)) (node (node (lf 1482805) (lf 125359358771296) (lf 1482805) (lf 1482805)) (node (lf 139653010940122) (lf 1130525566220091472) (lf 139653010940122) (lf 139653010940122)) (node (lf 3482023) (lf 1071947978161864742) (lf 3482023) (lf 3482023)) (lf 9150359765465805717532))) (node (node (node (lf 5436219409) (lf 9150620980841263448104) (lf 5436219409) (lf 5436219409)) (node (lf 1468220762757849154) (lf 8634112172065223917654) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 61030076604459) (lf 792708308187611144) (lf 61030076604459) (lf 61030076604459)) (lf 3359083)) (node (node (lf 2080595991) (lf 136351522422836) (lf 2080595991) (lf 2080595991)) (node (lf 5839167571) (lf 1130507969201946632) (lf 5839167571) (lf 5839167571)) (node (lf 1153054011731837104) (lf 104460584468492) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 102266124582956)) (node (node (lf 96768365985928) (lf 9371900854828492554298) (lf 96768365985928) (lf 96768365985928)) (node (lf 1794139) (lf 137999849701414) (lf 1794139) (lf 1794139)) (node (lf 1007675) (lf 130849266024474) (lf 1007675) (lf 1007675)) (lf 117661971955796)) (node (node (lf 1107989974220161190) (lf 139653681234026) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622460577) (lf 891787497707765768) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326235) (lf 130849266286634) (lf 3326235) (lf 3326235)) (lf 119857237147676))) (node (node (node (lf 5838921751) (lf 116559775957036) (lf 5838921751) (lf 5838921751)) (node (lf 114362498449544) (lf 8634112174264247173210) (lf 114362498449544) (lf 114362498449544)) (node (lf 7584194661) (lf 720657306387382284) (lf 7584194661) (lf 7584194661)) (lf 3506553)) (node (node (lf 3422904355) (lf 131953610063926) (lf 3422904355) (lf 3422904355)) (node (lf 121510599237781) (lf 137999849668620) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023651) (lf 6051252713483388846100) (lf 2023651) (lf 2023651)) (lf 117659824472116)) (node (node (lf 103365905588388) (lf 9371981919621785370682) (lf 103365905588388) (lf 103365905588388)) (node (lf 6241869901) (lf 138003608223786) (lf 6241869901) (lf 6241869901)) (node (lf 2105565) (lf 6494001601647080685604) (lf 2105565) (lf 2105565)) (lf 128657491050586)) (node (node (lf 33539064422427) (lf 8412724216084984234060) (lf 33539064422427) (lf 33539064422427)) (node (lf 15772459235) (lf 7231799291609604079624) (lf 15772459235) (lf 15772459235)) (node (lf 3359035) (lf 1071961172301643838) (lf 3359035) (lf 3359035)) (lf 8043735265026314502172)))) (node (node (node (node (lf 548883) (lf 9150611967044938924060) (lf 548883) (lf 548883)) (node (lf 12685107357) (lf 8412724220483030745172) (lf 12685107357) (lf 12685107357)) (node (lf 61029808136231) (lf 720650712136286216) (lf 61029808136231) (lf 61029808136231)) (lf 3211601)) (node (node (lf 729109) (lf 9150548925446248644652) (lf 729109) (lf 729109)) (node (lf 120960239378628) (lf 9371981942711529554020) (lf 120960239378628) (lf 120960239378628)) (node (lf 62129856897071) (lf 108856348983308) (lf 62129856897071) (lf 62129856897071)) (lf 1277980)) (node (node (lf 12215189671) (lf 8634103147273783115830) (lf 12215189671) (lf 12215189671)) (node (lf 9076798002144061571270) (lf 1130534358420930582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147447) (lf 855766396733440022) (lf 8121147447) (lf 8121147447)) (lf 119859250413626)) (node (node (lf 132503030833321) (lf 139652204838996) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825498701915) (lf 1130534361105285182) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445881521099733975230) (lf 792724798848761894) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 136355146301546))) (node (node (node (lf 9887797112474236461060) (lf 125355600674856) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 5570617411) (lf 9372026969911710318676) (lf 5570617411) (lf 5570617411)) (node (lf 62129454243881) (lf 8191102041038283653128) (lf 62129454243881) (lf 62129454243881)) (lf 3318163)) (node (node (lf 15944730714125) (lf 9150666019036560490540) (lf 15944730714125) (lf 15944730714125)) (node (lf 62128917192781) (lf 16845283354) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 1071947978161569804) (lf 62129856913457) (lf 62129856913457)) (lf 112161460944936)) (node (node (lf 57727112224777) (lf 128655343566906) (lf 57727112224777) (lf 57727112224777)) (node (lf 8120967257) (lf 855771897982861344) (lf 8120967257) (lf 8120967257)) (node (lf 2039929) (lf 738678302235164698) (lf 2039929) (lf 2039929)) (lf 2031736)) (node (node (lf 1098977826827436180) (lf 136354475212896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690018385) (lf 1130534362850115672) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178765) (lf 891809487940616234) (lf 3178765) (lf 3178765)) (lf 7527091322972686172188))) (node (node (node (lf 1220629) (lf 8633895976193365557292) (lf 1220629) (lf 1220629)) (node (lf 15503909063) (lf 9150666042126304673878) (lf 15503909063) (lf 15503909063)) (node (lf 109412288176133265261412394) (lf 7969849198544423469064) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3285391)) (node (node (lf 6375596055) (lf 9150639001836842729524) (lf 6375596055) (lf 6375596055)) (node (lf 14698586323) (lf 137997836697608) (lf 14698586323) (lf 14698586323)) (node (lf 1153054011597390000) (lf 6051207677487115059220) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 123156845821996)) (node (node (lf 10994520702001000833058) (lf 8634058113476532584506) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 52232909840411) (lf 137999849963558) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056379) (lf 1071965570347876378) (lf 2056379) (lf 2056379)) (lf 126458065109076)) (node (node (lf 9076653868811560468630) (lf 8265096220299510841420) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8302034753247350751392) (lf 1071931485486940168) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3277089) (lf 8191237178713918963774) (lf 3277089) (lf 3277089)) (lf 128653330300956))) (node (node (node (lf 14362787991) (lf 125355869110316) (lf 14362787991) (lf 14362787991)) (node (lf 58829979623499) (lf 8855491117547673960538) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315693613) (lf 792714901499052044) (lf 7315693613) (lf 7315693613)) (lf 3391869)) (node (node (lf 55528357437477) (lf 8486421108292781178934) (lf 55528357437477) (lf 55528357437477)) (node (lf 9002984002601856041108) (lf 138001997414412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2056371) (lf 7305631310497920057364) (lf 2056371) (lf 2056371)) (lf 126455917625396)) (node (node (lf 129754989961380) (lf 9372026955618059157562) (lf 129754989961380) (lf 129754989961380)) (node (lf 6510321693) (lf 1130512369932877872) (lf 6510321693) (lf 6510321693)) (node (lf 1941693) (lf 855774093314965540) (lf 1941693) (lf 1941693)) (lf 125359358771296)) (node (node (lf 94905178124558541550665770) (lf 8486529206778466173004) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 57731139018789) (lf 7969669054559328321544) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506491) (lf 8781650087062056714310) (lf 3506491) (lf 3506491)) (lf 8634031075386093895708)))) (node (node (node (node (lf 4630585349) (lf 9150638988642703196188) (lf 4630585349) (lf 4630585349)) (node (lf 1564735) (lf 9150593983432754987092) (lf 1564735) (lf 1564735)) (node (lf 135805726941351) (lf 6125057697579801018376) (lf 135805726941351) (lf 135805726941351)) (lf 3424597)) (node (node (lf 729097) (lf 9150566939844758159404) (lf 729097) (lf 729097)) (node (lf 1062970472298815684) (lf 9150666049822886068324) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 132507192090855) (lf 738678302235164684) (lf 132507192090855) (lf 132507192090855)) (lf 119857237147676)) (node (node (lf 26940786663461) (lf 9150620988537844842550) (lf 26940786663461) (lf 26940786663461)) (node (lf 9076798002144061472918) (lf 16844668954) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798679) (lf 720658410730946582) (lf 7986798679) (lf 7986798679)) (lf 128655343566906)) (node (node (lf 16107577512) (lf 136353804124246) (lf 16107577512) (lf 16107577512)) (node (lf 105785658228184424664121374) (lf 1130525565549002822) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17249067233) (lf 7231979452087373643814) (lf 17249067233) (lf 17249067233)) (lf 139654620758136))) (node (node (node (lf 2214731789) (lf 139649252048936) (lf 2214731789) (lf 2214731789)) (node (lf 55531042086981) (lf 8855419057754612645974) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500738601) (lf 855758700152176648) (lf 66527500738601) (lf 66527500738601)) (lf 3490145)) (node (node (lf 121506840682645) (lf 112162266251316) (lf 121506840682645) (lf 121506840682645)) (node (lf 101553901350691461298487312) (lf 16845283402) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 13577312605488510992464) (lf 118753161723916) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 125355600674856)) (node (node (lf 7046766601) (lf 8043699252721969889338) (lf 7046766601) (lf 7046766601)) (node (lf 136903762043093) (lf 137999447310368) (lf 136903762043093) (lf 136903762043093)) (node (lf 140754200477940) (lf 87965896540186) (lf 140754200477940) (lf 140754200477940)) (lf 119860458373196)) (node (node (lf 4228309031) (lf 131956697071716) (lf 4228309031) (lf 4228309031)) (node (lf 12986944728738600517664) (lf 666607512983797768) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211535) (lf 891817184522125354) (lf 3211535) (lf 3211535)) (lf 8043618171436002656284))) (node (node (node (lf 117110136348821) (lf 7527109346167288709164) (lf 117110136348821) (lf 117110136348821)) (node (lf 13356277897) (lf 8486511200076538052698) (lf 13356277897) (lf 13356277897)) (node (lf 137454927315179) (lf 891787497976676360) (lf 137454927315179) (lf 137454927315179)) (lf 3359091)) (node (node (lf 10625756950164884652048) (lf 112162400469046) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734814781461) (lf 137997836943368) (lf 46734814781461) (lf 46734814781461)) (node (lf 974947) (lf 747678904554307604) (lf 974947) (lf 974947)) (lf 131952938975276)) (node (node (lf 1417261) (lf 8486529196882861523002) (lf 1417261) (lf 1417261)) (node (lf 122610379350227) (lf 1130534359494672422) (lf 122610379350227) (lf 122610379350227)) (node (lf 892989) (lf 7674701306558673305632) (lf 892989) (lf 892989)) (lf 123159664394326)) (node (node (lf 450601) (lf 8855392030659290234956) (lf 450601) (lf 450601)) (node (lf 9445746396616225063072) (lf 666607514460258312) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3326247) (lf 104460584566846) (lf 3326247) (lf 3326247)) (lf 7822338307344378200092))) (node (node (node (lf 1543675913) (lf 139649520484396) (lf 1543675913) (lf 1543675913)) (node (lf 12175328513094859710530) (lf 9372063002007264231514) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 15906726093) (lf 81368826675212) (lf 15906726093) (lf 15906726093)) (lf 3506557)) (node (node (lf 125905692598437) (lf 8265096208204882935862) (lf 125905692598437) (lf 125905692598437)) (node (lf 52232641470535) (lf 8255242252) (lf 52232641470535) (lf 52232641470535)) (node (lf 9224480056518695862450) (lf 720657311219318804) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 139650057355316)) (node (node (lf 7449485359) (lf 119860458373196) (lf 7449485359) (lf 7449485359)) (node (lf 15101305051) (lf 1130525564072607792) (lf 15101305051) (lf 15101305051)) (node (lf 69826975227999) (lf 90166933143588) (lf 69826975227999) (lf 69826975227999)) (lf 136354475212896)) (node (node (lf 137451705696443) (lf 8634112166567665778764) (lf 137451705696443) (lf 137451705696443)) (node (lf 107598678076773038304034852) (lf 720650709317664776) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3162439) (lf 8486466129995403804700)))) (node (node (node (node (lf 1188972292932182020) (lf 98967321215016) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 140200551866551) (lf 9371972926716181774420) (lf 140200551866551) (lf 140200551866551)) (node (lf 1071983720075411622) (lf 738665112659066888) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490135)) (node (node (lf 50031738707987) (lf 8634103141776224976940) (lf 50031738707987) (lf 50031738707987)) (node (lf 7449747535) (lf 9150639029324633423974) (lf 7449747535) (lf 7449747535)) (node (lf 1144046262788374758) (lf 87965896540172) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 128653330300956)) (node (node (lf 26940786663433) (lf 9372062982216054931510) (lf 26940786663433) (lf 26940786663433)) (node (lf 66526426882133) (lf 16844931098) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 792716001010860054) (lf 16712130775) (lf 16712130775)) (lf 1671244)) (node (node (lf 3959873587) (lf 128657491050586) (lf 3959873587) (lf 3959873587)) (node (lf 140202833862871) (lf 138003205521482) (lf 140202833862871) (lf 140202833862871)) (node (lf 3187075) (lf 891803990651093030) (lf 3187075) (lf 3187075)) (lf 8043555121041219354652))) (node (node (node (lf 3288473609) (lf 8486529186987256873000) (lf 3288473609) (lf 3288473609)) (node (lf 125908377247941) (lf 8855446079352376918102) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030211084363) (lf 1071931485487185928) (lf 61030211084363) (lf 61030211084363)) (lf 3424613)) (node (node (lf 120958896808084) (lf 123157382692916) (lf 120958896808084) (lf 120958896808084)) (node (lf 132506252353741) (lf 137997836304392) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 972874282441244684) (lf 132507191877809) (lf 132507191877809)) (lf 136350717116456)) (node (node (lf 97318121808009) (lf 9371864826031473524794) (lf 97318121808009) (lf 97318121808009)) (node (lf 15101272277) (lf 87968782811168) (lf 15101272277) (lf 15101272277)) (node (lf 2056315) (lf 855775192826560538) (lf 2056315) (lf 2056315)) (lf 128656551526476)) (node (node (lf 34638307581975) (lf 131956831289446) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025113761) (lf 738665108095467528) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227927) (lf 107757106135082) (lf 3227927) (lf 3227927)) (lf 8855274910680699322396))) (node (node (node (lf 116560313417877) (lf 8855274919476792344620) (lf 116560313417877) (lf 116560313417877)) (node (lf 14027366537) (lf 9371954915616207143002) (lf 14027366537) (lf 14027366537)) (node (lf 7584194667) (lf 999873890375778312) (lf 7584194667) (lf 7584194667)) (lf 3408249)) (node (node (lf 1835169) (lf 123157516910646) (lf 1835169) (lf 1835169)) (node (lf 102762974726246480931749908) (lf 87968782221324) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811091) (lf 81368826724372) (lf 811091) (lf 811091)) (lf 102266661453876)) (node (node (lf 24741897609229) (lf 9371972912422530613306) (lf 24741897609229) (lf 24741897609229)) (node (lf 137453853434066) (lf 138001997414442) (lf 137453853434066) (lf 137453853434066)) (node (lf 2056429) (lf 8781505950983259668512) (lf 2056429) (lf 2056429)) (lf 136353804124246)) (node (node (lf 991285) (lf 8412697194487219961932) (lf 991285) (lf 991285)) (node (lf 7181492323) (lf 6124994647185017716744) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 972881980096708670) (lf 3309867) (lf 3309867)) (lf 8633995046589074866204))) (node (node (node (lf 5972959255) (lf 8633995055385167888428) (lf 5972959255) (lf 5972959255)) (node (lf 44535388921925) (lf 8634112177562782056544) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177901) (lf 738672804676943884) (lf 16175177901) (lf 16175177901)) (lf 3408255)) (node (node (lf 125355869667493) (lf 9150539923744552026166) (lf 125355869667493) (lf 125355869667493)) (node (lf 103367511432038939215151126) (lf 1130494776001740822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958517) (lf 936830091722571796) (lf 958517) (lf 958517)) (lf 119858981978166)) (node (node (lf 4228243495) (lf 117661971955796) (lf 4228243495) (lf 4228243495)) (node (lf 15101305045) (lf 1130512370872401982) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902529118) (lf 8191147092427720228900) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 131956697071716)) (node (node (lf 4094124085) (lf 8265105231896812109908) (lf 4094124085) (lf 4094124085)) (node (lf 1099008066820260004) (lf 891787497707880456) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293511) (lf 8855419025868775440412))))) (node (node (node (node (node (lf 286725) (lf 8855446047466539712540) (lf 286725) (lf 286725)) (node (lf 4094009373) (lf 8412697198885266473044) (lf 4094009373) (lf 4094009373)) (node (lf 61029942616135) (lf 6125039683181291503624) (lf 61029942616135) (lf 61029942616135)) (lf 3342667)) (node (node (lf 270357) (lf 9150539918246993887276) (lf 270357) (lf 270357)) (node (lf 44535388872717) (lf 9372063005305799114848) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856929895) (lf 2818785292) (lf 62129856929895) (lf 62129856929895)) (lf 98966515908636)) (node (node (lf 10847144912193109426215) (lf 8486484158687564480566) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 122609976631447) (lf 1130517865746268182) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523817079) (lf 7674728321559367811092) (lf 8523817079) (lf 8523817079)) (lf 112162668904506)) (node (node (lf 11215841098488869093392) (lf 128657088397396) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14832738461) (lf 1130525565012131902) (lf 14832738461) (lf 14832738461)) (node (lf 140203773386943) (lf 891803990382428198) (lf 140203773386943) (lf 140203773386943)) (lf 136354877866086))) (node (node (node (lf 42334217674757) (lf 117659019165736) (lf 42334217674757) (lf 42334217674757)) (node (lf 139650796044470) (lf 9150639019429028773972) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500755045) (lf 747672309900558344) (lf 66527500755045) (lf 66527500755045)) (lf 3490139)) (node (node (lf 1286173) (lf 9371981911925203976236) (lf 1286173) (lf 1286173)) (node (lf 7449731143) (lf 9150666053121420951658) (lf 7449731143) (lf 7449731143)) (node (lf 139654017663206) (lf 972867685371379724) (lf 139654017663206) (lf 139654017663206)) (lf 98967321215016)) (node (node (lf 26940786647049) (lf 123157785346106) (lf 26940786647049) (lf 26940786647049)) (node (lf 66526963769429) (lf 138004682096666) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577781975) (lf 855766399552307222) (lf 16577781975) (lf 16577781975)) (lf 1884262)) (node (node (lf 103915996881045) (lf 126458870415456) (lf 103915996881045) (lf 103915996881045)) (node (lf 139653010940118) (lf 138002668781648) (lf 139653010940118) (lf 139653010940118)) (node (lf 3514795) (lf 8781587019075087368230) (lf 3514795) (lf 3514795)) (lf 9371720694350722990108))) (node (node (node (lf 1812127763) (lf 9150666016837537234984) (lf 1812127763) (lf 1812127763)) (node (lf 1468229558850871362) (lf 9150621006130030886998) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 58830516477995) (lf 8781442887394336833544) (lf 58830516477995) (lf 58830516477995)) (lf 3391851)) (node (node (lf 4228112411) (lf 139650057355316) (lf 4228112411) (lf 4228112411)) (node (lf 6107603027) (lf 891787500862357512) (lf 6107603027) (lf 6107603027)) (node (lf 1085498367919390896) (lf 1071965570347876364) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 1409068)) (node (node (lf 58827831877675) (lf 8043744288718243676218) (lf 58827831877675) (lf 58827831877675)) (node (lf 52233044189259) (lf 1130500274633703462) (lf 52233044189259) (lf 52233044189259)) (node (lf 2089211) (lf 1071953475719790618) (lf 2089211) (lf 2089211)) (lf 119860995244116)) (node (node (lf 1107989974220161174) (lf 139654083887216) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 141302345441441) (lf 74771756843016) (lf 141302345441441) (lf 141302345441441)) (node (lf 3440925) (lf 1071971067906097194) (lf 3440925) (lf 3440925)) (lf 123155772080156))) (node (node (node (lf 10256777044239291965458) (lf 117659287601196) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 118760544960648) (lf 8855473103149164445786) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584194637) (lf 738671705165299724) (lf 7584194637) (lf 7584194637)) (lf 3187075)) (node (node (lf 6644129827) (lf 136351656640566) (lf 6644129827) (lf 6644129827)) (node (lf 119311307415701) (lf 16844668940) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 6125039689778361270292) (lf 2023635) (lf 2023635)) (lf 119858847760436)) (node (node (lf 1062952877965025444) (lf 8855491099955487916090) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 6241869853) (lf 16845176874) (lf 6241869853) (lf 6241869853)) (node (lf 2105533) (lf 7010510435711887654948) (lf 2105533) (lf 2105533)) (lf 131956025983066)) (node (node (lf 34638576115739) (lf 8486511192379956658252) (lf 34638576115739) (lf 34638576115739)) (node (lf 15772475619) (lf 7305586267904576503816) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 108858631077958) (lf 3391803) (lf 3391803)) (lf 8265096193911231774748)))) (node (node (node (node (lf 548899) (lf 9150620974244193681436) (lf 548899) (lf 548899)) (node (lf 12685058221) (lf 8486511196778003169364) (lf 12685058221) (lf 12685058221)) (node (lf 131407143526599) (lf 7969714090555602108424) (lf 131407143526599) (lf 131407143526599)) (lf 3244369)) (node (node (lf 270345) (lf 8265123224305089069100) (lf 270345) (lf 270345)) (node (lf 129756332400836) (lf 8855491123045232099428) (lf 129756332400836) (lf 129756332400836)) (node (lf 69826438324327) (lf 4966268940) (lf 69826438324327) (lf 69826438324327)) (lf 112160655638556)) (node (node (lf 15436415143) (lf 8855464076158700388406) (lf 15436415143) (lf 15436415143)) (node (lf 8191327264458147414166) (lf 137999446966298) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800679) (lf 7010483406417541988374) (lf 8523800679) (lf 8523800679)) (lf 123157785346106)) (node (node (lf 11879678120) (lf 119861129461846) (lf 11879678120) (lf 11879678120)) (node (lf 53332690034719) (lf 138001997447238) (lf 53332690034719) (lf 53332690034719)) (node (lf 9445881521099197104318) (lf 7969786164642314584102) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 139653681234026))) (node (node (node (lf 9887797121270329483268) (lf 128654135607336) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 5570650179) (lf 9372062998708729348180) (lf 5570650179) (lf 5570650179)) (node (lf 66527500754985) (lf 747672311913824264) (lf 66527500754985) (lf 66527500754985)) (lf 3375457)) (node (node (lf 18143888187405) (lf 9372026947921477763116) (lf 18143888187405) (lf 18143888187405)) (node (lf 12396716473473078771788) (lf 16845283370) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856716849) (lf 104457765732364) (lf 62129856716849) (lf 62129856716849)) (lf 117659019165736)) (node (node (lf 3288670217) (lf 131953878499386) (lf 3288670217) (lf 3288670217)) (node (lf 12691900407449987498068) (lf 855771898385514528) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8121032793) (lf 87963749056538) (lf 8121032793) (lf 8121032793)) (lf 2080894)) (node (node (lf 9002857884217955877012) (lf 139653010145376) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332689952801) (lf 138003608305758) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195149) (lf 972874282441244714) (lf 3195149) (lf 3195149)) (lf 8412535038512355262492))) (node (node (node (lf 3557007381) (lf 9150404810258172526636) (lf 3557007381) (lf 3557007381)) (node (lf 15436792007) (lf 9372026971011221946454) (lf 15436792007) (lf 15436792007)) (node (lf 109412288167125515646877738) (lf 8781505937789120135176) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3375473)) (node (node (lf 6375858207) (lf 102266795671606) (lf 6375858207) (lf 6375858207)) (node (lf 14698602707) (lf 1130517864806744072) (lf 14698602707) (lf 14698602707)) (node (lf 974965) (lf 675621310784782356) (lf 974965) (lf 974965)) (lf 125355869110316)) (node (node (lf 10994736874783114616866) (lf 8855419042361449857082) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 50033349713947) (lf 1130517866820010022) (lf 50033349713947) (lf 50033349713947)) (node (lf 1007709) (lf 87965896622112) (lf 1007709) (lf 1007709)) (lf 128657088397396)) (node (node (lf 3691421737) (lf 8412670172889455689804) (lf 3691421737) (lf 3691421737)) (node (lf 9445746397716005191840) (lf 5534689829625983565832) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227943) (lf 882809987549134910) (lf 3227943) (lf 3227943)) (lf 131951865233436))) (node (node (node (lf 14362787991) (lf 126455380754476) (lf 14362787991) (lf 14362787991)) (node (lf 58829979639883) (lf 9371999951612480929882) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315497005) (lf 855765297221763084) (lf 7315497005) (lf 7315497005)) (lf 3416479)) (node (node (lf 55528894308389) (lf 8633995060882726027318) (lf 55528894308389) (lf 55528894308389)) (node (lf 9003002017000365523092) (lf 16844931084) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859795) (lf 720657309206052884) (lf 1859795) (lf 1859795)) (lf 128654940913716)) (node (node (lf 3288719403) (lf 9372062984415078187066) (lf 3288719403) (lf 3288719403)) (node (lf 6241820749) (lf 138000521052208) (lf 6241820749) (lf 6241820749)) (node (lf 1810621) (lf 891802890870800420) (lf 1810621) (lf 1810621)) (lf 126458870415456)) (node (node (lf 94905178124558541550665754) (lf 8634103159368411021388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 107598678076773038304280644) (lf 8191029983444245594120) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522875) (lf 118754235842634) (lf 3522875) (lf 3522875)) (lf 8855392004271011168284)))) (node (node (node (node (lf 2483134469) (lf 9150666010240467468316) (lf 2483134469) (lf 2483134469)) (node (lf 69823216705591) (lf 9371954912317672259668) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 738665108498317320) (lf 131407143297191) (lf 131407143297191)) (lf 3490133)) (node (node (lf 32437673631771) (lf 8412724198492798189612) (lf 32437673631771) (lf 32437673631771)) (node (lf 5436465227) (lf 9372026978707803340900) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735787) (lf 87963749056524) (lf 140203907735787) (lf 140203907735787)) (lf 123155772080156)) (node (node (lf 22542605918217) (lf 9371981917422762115126) (lf 22542605918217) (lf 22542605918217)) (node (lf 9076798001593970114710) (lf 138000520839194) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 738672805079711766) (lf 7986667575) (lf 7986667575)) (lf 131953878499386)) (node (node (lf 131953275011240) (lf 139652339056726) (lf 131953275011240) (lf 131953275011240)) (node (lf 105785658223678075989245982) (lf 138001997692998) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 17249018097) (lf 7969849215037097885734) (lf 17249018097) (lf 17249018097)) (lf 92369446043676))) (node (node (node (lf 3288473613) (lf 8265105207707556298792) (lf 3288473613) (lf 3288473613)) (node (lf 14295867589) (lf 9150566962934502342742) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642281) (lf 891787497708011528) (lf 66528037642281) (lf 66528037642281)) (lf 3514795)) (node (node (lf 103364831715476) (lf 116560312827956) (lf 103364831715476) (lf 103364831715476)) (node (lf 12396716473473078771728) (lf 138003608412254) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 13577312605488510992432) (lf 6979665932) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 126455112319016)) (node (node (lf 97318121824421) (lf 8412634134196832010298) (lf 97318121824421) (lf 97318121824421)) (node (lf 15101272279) (lf 1130517866417356832) (lf 15101272279) (lf 15101272279)) (node (lf 1153058410315284696) (lf 972865486348091418) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 123158993305676)) (node (node (lf 4228309015) (lf 136354743648356) (lf 4228309015) (lf 4228309015)) (node (lf 12986944727638820388896) (lf 675614712372756488) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244303) (lf 104458571202602) (lf 3244303) (lf 3244303)) (lf 8264979100320919928860))) (node (node (node (lf 12080873621) (lf 8043618180232095678508) (lf 12080873621) (lf 12080873621)) (node (lf 14564335815) (lf 8634085152666482901082) (lf 14564335815) (lf 14564335815)) (node (lf 137454793089250) (lf 8191246156226359771144) (lf 137454793089250) (lf 137454793089250)) (lf 3391859)) (node (node (lf 1319068) (lf 116560447045686) (lf 1319068) (lf 1319068)) (node (lf 102762974726248130400632900) (lf 1130534357481406472) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974931) (lf 81366679240724) (lf 974931) (lf 974931)) (lf 136350985551916)) (node (node (lf 26941055131685) (lf 8634103149472806371386) (lf 26941055131685) (lf 26941055131685)) (node (lf 1126021967399051474) (lf 138000520839210) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 761917) (lf 7969849211738563002400) (lf 761917) (lf 761917)) (lf 125358687682646)) (node (node (lf 8120623145) (lf 9371900864724097204300) (lf 8120623145) (lf 8120623145)) (node (lf 1859683) (lf 7010429355525432049672) (lf 1859683) (lf 1859683)) (node (lf 3162411) (lf 1071961172301398078) (lf 3162411) (lf 3162411)) (lf 8265060165114212745244))) (node (node (node (lf 188437) (lf 8043699245025388494892) (lf 188437) (lf 188437)) (node (lf 12175328519692063703115) (lf 8855464099248444571744) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15906726061) (lf 936830091722391564) (lf 15906726061) (lf 15906726061)) (lf 3539325)) (node (node (lf 125906229469349) (lf 8412670160794827784246) (lf 125906229469349) (lf 125906229469349)) (node (lf 65427317907527) (lf 137998775828502) (lf 65427317907527) (lf 65427317907527)) (node (lf 991349) (lf 6493992585651732906004) (lf 991349) (lf 991349)) (lf 102266795671606)) (node (node (lf 3154468903) (lf 123158993305676) (lf 3154468903) (lf 3154468903)) (node (lf 14832853205) (lf 138000521297968) (lf 14832853205) (lf 14832853205)) (node (lf 69826975227967) (lf 7010555471708161441828) (lf 69826975227967) (lf 69826975227967)) (lf 139653010145376)) (node (node (lf 137451571470514) (lf 8855473095452583051340) (lf 137451571470514) (lf 137451571470514)) (node (lf 125909316706469) (lf 738665108095582216) (lf 125909316706469) (lf 125909316706469)) (lf 3211591) (lf 8265123215508996046876)))) (node (node (node (node (lf 1376393) (lf 100066832859176) (lf 1376393) (lf 1376393)) (node (lf 12819316918) (lf 8634112170965712289876) (lf 12819316918) (lf 12819316918)) (node (lf 1108012517094375590) (lf 747672307753074696) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178841)) (node (node (lf 10404224882845128286226) (lf 8855464070661142249516) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 5302214727) (lf 9371999958209550696550) (lf 5302214727) (lf 5302214727)) (node (lf 1144046262788374758) (lf 972865486348091404) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 131951865233436)) (node (node (lf 57727649128487) (lf 112162668904506) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973401685) (lf 138002668584986) (lf 5973401685) (lf 5973401685)) (node (lf 16712130743) (lf 7010555464011580047382) (lf 16712130743) (lf 16712130743)) (lf 1736788)) (node (node (lf 12282405043) (lf 131956025983066) (lf 12282405043) (lf 12282405043)) (node (lf 140202699612375) (lf 138003608223818) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195139) (lf 7674737338654227218470) (lf 3195139) (lf 3195139)) (lf 8412490002516081475612))) (node (node (node (lf 5435957257) (lf 8855464068462118993960) (lf 5435957257) (lf 5435957257)) (node (lf 125358554316997) (lf 9150593984532266614870) (lf 125358554316997) (lf 125358554316997)) (node (lf 61030211084331) (lf 7010555456314998652936) (lf 61030211084331) (lf 61030211084331)) (lf 3457381)) (node (node (lf 2214846491) (lf 126455917625396) (lf 2214846491) (lf 2214846491)) (node (lf 16175079633) (lf 1130491476527284232) (lf 16175079633) (lf 16175079633)) (node (lf 132507057660081) (lf 96764002959372) (lf 132507057660081) (lf 132507057660081)) (lf 139649252048936)) (node (node (lf 96768366002340) (lf 8043735281518988918842) (lf 96768366002340) (lf 96768366002340)) (node (lf 16711885013) (lf 137999715483684) (lf 16711885013) (lf 16711885013)) (node (lf 1040507) (lf 891803990382395418) (lf 1040507) (lf 1040507)) (lf 131955086458956)) (node (node (lf 105015642841255) (lf 136354877866086) (lf 105015642841255) (lf 105015642841255)) (node (lf 141302345490593) (lf 747672307484426248) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277079) (lf 108856617779242) (lf 3277079) (lf 3277079)) (lf 112160655638556))) (node (node (node (lf 1237015) (lf 9150422824656682041388) (lf 1237015) (lf 1237015)) (node (lf 14564237449) (lf 8855464095949909688410) (lf 14564237449) (lf 14564237449)) (node (lf 7315742821) (lf 972852293282758664) (lf 7315742821) (lf 7315742821)) (lf 3424633)) (node (node (lf 15033704604) (lf 125356540198966) (lf 15033704604) (lf 15033704604)) (node (lf 102762974726248130400518164) (lf 87969184874508) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111830139851395718072385586) (lf 936830091722440724) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1474612)) (node (node (lf 33538124898317) (lf 8634112156672061128762) (lf 33538124898317) (lf 33538124898317)) (node (lf 1810525) (lf 16844931114) (lf 1810525) (lf 1810525)) (node (lf 2056413) (lf 882793494874718240) (lf 2056413) (lf 2056413)) (lf 123159932829786)) (node (node (lf 991273) (lf 8486484170782192386124) (lf 991273) (lf 991273)) (node (lf 7181459523) (lf 675614713715015688) (lf 7181459523) (lf 7181459523)) (node (lf 3457325) (lf 8781623061066245931070) (lf 3457325) (lf 3457325)) (lf 8855355975473992138780))) (node (node (node (lf 188425) (lf 8855355984270085161004) (lf 188425) (lf 188425)) (node (lf 51132727140427) (lf 9150621011627589025888) (lf 51132727140427) (lf 51132727140427)) (node (lf 15906676941) (lf 82466190835724) (lf 15906676941) (lf 15906676941)) (lf 3506559)) (node (node (lf 125356406538405) (lf 8265105215404137693238) (lf 125356406538405) (lf 125356406538405)) (node (lf 119311441748119) (lf 137998775959574) (lf 119311441748119) (lf 119311441748119)) (node (lf 2040053) (lf 7969849205141493235732) (lf 2040053) (lf 2040053)) (lf 126456051843126)) (node (node (lf 7449468967) (lf 119860995244116) (lf 7449468967) (lf 7449468967)) (node (lf 15101305037) (lf 138001460576318) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902529086) (lf 792723701350400036) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 136354743648356)) (node (node (lf 4094124077) (lf 8412679184486756958292) (lf 4094124077) (lf 4094124077)) (node (lf 1099004218327990436) (lf 74771756957704) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3162443) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 548869) (lf 9150593952646429409308) (lf 548869) (lf 548869)) (node (lf 12685107381) (lf 8486484175180238897236) (lf 12685107381) (lf 12685107381)) (node (lf 61029942616103) (lf 7010483398720960593928) (lf 61029942616103) (lf 61029942616103)) (lf 3490125)) (node (node (lf 172041) (lf 8043744281021662281772) (lf 172041) (lf 172041)) (node (lf 100344827939107644646129676) (lf 8855473108646722584676) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826572574827) (lf 96760244682764) (lf 69826572574827) (lf 69826572574827)) (lf 100066027552796)) (node (node (lf 10847144912193109418018) (lf 8634058111277509328950) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 118211661586583) (lf 1130522263792844822) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147495) (lf 1071938082557460500) (lf 8121147495) (lf 8121147495)) (lf 116560715481146)) (node (node (lf 91882494582086001678942224) (lf 131955623329876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1826911) (lf 138001460822078) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106334) (lf 1071947978161602598) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 139653412798566))) (node (node (node (lf 42334217805837) (lf 119858042454056) (lf 42334217805837) (lf 42334217805837)) (node (lf 5033730115) (lf 9371999948313946046548) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498665) (lf 7674593206973476683784) (lf 57731273498665) (lf 57731273498665)) (lf 3244383)) (node (node (lf 18143888236565) (lf 8855491092258906521644) (lf 18143888236565) (lf 18143888236565)) (node (lf 7449862223) (lf 9372063010803357253738) (lf 7449862223) (lf 7449862223)) (node (lf 1974385) (lf 90166933094412) (lf 1974385) (lf 1974385)) (lf 102265856147496)) (node (node (lf 57727649128485) (lf 125356808634426) (lf 57727649128485) (lf 57727649128485)) (node (lf 6510288981) (lf 137999447048224) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 8781505945485701529622) (lf 16577781943) (lf 16577781943)) (lf 1917034)) (node (node (lf 1098981675319574692) (lf 128657893703776) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 139652943790294) (lf 1130534362313244752) (lf 139652943790294) (lf 139652943790294)) (node (lf 3178761) (lf 8781650069469870669862) (lf 3178761) (lf 3178761)) (lf 98966515908636))) (node (node (node (lf 3422773267) (lf 98967589650476) (lf 3422773267) (lf 3422773267)) (node (lf 1468229559387799623) (lf 9371981935014948159574) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 109412288176133265261609034) (lf 7305766411889671651336) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457387)) (node (node (lf 6375596059) (lf 8634103146174271488052) (lf 6375596059) (lf 6375596059)) (node (lf 6107619411) (lf 891787501265010696) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107209818288) (lf 675621309711040532) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 117659287601196)) (node (node (lf 58827831894059) (lf 8265123232001670463546) (lf 58827831894059) (lf 58827831894059)) (node (lf 51133398212635) (lf 1130507971215212582) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056427) (lf 891817184522125338) (lf 2056427) (lf 2056427)) (lf 123159530176596)) (node (node (lf 1107986125593821334) (lf 139654620758136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 141302345375905) (lf 972852292208394248) (lf 141302345375905) (lf 141302345375905)) (node (lf 3490077) (lf 8781541988576371720240) (lf 3490077) (lf 3490077)) (lf 125354795368476))) (node (node (node (lf 1491095) (lf 119858310889516) (lf 1491095) (lf 1491095)) (node (lf 118761216065672) (lf 9150621008329054142554) (lf 118761216065672) (lf 118761216065672)) (node (lf 7584194605) (lf 747678904554258444) (lf 7584194605) (lf 7584194605)) (lf 3219847)) (node (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (node (lf 9003002018649834406084) (lf 138000520839180) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023603) (lf 720657307058569236) (lf 2023603) (lf 2023603)) (lf 123157382692916)) (node (node (lf 129754184655012) (lf 9371999934020294885434) (lf 129754184655012) (lf 129754184655012)) (node (lf 6510321749) (lf 138004682096682) (lf 6510321749) (lf 6510321749)) (node (lf 2007261) (lf 7969741127546529169444) (lf 2007261) (lf 2007261)) (lf 136354072559706)) (node (node (lf 34638576050203) (lf 9150593979034708475980) (lf 34638576050203) (lf 34638576050203)) (node (lf 128658297356515) (lf 675614715862499336) (lf 128658297356515) (lf 128658297356515)) (node (lf 3440955) (lf 1071965570347909190) (lf 3440955) (lf 3440955)) (lf 8412670146501176623132)))) (node (node (node (node (lf 1161964990027153412) (lf 9371981903129110954012) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12685058205) (lf 8634085149367948017748) (lf 12685058205) (lf 12685058205)) (node (lf 131407143526567) (lf 8191075019440519381000) (lf 131407143526567) (lf 131407143526567)) (lf 3375445)) (node (node (lf 5972959241) (lf 8412697176895033917484) (lf 5972959241) (lf 5972959241)) (node (lf 129757137731789) (lf 9150639028225121796196) (lf 129757137731789) (lf 129757137731789)) (node (lf 69826438324303) (lf 118753161592844) (lf 69826438324303) (lf 69826438324303)) (lf 116558702215196)) (node (node (lf 15436529831) (lf 9150611981338590085174) (lf 15436529831) (lf 15436529831)) (node (lf 9076798002144061571222) (lf 137999715434522) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800663) (lf 7969714098252183502870) (lf 8523800663) (lf 8523800663)) (lf 125356808634426)) (node (node (lf 131953275011240) (lf 126458199326806) (lf 131953275011240) (lf 131953275011240)) (node (lf 69825498701911) (lf 1130517868967493702) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249067257) (lf 792724800862027814) (lf 17249067257) (lf 17249067257)) (lf 136355548954736))) (node (node (node (lf 1216014783430770704) (lf 131952670539816) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 6644392003) (lf 8412697199984778100822) (lf 6644392003) (lf 6644392003)) (node (lf 66528037642341) (lf 8781397851398063046664) (lf 66528037642341) (lf 66528037642341)) (lf 3408225)) (node (node (lf 85837127663781805736280084) (lf 9372062976718496792620) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12396644407632502292496) (lf 138000521404464) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129722695761) (lf 108856349114380) (lf 62129722695761) (lf 62129722695761)) (lf 119858042454056)) (node (node (lf 7046832169) (lf 136351925076026) (lf 7046832169) (lf 7046832169)) (node (lf 123709622509781) (lf 1130507970812559392) (lf 123709622509781) (lf 123709622509781)) (node (lf 13872496543863466164312) (lf 855771894291628058) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 116561923440716)) (node (node (lf 1098981675319459988) (lf 126459138850916) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332287299617) (lf 1130534363252768862) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244301) (lf 96764002959402) (lf 3244301) (lf 3244301)) (lf 8855256896282189807644))) (node (node (node (lf 5704491029) (lf 9371765739143089799212) (lf 5704491029) (lf 5704491029)) (node (lf 14027382981) (lf 9372062999808240975958) (lf 14027382981) (lf 14027382981)) (node (lf 131407546245347) (lf 7305793433487435923464) (lf 131407546245347) (lf 131407546245347)) (lf 3457393)) (node (node (lf 1318945) (lf 8486340043499488362550) (lf 1318945) (lf 1318945)) (node (lf 119861130461395) (lf 1130522262853320712) (lf 119861130461395) (lf 119861130461395)) (node (lf 958547) (lf 7010438369321756573716) (lf 958547) (lf 958547)) (lf 126455380754476)) (node (node (lf 10994736881380318609451) (lf 9150566947541339553850) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 104576584825608357357961290) (lf 1130522264866586662) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007677) (lf 87967909888032) (lf 1007677) (lf 1007677)) (lf 136353669906516)) (node (node (lf 450613) (lf 8486457149184428113996) (lf 450613) (lf 450613)) (node (lf 9445746397716005126304) (lf 666607513386516488) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3260711) (lf 8191246185913173721150) (lf 3260711) (lf 3260711)) (lf 136349911810076))) (node (node (node (lf 14362787991) (lf 128654404042796) (lf 14362787991) (lf 14362787991)) (node (lf 58829979607107) (lf 9150666044325327929434) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177963) (lf 882786895388639244) (lf 16175177963) (lf 16175177963)) (lf 3441021)) (node (node (lf 55528894341157) (lf 7896161326730020814902) (lf 55528894341157) (lf 55528894341157)) (node (lf 1761367) (lf 138002668584972) (lf 1761367) (lf 1761367)) (node (lf 1859763) (lf 7674566191972782178324) (lf 1859763) (lf 1859763)) (lf 131953475846196)) (node (node (lf 3288719399) (lf 116561923440716) (lf 3288719399) (lf 3288719399)) (node (lf 6241820701) (lf 1130517867491098672) (lf 6241820701) (lf 6241820701)) (node (lf 9445858999802391134396) (lf 90164919877668) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 128657893703776)) (node (node (lf 94905178115550791936065562) (lf 8855464088253328293964) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 107598678076773038304280612) (lf 675614717875765256) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3350935) (lf 1071978764487606346) (lf 3350935) (lf 3350935)) (lf 9150539909450900865052)))) (node (node (node (node (lf 4630618117) (lf 9372026939125384740892) (lf 4630618117) (lf 4630618117)) (node (lf 69823216705583) (lf 8855464092651374805076) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108016365720846534) (lf 6493992579054663139336) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359063)) (node (node (lf 50031738724379) (lf 8855446056262632734764) (lf 50031738724379) (lf 50031738724379)) (node (lf 5436465223) (lf 9372063007504822370404) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735783) (lf 855771894291628044) (lf 140203907735783) (lf 140203907735783)) (lf 125354795368476)) (node (node (lf 57727112241189) (lf 9150666024534118629430) (lf 57727112241189) (lf 57727112241189)) (node (lf 1777753) (lf 138001460477978) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 6493992586751244533782) (lf 17114800375) (lf 17114800375)) (lf 136351925076026)) (node (node (lf 1466419) (lf 123159932829786) (lf 1466419) (lf 1466419)) (node (lf 123710025195735) (lf 1130534361642156102) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249018081) (lf 8191210143922015158310) (lf 17249018081) (lf 17249018081)) (lf 94568469331996))) (node (node (node (lf 5435957261) (lf 9371909852132142661672) (lf 5435957261) (lf 5435957261)) (node (lf 15369609413) (lf 8412724221582542372950) (lf 15369609413) (lf 15369609413)) (node (lf 13282196226605860044840) (lf 74771757088776) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3375461)) (node (node (lf 120957017759892) (lf 117659824472116) (lf 120957017759892) (lf 120957017759892)) (node (lf 15101206733) (lf 137997836189704) (lf 15101206733) (lf 15101206733)) (node (lf 132507192107185) (lf 130849266024460) (lf 132507192107185) (lf 132507192107185)) (lf 128654135607336)) (node (node (lf 92919941079177) (lf 8486421110491804434490) (lf 92919941079177) (lf 92919941079177)) (node (lf 136904298930391) (lf 1130522264463933472) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905708437720) (lf 90162772344858) (lf 136905708437720) (lf 136905708437720)) (lf 125358016593996)) (node (node (lf 7986470967) (lf 139653278580836) (lf 7986470967) (lf 7986470967)) (node (lf 123710025179345) (lf 74768535617544) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260687) (lf 104460584468522) (lf 3260687) (lf 3260687)) (lf 8412553052910864777244))) (node (node (node (lf 14228357269) (lf 8412553061706957799468) (lf 14228357269) (lf 14228357269)) (node (lf 14027382921) (lf 8855446081551400173658) (lf 14027382921) (lf 14027382921)) (node (lf 137454927306978) (lf 8781541966586139164680) (lf 137454927306978) (lf 137454927306978)) (lf 3252619)) (node (node (lf 15033704604) (lf 117659958689846) (lf 15033704604) (lf 15033704604)) (node (lf 102762974726248130400632852) (lf 137998775795724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007715) (lf 855765297221812244) (lf 1007715) (lf 1007715)) (lf 139649520484396)) (node (node (lf 26941055131661) (lf 8855464078357723643962) (lf 26941055131661) (lf 26941055131661)) (node (lf 137453853442267) (lf 138001460477994) (lf 137453853442267) (lf 137453853442267)) (node (lf 14020074998952721350716) (lf 8191210140623480274976) (lf 14020074998952721350716) (lf 14020074998952721350716)) (lf 126458199326806)) (node (node (lf 991287) (lf 8855401037858544992332) (lf 991287) (lf 991287)) (node (lf 6913040483) (lf 675614712641273864) (lf 6913040483) (lf 6913040483)) (node (lf 3195179) (lf 8191291221909447508030) (lf 3195179) (lf 3195179)) (lf 8412634117704157593628))) (node (node (node (lf 2214780937) (lf 8412634126500250615852) (lf 2214780937) (lf 2214780937)) (node (lf 12175328519692063694914) (lf 9150612004428334268512) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16175177957) (lf 972858889278226444) (lf 16175177957) (lf 16175177957)) (lf 3359103)) (node (node (lf 125906229502117) (lf 8634031089679745056822) (lf 125906229502117) (lf 125906229502117)) (node (lf 52232641372183) (lf 720658412006014998) (lf 52232641372183) (lf 52232641372183)) (node (lf 958565) (lf 738671707715567636) (lf 958565) (lf 958565)) (lf 1490998)) (node (node (lf 4228243499) (lf 131955086458956) (lf 4228243499) (lf 4228243499)) (node (lf 14832853197) (lf 1130534360165761072) (lf 14832853197) (lf 14832853197)) (node (lf 69826975096895) (lf 792723699337134116) (lf 69826975096895) (lf 69826975096895)) (lf 126459138850916)) (node (node (lf 137451705688242) (lf 9371981929517390020684) (lf 137451705688242) (lf 137451705688242)) (node (lf 130307497435301) (lf 747672307484540936) (lf 130307497435301) (lf 130307497435301)) (lf 3227975) (lf 8412697168098940895260)))) (node (node (node (node (lf 42333143965709) (lf 102265856147496) (lf 42333143965709) (lf 42333143965709)) (node (lf 139650796044470) (lf 9150621005030519259220) (lf 139650796044470) (lf 139650796044470)) (node (lf 1108016365720617126) (lf 6494001586253917896712) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3359067)) (node (node (lf 10404368998033204142098) (lf 9150611975841031946284) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 6375989323) (lf 9150666050922397696102) (lf 6375989323) (lf 6375989323)) (node (lf 131957436268774) (lf 87967909806092) (lf 131957436268774) (lf 131957436268774)) (lf 136349911810076)) (node (node (lf 2751782921) (lf 116560715481146) (lf 2751782921) (lf 2751782921)) (node (lf 66526963769431) (lf 138003205521434) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783975) (lf 7674701301061115166742) (lf 17114783975) (lf 17114783975)) (lf 1753174)) (node (node (lf 12550840499) (lf 136354072559706) (lf 12550840499) (lf 12550840499)) (node (lf 123160269373654) (lf 16845176906) (lf 123160269373654) (lf 123160269373654)) (node (lf 3252619) (lf 8781541983078813581350) (lf 3252619) (lf 3252619)) (lf 8633850931400998748188))) (node (node (node (lf 3288604689) (lf 9150611973642008690728) (lf 3288604689) (lf 3288604689)) (node (lf 1630279) (lf 8486529212276024311894) (lf 1630279) (lf 1630279)) (node (lf 59930564976683) (lf 792708306174345224) (lf 59930564976683) (lf 59930564976683)) (lf 3506533)) (node (node (lf 2214846487) (lf 128654940913716) (lf 2214846487) (lf 2214846487)) (node (lf 131956429430988) (lf 137997836435464) (lf 131956429430988) (lf 131956429430988)) (node (lf 141303419117745) (lf 972881979022753804) (lf 141303419117745) (lf 141303419117745)) (lf 98967589650476)) (node (node (lf 92919873962120) (lf 8634031091878768312378) (lf 92919873962120) (lf 92919873962120)) (node (lf 16711950553) (lf 1130500274499485732) (lf 16711950553) (lf 16711950553)) (node (lf 1007723) (lf 1071947978161569818) (lf 1007723) (lf 1007723)) (lf 136353133035596)) (node (node (lf 105015642742935) (lf 139653412798566) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709890961569) (lf 74769609359368) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195163) (lf 936857579513495594) (lf 3195163) (lf 3195163)) (lf 116558702215196))) (node (node (node (lf 3691175955) (lf 9371783753541599313964) (lf 3691175955) (lf 3691175955)) (node (lf 14564335753) (lf 9150612001129799385178) (lf 14564335753) (lf 14564335753)) (node (lf 7315742797) (lf 8781650052977196253192) (lf 7315742797) (lf 7315742797)) (lf 3449251)) (node (node (lf 2885984291) (lf 126456051843126) (lf 2885984291) (lf 2885984291)) (node (lf 119311307530389) (lf 137999446966284) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056437) (lf 972858889278275604) (lf 2056437) (lf 2056437)) (lf 112162266251316)) (node (node (lf 26941055082509) (lf 8855473085556978401338) (lf 26941055082509) (lf 26941055082509)) (node (lf 6510321755) (lf 138002668585002) (lf 6510321755) (lf 6510321755)) (node (lf 2056381) (lf 87967910150176) (lf 2056381) (lf 2056381)) (lf 125358956118106)) (node (node (lf 1531963) (lf 8855419052257054507084) (lf 1531963) (lf 1531963)) (node (lf 7181459491) (lf 6493929528659879837704) (lf 7181459491) (lf 7181459491)) (node (lf 3178801) (lf 999903577860980798) (lf 3178801) (lf 3178801)) (lf 9150503880653881835548))) (node (node (node (lf 5972877321) (lf 8265096202707324796972) (lf 5972877321) (lf 5972877321)) (node (lf 59928820162635) (lf 9371981940512506298464) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906676909) (lf 792716001010696204) (lf 15906676909) (lf 15906676909)) (lf 3539327)) (node (node (lf 125356406571173) (lf 9150548930943806783542) (lf 125356406571173) (lf 125356406571173)) (node (lf 122610110881991) (lf 1130500273559961622) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007269) (lf 855765300040679444) (lf 2007269) (lf 2007269)) (lf 128655075131446)) (node (node (lf 7449600047) (lf 123159530176596) (lf 7449600047) (lf 7449600047)) (node (lf 15101304989) (lf 1130517868430622782) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902398014) (lf 7305766427282834440228) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 139653278580836)) (node (node (lf 4094124061) (lf 8486466160781729382484) (lf 4094124061) (lf 4094124061)) (node (lf 1099008066820014244) (lf 972852292208508936) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3195211) (lf 8412724189696705167388))))) (node (node (node (node (node (lf 286739) (lf 8855464061865049227292) (lf 286739) (lf 286739)) (node (lf 12685107373) (lf 9150566961834990714964) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 7305631303900850290696) (lf 57731273252903) (lf 57731273252903)) (lf 3178833)) (node (node (lf 5972860937) (lf 8265105209906579554348) (lf 5972860937) (lf 5972860937)) (node (lf 1062970472298815684) (lf 9150621013826612281444) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826572574823) (lf 104457765601292) (lf 69826572574823) (lf 69826572574823)) (lf 102265050841116)) (node (node (lf 127005875314855) (lf 9371927874227233570870) (lf 127005875314855) (lf 127005875314855)) (node (lf 122609976533143) (lf 1130525562327777302) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147479) (lf 720658405899059222) (lf 8121147479) (lf 8121147479)) (lf 117660227125306)) (node (node (lf 11216124826914795094032) (lf 136353669906516) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332690034775) (lf 1071961172771455038) (lf 53332690034775) (lf 53332690034775)) (node (lf 9445881521099734106302) (lf 7305703377987562766374) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 131957099724906))) (node (node (node (lf 9887652997286160605188) (lf 123156577386536) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 5033746499) (lf 9150666041026793046100) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642343) (lf 7969741112153366380552) (lf 66528037642343) (lf 66528037642343)) (lf 3277151)) (node (node (lf 18143888236557) (lf 9150638997438796218412) (lf 18143888236557) (lf 18143888236557)) (node (lf 1712209) (lf 9372063014101892137072) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 891803990382395404) (lf 62129856913489) (lf 62129856913489)) (lf 1376296)) (node (node (lf 2751766537) (lf 126456320278586) (lf 2751766537) (lf 2751766537)) (node (lf 8120901717) (lf 1130500274231050272) (lf 8120901717) (lf 8120901717)) (node (lf 16577650871) (lf 972859989864153110) (lf 16577650871) (lf 16577650871)) (lf 1966192)) (node (node (lf 1098981675319574676) (lf 131956428636256) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1843297) (lf 118755511042136) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 855780690384781354) (lf 3211529) (lf 3211529)) (lf 100066027552796))) (node (node (node (lf 5570256915) (lf 100067101294636) (lf 5570256915) (lf 5570256915)) (node (lf 12027736550504854511682) (lf 9150639020528540401750) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 109412288176133265261609002) (lf 855758700957646856) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3244399)) (node (node (lf 4228112407) (lf 8634112153373526245428) (lf 4228112407) (lf 4228112407)) (node (lf 14430150867) (lf 1130512367248523272) (lf 14430150867) (lf 14430150867)) (node (lf 1153054011731607728) (lf 5903633724897170210836) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 119858310889516)) (node (node (lf 58827831861283) (lf 8412697184591615311930) (lf 58827831861283) (lf 58827831861283)) (node (lf 52232909905995) (lf 1130512369261789222) (lf 52232909905995) (lf 52232909905995)) (node (lf 2056411) (lf 972881979022753818) (lf 2056411) (lf 2056411)) (lf 125358553464916)) (node (node (lf 1107989974220062870) (lf 8043735291414593568844) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9445746397716005191888) (lf 999873890375270408) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3522845) (lf 7305793463174249873470) (lf 3522845) (lf 3522845)) (lf 126454307012636))) (node (node (node (lf 1753239) (lf 123156845821996) (lf 1753239) (lf 1753239)) (node (lf 118761216049288) (lf 9371981937213971415130) (lf 118761216049288) (lf 118761216049288)) (node (lf 7315693645) (lf 81366679191564) (lf 7315693645) (lf 7315693645)) (lf 3375485)) (node (node (lf 29140078370853) (lf 8043699250522946633782) (lf 29140078370853) (lf 29140078370853)) (node (lf 9003002018649834406036) (lf 138001460477964) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056419) (lf 7010483405318030360596) (lf 2056419) (lf 2056419)) (lf 125356405981236)) (node (node (lf 129754989985965) (lf 9150666026733141884986) (lf 129754989985965) (lf 129754989985965)) (node (lf 6510321741) (lf 1130507971886301232) (lf 6510321741) (lf 6510321741)) (node (lf 1941725) (lf 747687705076613156) (lf 1941725) (lf 1941725)) (lf 139652607492186)) (node (node (lf 32439015923739) (lf 9371954907919625748556) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 7674521149379438624776) (lf 1876069) (lf 1876069)) (node (lf 3473723) (lf 8781587036667273412678) (lf 3473723) (lf 3473723)) (lf 8486457122796149047324)))) (node (node (node (node (lf 872488965) (lf 8855491083462813499420) (lf 872488965) (lf 872488965)) (node (lf 12684992669) (lf 8855446078252865290324) (lf 12684992669) (lf 12684992669)) (node (lf 127008828350631) (lf 720650714149552136) (lf 127008828350631) (lf 127008828350631)) (lf 3391829)) (node (node (lf 729121) (lf 8855419034664868462636) (lf 729121) (lf 729121)) (node (lf 129757137707204) (lf 9371999957110039068772) (lf 129757137707204) (lf 129757137707204)) (node (lf 110621361574202983892762670) (lf 130849265893388) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 117658213859356)) (node (node (lf 1384489) (lf 8634112154473037873206) (lf 1384489) (lf 1384489)) (node (lf 9076770979996205891734) (lf 137999849668634) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523800631) (lf 8191075027137100775446) (lf 8523800631) (lf 8523800631)) (lf 126456320278586)) (node (node (lf 16107577516) (lf 131955757547606) (lf 16107577516) (lf 16107577516)) (node (lf 69825364451415) (lf 1130522267014070342) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067249) (lf 8781442903887011250214) (lf 17249067249) (lf 17249067249)) (lf 139654083887216))) (node (node (node (lf 1140957193) (lf 136350717116456) (lf 1140957193) (lf 1140957193)) (node (lf 1613893) (lf 8486484176279750525014) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 792708304429465608) (lf 62129454227497) (lf 62129454227497)) (lf 3440993)) (node (node (lf 85837127663781805736230924) (lf 102266661453876) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12396716465226540220432) (lf 138001460928574) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129454063665) (lf 4966400012) (lf 62129454063665) (lf 62129454063665)) (lf 123156577386536)) (node (node (lf 57727649128457) (lf 139650460008506) (lf 57727649128457) (lf 57727649128457)) (node (lf 14564384981) (lf 1130512368859136032) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315284696) (lf 891800691847462938) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 117661435084876)) (node (node (lf 1499191) (lf 128658162139236) (lf 1499191) (lf 1499191)) (node (lf 12986944728738600517712) (lf 138004682096744) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 1071953475719790634) (lf 3162383) (lf 3162383)) (lf 102265050841116))) (node (node (node (lf 5704687637) (lf 102266124582956) (lf 5704687637) (lf 5704687637)) (node (lf 14564253893) (lf 8412724223781565628506) (lf 14564253893) (lf 14564253893)) (node (lf 1126030764565946594) (lf 882780298721918984) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3482023)) (node (node (lf 6509830173) (lf 9371783759039157452854) (lf 6509830173) (lf 6509830173)) (node (lf 1744981) (lf 1130525561388253192) (lf 1744981) (lf 1744981)) (node (lf 1007735) (lf 738671705165348884) (lf 1007735) (lf 1007735)) (lf 128654404042796)) (node (node (lf 10994736881380318601250) (lf 9371927876426256826426) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 104576584825608357357961242) (lf 1130525563401519142) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 893021) (lf 7010555469509138186272) (lf 893021) (lf 893021)) (lf 119861129461846)) (node (node (lf 8120623157) (lf 8634031101774372962380) (lf 8120623157) (lf 8120623157)) (node (lf 9445746397715736690848) (lf 5903624711100845686792) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3309863) (lf 891817186803892286) (lf 3309863) (lf 3309863)) (lf 139648446742556))) (node (node (node (lf 2214780949) (lf 131952938975276) (lf 2214780949) (lf 2214780949)) (node (lf 12175256455500821782594) (lf 9372026973210245202010) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15906726117) (lf 891794094777597964) (lf 15906726117) (lf 15906726117)) (lf 3473789)) (node (node (lf 99517413531813) (lf 8043735279319965663286) (lf 99517413531813) (lf 99517413531813)) (node (lf 48934106488855) (lf 138003608223756) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 7969714097152671875092) (lf 1728691) (lf 1728691)) (lf 136351522422836)) (node (node (lf 4228259887) (lf 117661435084876) (lf 4228259887) (lf 4228259887)) (node (lf 6241755165) (lf 1130522265537675312) (lf 6241755165) (lf 6241755165)) (node (lf 2089087) (lf 972867685371428900) (lf 2089087) (lf 2089087)) (lf 131956428636256)) (node (node (lf 1126004373065261234) (lf 9371972922318135263308) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 107598678076771388835266596) (lf 8781325793804024987656) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3547567) (lf 130849266532426) (lf 3547567) (lf 3547567)) (lf 9371900838335818137628)))) (node (node (node (node (lf 1122313) (lf 9372062967922403770396) (lf 1122313) (lf 1122313)) (node (lf 69823216705567) (lf 9150611997831264501844) (lf 69823216705567) (lf 69823216705567)) (node (lf 1108016365720846502) (lf 7969732104954111623176) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424599)) (node (node (lf 50031738740763) (lf 9150593961442522431532) (lf 50031738740763) (lf 50031738740763)) (node (lf 6376005711) (lf 8855491124144743727206) (lf 6376005711) (lf 6376005711)) (node (lf 140203773485287) (lf 891800691847462924) (lf 140203773485287) (lf 140203773485287)) (lf 126454307012636)) (node (node (lf 3288670247) (lf 9372026953419035902006) (lf 3288670247) (lf 3288670247)) (node (lf 53332287348821) (lf 138001997414426) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 7969741119849947774998) (lf 16712130791) (lf 16712130791)) (lf 139650460008506)) (node (node (lf 3959857203) (lf 125358956118106) (lf 3959857203) (lf 3959857203)) (node (lf 140202833862875) (lf 138002668585034) (lf 140202833862875) (lf 140202833862875)) (node (lf 17248952545) (lf 855775195645329446) (lf 17248952545) (lf 17248952545)) (lf 7527046286976412385308))) (node (node (node (lf 2214731785) (lf 9371954888128416448552) (lf 2214731785) (lf 2214731785)) (node (lf 15369674949) (lf 8486511197877514797142) (lf 15369674949) (lf 15369674949)) (node (lf 1925227) (lf 999873890375516168) (lf 1925227) (lf 1925227)) (lf 3391845)) (node (node (lf 120958896832669) (lf 119858847760436) (lf 120958896832669) (lf 120958896832669)) (node (lf 16174948557) (lf 1130485978969063432) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363505) (lf 855780690384781324) (lf 141303419363505) (lf 141303419363505)) (lf 131952670539816)) (node (node (lf 97318121824393) (lf 8633995063081749282874) (lf 97318121824393) (lf 97318121824393)) (node (lf 16711885015) (lf 1130525562998865952) (lf 16711885015) (lf 16711885015)) (node (lf 140754200461528) (lf 792723697592205338) (lf 140754200461528) (lf 140754200461528)) (lf 126457528238156)) (node (node (lf 3691307031) (lf 128658296356966) (lf 3691307031) (lf 3691307031)) (node (lf 123710025179297) (lf 720650709317550088) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293455) (lf 1071961172301299754) (lf 3293455) (lf 3293455)) (lf 8633913981795782049820))) (node (node (node (lf 14228553877) (lf 8633913990591875072044) (lf 14228553877) (lf 14228553877)) (node (lf 14564253833) (lf 9150593986731289870426) (lf 14564253833) (lf 14564253833)) (node (lf 1941613) (lf 936823494653067272) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 15033704604) (lf 119858981978166) (lf 15033704604) (lf 15033704604)) (node (lf 102762974708232082422267924) (lf 16844537868) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007699) (lf 891794094777647124) (lf 1007699) (lf 1007699)) (lf 100067638165556)) (node (node (lf 33538124898341) (lf 9150611983537613340730) (lf 33538124898341) (lf 33538124898341)) (node (lf 137453719216338) (lf 138001863180330) (lf 137453719216338) (lf 137453719216338)) (node (lf 2105595) (lf 855771897110446112) (lf 2105595) (lf 2105595)) (lf 131955757547606)) (node (node (lf 434217) (lf 8265123241897275113548) (lf 434217) (lf 434217)) (node (lf 7181475939) (lf 5903633718300100444168) (lf 7181475939) (lf 7181475939)) (node (lf 3244331) (lf 936853183077679166) (lf 3244331) (lf 3244331)) (lf 8486421093999130017820))) (node (node (node (lf 270359) (lf 8486421102795223040044) (lf 270359) (lf 270359)) (node (lf 1679437) (lf 9371972933313251541088) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 81370839941132) (lf 16175177933) (lf 16175177933)) (lf 3383707)) (node (node (lf 98967590600869) (lf 8855392018564662329398) (lf 98967590600869) (lf 98967590600869)) (node (lf 65426780905495) (lf 1130491477466808342) (lf 65426780905495) (lf 65426780905495)) (node (lf 958549) (lf 7674584206371291693076) (lf 958549) (lf 958549)) (lf 112162400469046)) (node (node (lf 7449468971) (lf 139651667968076) (lf 7449468971) (lf 7449468971)) (node (lf 14832853149) (lf 1130511271360757822) (lf 14832853149) (lf 14832853149)) (node (lf 69826438225983) (lf 7969786163542802956324) (lf 69826438225983) (lf 69826438225983)) (lf 128658162139236)) (node (node (lf 1548349) (lf 9372062994310682837068) (lf 1548349) (lf 1548349)) (node (lf 1099008066820260036) (lf 74769609474056) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3260743) (lf 8634058096983858167836)))) (node (node (node (node (lf 42334217707533) (lf 112161460944936) (lf 42334217707533) (lf 42334217707533)) (node (lf 17047216314) (lf 9371981933915436531796) (lf 17047216314) (lf 17047216314)) (node (lf 9076870067985174806694) (lf 7010510420318724866056) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 10404369013426501156891) (lf 9371972904725949218860) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 7449731147) (lf 9372026979807314968678) (lf 7449731147) (lf 7449731147)) (node (lf 139654084813034) (lf 855774093314916364) (lf 139654084813034) (lf 139654084813034)) (lf 139648446742556)) (node (node (lf 7046766631) (lf 117660227125306) (lf 7046766631) (lf 7046766631)) (node (lf 6510288983) (lf 138003608223770) (lf 6510288983) (lf 6510288983)) (node (lf 17114783959) (lf 7969849206241004863510) (lf 17114783959) (lf 17114783959)) (lf 1785946)) (node (node (lf 12550856883) (lf 139652607492186) (lf 12550856883) (lf 12550856883)) (node (lf 1144037465621479638) (lf 138004682096714) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3318163) (lf 91266445033510) (lf 3318163) (lf 3318163)) (lf 8855211860285916020764))) (node (node (node (lf 5436088337) (lf 8855473075661373751336) (lf 5436088337) (lf 5436088337)) (node (lf 56630687883331) (lf 9371972927815693402198) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076801099) (lf 7969786148149640167432) (lf 61030076801099) (lf 61030076801099)) (lf 3342697)) (node (node (lf 4228128799) (lf 131953475846196) (lf 4228128799) (lf 4228128799)) (node (lf 1728595) (lf 1130500272620437512) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837136) (lf 999903577189629964) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 100067101294636)) (node (node (lf 96768366002312) (lf 8855392020763685584954) (lf 96768366002312) (lf 96768366002312)) (node (lf 1117015867454570708) (lf 1130507971080994852) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1007707) (lf 4966400026) (lf 1007707) (lf 1007707)) (lf 139651667968076)) (node (node (lf 855784546461073558) (lf 131957099724906) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709890896033) (lf 792708304429219848) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277083) (lf 1071965570347876394) (lf 3277083) (lf 3277083)) (lf 117658213859356))) (node (node (node (lf 3691241495) (lf 112161729380396) (lf 3691241495) (lf 3691241495)) (node (lf 118761216065732) (lf 9371972930014716657754) (lf 118761216065732) (lf 118761216065732)) (node (lf 7315742765) (lf 675621309442588684) (lf 7315742765) (lf 7315742765)) (lf 3473785)) (node (node (lf 2886000675) (lf 128655075131446) (lf 2886000675) (lf 2886000675)) (node (lf 117112149942421) (lf 137999715434508) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056439) (lf 81370839990292) (lf 2056439) (lf 2056439)) (lf 116560312827956)) (node (node (lf 90673421238059478307651620) (lf 9150620990736868098106) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6241869909) (lf 138003205521450) (lf 6241869909) (lf 6241869909)) (node (lf 2105581) (lf 972865487422292000) (lf 2105581) (lf 2105581)) (lf 126458467762266)) (node (node (lf 34638710399003) (lf 9371927886321861476428) (lf 34638710399003) (lf 34638710399003)) (node (lf 15504023779) (lf 7010438362724686807048) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 8781650082664010203198) (lf 3211569) (lf 3211569)) (lf 9371864809538799108124))) (node (node (node (lf 729111) (lf 8412670155297269645356) (lf 729111) (lf 729111)) (node (lf 44535388921869) (lf 9150666047623862812768) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906480301) (lf 87963077918732) (lf 15906480301) (lf 15906480301)) (lf 92369446043676)) (node (node (lf 10846928735012546469922) (lf 9371909859828724056118) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 122610110881943) (lf 1130507970141470742) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007253) (lf 8781505944386189901844) (lf 2007253) (lf 2007253)) (lf 136351656640566)) (node (node (lf 1450033) (lf 125358553464916) (lf 1450033) (lf 1450033)) (node (lf 14832804045) (lf 1130522266477199422) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544365527102) (lf 8191210142822503530532) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 128658296356966)) (node (node (lf 4094074925) (lf 9150548947436481200212) (lf 4094074925) (lf 4094074925)) (node (lf 1892455) (lf 999873890375385096) (lf 1892455) (lf 1892455)) (lf 3244363) (lf 8486511165991677591580))))))
set_option maxRecDepth 524288 in
private def p21622 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3bc617680669ddf3bbc2a185491de23be610f8b829def12940c34ef386923bca777ceef06923bd62a18ef38a92087c5bd4ef183ca2d82777c1e51d9d3bb61a48b5a9dd7150c2a2849f1d622da425c8b8c9dd307942a285491dcf11044944ee596a612e45ae4ee396122e240218ee183ca028276fcaff16023b761368eca9d5f15dc7574edb96ca2ace2bb899e81c30d8c0f285390a8615142a4844106920d2c1368965029a053c1388ab30ae6080c0704b07960e0d245804ed996120a7c5804ed796b23ac476a4ead9d5a05d40bb8b791d622e22756cb5516b23ac47564ed596b60a7c5b24ecd9d5a3b32769c5430a8a127c75884b917220a5c5c64ed197060d245bd4ecf96b60d245b04ecd96aa05dc5c44e9389ce137c071c4150215038607180e108d637f2591c49b1d262c8a765c44104e93ab60ba8eac9d93080c6fe4eb18a861514758426d82ea0794004800b014209b40a74599825e166272ece5d172a0a6c5cf4ec78b5e00b2762c1e5109d3b0e759816f16a93b0658880df02013afe14e8b189d7b0a745bd417b9d7a05ec0be8b449d7b2d440bc8b889d7715dc1a4899e9c9b11044a441019c9a040275cc44116a9194e335865309b53ade2a385430a92235c4cf821312413ad617683a7073d3ace0ba816b16cd3ac620984a29d5f11045cd4ead82fa2d92755c5570ab21294260841316b22da45bc81750072061a730c3ff0485391e1d582b2854b0a9472341039cc2040a728c121170918a6006802d1ca2166a2dbc5b70292176631485d89d4f3a9c5914ea98bea0902753c1e516c939e673c802c9ca707940168e5301350c4601682ad062216ba566cb5303ca2d9a03cc07915993a960f28148956f2adc01645e38cd6178a582c4ab137d126e24d810f00362c1455c4b3589d2137c0e04b05964204c424d4af78aaa19643358668956f19242da407980f22bdc0468ab680f301f403c8aba959b2c1459a807515993a8e2fa8e63844e0902462c4b9093d168e2d186128cb7197432d46198c3218cc33d460f8cd6183a24dc5451056231424d8e629d4312ac4b14e638aba15642a281670d9d126e46285cf1d3a2c5474f8e9b031213a426f849b020e070224dc5430a8a126c7318b229d3f15144364e9b8a86151474d8e9e918b231474ec5450a9224a274bc3ff1193061c2528498918f2dec14f8b88918b3a5c58882111d3a2312008c0110031231646284e909be15144638b1302aa2b5a463c1330382237a462c55d09ba13a427384df0aae15642a28b0d034a3a7c0e081070a622c841fc8ea1118a231c21188c89d43151407689ae9d3f151446f4e9d8a86151474dc21313813a660a98b0c9d2f173c58a4e958332084c0f54e939622110458c4e039c062ae2748c5470a86155c2ac854507723a12747c549043d3a3627384df0a86151420d84a29d0b132424f4b3b9d0a2bcc05d8af68ba7198c2e94adf96762b7c5714b3b82ba055459d4e8b88822d22744c29f169116e601685b900c53a1e020802c8bc319dc2f043c18782036254bc403152d398e2a28543136e398c24389c09d0b02f40608b0a95bf054c56f4e83969210245c54e499c9206126fec4db0aaa37f432846758aaa37f433a4e819bea18d273fcb8d1cd22e8273ecae91cd22bba730ce610b9539ee2428a669cf316bc33185a89cef15242a2854312c212144ad4e5d853e0a8c5c5459d8b6600b22ccc02d0b5e16cc2cc859d0b4a17d472e80189ceb00b412185b31ce719542fa4e71844e2e5a737c0df020139b611382429cd7089c17a82469cd3151c2a183070749399e2d585df8cca177a732c4a91cc715142a189c3137e122c4dc45b98b72398632a85b29cbf03040628b069cbb001412145bf8c9216fa72dc0a301a5396633285bc9caf12bc5d74e558cc617c2729c5bd1ca319942d845cf8a92150c10f459f8b3e173a727c6790c8719ac3214e4d8b9e00b42cf85b681ff037c07f4e4b8306392601685dd0cc616ba723c29d173d19362ab84df09ba14c22d0c5a10c993916281857b1bef37dc2964e43854e0a1a720c58f092a161a71fc4ff04660dfc1724e3d89fe0cc4299466189f60cec29745a38b46198271dc369019e0ec2056c095015938e62818e309c6f14040cd81a69c6b13ec2c9852e9c670ec427b82c10c5e184416a457d8a1e15f2718c53b0af938be15384be8b87170c308c65d0c2138b627d85170a6117a631186330bd138ae27d852e9c53183430ac6770c29389e289831f00c20be2325c53b0af212c433a86770c95389627e83f70ace0b92711c58d0a61388609c801a8a6f165429b41f38a92081c0f94e1f8a9207ca2fbc5f70c9216ea70ec205033a06921f8c4f507e2386e2aa86390cba19b270cc52f0a2e14641254e1786f60a3270ac4e109d60c32709c00504820f141574e118a2e14d2707c293056138361a085430772380a705c37b0521382619e85369c0f13ec29b4e0589f6145429943c58be20c46331860686170c44271830a877f0f141df856c9c072b241a48ace9c03140407983fc87730ee41d04dff8706083c2b6461d869a155430e8dfd8cee199a6fdc53f08ba09a422446378cb2176e335863682bf14fc1b0846b02be15542ed864f0cdd37e61bd856c9bef195c6fac6770ce937ce3e581fd125536566ef8dcd081236526f8c823063a209a296c4f30a59) (ReplayFast.packedGroup 6 0x192431385b10cca17f406180e116ca2d842bb839107522d6c5af826f049e09e45ab4b958a8e150c2a48b91172a15dc4a781e516b1250e06180e10a8e150c2a285491d1a127c25184a507fe3c145a78b4102ea0794016894f0b5e092433189430c0e0e341594f05818605e477ac11d020300b42d786630b4a006400181009d573b2c5aa4e51800a394400c4ea98aee0e4a74ec5af0cc616940028e83823a006211fc0e10a8e139c26f85430a8a08f414a8e8d02f6107c11f8b83168a2e240628409005a299c53085af0b66121433186550c0e17d4159838d160108fe11e8e8d02f60a54061802d0b6619542fa8b010b6619542fa85b10cca17f426f823d09ce107c14a80e1047e090c74e8e8308123b2c5a04e9d8b6619542fa829501c2137c11e84e7083e08fc1218b51080e2eba11fc5470a86089c11f8b9b173e15dc5334b01847a090412282271d062e7a114c0c301c2002411380a103ca2d6a070c0e11602173c1144b998c0e0aca114cb9901c2151c2a183a5045239fe5bc8e6905fa2bfc03e8b7e9cef151c2a183a50a8a3a3412484a2973303842a38543074208a45cc85cf1cee02345d4c5470a862ea273bcb7d076a2dfa707c23d1d192ea65be83b916592cee2a1854901762cec59681bd04452e8e32a8ea8973308a477a822901c2151c2a183a505da0e841d38b9317120a542a28549044e09042f885f50cc6195430385b3055a09fc1348b99005a025c3884b9982ee2b8a5c9c2950a86151424f84a3094a0f161ff83c4969b151c2a183b90b9e2df24aec2a3047a151c2a183a505da2d34113895c969b0a8c5a643c5848a0f14159495d9d060912304c4a50a8615142a48965090e16b62a48e7712b916ae007822704fe00a42d685ab0caa19942fa86091e2508a60708229160300dc017803b0a8e150c57683b915b92bae2a3854315da0ee459242299e2203842a3854304520e9421d8aeb171639a417e8b9316012bae788822903ca09ac74e443b83ca08f414d82951cba2bac5cb42299e2203842a38543045210ec7748b8b1cd22c041d282fd172701f45cc443b84523c440ba80c3005a16bc33186070bba084407085470a860e941768ab116e62d1c21d85d7171639a45804b738a8e150c1d083a70a8a3ac424f84a316e62da45c9812f1d552ac62a38543074a2e5455882fd00fa2ea25b9c17f0a861514775849f094a0aca21dc54701c2150c1d083a7074a0bb47888175018600b42d886650baa16bc331860703ca0e142a28b4701be053c13485d7156210ec5848499094a383c15d8b039cfe2c0a584c3ff020204640908b7295632e547348b088baf030c2eb443b805a16bc3318607042213a426f8549087618745ca8e6903922c240dc86f28c3b150c2a2849f094612e41ff8f05174510ee2a3854307420e9c15642299e2205d4061802d0b6619542fa85b10cca079407083850a8e14e42a18f171dd22ac41d282ed048217542de8009001608a404d814f02920d8c101843b0c393c5e7888175018600b42d786630c0e079407085470a86151478b8b9f093e2bac1d084a5172e3c661d382b29e2f3c440ba80c3005a16cc32a85f50b6219942ea85bd01c209b45a64f138a8e150c1208eb505593c460708f071daa3c440be80c301c2151c2a1802d0b6619542fa8b5b1e263c565ac8e6915f60e9417e807d16bd3c4e1138b4d8a8e150c7894b478a8e150c5a38e6915f20e9417e807d16992dbe5b7807d15f93c4e1d282ed048116e60be80c3005a16cc32a85f50a8e150c5ad8b411e262d6473485b915f53c4e2a38543044e102412382ed07493c460708f0716c916e61d2804303720bb42dc4f078186151c2a1854507420e9c7838eb1093e2d6478684a51dde17c42fa86630caa181c2d982b3005a05bc7724f078a8e150c1d28e5f1e163c1c7868f0f9cd20bf45af807d15f53c365ac829b16b53c2e0b7817916853c1e061802d0b6619542fa8eef16b23be62a38543074a0bb40618e691682175c57d4eef8a8e150c1d282ed1cc62d6a72fc5470a860e9417680c309ce137c2a2817f093e128c20d8e6916b62d047728afb02f20a4c2ebc043037216e2070ce5f01c200bc57740e19cbe2e6c78385d71cbe2eb414f80c302fa00b42d886650b7a17542fe8b6108820794070814f000e026a5c4c5cf1711397e1a485d716b63bd45cf85430a9207942bb8716973b06c45a445d79df22e745cd8eef002e150c2a28549093e12e45b88bab025e2d842eb80c31cbe2e0c11181bd027e1a922ebc16b025e00e42a1854509460ffc7848b911d622d3c06f8e6f0202172c13586550bae053a784c0390536166277ccb9d1742150c2a48b611e12030c77c4f09973a2e6c77e8f078b9e2e0a782c121020139b61498e6c9dfb150c2a284a307fe0a4c01d8175005a16c42d986650caa16f42ea85f50b9609b41218b911d622d3c77e8baa9e0700e40178ae49e0300e415084070b313bce01685af0cc6181c1574b9d8a862e747794aeb8a8a150c24f84b916d615742ac854915d52e761a48eef0aba150c2ac85450a922e7424f84b916b62dac575caeb02ce05543604eff95d6059c776c1551d892e767768175069203142a18545172e00ec14b802d0b5e16cc33186550c0e17d42e5849f094612941ff8efb17163ac45a48b9d1dfb04847374efb852e00ec15983870489)) (q (ReplayFast.packedGroup 6 0x2ea430e40098b9e011c0708b67018600245ba817d005a16c433285bd0baa17f45b58edd16a500260238b670186000402280091dd501160238b6701862ab407085470a72150c2a285491e162d0c01685b10cca16f42ea85fd02fe2da45b585ab16a62b340228b7082ff011c5b380c3001300245a94001808e155c2ac82a70002132414c8293173e150c2a2849e8003173c15380470aae156413e84c5072203842a385430a9205fc10a80010956189c4a5857103ca3c52000c27d1d9a038415380470aae1564262817f042a030c01685b10cca17542de85af0cc6169400042158a8e15145c48b5509560852000cb651d4e0002313c5470a8612ac2bb8a6e82ff0a9c02385570ab209f426280e102fd16ae2a38543074a0c1c17e8b6e891b011c120410182de04021c8c5cf07210f1673d8a6087230a9c02385570ab209f426280e10a8e150c0bf8391018618745c483a5074212ac17982ed074e0f121c8c27d01c2011c15385570ab213140bf854707222e242558762872309f4766802d0b6219942ea85bd0b5e198c30385a501c2011c15385570ab213140bf839103ca00021c8c5470a862d942558a6f056615dc1d383a116c10bce255809284fb011c15382418a86155c2ac85451d0900260238eb3005a16cc32a85f50b6219942de80e1159a0284004804304823bc457e4101805a16bc33185dd0a8615145a081191d2e040210acb7b088229a2000c0e10a8e1524050894b0002001c00c8181029105fe2a385430a8a15245668b751292253c242894a8127151c2a1854514de29a42458a62808f03842a385430a8a05fc0238093042a09f476b8eeb05e22e243b3848d0ec10bc6070827a84fb085411e829b172e023472e4215852a0a641498b9f1d622e2a049c047012608540618b3b0b9e2d3430e42158a86152410f82150126011c0bf80e11dd60a94462822d04f7151c2a483a8845b151c2a18b6515662d52115c5470a8615240f28577129d08562e7809301c208ac766802d0b6219942fe827d045a024c1158ecd005a03842a3854907520852115c17f0a86151424f84a3011a3b941ff8b7d1ce205d473a42158b6a192431385b10cca17f407085470a72150c2a2854916ca2aac2bb8ea9129e29ac1c882f305e22d6c0f181df087e10e4113826f06ce37f2049c0e10a8e150c2a48215018603042e7861d15fe0e94183870916f22b9c5bd80930b5508562e7804701c20854756802d0b5e198c2ee8607045609ec15288c581c2151c2a185490ae20e941d48f0f16b115c62a385450a922d845d681e51c9a2e6a13dceb116e62e42115c047042a3ab401685b10cca17f407085470a72150c2a285490ae209ec5578b55171208ac5bd4571808e03842a385491d622de41d48b58842b038410a85711d9a00b42d886650bfa09f4116c5b30caa17d42d886650bfa16f407085470a8608b41d282ed048223140048ee0845b03845d68b61045a2e6a2b8c9430ae22e0a4a1c5470a860e941d082ed074e2e4a2b8cb611dfa2e6a10ac0e1042a3b3401685b10cca17f413d827d96aa2e241168b7a84f703842a385430a921c243b385771d4d085615380e10ab6151c2ac821515ce0a345bd822984fe1cc210ac5430a8a128c1ff80e10a8e1524384876704520854016422d844e3b2a115c4411d5625245358273045608b40f381e10ae209ec13e8dfc918b16cc32a85f51ddd187606180c5170508fe153855b0aae03341d583cd047d0ab65968175164908fe2a385430a8a15244a28a5914a6051410a8b54845316cc32a85f50b6219942de8e6d048608a45bd40478a863a3c0234103820600b2023c23f008e2df4070808d054b2e245bd85470a8a3ae43b0408d8a8615144624047847e03842a384e909be150c2a28047011a250c1528e5d1cd2072476c8ab11d1206e4483848d12090a9611e8e5c811b02341528bad053e2e6a046c5430a8a127c25c8ba1053a2e5a023c0c301c2011c4a1817b005a16cc32a85f5013e25745a38047047e030c070894302f600b42d986550bea027c4ae85470a860e841d282ed070a005c2eb8b0307720ed40468e6900f10236597808d171d027e2a38543074a0bb45808ab0808f030c11f804701c2151c2a185450a92027c15681e512923abc4a742ad96c203842a385431565027e07085470a920ea45b240478a86151424f84b916962d740bc80df0c39011606f826d1292253c04f80a1029209bc21e84430aea0dbc02380451d9108fe11f82ad05320a4c73b8b9e855b0ab45a2823f01c2151c2a183a5074239dc17683a7171239fc2a384e709be150c2a2823d1602102420f85f114ce2984331848517312e562f98ae98cca17f2156c23f01c20ab414c829312862e7a156c0c3047e03842a38543074a0bb44a1817b005a16c42d986650caa16f42ea85fd0bea2c041568ab1168e39a42eb8edf0b710ab62a38543074a0bb40708943018600b42d986550bea2c042d786630c0e0e841d382ad171609fc57449438a8e152472f83a983ca1c2211fc0e1075208fc5c18b45018a2dec4a1817b171200b42d785b10cc619942d285fd1ca23aaa4a1c5430a8a128c1ff8b5502e63bd21d4c29705262e6a11fc23f01c2151c2a1894302f62e541d48b4f15662d421d4c0c3005a16c433285bd0b5e198c2d280c301c23a741d481e50142000474143a98b6a) (q (ReplayFast.packedGroup 6 0x11406881c9925209a415a891a81a3030c27484df012a03442e486490b6a00b41358f0d1d3639a40e442a584b20a3a13ec0c30a8e15145a98ae3164a029c01980d10f921f042e4826b156d09ee2da802c8203002404f407980f22dc204fc55d0ab615642a48167016e04040f2827b013e0d247768aee84f7151c2a48b2715ca2dc405383490f6104062a38ae3164a2d8405383490f81032e00480cb168207945a18b41169615742ad85590a92059c1468ae104fe055442840cb80120404065423d85263a1a116c4c90453106c24c41018a8e150c1d282ed07420e9c1c28f0b0aba156c2ac85450a92059c146810103ca08a45b68aed02aa215c429826910a108a6061829304522b94020802d0bae16cc56a86551d4639f2114c293018600d413f83108203151c2a183a505da3c2c0618b5315c62d740198293005a3be42d98b590caa3a8a065c55d0ab6151c2ac854902ce0a3406581e503c604045b68ba102aa0d2442941e380f22bba080c5470a9209fc428893102aa0d245b840cb8a8e13a426f85430a922b8c5b08b5d069209fc49889df042607044734093852600b4020803f164d00de2ab855b079a00042a385491c062b3c5658abb07562512008ce790055002627384df0a8a152400480111646030c060861d16f62d145aa8b8915fe39a4220841f16f200dc204809712b500460658b15018e00440498af28197030c060861d15fe024e7348e8c8013002427484df045a07240498b23019604045bd8b4517122bfc22081b70086037c2a385430a8a241476883a505da018c2dd86490b9a04142028b84820313a426f81c903c606c408041e383ca1524379410183662be2065c093164613a426f822d0392002400085470a862af45aa8b5b16822bec5b281b9053e032c0f183a505da175c12a810083c7151c2a18b611d9e15dc48340cb96ca2aac2a384e709be14e42a185450a922d6420f80cb119a240c489890f03bf078c0ef834b068a15cc21f84391bf9024e27484df045a07242ad8559011a08a424d8b1516322c3c5798b1b037208f40494229845a151c2a1854504f63a34251822904920e92114c08d09d2137c0e4855b0a8e1564146827d16f63b445be822915cd09f62a385450a92079437987090e221c0c583826903722d2213dc08d09d2137c0e4855b0a8e15642a28b5516b62d0457d81b90dfa1be411ec28d04d21bda116c4e909be0704032422585760f4210bc4410c12258a10ac33301b105fe5cb803f166105ee5be803f165905e60008abb007e2b2a080cb5d006a2b8a070cb6100f30d240224009801205d40b98b44801301e45aa40018b9e00040048b1480770a6c7588b7880130024070403996d62d4c2208b7480130004080803b0202002401c407d8576132201ccf0b0002151c2a18b17161e00e41d2830705fa2bcc03e8b1c8073000458880df162600e40088b1f1d7e05fa080c0090002151c2a1854516262c640b7824109460ffc5908f09017e00441dc8b0a81ff3acc7618b5280130024070c0011645032e5b284091681002604680011636002404680010127156c2a3855915ae0a341148b1880f305e45a0400980022c5404680011636000403c800900773ac458b40098a8a150c046800909460ffc01d81750002126c2ad85590a922c3c58c8b21051a0a4c13481210e061cfc10b8ec080f315142a1808d0012127c25284a307fe00ec0ba8001052a250c008802d0b5e16cc33186550c0e17d477d8b1e808f39542d2403b80022c42008c0cb163d00062e780e100220a94070827b000100de5a28b890a8e139c26f8545083e2de42048a6080030384000802f0076004401b8aeb045a2d82008c011011a3c0c00040118002002601d802f15d900062e780e10a8e152400483a90002231c004800100223ac41788b7905362dea008c48d0002005c2a385430022011c75e8b8316f20e941dc830705fa01e2023c0e1008b2cd475b40118012000414d8b7b08760002004c0011daa00045aa8b5b053a3c1c5b040018b9e0384008800104f60a92000c0110002011400480471d8600b42d786630bba03845b28ec30a8e150c2a2812b1332267c2428186802300040228009008e004476185430a8a024c17884a31d620ffc5bc85991709024e2a1854509463ac41ff8b590b322d8a008c001008a0024070810102f600b42d785b10b66198c33286550bba16f42fe85cb0126004407f8b7d16f22e245bd8ecb044a09345bb40ff81c205ec2a385450a9207944a480ff1d162d4207fc001008a03840f285490a8e150c4a7811901fe39bc0d7823d00ca3b8a008c09300020114080817b005a16bc33185a5001208540088b7c847b121c0c34215820203842a3854316ca16e4559857081270004022810102f600b42d986550b960024049821503ca2d145c48119081239ba10ac0e1013f151c2a4870881272d040008101008a05ec01685af0cc6177400481191dee137c273823d083e03842a385430a8a027c20483c50125027e01685b30caa17d4004809f175a3c045d741018002011400480471c1e0404759802d0b5e198c2d2821505e200465bc8b45023209340088b7682ff00b42d786630bba150c2a2811902fd08560008045008e0404759802d0b5e198c2ee80090a8615145a5811901be05fe58488c882032d54000804502020022022c0c30176) (ReplayFast.packedGroup 6 0x44000801b15810046004855d09ba13a401381e50072004409a81a50aae137426f85310a9224b40ec88ae8073006c008c02703ca004400385470a9200e449080011c1a090201cc001157e2b242a385430aae156456981c9077213140f140278012004407f80c3000215742ac8abd16a62d6c013810f026a058c2a38ae315be00cc74f886504d6392a013c00100362af2008c009004e004402281e5000215142a48ac91dce2b4a013c0090002024c0048011008a0794000808d1596156c2ac8549156a0a3413f87028023002400080451579001e004800700222dec5aa80271712110401d8038807f2e245aa8b6700022b042ae85570ab2151409a84c1170a2cfc0b184a902a6229201dcb8916ce000456084e709be155c2ac854504aa13045c2841516f212a454b403980222dec0048b55000e009c5c4844116ce155c2ac8545098a2c145be402796ce2cb401e80bb01fe150c2a28eb100762de4113802d0b6619542fa8e61094500460038079000e004401382550012001c008803f004e00e407f8e5d03ca030c27384df013e03440878135082a040407040d18aba15640b381e509ba139c26f85450a920964068841507ee03e410b80e18aba15640b3854916ea2b7c762403981fe2d9412a8b59053e030c5a98b25007a00b42d986550bea089c01c8b610aba156c2a385430a8a02dc571827d014e0e9c3e487cf073e122c17682468073151c2a18eba804f00fc0138293053e2e92013c55d0ab20024003801101c604d40b1810f007e038406180ff004e00e47748e570455040601384410c11038e003801b002103862ab8559098a151c29c85430a8a15245a98b6515562d7425589c3137e266c0ef892a807f001c2a18545007e127c068809e804f009c0708b2700662b72070c03d00622b92013c02d0b5e198c2d480e1164e2cf457280a70026056401340e195be3922068c5470a860aec1d0403f800e0902008c0010a8e150c2a28549157a079407089291242090424f8269056e246a003c0090002139c26f8007007e2b0409b80d1007e0024003800100222b0201fc0070012000427384df007e2b2409b80d1007e00045648009000e0042068c25501c500fe004800701c204dc01f82551d2500fe00480070022038201bc249061d00462ab8559097e04dc0c84007801200042a18545011a3ac424f84a3094a0ffc0038ac116f62cb401d8b7d02f62de411382430be2198c30382b3055e0eb413c8b7f04b62dda003c0090a86151401b84a307fe127c2528eb1011a151c061800716b62e5c0bf8b8b02ea0a5401685af0b66198c32a86070bea0acc75a8244800f030c00485430a8a128c1ff849f094a3ac404680d1026e062c0b6800700222ccc01a8adc8023023401f803115d9001e0f2817502a2040406184a5005a16bc2d886630cca181c2de85d5029a3a940038003014209a400882af15d905b60808b2516ba2d6401f8227048617c4331860705660abc1d6827916be096c5ab410185360a4c5c640d180022af40bc8acb158e05d414982271ce900de0048037019700040228ac0806f002401b800101272b24022c137003500de01b804501262d82022c349008a024e0f28100808b151c2a18eda806f187400485470a92023401b8eb1008a024c09b818b03220544252816d019600fc59280d1166d05b62a3854917422d74068c3490751032e01685b30caa17d42d886650baa16f42d786630c0e13742ab84df0a6215240658b6117562e440f2826d125a090c215881c81970d240658e471649032e0f28ea5000e0282049c175055a2d845ae8349047d011614d8ed2806f000455e81e5006d00260048b15161e13a426f81c103621bd2004c0090a8e150c2ab8559008a2dec5a28b6702da024c06680d11712231c06583b91752131402084ab030e08f42d786630c0e0a5a0c3cb89168a139c26f80c115fe39a420f8b7905e6102404b85ac81a32d145b3816d0a8e139c26f85430aae15642a280cb077203440608aff1cd208b2068c5470a860e841d380cd17520104149823d0b5e198c30382f1056209fc57340cb96ce2d1427484df17060d240e080cb09be0d240008ac109ba151c2ab825d16fe14cc5c2852b1339032e5c1861d02da2df406885b10cca16f40658aff0086396c04e40cb8ab6155c03580d9042a0f1a049c04500122dec0498b8916ce139c26f85570ab2130420b8e651709024e5b38b2d01762d140b680011582045c17e8b830126032c5be409396ce2cb401e80930b5e198c2ee82f1030d0bf62a383490e3d032e2a3854301960e82178c4af17090a5e78c80d8845715245ae8eed15d908a61a583451bf9078e00085450a922af456581e508823a820e4c001157a380c1158ace8203151c2a28549124224a41a484411759038600085450a922b4c55e844103ca24a201cc5450a9200e45668928808b13a426f8549008a2d6c0f281c1173a232a068c041052e00b2065c4e709be150c2a28255057608a203ccb5b16d615742ac85491dfd011600485470a86032c02283b901a201e40f280091e16030c2ae85470ab215142a4816703c60554019885310ae0d241358b4f005a037c2db40798a8e150c1dc807881a3151c2a183b901c1011600480cb0202151c2a183a101a2079402285450a920722068c5470a860e841d38f0b0a8a15245a98b25007a)))) (q (q (ReplayFast.packedGroup 6 0x1ce2027c04f009a012c36f404f8d06013c34648c5998a317c0538cc6910b0b0418d82d490cb0db428980610636013417c8e2905a9214e1eb814304d20fda2b9c573007d21466408d3502aa34da39cc2c903bd194610586508df30a5c2d084b08de711e40b345e785d6179a33bc29705d20eaa339cc831a5602ac66946718dea084c39540478536011a1e2c675078918fe2a081fb0c7d19be39c84c50e6919b6165839b016519ae335878708ca1b3a335c45908be1b42334c66908c2116c3c346698eee11643bc465181de05a2327c64f0ca1199e67d80a91979193e3278ce701523252328c6511a59199617e82d48cc70b2c0ef46618e860c8c3ad45a38b460b522e2c5c50525197630182d28cab13cc29686590bb60abc26a83a88ca333540558c868c9f02940538c6a8c9302a464d464587121c22320c53b08be122c15786790b5518fe22f8143055a17840f4463b8536089c1238b9504e916b61db83a28b57142c1e245a78b4e310408e8d8c8b4f04b408b812b185512ce230862684f30df419682c70b5906161eb83ea829f09fc13c8c6c812f12cc2d0865e8053104c086401380260612005c29f088205dc01a827f005216a42e9835504e209cc00585ab012e053a0c1c3430561003600685a682931494278403982d6060c01c8148830b09fc0ae802b1cce0612310c19b041a058a0c6c13703190c46188867b0c420bac24283ed09a20f3231cc143090a36da319c553062e38ca318c1b31a2d189e1ea83a88c470b0418b82d48c3b0d0c33d461786f2061a309c51b0c13164c0714607890a0f12302c46d0ad9180e17e82b08bfb146471545fb833a387a2fbc60f0bb60eac26c82d28beb03d40d545f1833a058a1fcc45f055a0b9c1fc4197846e0b1c0cb45ef81e604022f6c5970ad908962cb82248bd70a5c17583f68bcb0b1c0f845df833606a22eec339030d175e30885e48bab0f840b645cd842202d22e5c37503910bc617882b08b9308dc71245c78ad2158c25f45c58c220b522dec22f075516ee17382ac8b7301440d545b7849a061a2dacaf70a5916ce19d8e348b63014408045af87ae0fda2d6c05103e116ae14f8356850f15a42b582868b4b0dd40ef4047844e090c023801880c70bd422185f700c5166e1f1816c8b3312e424e458b859607221e7c3e3093d0f261e78561079116261658371072a0722262c46f098915f62c8857c8b0f0f94278458584660a1a2bfc521042915f61998399078d15ee0ba8e528af301542bac20d01fd15ce02b8381016d15c627080e28ab7066c07f45558a3e16441cc81f48a7311c40f745378972315a249c46d092605ea25ec21f0442082429844bb897a12ec2b6453586fe15b2299c2210a63067c70f452f841e14ae23c816889cf128424f84df87c607ba26dc32f058e38fa262c3e103dd126e1f1841a891b11b40f744558b061282229c2830051059628f821482c305942b4816088a30adc264444f88e215b2225c47302cd11262c68e04888f164428f8399042911162c98e06838f019c29381c0837f06fc27281c6852b0a547094443853a39aa21fc4fb1c3110ee2a08e94887314ec72243fd8a7615f21fdc4fb1c110fe629e844887ef14f422543ef8a7a111a1f6c53d08890d3629f834c87d713d41f742d789ee0b5a16dc4f705b50b6627b82d885ab13dc16a43cd8a7615e20f4c54103d10d3e29f834e83db15040f641eb8a8207aa169c4f705a50f1629d857a875b14ec2bf43ab89ea0faa1d4c4f507d900f627d803c8723197430b43598cba18e2157c66b055d0d5e3318ec686ab198c2fd43538bde17aa1a3c5ef0b8d0d0e3198630862318cc31142fd8c66184a179c6330c090bc631985c485d7193c32242e98c9e18ea13ec67704f90b9e33b864085cb17b431f400d8cca0032159c6730aa90ac63388554855f19a42aa42ad8cce155214bc66f0aa90a4e336855484fb194426d400d8b360032136c5170cc109ae28c8e3c848b150c720424189f6388a11fc4fb0a6d08f627d8e10845b13f41fc41a98a0206a20d5c501035508ae2a1858a842f150c2c342158a8616120fac5430b1107c627f82e683df151422941e38a8e0d520efc54706ad07262a38352835b13f41fb41a789fa0ff20d2c4fd07f5065e27f82e8830f13fc172417f89fe0baa0bdc54508a105e62a2845482db151422741638a02069a080c501035903fe28081a481c713ec29840e189f614d2068c54903e9032e2a481f0816b15240f740b38a8e0d6204fc5171c69024e2808e1c80030004563408d80022b4203cc5910ad900fe05a856b016500f619b85190a5d00ee01d80a7014a31c201dcc99015233aa01cc5df0ba900b61d083a305960d5a013c117023a30f2008c38d110900262f68602800f00042ae84dd0a8e13a429c85430ab21524004800709362aa458a8b1915722c44591843d08863ac458b829b044e00445898027005a04d47488b0d02c6069458f815310e221944228575068e0d0c427819703f237f2016c00100362ae2013cb13162a2c440ba800115722c2c05f803d004e043c09a8e991c95009e58a8b0b017e3ac458b8b1102ea2c4c01e802d0b6619542fa8e610215004600380090002011455c4007801200042ae85470ab2001c0088ac116f62d540658b67004e04d459f816302a621941a48b831d222e24220803e804f) (ReplayFast.packedGroup 6 0xac244cc8a508ca118444c48a5951611a44524b8b80ca0c4a3fbc36906ba1fda5c4c475034d28b61c48a2c970b164c19d8e0697070e3c1c48a3a96ff2dfc52b836310092dfe1ae83690ff526565bf897306c226525bfc35d06ce25c25bec6370a591f0e3e0835d0f852dee29282208b6b13cc2da4b79871e28d25bbc36306d226525bac47515792dce281850513e92d9629184f093cb116c5b247dd93ca1f741b3880493cb0dbc1b489e496e32dc44b9836f0f852dc61b383690f752816502836113992d7623a8b5c91df1394304454989f615240cf851b09e11f8e477835d11e11f863f0835d06c61f8a3f0ca0106d21f825b7c19f01a126fe4df863c96af2d5c3d241ff840207fa3f9c36d0fe527661af836b13b12db6234886c8fe70d7c1b287f296d70d7c1b2899496d30b0c2f54b67846217da4ebc35f06d60d944eb4b6588be21a25b1c53301952d3e5a7863c8f2b0e341e6465d8a4a07122f5c4f70cb907fe0ff879488bb0d943e142f38a4a038a158c51504290a16118845d09ee0ac414985eb05e60d64142815915f92d862b5858a96bf146c071431986320c8c51a4b5588b62d525aec593097d2d6e2c98e2c96b30aec25f4b578406211243ccb5708d2119c43c4b57913211ac4f54b5588be117443a47d392fa0da43de47d18fa62d543e883670fc52d561b4836f13911f4e1b5836506da1f4a5a9cb5312da0dbc3de4b5386d60db43dd4b41930e2d044594b5188462b225a7c2fd05b52d360c484c88c07180c16d4b4b8a46105252cc38d14b12d2629e83d708b62d1e70d83a8968b18741d74b43819e1f12516c38d14592d060e788d28b5f116c2d74acb820e1062457c591159507e60fc88ae967f0bf431e4b3d8a4a070259dc4eb09c20c2259bc23515792cd61ef8b2c85e30bc40574b3387aa108423086769663043409f4b2f821a04f2596c517082928de1c78a3692a325444954439890a10e2593c4870b552c9629d82af0cb22b02591c6590a5922be45781fd0f492b3e27a85eb8a7a116c1eb85ea83f307e410087ae85b30db416c490586fa2b3a2bdc0c30af503a648280e880c703240314afd88b62bf2056c1fd0159231e1af88c6862312141884ad1818a2b42590c375051d2b1e27f8ac688a700d422948658582219203ec59700f9114623b84508bbb0de42ee4b1f826a03da531c51914c5061622d81848b6f147c2db44b3884212ca311c3650c4517561bb858a87f716541fd446f88de175255ac20b15690cd62ca8334928711ac4a14ab38a822aca566c58f1599088e2a48222963b0aa41d74b1b865e061a58cc46107552c5e276841a962b0f84237822c9627067410280b4820b04cc08440df81be0412588c39b0b152c3e48e81fd0f792c360fe87be92a310b4213895095fb08c40c246678cce351a324cafd0c9234ca585c37903e1144628885070a1a2a82584c52507be1052583c13903212c162938307038902b61b180ac9607140c6fb83cc8aff087c2bf821a96030c6c18f832114212bfe23383aa87670d7c16182d28307060c1d94afd815602946464afb8b1e15b257cc37505192bde1c085e495e705cc7374aef850209ba576c3d708b60ea2575c3df04592b9e27584e1061d2b5656a8c2a883b0f541d54419883a138420c4ae595ca34bc0548c9695cb02ac0528c888c53140c1e641ad835a2f3c5d880a7179906b60d68bb701522fc20d6c0ab014a2ed202fc4750359017602f805d0c512b8e16082d2822304440898c3e879f106c1e7841c95c301fc5eb4adf80ee2f2a56ecbd700e62f3a56bc08b010a01ec6634ad58222310230ac6151c4d090628a8240918b0e0c02a462b87be106a30ac6150c55012e02588c4955f12042208aaf0e221c3c569c3e302f12b461a480a0820b05cc08244c784760b8c13244c38986157c2634acf841e02da2dbc3990b220cb41e382c70b6e0c2216cc02504060b62566c4951597147410a4ac98a0a14b2563c2c70a4e13c226cc24b04c50fb619d8e3e869b0f5c1d5431188b20e2418884d909a60fb472783cc86230e2422c831106992b06281852c85a3136416883ea957f15a42b380b6957b0f7c0d64abb8a4e0c221a6c35d07120d3216cc0af0b860b6255cc04902011bbe37f86ef0d712ade3c184290d711ace21984270d651bbe0e586ee956b11f407a8168956714ec29e871709261c42558c4411b1d2abe243848b0e2625743884aad8c1a185417c4aab89c2145c28a899c92970dec4a54aa9856a385a122c51d04892a5e1b284f70332084c31f485388ba214a3b9c7730eb60e343b34773870e0e3c3b94a6980c2343c0458bea94c7138c28a83a3016529660c183b093bf180c46345fd867a38aa19ac3350bf90ae61bd82b8929711c44a549c3842618e24dfc2fd05a519be235866e933b07bc0bc846d0941266e0f787770d6a1bac079822c92c70dc4466495d88da05ea15cc4770571252e15a828c9287119c22e86cb098a1b3a398c36f06c61cc2487c0f102c100de2918036920f33840538c62920b05640a98cb681d3327c0aa8d7281cf03a407380ed0d6103a635180e90dcd0ae615c828c92070f5c1d448e7828619ca466c39703c519ce33988cd014e02a467248cd8ce6319c0528c928447150c1118006919302540128851190a054c641466f88be11a433748c7864a0b0c16a437386e6)) (q (ReplayFast.packedGroup 6 0x2ddc3e147f78fee20041b18a5282cb0e6c0b2456584060da415744dd8aca137401644518312114233bc3d50ced310622d8c4098df387c10f4c658652282a60cc1c5158e019a5f4c5f716452b56078847d0459044e0898ad51831044e5f48119022635ea5f4cd6702463632001cd9b1b3a361c0018ca6950f0ce411d4a8582ee05cc0b58d8e8c530e2431448dd890a0fba421c3e315f505fe1c0817e908326f4493821311b920fe0ac828110bd102641e8d9f1bc610246f7483d907a36642018da0907b101c2028de4907320e4637442b88563192325c69d0d3e1a6c32586968937127c24d84a0907731d466e80a719dd20e667480a719ad10ae66880a719c510a62158429107a210c2108840885710ac41f883b084e20e241fc423085a20fa215c42b086210cc542442997d22a442148a8697d310942178a9c95bf1a5436581590ce521f603b808b011e2fa2300cc530692314205fc0bf1a1107ae0cc81ea81bb020c0668ad715bd00e606e8153007117a612c825b07a117662ec84071afa0fa46e345d99ac60fa46c845d3819e1efa2b8c9ab019e1f3a0e4c371072e07221aac5230492107a1a7c0f3069e03fc2b485630ae208b21a7c4e509da038c2af822c853f10b423084f50caa13442678b4684e70144310418391060c9444b417186520c9c43e414d81e6156a0a5cb271d0212ca015c1fd055d002e2f4834e800b150406781fd0305000e2208171053e09fc0058155000a000c138814b0bb21802005c27f02aa11040b88041053e002c01585a90ba60d540a6809504e535be0b086a099730a6c7314b1d87c632e231bc367163909f60ca827c8033189c31b8ac8801b003400c45a38b4614b265cc47302d9315e153826096af08dc55e4b21841638da57dc46d1971259622d8c568b0b0dfc2c247f38a862bea3f0c7f30fc107fe0ff8b56869b116c1a6494f88e22c822f8c2050be1187629d894e8b6f14ec4b243f986f216da114c53f04510a2e29e83f885130a2c2b38288875f0ebc30e8e309adb082c07780fe9ad3082c2b645c381de024a056c3630586013416a85c3015934de25184be99d7082425e80ca92db25b44b8836b12f5073e0e788b896d30d7c5b445cf8b9e001a5c1c4ed09c2070a52bc3770cc5104620884f09467149420d482f970628cc52b45118a2233aa40cc819105d02de10680b692db0d7c1b0896c92cb150429e8964929f14fc2a0894e997312440b64ca1994235d40aa8d6c996311d411640e981d2369c655815d1ad1279e69b8a1306d6279a651c56309812ebe5d78dab197205646bb4baf975e054c0ae8cb0975f328c0aa8d6e88a721841b288668103198c1d181e280e30d945d74015802a114a037c06f17d20204686406f80de01c46054d7389de058a69ac06703890ff671883fd1a69270627581de903307640ed8818838f071c0df492f925e050c4e04d47845a13b407f430186020bec278492d925a084c4714a33871a28ca69bc36506ce274a662ccc7198917b61be85ec9a6b142c48848c1922614b2417c8c103ae20ba699c8e303a220ba697c91d0426234a2d3c5a7026204b408f8c1c9a571584071450f8a06143a68bc8d10426246a67dc0d9007d33ae2828a44998f0c9c6634cd58476098a669c3271305331e1908978998b261c18d8990997b019418749178a06142448b4cb784920ccc1314c99866632624c5c2c31315025e242809715810f36199822485f3143417c83cc8a1f143428788fc993f145c2fe4c9b8a3617f233ac675164d17f62ca85fc83e30e040f84a35864228d24fdc31d13f524061af89008c3312bc72442f98c320be22c2c2b708ee1612481c45b1205144e162851291eb075447a4c998492097a64bc2b7192b11dc1484afd84622d3c57e48a788d2116c4534c9383aa236a0dac1b51bf9323602084ab02e23922481c52d0c6e240a5d2c5db0c1e240c5d282d48c3f075446945138a26018430f439187220be230fc3870c3e0d3a142c53d0509322619880e0990f092420c4c8583a2209a636c51b172531ae1ac84b298bf315c72783ac97970c444cb428584d20a125d2c04901ca06aa463c611118d226628c8bca88bf226422c845f08b6226a518c389071a28c2008c389002127264e4819d1749315e1eb83ee988314f470d834c9857146c0704bf18b1a09aa30fc61f05f12d561c0873890f32d5443c4b4989ea2d224c5c2c113150c361d0830c8c2b18541d74bd780de0ec20d2c0f303492c4e1088b1297970cdc0704bb78b2600f25d8c53b0a7a2a925d7c36712d9275e1ef89d696970c444584a0187be06924ebc249169527261048e1e938f11d457544fd93ae13f41b3835d138d13f64e483611401052627e83df029129ae29e8a6a8bab0e6c2ea49138a0614242828912975b019c0df4bab87b2120c1f74ba9893e10525d2c209173d2e861c4848b04d237b25cfc0d90ae52e76284850711a92e6e06c80b69733073446c4afb89fa11d457d4b97890a18a2188c26906212c6e1638b1a8b9b122c2e685aa914b229422f845911512e56188826910bd192e2818487084e192a20bc525020e0f7c20b4b93867603825c8c38f0c51073e4d481cf11b12dd611b8b74847308e41474b3788f62cda535c53b0a7e29aa5c7c19f043202d25c6c51901c12da629f8b68914b2a8c23288a68c3f0e4430f42b18b1a) (q (ReplayFast.packedGroup 6 0x3ae5fa80c11846089c14d82f506920e4c5d18624813b043404e85150a3e1e0c0368759080e100c5ec8c2d05ea1604614409d89c21394086822101a2016c4ce86fd0efe1e2c38884070426307a02dc065021a10dc251805b013a037c203884081bf306c2208c2c813b30c42208c4a80b704346238be5184620f40dc86fa803b180404e8b7b023e040c06f805b013a18041ff8001028e0f3c075841509d60f8c1898221035e041c0ad801d18b20bd43ab86ab085e1d4a00ec16b08822f2462e801d180105ae2288bf682b71ad43bb842f0f0d03ae3008147079e0274110810701d5051e08f810301be016c04e82110c0200040a384eb062618241f183ff0f221d943c4875905de0bdc17a8c59178e2ffc61b829b044e110413480c1068a317439e840d057230a43b8817300c60eba0a3c09d0c02106c0a3841509022bec3048601023e29ac081809d04221dec3c887650f1213d422d8a870ee20e241ae8c5f075a2ffc33c82af03ee078470f8714823f0274300811f03c602cc2b584ef18dd047e300809d023e151c01683a309ba15ac1a8852302b613b4637415b883613c40a3c1bb0441047e1b881df09c613ac20a841b0442041c54380eb89ce157c071877b0d7210bc3c640df8c020ffc00080df01d62ecc5f2810306820dcc08f83a306e2077c27184eb082a051c5f0823b150e252c24f4147844e0a6c1408146823f0dcc1a08be5044e0a6c5d982ed0596091c2d285f304762ba45778be0820703ac30083a1074a148c081833302b63352081c2c7065a0c3a075c09d0c02000407582ed06060bfc08183a100420e9c3b2811f02b6335416781870bca131c1dc816b178a302c5fe80a7097a1a720b5c32b0c36395465c808f1811056e15a8264823f159c1bd837909be06543c4410386e6169466a40eb80da0e8c1d281bd06e2270451940df813a180406f8bf7186a2f6c61b834902d5037e04e860101d605ac06f8bc3176a0d245e340df8c02027400080df17f6316415080c504420ffc0d78525037a106424d8c23023e05cc0818033006a14dc61e40df8c0202740b5800102b609a406f806d0a4a06f420c8a3309360f8c304878881bf037c0b5c2210a4a06f420c8a33093613ac05986090ec9037e113829b07fe0bb406f824682b70004113829b013a18041ff815b0486037e2fc859f044206bc0de80df17ea0d24614415b844e0a6c0a340eb87fe00045ea8beb17ca0d241508227036605dc0b58bef17ba03ac0a3c14704dd03ae5f58be517aa0d245d9827f17ce12e4075815b0ec906ce5f2822717aa0314150834917660ffc0318be7036609d41378277050203ac6688be083670a840a3c05d0bfd03ae28b8be5176609dc1408be10476327c2d982bc813b1804000872901d606ca031c0351ce90176739824280430e8419a83a4803b0304021822705360bd41a48063088618ec2f98e5915d22b4404e826f028a051c00e802100b906ce28b800707fe038c2af85610ac616542c984df09ce00b40658b2d0832078c03284eb02120c4c35d813302ce06cc6188c4b187612a41a541b380ca06cc395871d0ee631645ff8c5d03ca2aba0d9cbf7186a2f6c61b80430366018a35dc1410aef05a40c740eb8a2e001c5b780e30dfe157c2b085630b2a164c26f84e7005a0644596816709da03e407f8375186230dc61c857701f61df438b86bb0de203ac5f981e518251d362af81668dff041c20d84ed03811b2e10380ca8c0309043944533840a17ea228c04300c630da1bac16106960dd421784258eee1b2c0a1870c86eb1ad46b781430d490d2e368878702861c4a0adc15b03c506d65de8c1302ba30ba0cac74d0ef61cf411d823104d2313a0adc37106e60dd415e823b04c100060ad8001032a159c2b48425036a087c2998424836b2fe428e81b506961d942c18600884b2fe46198c450196079438a434b9866314462a841508820f8c3c441b58a3a19b40f181df036a13ac2c18414832b056c000877b1866314426f878907ae116c2208c55084a11443b881950eca0dcc336874d036a160c0f183750e7a334465341b597f230cc62281e50e2a2dbc37f806d03662f8a0cacbf9186631445618ac506ba18041a58583188a079438a8b6f0196034437f81f7032a06d2228c9630eca09a4554873c884b30cc628844118aa314c54384e680032fe46198c510002145c12080e30abe15842ca859309be139c0168c550c02078c610415b8eaa301c5e08c3318a21dec21284210d721e3463a8a8718a6124c3c4815b189a098414082b70e79056e3bd845b045e33442288233056e11dc369874d04ca2be40ad831516d21d92668c73d047609a41b98764950f0aec15c8265150e0982629c7910ef600043b88c53005a0e841ba83730e7a08ec3a68ca784623132629cbf918a618041c687650eb20b2c0594c7597f200042b0858f0b2e00b40f186010ec9301e5fc8c3318a200041208c0701c6157c2b085950b26139c01681e318aa05ec3008c2188821d82603caab0a36128c0868b7d98aa101461047558f062df4224878501c208fc28c876b07461d541c68c5296fb0cdc19e806717c6036403b8c0696ef13146198c5118aa11043c48b350efd2d362b185691699294e5be834c900b1fb41b288048f670da41b287e480f3150c03c47b18f6625141b487b08f670d8c1ae87b28f87) (ReplayFast.packedGroup 6 0x1394276841480df00040378728813b08242b940879a8a101c69c406f80de021c2b9856316be040c36d408781b208fc19e80d880df034c04e804f00de01940338331185501be19d8017010e01ba04ec053013a1a24048883a813b014c19b806715ad007600e800080eb339403a8cca80bb146c30481910e9a038a021c907199d00ce6488d290152338200fc51b0482038c10f85630a61007609886a68027090428b8609079d000e090812f02523582000c01d013a007c00980d1003a00040dc851b0bfa006c28d84c5093a000c695802188f60172001c10b057a1c8c00181091859004e068801f003a000426287290a362d7c32686130abe15842b185950b1a038401681e30a62017404d84c5121e078c02e80c5057a087c010849d069e043c0bb804301d200cc201817d186636f46d48cad1b7604d42538035002635aa019cdaf1a8232d46df8dc11b8605bc0618033053612bc13f8ef28087087c0f184c50cd60d2c021892f0a16121c096417787a610041168b1f180d017611a828e8087131436080c500ba08d4021412d82e604b464781551a8505ce38481430ec104b610f870103f607940f38b870452374a062c6cf0da21b543648b950d8d00860f1849d021e04fc02e82bd013620f40828a85000600840968407053634f46548da51b4600cc0aa80c50c3104b66a48cc31bd2379c0198155018a0a7430c4003820a20f42028403000634ea082c105080a100c6c140e9986204d407441059b7e101c6c240d181a2007400081050e5104262038c54820b2d7c309855f0ac6063c078816881a300740c8809d8c261ca202dc19f03e5007e00e800107be2c245198107003e0644000801d16120f7c519801f0e522c2425b82f2803f007c083852500b611d44e3809d0376059a04ec4c501ee184c29987890d721c543698143025a30ba02dc4c50c02127a00fc10700350076000801d003e0f7c04e805b15aa1b2c084817680b7063c02d89c7020a05da04ec3df0436016c56a81090c56145c394405b831e09140b98728803f180404e821b000200740da84c50946007c02d8b76813b027400e818f032a1ca447780d0813b072c0008ab5003a06d426281910dde164c0718515013a128c00f8b768397000423e801d036a131456a80f1031213b42708169093a07cc2b1821b042e007c39141b5836a11f400d8ad501e213840b481bb8ac6038c39441b9956e1e320dac18b0272063c23a822d09c2182439441b395ca20e200ec01d032b180411041778c5614741104175836a05d45dc8153177d05d60aa81591829007600e8000803f000426284a3021a007c5be4173898a2cd45ad849e80b70004262805b0efe007e203801e80870a3c1bf838300ae013c5e88bcd03ca2f4a00ec72900860074380404381a2032c272856301c5007626287250dea010c361814302e6157c00e41738d86131439281730b1a164c395872709ce270a0b9c4c50e4a1b0c0a1801d8e4a0904071872b0a2e084c00e872280871bd455a890f0db6072c35340219b1e101c6e240018002010c010872881db139458b4021803600842c980ed0482038c70384e50a2e2aac12e84a30b8e130c09c80fe81db00845db810f0b26129412080e31c0e0fec28b8aab0676097408684a30b8e34dc2618b9f08f2036409c804f00a601940b986850d2a1a0c340868f01da018466441738ce610ac41c840715e610d417285d08097014c03286f70e5e1a2c36e8061009500861208020829f00fc67a8d0107d22b7c63840eb829e03aa0adcc6718c6054c63441478d7e073435e40eb851203aa010c02100350286271815b14c500860a384e30a32028401083a302b70dc40ef40a1828e056c27180b31556145c11f8e070142157c2b082a50519056e27180b30a2e04342728aab07f602840ad85670ad211fc0c7813b01fa058c5cd833b00a9056e02e856b06fe0e0c0ad8b0702ce03f40b5c05502c5056e2bb813a81431264050414784460384071855f0ac21654273817b005a01740f180a101c6158c2ca85610abe038402e84e702f60f3c5d48137026a13b40b380ff0442032c111802d03c62e6c08f87170ece1cfc36a88c90d3d047e08186ed0dd61b945a586e28207073437a40eb99ee33e4639883f1a05010e00086010e52006c309851b16be157c2ab85610b2a0384273802d02f6078c021805d0143026c050873508421cea050c0a10f1e1dbc3c38ba10ec50286210877d0ed22f2c3bb409b8f021dac3bf87850ebe0c4439b405d84ba0a32021c107079d0076251848b1b6d002610c8b6e8003007439180010e421084394851b0c121c9a000c01d0002002400f84070e45007e0868c1b17ea007c251899d09da088460f80d103ca1c0200fc10d18460a6c5dd8bf51836037c61684030efe05ec23984710d9a1cdc1108043004a007c2bd8c1e801304342b780090136306c61180df185a0a6c113840302ee123c02e86468013002404dc40704821e0a021cbf50086026a004c10d0012026e0328bd880130434611822705362eec5fa8c1b0ade010c06080eb1852160c60f817503ca026c17682ef184e040c1ce8341014217042df800904f609d40198035086e30742cc8c2482070ed41db8c25180600d4053857a8137306c5fa8c1f03ca05d4060804318460a6c5dd8cb90be639cc72c859d013600c405180d31805))))) (q (q (q (ReplayFast.packedGroup 6 0xfc028808700922afc0a88041000213cc0fd8023001a1cb44ef8732804713cc3a186610c06076c1178e010d5900360a181fb000a004c08280b707062ad4059853315660544020800109e609a46578d3f004602642dd801304d2352c6578031000a041405b8383156a02cc2b08abf1bf60fdc24083d307ba0f6c260822d1c4230d4098800c800b054436d8013000a021c34486730a661c0406884c5156a00bc39240d18a661c040be815f0d86210c06840758d12018e392871f0e32018c380400580260544020800500ea05140b7853302fa1b0c0c286910d0e1a543458699028607ec1348ace82fb00040be86a708621c820c2c19f0a662acc00084f301660a5c17586c30e4a1c7c38c872110a61c020bec4790ca1018e0a1806282df210c0afc0010e46108c390414580ea00140a880130002014c37380470846210c3744075800a054400984c500ea014c0234075898a001455a871f0d121b0c29980750e0203460a1872480eb14cc38c8063804a32bc6418269012a1c42023c6e30d061b743758269007500160028104803f0adc00f400588ee000415b828d051215842b5837f045e12fc02a8235000a051c2118173092a057c000842302e6210c669845b0a662acc0098151008213cc0cf829705d2061407281ab033601d2002c2b705120ae423b828d06fe08d402a8277094a004c0008529000a1a443ad87430eba033c026817d007610c42118ced18c2093c12d833f006a06cc5e782ed052a011a002c289046a11dc146837f00aa158425f822f0a662acc15c82770026054402084a5000214a4068817d0ce600ec127833f03660bb414d8227197217cc7398ae90c1609c421e819f000a1d14155804d02dd0016009800109e60abc5b4862d0e0a1d1c71d80cf000a02540a284230716018c63f419f8a6607f438040d189020004349868d01a20ecc24a860d0d3e37d4314417d8c9220ea020c35b033e05f402080b703690106371804106ba0ae437241b982fa06d6348819506c21614345419f86e6021c01f8195832a0db41b783690e5a0ae43a241958d1a0dac1b2868b05721a4a0bec36906c61cc415c875a82ef1ad426286b082b700043b684c510861da4211876a807700ec0ad8d310156322a0bac339044905ce193874882df33b466d80a718e5057e193868c82b700ec66c415183b200020a7c45709be19a20a3c3270e8d04fe1bf8238825f0df403c412d80021bb421684270dce2cdc3744121846e2c6a08fc53f0a821c22084c233051d004e009810581d60002020c6e306c21b7201cc041007103ae0ec86da816719bc4a1885e8027140429980d901a608341be80eb00261fcc23a821f000e17b2009c0b301a6083406c837d0172014407582b912da01240748541000213cc38d87210e320c9c218823108ce1a9c30182bb03f6004c36140eb81d6040e0008721085a1c9a075c0b301a6083406c837d01720144280853301d625b42628ab50cd601240748541000213cc38f871b0d860c9c16181fb0b8903ae23d80791c2e087c00383be81d314cc38040d180021a5c21186948197131400084f301961ab435a86b70d4a1a840a186b303f62cdc354826902be0d84254828a8197076c00040b381a602cc00080c583aa1bd2059c37701b2258c675821f03be13bc27180a18cc6027e03381c2810f0dcc02a805706ee02da037c22f1635007e11a828880031ca4000801f1132092a02cc5610ac62e6a025c55f0ac605a200fc5171a56000400f82490096016411e806701b2095c19d83150a2e02dc02a824101c60e8c2b181e31c6e01bc03a868f14d21a1203ac21f00be193a037c7730e9e1c1c34787510ba602b43a040598a2e2e4c02c405f8ce21c0202cc01f01b2015c01f804f00020924033801f01b2012c28b824101c608f410f83a30abe15842b1859304a6095c12784df051a2af40f1805900be064435d8133037e047c395405f82ce03f435d837480b301d45e8404b8002092400f853300b20d0402580870816027c19d82cd01b2015c2a4803f02061b8437286830dbe1b5c1c38864809701641a0853300020924025840b013e0cec5ad82cd0a92051c00e8241093d012e0008249003e01641a0839d15a60ac46758b6301ae15a42b1856b040e10fc0258253051a031202cc0590d86016c03786ca80b314cc000801f02a2021c205809f04a60cec12780d900ae0a2401f804f00b2017c07e814f01d61c6202cc533013e0cec02b803f02a2063c02c85311c3e032c27782210b0602cc38f409f8a2e1124715809f0abe139a043c1510a66007c00089c901ae012c0c7808700b3054412485690ac610fc1368257049e0164033804f157a03f40ba815b00ea05640aa8cf2810f14c4065806f84820882025c5330492145c04f85b304a6093c029804f16ba171c14480fd0a62012c075814e803f00043948335193e092a00ec47309bd005e23f8dfe802706245a686f2800301bc0008729001f066c28d801f03862264033400180de14cc380801d00de003c00080170e521c8c299821b021a090409e813f0ce203bc043818f0b26038c28c8aab01420e942518409020a36541a481730d8d003e0378533003a043c000801707fe1ca428b80130482038c083855f0ac6164c26f86bb01de1c9438082210ce2003c017c1430d85003e655800f005e36cc0238db08153) (ReplayFast.packedGroup 6 0x2ae27a8b32814b115c0f78878808737846e884411b6900ce02180330156029464043cf8ad638da1dfc6990d36121434f43b98a66087a108c2111ab90bd627a84f7142d031e28382f4818711e403e40c186c625ea05fc81b103a084c41840bd8a7615044b540bb8176030405e80c71a5902ee05f80bb0186342a05fc0bf1a0d0ed603d807317a50ece666808517bd0ebe10580ef02010eb60b086c487472de453b439b89fe14d21c9c89d115222b40a588a087170e2c18d832711f90e2e476832111f10e065508aa708422a52138ca2b064a2a0a137c27104dd0dd61b58231169e079a1b8c46908ce217a056c0cf064a02b2015c4f508c200aa1a8c56b0ad20a321a5c51f073207d21a0c64f0d39002e1b680950586002c0f5433d8f5e1f3c10987a6866b034c1e84331858e185a195c0d307950c4e27b84f911650c463e9836d08b90c3e53f8325144d0c2641681d7117d0c0e2b58b1085430a844d242f785fe162a08ac11513690bd6284850311fd0bce4178a708503119c140402386be008a178c50d0f29026627f809885df116446e42ed80762e7a10dc1bd04350b962c1849e832f0cbc0cb42a58a520a9216cce3907f90a6614c8c8c859f13cc59242b186d62bf2155c0eb0e510a9628185108543033c3e4429d86ce08c41918be8853708bc57f429584960992145c4571c5d0a1627b85c480f30dec03c428186d62d9a0dac4f7036909fe1248523058e0c2213dc04d0b4509de11882c1009a0b6213ac3210b6909c61388a9d09162a8a138c485090e2a62137caa1154e120c552426d837a0192135c45b16d905e624b817884a7148469a424f85760cfa0aec56b0ac2038c272816281d305740748c7a848f042c0e242438a820664329423f87360b2c2e542398a7213ac2d24235896e12d42b6422d89ee180a0aec0e91a26057468c402b8a8200aa114c48512c907d610d81f482bf050c0af4227852613541d5422387de179c0f442178b2609aa108cc9d0502356a0f9c59703e508264178a82840f11dc2cb8df883e7151430241e784622bfa0f2c2491595078626984cf06da17120eec22d0ad2156a0ecc2490c55072e10585f4837f24840fe87c0836b0db40da41bb833635b20dac04d0b89069e58081a7064e0ca44fc4153864e31920a2c145197632940a98cb2836704d400d41a79602069c51d41ab856a382a0d3cb01064a27fa0cfc38714950616517838d14a1060e52a8a3114dd05f60be8d0f00f630320bec08b00ee2faa0bbc4e309de070a0b8cad915b60bc2082c87d020905be2808d6882bf11645d5415b841a16e20acc1430332084c0fd81e882af0b04118836b05a50556402836d06d228420a8c4ed09c20702078c47d01e22baa0a2c1451b5a05646bd414582ba05546b8413f88e2166a098c40d082104b62cb84c90ace0892094c00118ed034629e80d0824b015471b411b93420c8c4bf411591b6084c4924113908e213c1098870820b0414605807b1a1904160488ae0820724b44e240e981d205640a98c7c81d331e40aa8d1481bb05c40c140d18a7e15044a440cb904e033c3c940038226034400180cb022603440018c1481a3044c0928129022a3072065c11b182102de56b80dd15b902761b6836f139902661638b6480eb0e7456640478e0213cc37a821b03320914338863e8077014401d403f80ea1b0a01dc20d070202e2017c533033e004e34381fb0d0100362a0853d0e21001615e8266800300040098151000a00bc262803b008e003437186ed0dd6021c2198427007e1a8c374868307be19cc56a81430d79003602381dd007600bc00280130002003404380b70ec6109c3af8aeb14022afc031c23700a900360178ab5008e077401d84c507ce00140a8801300020034219842701a2026407980cb0ace15a40d584ef03be1c7a023c0e9020900ee0a880130682018c01d86d9008e0274029403b80c600bc26280050026000429987130e2210cc21386a50e1e03cc59b8aeb14021c0c55f823704d21a1c02a803a80c70d040318103008f004c01f802f098a00140a8812d008d040e009806303ba00bc26283e7000a05440008ab5001a10cc2138099019615a42f780d1807e19fc35088e702ed032e1ef8ab5007e0f9c575899b01e619fc47386a0813300fc34b877f11ce1b32031c1dd068200bc00281510026018c04c86ed0d3602dc55f820d1a8d026603181dd068200bc262800502a2004c0008433084e026402a8057157e2ad433580b715d6069c3a486cd064e08bc0fd8b68816f00bc55a800501ca03cc065409981321a0c3748abf16ad0266028867f0d2e03cc11b8a0080c7077401780a300a601540188341098a018c55a86c2806311ec09f402f800a040a011c2c3009a0b52006c03f0d360d2c339400580260004002803f010e00340118761098a210c3ae84230ebd008e00080050026041405b837d001a056c1c18533156600fc028804902a201042798023098a2ad4388874b01661b3c0fd89de804700340af88430e4900360028013020a02dc1c18533007e0144043804902a20104000800d004600bc0fd871f0e321c6c1428720805f0034082817d0d85008e11d8ab30e0a1c24381870d064e0b0c118846715fa09a46dc85eb01ca055c29786c0801b04142998701020a2ad436180050026041405b8383156a02cc1be85331566)) (q (ReplayFast.packedGroup 6 0x2a628486f4812f025c05481bd093e0792054c0a9012e06f60cd81898a4a041c69a40a9812e066c2928107038209fc22f81e505ca1c94083819b0a4a07140c4824915760c540de800109e614f4054820d0c4215d40248b9b0cda03941ad829f05261da43ae88c70e8d02a629e81e5090206f40cd8525020e070410c84b5024a1f842b4856b0df20a9c146803e812f14cc04b827f000214a405481d50716079c0898849087221320f3c00111be031c294838b0a5a196432188e5119608a446d40a983ce09fc124852301520b4c1ca81d505dd02a604b827f08be10541998598812f14cc28e81e704fe117c04b80a905a607d40f682ef91a60d7c46b41ed8a3a07d400084f30a12331c296865903da0d7c3848999131610cc4cb41ed8002142429686590c86178c430870512fe260c0cc814303da0d144bd42d386b604d61068b9a8153117c0008529015207d406885c6815314a40d3833f174e16ea04bc5d5012e0d2c0ea87e306ca240204bc5d501a20924106800109e60a4c30881d5012e16d426988d30b72171416980a901da0124117848102021be409a8c56812f0d2c25440398a1214b432f85a10cb2190c48183d70872121404b82ef042600e20f3c53304fe15240f341f58b220e5c0fa425f822a11420f3c56d0b6e097c13f845f000214a40f382b503aa237c2e080c7071616d22e0c00109e632641178c4111b5079e22f856d0b6e09fc000852903ce0c5466285998492148c2cc8cbc8adb097c13f845f000214a42e0856d056a0dec2be85c7973a33142da45c18002150426784d70a7a1edc13d893c8adb000429481e7198a0d2e2c8834a84bf09fc188825e882b13cc2db82af0cb200040ea84a9158215b21a8cb9d0b69097e13f845f000213cc00682af0cb2097c20a85bb06a216fe193871a86a3092427982af0cb20004296829f09a6142407288d30b8a01240d481010152120437c82a706a116ee27982af0cb214a40d38b9d0a59105608d84150a59097e29481e7062a069c11d825e83cf13cc1498359055e196429684d109a6142420a88d303ce171402687a8882b142426988f3082a1eaa2dcc0ff02c60394024829f050a23ca12fc249057a097a13fc03b0a6609fc2dc8373007d16e615a8233051113de2a0853d09ee2bc43db8025126d09fe2dc85250336041c13f81c5065e019a2dcc001001a16e422f857b173a16d41b987c28b730c54062827f8a4a066c08381c1038a019c0f282e504fd16ce0ea890a8b6316c43da820310a916c60fd81fd0f35168e2d189248b5f272425c45a58b4a1ee40fd879e8b4b07f410188588b4707f43e2459f865228d22b9ca21145222040ac893e88472a4c2118a9e872b0e542b9447b88f626c22cec32f04fd16064bf836d0f8912a619484a8898313041b2836d0ffd130650583690fcd02762c0809d098116562ca87e906d61f622cac36d06de273a285c50b0b2902560fe80948b37166c3f58369141d166e1b2836d1005111e24e8446840322ec10087c68b33138c2758ba88b2b27441b787ea8a8f08dc5c442678476099a258c9d913960d8450144a58a8e12c218cc319094912a619388f0830b06141c48a3688b7116c25489e08b17108c42044b189621f922c0c09d0fcd15fe0fd89228af7148c124832f058e32f22bcc9ef06d628622bbc9ab06ca26222b9c2cb171515be2778cbc8adb07544724557919607ec42345558aaa1fbc1b587de8aab0db41b789d28a9307543d3836d11a5151e1b6836b0fa914de0ea87a684d709ac4f289ae83b3148c0ec43318f660cc450445358a8214f44ad436786c20d9c528453183aa238228fc51f0fb60d843fc451f86de0d8c4ee451394be0e1c51f451190de07ec495450b86da0dac3ed44ff86be265a27cc8b906ce22c227bc5410a7a215a26ec5790bbd131e1938329141d091e033824689870f7c0ee43ef83b61e4a1ecc87913d221d44f5848b07b217341f78143126513061b587d6897b06cc13144b990d207ec49244b790d607ec49344b596c204921f5cb3f07d5004e00981fd0406213a258c36f139511262a0844887470e8c52744a986d62822248c46d092212fa252c9fb1411126e2638260891f15a4651448388d206d223ec5670ac213020c4c4eb060a28ca061c189018511ee21189b888e70ca41908a38837b0924199855507322cec18581bd146506d616081b488bb0db41af87f488b70d9c1b289ca88b30c142784451935e181c4da44498a7a254a198c7b306da1ff201cc039096109ee193827a865b0cb4198443b80a210f45854095812a0d8c21d4229828608a221dc2ad0bc210ea0b7c37b02dd05c60128170888708342d84345868a16ba164c0950a25072616481c8845715fc115443f98b601ec693420f832205820b4c20f02d110f610680511ae510de1028e1e886b11fc03c416f88fe05ba219c3d7048510c61b58231053a134426989bf15fd10be1408b228857039420dc0490bbd105619381b483d7025401185d703d505a623f81688823066c10580fe881b018457a440b8b2e2d62204cbed01163442203c07b00ee303a202c4cf09ae168a200c2c105090e6e23b839a82ff0b04121415b80a2056c277817e87ff0c9c026837485870b0c0da43fd81e62c5214ec46705390fde23c816e87bb116c5d243db88b2120c25841238246309a0bac37902e9) (q (ReplayFast.packedGroup 6 0xb0a0b8c817079a27dc1018170877f0cc448181e687470e8c232846308c221d21d1c3a3113611ac4f643a388ce11a443d40958c3a1084216880b15422444532809512bd037e06f8a9485e70bcc0c28421145a144a0c2c18514ce0e1c52242f3841210841d14209830a29f208ec813144e29b44b380ad14fd031e2328469152100ae417820905e60e1c5264011828a04741a680c70a5a196432b8df500562c0c00888871722222a015c7a31156227c015885c85f71194234880714e6255450a80ad14b50b2617d81c4833f226c539890b152628545458a9712a900c601880f881bf202452e8957012a2432013c02701bd00e601c85b482db11b4264412b8a8a0f8c04c40398072240c2d84123887e024403f8bec823b2dfc448884b10b6225c44482c90f41029e05383be823304dc0764117894205b2088c1170222305c08c8d76822f362c0918d64804f045c08e802681bf037c095819e87ef0fdc08b811d187d0fde613812b1b1506c61fb81b70362347a1fbc6311b250f762038408804f009c6218441185d067e6c08ab11b11037e06f8c228307067c0c143cd9506033c40b43af86da0d7c3fd418394722a041c78182833f28c40cf818283fb0924291856f02d507ae0fe81ea872f286c0a58a2487170154080422581a608921b3c36713b60d744f143618f9e0d8c4cf434d869a0dbc1b08798869b1e5c1b1887284d309a44b883630f75030606087bc869713fc4bf432388ba280c1b187e4837708cc0dd431d86e6079217ec5050a0e263217ac0970b690b6e283831d0b690a061b288d883cf079c1b2836d100109f631389b68187196432d85db018509e60c8816684870db4121426986de0d843e0422781520c8c113425f86e62652121c35f0f81089e2bf886683f70f7c04c41f190c226144c0815f1239078606983cc8393217c0fd891a837f150c2c783f6837b11d470041bb856a0a1a0bfcb43134105a6191843082b713cc17a40c389ea089a04bc4cb03c1011e3d380cf11b100e601c820303f61eda01cc85703fa1e72017c0970a52056c01c80c3005e0c5412f8013008e037405481fb0646248a023c05115ed00be0618039012e154c0fb8001005e27241ca803b0152011c0a6855b1c6e12e4072804915da240c31e84d30cc9011e04b8039018600bc4e4839503ee000402384b901e62bac2b38b9a808f155c2848553120603943618047031e0512061c03902b6025c061802f04f214cc078c327015100be01c802f012d030e01c815b012e154c0fb80010a66004c1ca82790152030c07280f309722bb4481863d09a6142417e82d50aae012471b40c3812e00e4299815b002609e4054855303ee00042ad85570a1214b432c860f018612e41ef81a5045e2ae416d40c38aa615440bf40a990c207ec48e4039807202a432880d9157d02a62e18097037606fa01cc1bb02b605a401c83270c3d00e60ad85c302d2030c0dd80f11926000404b81bb0152154c2a8810f02fe00e2054c659015214b20bfc2810bee08bc64c82b50e3100e60008983130a0d2c01c4169837615ea0adc097000205a40bf8013072a06f40ad8315198e014421e81f083130c840e4417f82fe05a44e48097031207543d38203108d072643182030f7d05a60bf809703ee14a42e18169034e0bb41214169837603c464981c902fe025c0dd85c304d200045ce852d0cb2195c2a9854d03ee13cc0b4834d04fa187a0b4c00103762e74296865901de25e4140816912dd09f61eb827c8393025c0bf80f10376170c1348001173a168c1c581c884d307dc17681bf83aa232c0fe87a682ff025c00081bf04be0e540de826902b7004c2a98b9d0a5a1964307815b09720f7c0d2822f007605fc0fd891d15c6247a0bfc86115c6218a0adcb9d0a5a195c32c85570026154c2a681f709e6294c48183d7045e03940ad817f03f6247413e891e82ff13cc430886302fe213a13ec2c104fa0f721cac86d03f624a212fc097033a07dc70f4189833a06220dfc09703ee14042e180c304be09a421a81be84d314a418a824308763312121c24306422c32121c321123d06fe04b81bb0b86030c12f80f1037e0d346498b9d07ae0004279852d0cb207241be88cd0e3610bc38188d11316090a0e4c397085e2c3a0dfc0970b86030c12f800103920e5401d8397067237ac13481be872f246c0fe87ba872b00ec177c92903fa1f2212fc5c3037603c41778cc70716031c04b810f000214b432b8df5072e097c1ca8985085e25d21cac551007210bc1ca40398aa2262401c88d2872f0004063839711ea10bc0ea890884bf097c2d942ef85de03bc221439783aa23aa177c1bb018e170c0788097021e00042d1834d05de2c3c0618df3198e0e2c2178396869b075446f42ef86f203bc177831506e6012c1d2832a85df00040dd80c7012e14b432c85db0b861c9407885a3069a08bc17743978aa20e564bb803911a10e2e07783af02d201521b4c35b03be25b204bc097068b06ec06242ef8bba13bc6b64097812e03cc5758569029a031204bc0c5012e066c292810703820ee42928107038a12545668419160a019a172c11508d2044a169c3790b2e0ce415d8373074a0f1a13fcd2f1311025e04b8726845315cc47b42198f72203c3d6879f02b220520fac9a706ca26120f6c3b90381079e50683690fd107963e28363132d) (ReplayFast.packedGroup 6 0xaec10e807f00d202440628103012a01ec09c80d3025902560628bb1002609ac18a87cd130e06d44c840918022011c005838b00fe01a415d8597043a14040f9849102da04e414a83bd034a03a41ee407f8022011c005838b043a0ccc03280c503c2040c2b3807b027201f2005c0110016031414c836d130d002e008817d01ca03cc005807f02b6004c04880c5114a2ec41578679198a2ec406681130a1e181c5238811036a288a048c17d01e6002c034801101ca01fc009821d012201ec0d98cc5043a06c414440918022011c0be800b01ca03cc03f809502b6004c18a809101da06cc12b80bd055e19e40668141090210640898b271486202c0da8a1c8227292451381b5102503365268a2b036a205a048c01302fa0394079800b0022011c03f821d012a0c5407680bd02b614040d280cd07860ef40c78b310122044c0a082771159050628783c48227120456940ed83aa0934298409581e6252c1d1407f80260cf40898115020611a4662807f0a960db4697816080ff0a7c0a0400b802205f4079815b01ca004c10e80470a020ccc03281fd02c601ec03f81ab04520d6c204858901da0244191825106160e141dd8433012a002a03fc0c5093209bc6ed807f1a4908a610e833303fa056c00985010356162410e833300f61874157867904520e1416c80d30866108c1c0422986660c2c70a825503de157c2b383c683570ccc03d801308ae0e8c15a837b0b1206ac048825106160e141dd8433087a12b4005c5310015058e0ad8013067a044c08a8103108203a423485050c4e0ba40ea8549052e234c26b827a81db0ad42388e0a808f17ec12480ed008e22640be80f301de039406d8011043a01540b184e50c1201a4114810e82eb036c0ba42298622045427a823508be16dc009823d0566263c1a9831b04510926076824902c613b44ce42498022015211ec01302260454420817108d20f542108438846b004c089811508d20c4419e8115108205c41ea843908420502076c047113205f406d8011047a01540b18069016e06cc12b80ec808f14cc023817d01de0874079801101b60bd4032810e834b0194045404782fa03bc009821d01e6036c00881a500ca07f408281a70366011c0d888d30f4e211c46a811502e2120a0d2c17d00220cfc12481a5036608d20a5c32702a6046c19484c70296284a067c299019e26a2138c0c702aa0c941388675061d011e0d880471aa50bd6081827f064e0bd2186c42d08f50bd6009833d0226045408180e904fe11a41b6804d00bd0a2647088e3049b0a7c46d423581da05aa0d2c0db0022015421a418d880a28620bec011071505d627a817f165105c606d853b0a8215c44c9840d119d05864c981b5131105064c7813b0a7615044b4413b836a2612086c0db0a7615c4595405f880a0bd2008c5330022017c1b9833906f203bc08680d302ea04ec1d283c907960ad42af84e702f600fa09dc3390af6136c196825100ca0dcc573899d007d043600080650203034c1ee40e9822a162c08140bb88d202961ea843880bf14cc10e80db014a01a4000805f0865029610e80db1132000403280ba802303fc27784e50022029407483790bba0dcc02580d306560f441d2824d197903a607f8093002203a403480db09ca038410e8001017710fc21940a581fe13b427284ef014a0de42ee80d302ea063c0a0813b04a217a4086855f09be2ea2052c093002603fc27784ed0022172471f84e501c2087406d80e900d200041b980a50175037e1cf861d01b608740628879020600ac2198b811b9235fc1f480de817702ec21940e989ca13bc0328373061902ee08183510642075419488fa802303fc276810106720cec19782e300d2069400884ed034a036c049821d018a040c045843304ae02ec02281608177031407680ba8023040417080ff09d21404008825d08761102008c09302020cbc03483390676036c17082e3043a01240be825700223254074810d1086031443c8171021f000421940e9820201a407f84e90092024c28080ed027608d44ae80db043a031443c8171086602ee4dd85d9136500460be8101065e01a419c80db05c20b8c19d83150126087407f84ef021e110c0c680bb03be03a4240828900020042074c39f01b6087421f80e88887063c09d417d8672024c10e837302f911060c7814086a31874081826906a110fe062810281231514227407b8122347c03d8c48812301fc0488bde82fb019406d83a1011605f4338870b0c8a1c5a21ac065016d067e10e80db02fe067c08a84351aad10f668e80771aa110ee25d814082e31f7406d8113125a05c2074c0e90306348403b8d54811710ec045807717bd10ee685807b180910e627a8b46853314dc3e640e9887201dc0748d1b1a4a0a6468e44399a9e35642558d50886b353c2578d508867348c03b8d56886314fc2a0894c815b1194230885510fe223444980ad0f35109e3cf885911022254056888e877f14fc2a0894680730efc01c44238846109c2168a8885e70bcc0c141eb94e224640f58a2a882b00041d185a50a3e0fc43bc400b944e24544098a6d0016259a13bca4d13ee2a545158277102d1026252850b013a052c2aa41eb902e07ac4b5440795922b043c243cd894205ea192ca1d064a29ea161c15b0a76080c593814b0cf229d42b288088407202c50e8a650406)))) (q (q (ReplayFast.packedGroup 6 0x2a60f88982814708340be4095924a024629680c3010b08bc4a7407f8a7e150426783bf12762544498829d128901e619489a280d714fc26b82d5127501a649183651239017e2388078809b0134232846913610136437846110d101162cb82bb06720de419a403d8cfa16aa015c32504062282014c2210169004606388a908c22272005c03d001615ac2b480290056004401ac2b7051900ae0798cb109da06a2008c02b0476002c1068205043a00a401e820b0ad6004464b804507f62edc0158609037a13940d480e5006a036c0348154806b0cf413f811505ca013401a82311a2e25da022c02b007a06f401480110016082c106820503ee011410e805f000237640448cfc808b002c1068205043a082c0fb8011005200f40de802b00be15a4035807d05760ccc034824b04c2011400081a51b2e348c0db88d080d7017c10e80db000233f40418d5680bf0cf413f8103064e013402f402b807a2e14014800b040a087410680c502061a74069864e805300f4005820d034600a42a380548053002c106805500160834014820b007a02a41178011040a08742b581f705c608cc02180db005600046ab808f1bb100ae17280a28053002c1068055001600f4106856b0086002c106820b007a068c5c48011040a15ac0fb8b85163601a42c28029163601a406d821d021d00a608182e501d22dc40968171122609d2008c03d0016081410e820d0ad6158c716802b044a0314199810300d20044014806b00c900a6008803d00560aec005820d0ad615a403e8225066601a42b18e2d040a0314081840b043a00a409c8064805306a40148257023100a609e802904c100ae005820d040a087400880c50ac638b403f40118022035c00540118016158c716803d040a0874105820d0ad607dc5ba857b108603142db8103008605d4008809104661f7415789c50cf2143c71883730055010e19c82248023002c2b18e2d040a0314081821d041a004400585630ad60814105803d0af6210c5ba8e2d041a068c64b806906e6037a01ec0430016081410e820d0ad6158c01e83fb00d6025408b80c5093209bc0818c4b016e068c0428cfe816f01ac5974095801600f41fd815c80d7096c12c8334807b010c005820d0ac6025401e8e0704b601ac054c5631c0e38b40d180ce812b002c102821d041608340fb8163016e02540628499114a09bc0818b870151025605b81630016081410e820b041a07dc1fe82f50192025408980e5021a02e40ad80dd029609c204ac0c907fa02dc0b1804304b6025419f40d7841a0152067c25b165d0326005820d00aa02de0b1800b041a036c021822f040a087410581f7046608dc1d180a301ae031424c826f019e3562051c0e902062dc408a80c303aa230419488d88087002c102821d041608342b585630ad207dc700804307f600f47168e07062a0cec08b85b708be05b407281a3030605d4035825d02720a440cf87d101460a5c159818d0462032417483530966275409d821880d7036c03580b683070cf413f81b5025905b600580430ac6381c19d80e309ca083402a81a8822f010c005856301c613847168569022d05560aa808300ee33320aacce700e6342a05cc6670531010e00582050416035c02140a9818a040c2db815501520abc05c86790b5605b2056c2fb015a109a04ac00b040a083410582f5062a08742b581f70226039403282f70306324c1868094830704740f58393015a0b0a04ac7e11926025414f82fb084d044e00585690225035e00581630ad20f3202fc33d04fe0b9406b80e900be040a0b6c0c51389058e005815d84160814021800b0ad2137a089c1a909da045a021c0c5008503b60b6817a8153288c0548a2b143a1904441400b801603141fd872880cb0ed41d94043893e03b200ac23b196d002e299800b02c600040328b9b0ace15840bd80c5002a12fc0218e0704ba0f041ee4043800208743c48103008500560b1800b05da2e6c1c185670ca205ec06283770ac2019415e80ed069e22647168e070476092c18a801481db08743c486d30e2a1e443c681030c7103264f88877126a278c4748a9713e902e64af88a115322a8453d8a971221028e2db80a901da0a5c17581f0806b09fc096831b030900561cf84fd0c3a087405180b90092057400a82f31b9a37546e48ddf197e100c253828313e500561cf8de11b9e375c6e58cc11bba348c1518035002a044c0c180c90b5212241ab415d8746045413f8841025a0f54200815d084214420aec40106ea072205cc15d017106966608dd70506372a0c6c297045a17ac17482d08123153c453809082fb0e0c5cd416382c605f430484e10a2e12342514185822a09fc420812d05820f541f582d682fb058c10e8007001606140be818d09c6038c2af81ef093d05f6270817c831b14042788517155612720c2c4e502fb0164071416d893211341e64163818a1ca20b0c5af028302a41ca82b1039104b64c988d50426247a089c185041103be514829f1431011e02385b481230314081809081db0e5c51040d7867a0db413f40cd875e281c1b187ec8183090c06040bd96921e22048c957121a2a340cc8090812b0a7c48b86548123255c31f889c80ff040c008c0d70681002e008800b00aa17c2023c53b0caa0632005c04707f6004400580ef0715002e008838b01e60044023800b0716) (q (ReplayFast.packedGroup 6 0x26c1638ac706e60f4c30e80b301a6010404b8297062a0ba40c3822f0756010c06b40c3818a006405540a189e60dc41348676813702a4062404d9382123200cc493001303140cd80a1009a03140cd80a1013600241f285cf158d002629480c500320c5405080090136030c07282c704e600040cd84f30a8a0dcc56383d301da115c2af856708e214cc08f8187002608bc06f841506560cd41c282a70c961cc41f886f90efa121c3ba40c38336156c2b4855d158e03b41f2409b8012006418a80c50002066c04d83b900ce071c0d9812281570ee44ce80671705026e00c80c5014209cc0c48009062a156c04985630ad6030c2db873901d20ee403383a502ee0cac0c38e3f0b3e026c117825f0155030e062855b0ad20f34004c0c5014209cc00c819b0a86030c56383d3020603941fc80010cda002408f801309b60e8c12f81078872035a081c0a1018a066c2a180c3158e0f4c16383f900320c54000855b012607dc2b58303030e08bc06f40ef81a218d417482e7052e1ec41b387f70a3e057c1a640df89e6047c26d83a304be0a4c1ac83ab01af0ca43b440c3818a066c2908543014209cc00080d701860f9406f8c188187035c06280a104e6066c29085010bbe156c0498373018600fa074c3210ead035e06280a104e61484000819b01ae34d406fc0d300ce06cc1ee40d78032031405082730312148418a8001033613cc2ad80930ad2158c2b58373023e05ec0f7806709d60f4c0e18e3f030e11541d1822f065611cc2cf825f1c362c62067c96d08720f540b940c98872051a054c19b09b902862df801880bf0e641954047862a12f200cc0c50336011c00c804d8a4a041c017854507c6306200cc5330032031402382730002017c07280a1009a117c060836103ca024628180a8809b03941398001033615140268091158e03b4238826881230d6c2a782a50a5a19642ed81e504d211c4064404d80020134060405f818a011c13980130032000402f85b708be028404880970f8606ec2ad40c981920a3c117841c818715ac2ae856907ca13c416f828e812f030c2da409180260004134845f0b6e13cc2da82ad059e14145b982e7012e2a6c4b08a6710a6228a02fc0c50ab615a41e680198a6603142a1804704e6066c00c805f01ca0dcc22f800107ca0304563831d01920f54048405f818a14840cd8019008e150c28085df07ca063c27882dd175e1b0a00cc04d0142017c07280c5008e09cc00080c1063a0064064c69706c61d7a048c091075102861b9804681230ba432f82fd0a59021617e85b480bf031402382730002156c2b4856b06e607bc02f83d3063a021432c85db075608bc147826880bf0dcc009800100be0216564872280bf13cc32c811f055d011e062819b008e1494083802f03820f8c0bc83b8808f14cc042804708be02841d1404780be03140cd80850aea039431080490002011c04880b7019202864a580a2812f2a245498959113e057c547409587b215e2048c08506ee017c062809109c6077a048c19b07720282023c0970972011a02fc0850122117c02f83a281230244062819b010a15d40728001016e017c000809501930d2c063c0c70a0a1c7c1af8980818f14b448186590bb6189c530835f143502de06080b7003212c2060c09709720efc2da85051359025e04b84d1099e141425b8438812f14b432a86590bb6025a02fc20d0a02017c05140b7940a0d7c1b589da8123024404240a98a5a19642ed890304f9025600080950cb22b2429689ad096e14d42688438812b176c04a80978a2212e425984b681230ddc106896317350216062819b010a025c02680c5012208140924047859e011a048c0850002004c048861d0182008e27982cf052616d4308850514ce287c011880c812302140628091015214142818a1f06da2032054c085018a000429686590c86024406380b701520db43e340b7818e03140008085012214b42c0865f0b42196432185db06b6189c20e80e5045e156c2b48b5301520db43e580b70f91031e0628001010a024429685810cb2176c0cd80c7013a01540d480e507520f4c29c40c7818a000429686590bb6189c07280550bbd024600980010122030e167850513790216062819b0a02150c2908085020e1974017849707c6107c22c8066810b031405c804d010902e61028b8e816f390c1ed40b58a0a240a023c04701de133c2698284812f041c1dc8b3c81230004296865909e60b3c15780950a8225644a08091085e24e2042c0b7010a004c062800109e62b2429684d1099e134c38f809706c60d7c3f3409785260d6430880b50bbe012404b40b7810a004c062800109e61964060806a812f0b544c0406b8bb6183c15784d50a820efc1d4842b00d502164b1804d018a000404280970fa20cc42cd84c103ce2d44282890314a6197c072822f0b42156c1ed82a7050d025e00980c5000213cc04a8659159214b429a84d109a6141c14983590c22025c05ac0e5075226b204bc5df0ab6012418182d513f9025600084f30bb60abc26a85410a7a11241d4893d01ca106c2024085818a000433680950fa20cc42608b510cb2176c042841c812b004c00084f3012a2b2429684d1099e141c1498a3d0fe227f41ac83a90856025a04ac013000213cc32c82af0a82133c04a84f30cb20abc2a080011246246c49281691239) (ReplayFast.packedGroup 6 0x24005820b0a56083a005c02b00ce000c0cd812b0cda002a008cbaf1add002e26d803e800b015402140038012042c033802b0336150c00880030b1e00140d1816b158e0fe41cd8493001603d41f2400b81b6002407c800103160fcc00d85a70196084435440058082002c002802b03360124033400b8a8e000a002c4930007019c015819b0a860024001820b000a03d40b58ac7014a0f92002c02b0822000e00880670056066c2a18009003e000c0d1816b158e0fe4018802f07e6006c00240038022015403384db001200ac00180670016008401c819b0a4210a400c845f0026140407780ff00de01f201cc03900830154008400b8732002a01cc02b00ce04842b5855a8007131400484290326051400d8002804301042b08b10803f004402a832f00cd00460158b21014200ac0338011008603940108097003e017c2498039136600043f08013017900e606887e10026000401c80dd023602ec0a94039800203443f0826b0071017e015805f00cd0086015801100ce14840cd85430a02007c24982c90b0d007e03380110056025c262801f007d004601580a100ce002402180e501560084214809700fe02cc00885bf015902ce2c8839906f60caa03fc02b00ce025c004842900be01fa04bc3031c6d01fe3e883a300260044056807f012d017e02f8e36804300ac033866d01660f3c01040b3898a00fa055c04301ca02840338009062a02ac21480b3066608fc056c0ad00221f8406040b38012010c05580e50142019c33683a308520c5405b8333002102ae01580671c6e14840cd85430a02158c0e282ff060208541f0849c80bf15ac2b1805e814300ac59080a0814b064422540a18012010c07c819700cd027624a818b091d026e4108829103e0ffc3c940958642218a048c4110055019e004801b00ce00040804003800635ba042c1450d85002e2c8800a80f3125c237406383360024123404d9c42059a023c0090a0204c408540438bbe00aa001c1930005010624e8164806b20844138169103d00ae004802a805f002407c402b818a34ca011c365135100460ad8011002610c4066811d136600ac63582928017127411540098a66008c00580090a360384011800b0336002419b851b043e027a011c24100130024394401981b613d40bf8b3880130d1400480c5029a15a470080c50336002407985df0aea018a004c0090032210c0174019818a066c21b800900321614004801905720064051800900320314092856b08ee00d200cc0c5004609cc0208009003221e40098047009a010c2db800100fa097c279829705d201e203ec0db02fe10946a640798a4e00040cd850100de156c0728b490c4e0ca453c406f858e15742b584f1163601ae1e985bc809b0de40f0404384e6000406d832f1abe15c40bf82a10a060b3c529835b00dd01060048023008e0b4c06280230082006402385b704e6004c43c80010b3e01e41ea804301ca097c21c4043818a008c020831504e6011c03c859f003216dc00980010ab615ac02184e3030e08bc1b980a0808703142ad855d004601040cd80431a69011e0628023008e00640cd80498a860f945634047818a00640cd85210a86008c139801310f2000400482530082010c072837309ee092c0238045037208bc1f8859e80870c5406280190002066c28085df07ca13c416f84d9026e051419083ac8083031400c802304e6004c000837309ee21e4134808480470064062809b01ca010c01180410c42012402680f1018a006404d80e50086008c0208621009201342db887900d616240a38001019d01ae0008a57014901362db8879000201ac0268141097101ae000887900d6162406384b080d721e422d809113cd010606280230032010c2db809b01ca21e40008009002601040f0856b0249010602087d1012d01060268595094a02d404e40238086026c0728019018a00040cd8023041a331c15285b710f201ac02084b880d70a9443c852d0b6a196432b86431bea010404a836b0e8d010629686590c1e176c4818627148227c40ab8a1a804700240628001003221e404d80e5008616dc0098023024a165c2b4804080470a9427987d100460a5c18c82e91692189c52082db14f1010e04d80e5003203140008009008601ac31085d5009202941be807c814b034443c84fd014a089c04b40a590f20584026c04d0b6901ae00c80c50002026c27b80430012004c0728879032a04942b5807d00d6025e0a980a5023501f615d857c80d713dc07288790073004c01c804d89a2141421c89ac8087031404d819b001214a4129823b049606cc061826080830aec69b40238fa216d200cc0190012161400c8041001203142a2819b0a02010c0d18207014605aa00cc0c50032008c055819b0a4e07b2011c5330082006401180c502660394004899d07a609cc009846d000201f41b9861d016606e40838096804714cc0048041026601ac106856b03ee00644ce83d301ca11b4000807d0fa22acc059804d0872046c011406b8082031400c899d07a613ac09980e5001211b4000807d024a2acc5cd80b306d20ddc0358227019101ae00084f3080e19642ed806b075212e2061c24f04c5024e1dc8150808711b471b856b0069010602080c50ab6002415b856b08da0a32020c0c50ab615ac0fb819b0aea024c00c80090a8a000427981a10186))) (q (ReplayFast.packedGroup 6 0x4c0064005805a0d94009800116820024002402d80260c441ad8001026a073a009c453002a0c441ad802500260202015c28111a50096038802512e500a61098068800f00240034021833a00a200fc38d168a0bc200bc317071a0d9416082f105f219e433d860f06862f5c442400f9036018441140018002002400780078e52076c3534001800e1314155851b0c26000407182410abe158c24f8aeb082e09e407b4001800e13141558613093a2d7c64d858d00b2014c636800101aa013c67881291a0a029c66f4007800e1c82001c2410005004e27d85430b1a005a003c013000e1ca200cc365058214341c6802a8027004c1f3801f004202a400c80f88043146c644851b048200ba00fc51b0bfa00c41f3801301f6006c010805701b233ec00f8033024e06b2010c03100260f9c1b9802d006a2fc410b83a1004100d60098373005a00c41f3851b073a1824010c0fb041e0c240c8802101ce21440c08ca1069235e2018c0130d4d00b641281d7116d00ae015808300ee2ab4311402b85820ec4319862f00e60e42013c53b14b2020c200402393020d944d1402183ae211200fc1d70f4900761c4883480270024155801d0026016c10f8b5f1132157c2b1804b175a04cc0b3401380120f9c07e8613031e004a00ec58d16bd00360118986800f0f9c2948007003a03e400680a9103100361f38007003a03e4075819b0ab615d42b4856b0212003200ec52900120aaa00acb6b0041002e4c183651349001e00380eb04160024015852901d6000c004819b0772071c0858525005e006c00383e7002a03ac004801f08ce001c29480030416156c0cd83b9038e042c292802f0b120074000801b011a002c29d853301ca09cc0228099004e0fbc2ce83d30c6a1cc41c284391bea37cc5cb82ee805711fc15c8278800f03ac105819b0a52000c00480070ab2159c1dc8b9b005a071c09280310215001e075820b164214a400180090a020ee40b38279000e00ac01a837f118900d625d828c805714a407580031642036404383a10012066c1dc81c70216000401580318a52000c292859d005f066c1dc809e8057076c01a402586d625f2010c97b06ba25f2008c1ff0902121c58e8200801b0044390800d03ee03142ad800d03fe031402d81f8803f076c40f400d8e32007c5b8801f08ce031400080eb0012066c2ad800d0aba15ac29d82cf08ce13cc1498359062a00042df802103b637c2010c2c7158e061c1e9829a803f007c00680ea803f03ac004801f06de0fba00fc0c50002119c075819b0ab61574010853b09e60a4c1ac802705660d1c167820b001202540ed8793004a007a013c32d00d62b1a010cb5301d6008400481db0002004441583d70135008623380c500020b3c075855b0ad2002426f8001002205cc1ea81db0135007e0478089015d0066004820b00b9004607580c5098614a400180c503ba00240858092801b14a400180090017076c41840059042074c46940038032000c106817d0032000c1068009000a002c1bb81bf0019002e00280190022000c106800b003e0914566849508f20004297804d01b20084082826d190d008617f83dc803f001400c8003041a0024006c0271735002e00c801100ea001400c8003001200ec55a801b057a0cfc13340058006083400c800506ee2e6a002c0190022000c106800903162e6c002849508f90016001803b000a0024008800d01f2275c0088009001a03e41ef85430056000c00c82bd033600ec002801b01b20004280800b0826099418083dc801707640084005801200ac001801b003201640c580110a42066c2a1833f034e0b340028149005e002a00cc963003e000c28085910a8605bc00c80110056066c00489050076006c11d8cb70a42150c166825309e204c420788af076e098a00fc01f00330044001820d0a0204bc015819b001200ec00683f512c6006400d8cb68033150c16681488023000c00c80a30021006600680310022150c004859102de03e2008c019001a00ac001820d0a42066c2a180090a020084085801100a2071469a8031047600dc23c804d07ca161c180830504c500de00f8031801a002408580f50316006c2d386a6804f159c13c4021803200ac00185210336002401080590036042c24e82bd038a34d410a830705fe0992010c02b0a42006422380628033124c00c401f805e003200cc003041a0024052800d098a00ba008c0030c4200aa006c02b0006066c2ba400b82220042002c543059a0e740238214800700ac05c80670006001400c82450436002c00681bf00aa0b1c1708036801b00ac03380030016003400480f9000600ac00c8009013a156a00cc0050056019c0018019003e002c0d98055041600340cd854300122b1c1fc840f04f211fc15e849a803f024400cc00b00aa00240c9800300ce0064009c001010900360cd854303f60152005c02b1642010c00480f90056000c033819b0a8605240e582cb00f22cdc01f400580ce000c005801f041600ac0cd816b0012019c0018005003e03d4009820b01ca00ac0cd85210a862b1c1fc83d3038200340a781910036059c23f825f0e5216741978583004200c4177802706521aba018c00108721c82010c19107ee1a9a00fc005005e019c0ec8002803300ac0cd854303f600ba005c495190d0016005800480270f8c24b83548017) (q (ReplayFast.packedGroup 4 0xc03d80650116036c05885ad1a42004400a40178002000c0048b13002d00460018009002200744194011801206841c3838f002100560f18014802f004c05f4015800a0024412801383a2004a005c00b0439004645c8003106d00160038011088a0cec00c8013039a001c00886090a2a230c28c88b5071a0e9c0118593062622cc00282c1002e005401284810515004600981cd000e22fc00882411186007c2408485090e22f409f88ba803f006400981cd000e09044618899116a0e34030802300220be400b82bf07da22ca008c013039a001c00888991169004600981cd000e004412088c28023006418f8013039a22fc458846305520e9c27c853b071a007c0108637004a22f431684cd05820b1415788b3116e2d540084025863e1852011c315002607340038b8d00320c7c45a81d10012208a010c485003d006600680011732006400688b880330024009800d1909005600c80268027000437a400d87f6001e00382aa80170814010400580260c440028015139200ac0d780c500d2002c00682410c1215dc28b802902b2008c1a9848b0079004e18889c9005606bc062806903ea0034120802b03320c440028015139215dc00580290025005600a8239004900ae000802a8027050c242854f0aa607a4111835309a219f43034005800a) (ReplayFast.packedGroup 0 0x28001000e2264001800b00da004c004800f0012006c00b800d0026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21622 : (runProg 6 (evenMask 217) (s21622,get4 s21622 0) p21622).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h96 h100 h116
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R u69 (R Z3922 u32 32) 69) u96 96)
  have u12 := (R (R (R u69 (R Z4000 u32 32) 69) u76 76) u96 96)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have good : Claims4 f s21622 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5038,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u62 Z1519 62),Z5761,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2616,(R Z6778 u77 77),Z2616,Z2616⟩,Z3668⟩,⟨⟨(R u12 Z557 12),Z5274,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1931,Z5851,Z1931,Z1931⟩,⟨Z2825,(R (R Z6918 u70 70) u77 77),Z2825,Z2825⟩,(R u69 Z4056 69)⟩,⟨⟨(R Z940 u3 3),Z5481,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2225,(R Z6212 u101 101),Z2225,Z2225⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7146 u101 101),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R u69 (R Z4372 u32 32) 69) u96 96)⟩,⟨⟨Z1195,(R (R Z5612 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u126 Z2393 126),Z6589,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3254,(R Z7567 u85 85),Z3254,Z3254⟩,(R u69 Z4700 69)⟩⟩,⟨⟨⟨Z265,(R (R Z5117 u32 32) u96 96),Z265,Z265⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z5783,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2667,Z6811,Z2667,Z2667⟩,Z3738⟩,⟨⟨(R Z625 u5 5),Z5305,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u7 Z1995 7),Z5868,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2876 u87 87) u103 103),(R (R Z6953 u70 70) u101 101),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R u69 Z4124 69)⟩,⟨⟨Z980,(R (R Z5513 u32 32) u96 96),Z980,Z980⟩,⟨(R u12 Z2252 12),(R (R Z6288 u77 77) u116 116),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u121 Z3057 121),Z7262,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R (R u69 (R Z4448 u32 32) 69) u96 96)⟩,⟨⟨Z1288,(R (R Z5632 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R Z2451 u79 79) u103 103),Z6680,(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨Z3335,(R Z7622 u101 101),Z3335,Z3335⟩,Z4935⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5185,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1787 u3 3) u36 36),Z5807,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨Z2735,(R Z6837 u116 116),Z2735,Z2735⟩,Z3801⟩,⟨⟨(R u7 Z716 7),(R (R Z5350 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u57 Z2086 57),Z5996,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2926 u116 116),(R (R Z7007 u70 70) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R u69 Z4200 69)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z5550,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2295,(R Z6404 u85 85),Z2295,Z2295⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7342 u77 77) u85 85),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R u69 Z4556 69)⟩,⟨⟨(R Z1389 u92 92),(R (R Z5649 u32 32) u96 96),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2498,(R Z6724 u70 70),Z2498,Z2498⟩,⟨Z3449,(R (R Z7677 u85 85) u101 101),Z3449,Z3449⟩,(R (R Z4983 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u12 Z503 12),(R (R Z5237 u32 32) u96 96),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R u100 Z1867 100) u116 116),Z5828,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u62 Z2783 62),(R Z6886 u70 70),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3863⟩,⟨⟨(R u1 Z828 1),(R (R Z5440 u32 32) u96 96),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2175,(R Z6052 u70 70),Z2175,Z2175⟩,⟨(R u121 Z2955 121),Z7068,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R u69 Z4280 69)⟩,⟨⟨(R (R Z1123 u70 70) u85 85),Z5580,(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨(R u62 Z2356 62),(R Z6484 u85 85),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨(R u126 Z3202 126),Z7490,(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R u69 Z4636 69)⟩,⟨⟨Z1455,Z5732,Z1455,Z1455⟩,⟨(R u121 Z2538 121),Z6756,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3589,(R Z7796 u116 116),Z3589,Z3589⟩,Z5013⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5045,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u126 Z1536 126),Z5768,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2632,(R Z6787 u101 101),Z2632,Z2632⟩,Z3690⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z5283,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R (R Z1972 u70 70) u101 101),Z5856,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2832,(R (R Z6925 u70 70) u77 77),Z2832,Z2832⟩,(R (R u69 (R Z4072 u32 32) 69) u96 96)⟩,⟨⟨(R (R (R Z964 u67 67) u81 81) u87 87),Z5495,(R (R (R Z964 u67 67) u81 81) u87 87),(R (R (R Z964 u67 67) u81 81) u87 87)⟩,⟨Z2236,Z6232,Z2236,Z2236⟩,⟨(R u57 Z3022 57),(R Z7179 u77 77),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R u69 Z4392 69)⟩,⟨⟨Z1221,(R (R Z5616 u32 32) u96 96),Z1221,Z1221⟩,⟨Z2404,Z6600,Z2404,Z2404⟩,⟨Z3260,(R Z7582 u101 101),Z3260,Z3260⟩,(R u69 Z4716 69)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5121 u32 32) u96 96),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u1 Z1674 1),Z5787,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2673,Z6815,Z2673,Z2673⟩,Z3756⟩,⟨⟨Z657,Z5310,Z657,Z657⟩,⟨Z2044,(R Z5890 u77 77),Z2044,Z2044⟩,⟨Z2885,(R Z6970 u70 70),Z2885,Z2885⟩,(R u69 Z4148 69)⟩,⟨⟨Z986,(R (R Z5517 u32 32) u96 96),Z986,Z986⟩,⟨(R u12 Z2261 12),Z6313,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3071,(R Z7293 u77 77),Z3071,Z3071⟩,(R (R u69 (R Z4464 u32 32) 69) u96 96)⟩,⟨⟨(R Z1338 u92 92),(R (R Z5636 u32 32) u96 96),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2459,Z6700,Z2459,Z2459⟩,⟨Z3372,(R Z7636 u85 85),Z3372,Z3372⟩,Z4955⟩⟩,⟨⟨⟨Z440,Z5218,Z440,Z440⟩,⟨(R u100 Z1799 100),Z5814,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2743,Z6852,Z2743,Z2743⟩,Z3823⟩,⟨⟨(R u7 Z723 7),Z5413,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u121 Z2115 121),(R Z6008 u101 101),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2930 u116 116),Z7039,(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R u69 Z4228 69)⟩,⟨⟨(R Z1044 u5 5),Z5562,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2310,(R Z6428 u101 101),Z2310,Z2310⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7382 u77 77),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R u69 Z4572 69)⟩,⟨⟨Z1393,Z5710,Z1393,Z1393⟩,⟨Z2502,(R Z6730 u70 70),Z2502,Z2502⟩,⟨Z3472,Z7773,Z3472,Z3472⟩,(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z543 u67 67) u73 73) u76 76),(R (R Z5241 u32 32) u96 96),(R (R (R Z543 u67 67) u73 73) u76 76),(R (R (R Z543 u67 67) u73 73) u76 76)⟩,⟨Z1879,Z5832,Z1879,Z1879⟩,⟨(R u62 Z2790 62),(R Z6890 u70 70),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3874⟩,⟨⟨Z877,Z5459,Z877,Z877⟩,⟨Z2186,(R Z6076 u70 70),Z2186,Z2186⟩,⟨(R u121 Z2960 121),Z7075,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R u69 Z4296 69)⟩,⟨⟨(R (R Z1127 u70 70) u85 85),Z5585,(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨(R u62 Z2364 62),Z6508,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨(R u126 Z3208 126),(R Z7503 u85 85),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R u69 Z4652 69)⟩,⟨⟨Z1469,Z5738,Z1469,Z1469⟩,⟨Z2576,Z6760,Z2576,Z2576⟩,⟨Z3595,Z7831,Z3595,Z3595⟩,Z5017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5052,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1553,Z5772,Z1553,Z1553⟩,⟨Z2657,Z6793,Z2657,Z2657⟩,Z3710⟩,⟨⟨(R u28 (R u12 Z566 12) 28),Z5290,(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R Z1976 u70 70),Z5860,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2852,(R Z6932 u70 70),Z2852,Z2852⟩,(R u69 Z4092 69)⟩,⟨⟨Z971,Z5501,Z971,Z971⟩,⟨Z2240,(R (R Z6248 u77 77) u85 85),Z2240,Z2240⟩,⟨(R u57 Z3032 57),(R Z7200 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R u69 Z4408 69)⟩,⟨⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R Z5623 u32 32) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨Z2425,Z6644,Z2425,Z2425⟩,⟨(R u126 Z3293 126),Z7597,(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R u69 Z4732 69)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5126 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1729,Z5793,Z1729,Z1729⟩,⟨Z2681,(R Z6820 u85 85),Z2681,Z2681⟩,Z3762⟩,⟨⟨Z691,(R (R Z5341 u32 32) u96 96),Z691,Z691⟩,⟨Z2054,(R Z5930 u101 101),Z2054,Z2054⟩,⟨(R Z2899 u64 64),(R (R Z6978 u70 70) u85 85),(R Z2899 u64 64),(R Z2899 u64 64)⟩,(R u69 Z4168 69)⟩,⟨⟨(R u28 Z990 28),Z5534,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2271,(R Z6328 u101 101),Z2271,Z2271⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z7301 u77 77) u101 101),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩,(R u69 Z4524 69)⟩,⟨⟨(R u28 Z1346 28),(R (R Z5640 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2477 u64 64),(R Z6713 u70 70),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3384,(R Z7653 u85 85),Z3384,Z3384⟩,Z4971⟩⟩,⟨⟨⟨Z485,Z5224,Z485,Z485⟩,⟨(R u100 Z1848 100),Z5818,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2769 u85 85) u101 101),(R Z6863 u101 101),(R (R Z2769 u85 85) u101 101),(R (R Z2769 u85 85) u101 101)⟩,Z3833⟩,⟨⟨(R Z782 u32 32),(R (R Z5432 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z2145,(R Z6024 u116 116),Z2145,Z2145⟩,⟨(R u57 Z2939 57),(R Z7055 u77 77),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R u69 Z4244 69)⟩,⟨⟨Z1076,Z5572,Z1076,Z1076⟩,⟨Z2322,Z6448,Z2322,Z2322⟩,⟨(R u62 Z3192 62),Z7456,(R u62 Z3192 62),(R u62 Z3192 62)⟩,(R u69 Z4596 69)⟩,⟨⟨(R u28 (R u12 Z1402 12) 28),Z5714,(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2506,(R Z6736 u85 85),Z2506,Z2506⟩,⟨Z3506,(R (R Z7785 u101 101) u116 116),Z3506,Z3506⟩,Z5002⟩⟩,⟨⟨⟨(R u12 Z548 12),(R (R Z5246 u32 32) u96 96),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1894 u5 5),Z5837,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u126 Z2806 126),(R (R Z6895 u70 70) u101 101),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3878⟩,⟨⟨Z903,Z5466,Z903,Z903⟩,⟨Z2200,(R (R Z6095 u70 70) u116 116),Z2200,Z2200⟩,⟨(R u121 Z2964 121),(R Z7080 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R u69 Z4312 69)⟩,⟨⟨(R u7 Z1139 7),(R (R Z5600 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2377 126),Z6524,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3228,(R (R Z7510 u85 85) u116 116),Z3228,Z3228⟩,(R u69 Z4668 69)⟩,⟨⟨(R (R Z1497 u77 77) u85 85),Z5743,(R (R Z1497 u77 77) u85 85),(R (R Z1497 u77 77) u85 85)⟩,⟨Z2586,(R Z6764 u77 77),Z2586,Z2586⟩,Z3642,Z5024⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R Z5075 u32 32) u96 96),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1592,Z5778,Z1592,Z1592⟩,⟨(R Z2662 u116 116),(R Z6804 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3722⟩,⟨⟨Z618,Z5299,Z618,Z618⟩,⟨(R u7 Z1987 7),Z5864,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2872 u103 103),(R (R Z6940 u70 70) u101 101),(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R u69 Z4108 69)⟩,⟨⟨Z976,Z5508,Z976,Z976⟩,⟨Z2245,(R (R Z6272 u77 77) u101 101),Z2245,Z2245⟩,⟨(R u121 Z3047 121),(R Z7227 u85 85),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R u69 (R Z4428 u32 32) 69) u96 96)⟩,⟨⟨(R u57 Z1248 57),(R (R Z5628 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2433,(R Z6660 u101 101),Z2433,Z2433⟩,⟨Z3318,(R Z7612 u101 101),Z3318,Z3318⟩,Z4929⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5178,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1755,Z5799,Z1755,Z1755⟩,⟨Z2722,(R Z6828 u85 85),Z2722,Z2722⟩,Z3778⟩,⟨⟨(R (R Z703 u70 70) u77 77),(R (R Z5345 u32 32) u96 96),(R (R Z703 u70 70) u77 77),(R (R Z703 u70 70) u77 77)⟩,⟨Z2070,(R Z5968 u77 77),Z2070,Z2070⟩,⟨Z2914,(R Z6988 u70 70),Z2914,Z2914⟩,(R u69 Z4184 69)⟩,⟨⟨Z1008,Z5541,Z1008,Z1008⟩,⟨(R u100 Z2279 100),(R Z6341 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3124,(R Z7323 u77 77),Z3124,Z3124⟩,(R u69 Z4540 69)⟩,⟨⟨Z1358,(R (R Z5644 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2489,(R Z6717 u70 70),Z2489,Z2489⟩,⟨Z3425,(R (R Z7661 u85 85) u101 101),Z3425,Z3425⟩,Z4976⟩⟩,⟨⟨⟨(R (R Z491 u66 66) u73 73),Z5232,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,⟨(R u100 Z1857 100),Z5822,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u62 Z2774 62),(R Z6871 u101 101),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3859⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R Z5436 u32 32) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96)⟩,⟨Z2161,(R Z6041 u70 70),Z2161,Z2161⟩,⟨(R u57 Z2945 57),(R (R Z7062 u77 77) u101 101),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R u69 Z4260 69)⟩,⟨⟨Z1082,Z5576,Z1082,Z1082⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6468 u85 85),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨(R u126 Z3197 126),Z7460,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R u69 Z4616 69)⟩,⟨⟨(R u28 (R u12 Z1410 12) 28),Z5726,(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R u57 Z2518 57),Z6751,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,(R Z7792 u116 116),Z3524,Z3524⟩,Z5008⟩⟩,⟨⟨⟨(R u12 Z553 12),Z5264,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1925,Z5843,Z1925,Z1925⟩,⟨(R u126 Z2813 126),(R Z6903 u70 70),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3882⟩,⟨⟨(R (R Z913 u66 66) u81 81),Z5471,(R (R Z913 u66 66) u81 81),(R (R Z913 u66 66) u81 81)⟩,⟨Z2212,Z6184,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7113 u85 85),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R u69 Z4340 69)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5608 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2386 126),Z6576,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R Z3232 u64 64),Z7519,(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R u69 Z4684 69)⟩,⟨⟨(R u62 Z1507 62),Z5754,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2608 u116 116),(R Z6772 u77 77),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3649,Z5033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5039,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u62 Z1520 62),Z5762,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2619,Z6780,Z2619,Z2619⟩,Z3670⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z5275,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨Z1937,Z5852,Z1937,Z1937⟩,⟨Z2826,(R (R (R Z6920 u70 70) u77 77) u85 85),Z2826,Z2826⟩,(R u69 Z4060 69)⟩,⟨⟨(R Z942 u3 3),Z5483,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2228,Z6216,Z2228,Z2228⟩,⟨(R u57 Z3019 57),Z7147,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R u69 Z4380 69)⟩,⟨⟨(R Z1203 u32 32),(R (R Z5613 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u126 Z2394 126),Z6592,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3257,(R Z7571 u85 85),Z3257,Z3257⟩,(R u69 Z4704 69)⟩⟩,⟨⟨⟨Z266,(R (R Z5118 u32 32) u96 96),Z266,Z266⟩,⟨(R (R Z1605 u79 79) u87 87),Z5784,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2668,(R Z6812 u101 101),Z2668,Z2668⟩,Z3739⟩,⟨⟨Z652,Z5306,Z652,Z652⟩,⟨(R u7 Z1996 7),Z5869,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2877 u87 87) u103 103),(R Z6955 u70 70),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R u69 Z4128 69)⟩,⟨⟨Z982,(R (R Z5514 u32 32) u96 96),Z982,Z982⟩,⟨Z2254,(R Z6292 u77 77),Z2254,Z2254⟩,⟨(R u121 Z3058 121),(R Z7263 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R u69 (R Z4452 u32 32) 69) u96 96)⟩,⟨⟨Z1331,(R (R Z5633 u32 32) u96 96),Z1331,Z1331⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z6684 u116 116),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3337,Z7626,Z3337,Z3337⟩,Z4936⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5190,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1788 u3 3) u36 36),Z5809,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2738,Z6838,Z2738,Z2738⟩,Z3803⟩,⟨⟨(R u7 Z719 7),(R (R Z5351 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u57 Z2089 57),Z6001,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2927 u116 116),(R Z7021 u70 70),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R (R u69 (R Z4204 u32 32) 69) u96 96)⟩,⟨⟨Z1032,Z5551,Z1032,Z1032⟩,⟨Z2297,Z6408,Z2297,Z2297⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7352 u77 77),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R u69 Z4560 69)⟩,⟨⟨(R Z1390 u92 92),(R (R Z5651 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2499,(R (R Z6725 u70 70) u101 101),Z2499,Z2499⟩,⟨Z3454,(R Z7681 u85 85),Z3454,Z3454⟩,(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z519 u3 3),(R (R Z5238 u32 32) u96 96),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5829,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u62 Z2786 62),(R Z6887 u70 70),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3866⟩,⟨⟨(R u1 Z830 1),(R (R Z5441 u32 32) u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2177,(R (R Z6056 u70 70) u85 85),Z2177,Z2177⟩,⟨(R u121 Z2956 121),Z7069,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 Z4284 69)⟩,⟨⟨(R Z1124 u85 85),Z5581,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R u62 Z2358 62),(R (R Z6488 u85 85) u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨(R u126 Z3203 126),Z7492,(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R u69 Z4640 69)⟩,⟨⟨Z1459,Z5733,Z1459,Z1459⟩,⟨(R u121 Z2544 121),Z6757,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,(R (R Z7821 u101 101) u116 116),Z3591,Z3591⟩,Z5014⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5049,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u126 Z1544 126),Z5769,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2651,Z6789,Z2651,Z2651⟩,Z3691⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z5285,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R (R Z1973 u70 70) u101 101),Z5857,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2836,(R (R (R Z6926 u70 70) u77 77) u101 101),Z2836,Z2836⟩,(R u69 Z4080 69)⟩,⟨⟨(R (R (R Z966 u67 67) u81 81) u87 87),Z5496,(R (R (R Z966 u67 67) u81 81) u87 87),(R (R (R Z966 u67 67) u81 81) u87 87)⟩,⟨Z2237,(R Z6236 u77 77),Z2237,Z2237⟩,⟨(R u57 Z3029 57),Z7193,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R u69 Z4396 69)⟩,⟨⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R Z5617 u32 32) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2405,(R Z6632 u101 101),Z2405,Z2405⟩,⟨Z3261,Z7584,Z3261,Z3261⟩,(R u69 Z4720 69)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5123 u32 32) u96 96),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u1 Z1677 1),Z5788,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2675,(R Z6816 u116 116),Z2675,Z2675⟩,Z3758⟩,⟨⟨Z663,Z5311,Z663,Z663⟩,⟨(R Z2051 u36 36),(R Z5906 u85 85),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2888,(R (R Z6973 u70 70) u85 85),Z2888,Z2888⟩,(R u69 Z4156 69)⟩,⟨⟨(R u28 Z987 28),(R (R Z5518 u32 32) u96 96),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2263 u36 36),Z6315,(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u28 Z3091 28),(R (R Z7295 u77 77) u85 85),(R u28 Z3091 28),(R u28 Z3091 28)⟩,(R (R u69 (R Z4468 u32 32) 69) u96 96)⟩,⟨⟨Z1339,(R (R Z5637 u32 32) u96 96),Z1339,Z1339⟩,⟨Z2463,(R Z6704 u116 116),Z2463,Z2463⟩,⟨Z3373,(R Z7639 u85 85),Z3373,Z3373⟩,Z4960⟩⟩,⟨⟨⟨(R u12 Z452 12),Z5220,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5815,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2744,Z6855,Z2744,Z2744⟩,Z3826⟩,⟨⟨(R u7 Z725 7),(R (R Z5418 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u121 Z2121 121),Z6012,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2933 57),(R Z7041 u85 85),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R u69 Z4232 69)⟩,⟨⟨(R Z1046 u5 5),Z5563,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2313,Z6432,Z2313,Z2313⟩,⟨(R u62 Z3182 62),(R (R Z7428 u85 85) u101 101),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R u69 Z4576 69)⟩,⟨⟨(R u28 Z1396 28),Z5711,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2503,Z6731,Z2503,Z2503⟩,⟨Z3501,(R Z7774 u116 116),Z3501,Z3501⟩,(R (R Z4988 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),(R (R Z5242 u32 32) u96 96),(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨Z1885,Z5834,Z1885,Z1885⟩,⟨(R u62 Z2792 62),(R Z6892 u70 70),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3875⟩,⟨⟨Z879,Z5460,Z879,Z879⟩,⟨Z2187,(R (R Z6080 u70 70) u101 101),Z2187,Z2187⟩,⟨(R u121 Z2961 121),(R Z7076 u101 101),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4300 69)⟩,⟨⟨(R u7 Z1132 7),Z5586,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2365 62),(R Z6512 u101 101),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨(R u126 Z3209 126),(R Z7505 u85 85),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R u69 Z4656 69)⟩,⟨⟨Z1470,Z5739,Z1470,Z1470⟩,⟨Z2581,Z6761,Z2581,Z2581⟩,⟨Z3596,(R (R Z7838 u101 101) u116 116),Z3596,Z3596⟩,Z5018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5054,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1566,Z5773,Z1566,Z1566⟩,⟨Z2658,(R Z6794 u85 85),Z2658,Z2658⟩,Z3713⟩,⟨⟨Z602,Z5292,Z602,Z602⟩,⟨(R u7 Z1981 7),Z5861,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2853,(R (R Z6934 u70 70) u85 85),Z2853,Z2853⟩,(R u69 Z4096 69)⟩,⟨⟨Z973,Z5502,Z973,Z973⟩,⟨Z2241,(R Z6252 u77 77),Z2241,Z2241⟩,⟨(R u57 Z3034 57),(R Z7203 u85 85),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R u69 Z4412 69)⟩,⟨⟨(R (R Z1234 u72 72) u96 96),(R (R Z5624 u32 32) u96 96),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2427,(R Z6648 u116 116),Z2427,Z2427⟩,⟨(R u126 Z3301 126),Z7601,(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R (R Z4908 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5158,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u100 Z1749 100),Z5794,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2684,(R Z6822 u85 85),Z2684,Z2684⟩,Z3763⟩,⟨⟨(R (R Z699 u70 70) u77 77),(R (R Z5342 u32 32) u96 96),(R (R Z699 u70 70) u77 77),(R (R Z699 u70 70) u77 77)⟩,⟨(R Z2055 u36 36),Z5942,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R Z2900 u64 64),(R (R (R Z6980 u70 70) u85 85) u116 116),(R Z2900 u64 64),(R Z2900 u64 64)⟩,(R u69 Z4172 69)⟩,⟨⟨Z997,Z5536,Z997,Z997⟩,⟨(R u100 Z2273 100),Z6332,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3120 u92 92),(R Z7303 u77 77),(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R u69 Z4528 69)⟩,⟨⟨(R u28 Z1347 28),(R (R Z5641 u32 32) u96 96),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2480 u64 64),(R Z6714 u70 70),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3385,(R (R Z7654 u85 85) u101 101),Z3385,Z3385⟩,Z4972⟩⟩,⟨⟨⟨(R (R (R Z487 u66 66) u73 73) u76 76),Z5227,(R (R (R Z487 u66 66) u73 73) u76 76),(R (R (R Z487 u66 66) u73 73) u76 76)⟩,⟨(R u100 Z1849 100),Z5819,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2770 u85 85) u101 101),Z6866,(R (R Z2770 u85 85) u101 101),(R (R Z2770 u85 85) u101 101)⟩,Z3835⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R Z5433 u32 32) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96)⟩,⟨Z2157,Z6028,Z2157,Z2157⟩,⟨(R u57 Z2940 57),(R (R Z7056 u77 77) u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R u69 Z4248 69)⟩,⟨⟨Z1077,Z5573,Z1077,Z1077⟩,⟨(R Z2342 u101 101),(R Z6452 u85 85),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨(R u62 Z3193 62),Z7457,(R u62 Z3193 62),(R u62 Z3193 62)⟩,(R u69 Z4600 69)⟩,⟨⟨(R u28 Z1403 28),Z5716,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2507,Z6739,Z2507,Z2507⟩,⟨Z3517,(R Z7786 u101 101),Z3517,Z3517⟩,Z5005⟩⟩,⟨⟨⟨(R u28 (R u12 Z549 12) 28),Z5260,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R Z1895 u5 5),Z5840,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u126 Z2807 126),(R Z6896 u70 70),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3879⟩,⟨⟨Z905,Z5467,Z905,Z905⟩,⟨Z2206,(R Z6172 u77 77),Z2206,Z2206⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7084,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R u69 Z4316 69)⟩,⟨⟨(R u7 Z1141 7),(R (R Z5601 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2380 126),(R Z6528 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3229,Z7513,Z3229,Z3229⟩,(R u69 Z4672 69)⟩,⟨⟨(R (R Z1498 u77 77) u85 85),Z5744,(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,⟨Z2596,(R Z6765 u77 77),Z2596,Z2596⟩,Z3644,Z5029⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R Z5089 u32 32) u96 96),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5779,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R Z2663 u116 116),(R Z6806 u85 85),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3725⟩,⟨⟨(R Z620 u5 5),Z5300,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u7 Z1990 7),Z5865,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2873 u87 87),(R Z6942 u70 70),(R Z2873 u87 87),(R Z2873 u87 87)⟩,(R u69 Z4112 69)⟩,⟨⟨Z977,(R (R Z5510 u32 32) u96 96),Z977,Z977⟩,⟨(R u12 Z2246 12),(R Z6276 u77 77),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u121 Z3048 121),Z7239,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R u69 (R Z4432 u32 32) 69) u96 96)⟩,⟨⟨(R u121 Z1265 121),(R (R Z5629 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2439,(R Z6664 u101 101),Z2439,Z2439⟩,⟨Z3319,Z7613,Z3319,Z3319⟩,Z4931⟩⟩,⟨⟨⟨(R u7 Z341 7),Z5180,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5800,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2723,Z6830,Z2723,Z2723⟩,Z3780⟩,⟨⟨(R u7 Z707 7),(R (R Z5347 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z2073 100),Z5972,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2920,(R (R Z6990 u70 70) u116 116),Z2920,Z2920⟩,(R u69 Z4188 69)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z5543,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u100 Z2282 100),(R Z6356 u85 85),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7325 u77 77),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R u69 Z4544 69)⟩,⟨⟨Z1378,(R (R Z5645 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2490,(R Z6718 u70 70),Z2490,Z2490⟩,⟨Z3427,(R (R Z7667 u85 85) u101 101),Z3427,Z3427⟩,(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨Z493,Z5233,Z493,Z493⟩,⟨(R u100 Z1859 100),Z5825,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u62 Z2777 62),(R Z6879 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3860⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R Z5437 u32 32) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z2162,(R Z6043 u70 70),Z2162,Z2162⟩,⟨(R u57 Z2948 57),(R Z7063 u77 77),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R u69 (R Z4264 u32 32) 69) u96 96)⟩,⟨⟨Z1084,Z5577,Z1084,Z1084⟩,⟨Z2348,(R (R Z6472 u85 85) u101 101),Z2348,Z2348⟩,⟨(R u126 Z3198 126),(R Z7466 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R u69 Z4624 69)⟩,⟨⟨(R u28 (R u12 Z1414 12) 28),Z5727,(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R u57 Z2524 57),(R Z6752 u85 85),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3531,Z7793,Z3531,Z3531⟩,Z5009⟩⟩,⟨⟨⟨(R u28 (R u12 Z554 12) 28),Z5265,(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨Z1926,Z5845,Z1926,Z1926⟩,⟨(R u126 Z2815 126),(R (R Z6905 u70 70) u85 85),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3885⟩,⟨⟨(R (R Z914 u66 66) u81 81),Z5474,(R (R Z914 u66 66) u81 81),(R (R Z914 u66 66) u81 81)⟩,⟨Z2219,(R Z6188 u85 85),Z2219,Z2219⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7141,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R u69 Z4352 69)⟩,⟨⟨(R u7 Z1148 7),(R (R Z5609 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2388 126),(R Z6580 u101 101),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R Z3233 u64 64),(R Z7520 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R u69 Z4688 69)⟩,⟨⟨(R u62 Z1509 62),Z5755,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2610 u116 116),(R (R Z6773 u77 77) u101 101),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3661,Z5034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5040,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u126 Z1533 126),Z5763,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2620,Z6784,Z2620,Z2620⟩,Z3677⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z5277,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨Z1949,Z5854,Z1949,Z1949⟩,⟨Z2827,(R (R Z6921 u70 70) u77 77),Z2827,Z2827⟩,(R u69 Z4064 69)⟩,⟨⟨(R Z943 u3 3),Z5484,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2230,Z6220,Z2230,Z2230⟩,⟨(R u57 Z3020 57),(R Z7172 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4384 69)⟩,⟨⟨Z1205,(R (R Z5614 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2401,(R Z6596 u116 116),Z2401,Z2401⟩,⟨Z3258,(R Z7577 u85 85),Z3258,Z3258⟩,(R u69 Z4708 69)⟩⟩,⟨⟨⟨Z267,(R (R Z5119 u32 32) u96 96),Z267,Z267⟩,⟨(R u1 Z1666 1),Z5785,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2670,Z6813,Z2670,Z2670⟩,Z3753⟩,⟨⟨Z653,Z5307,Z653,Z653⟩,⟨(R u7 Z1997 7),Z5871,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2878,(R (R Z6957 u70 70) u116 116),Z2878,Z2878⟩,(R u69 Z4136 69)⟩,⟨⟨Z983,(R (R Z5515 u32 32) u96 96),Z983,Z983⟩,⟨(R u12 Z2255 12),(R Z6304 u85 85),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u121 Z3059 121),Z7264,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R u69 (R Z4456 u32 32) 69) u96 96)⟩,⟨⟨(R Z1336 u92 92),(R (R Z5634 u32 32) u96 96),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6688,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3351,Z7631,Z3351,Z3351⟩,(R (R Z4939 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z404 1),(R (R Z5195 u32 32) u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1790 u3 3) u36 36),Z5810,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2740,Z6849,Z2740,Z2740⟩,Z3806⟩,⟨⟨(R u7 Z720 7),Z5404,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u57 Z2095 57),Z6003,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2928,(R Z7037 u77 77),Z2928,Z2928⟩,(R u69 Z4220 69)⟩,⟨⟨Z1038,Z5559,Z1038,Z1038⟩,⟨Z2304,Z6416,Z2304,Z2304⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7363 u77 77),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R u69 Z4564 69)⟩,⟨⟨(R Z1391 u92 92),(R (R Z5652 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2500,(R Z6727 u70 70),Z2500,Z2500⟩,⟨Z3456,Z7717,Z3456,Z3456⟩,(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R Z5239 u32 32) u96 96),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5830,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u62 Z2787 62),(R Z6888 u70 70),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3868⟩,⟨⟨Z864,(R (R Z5442 u32 32) u96 96),Z864,Z864⟩,⟨Z2183,(R Z6060 u70 70),Z2183,Z2183⟩,⟨(R u121 Z2957 121),(R Z7070 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 Z4288 69)⟩,⟨⟨(R (R Z1125 u70 70) u85 85),Z5583,(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨(R u62 Z2360 62),(R Z6492 u85 85),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨(R u126 Z3205 126),Z7497,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R u69 Z4644 69)⟩,⟨⟨Z1461,Z5736,Z1461,Z1461⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z6758 u101 101),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3593,(R Z7822 u101 101),Z3593,Z3593⟩,Z5015⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5050,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u126 Z1545 126),Z5770,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2652,Z6790,Z2652,Z2652⟩,Z3707⟩,⟨⟨(R u12 Z564 12),Z5286,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5858,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2839,(R (R Z6928 u70 70) u77 77),Z2839,Z2839⟩,(R u69 Z4084 69)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),Z5497,(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2238,(R Z6240 u77 77),Z2238,Z2238⟩,⟨(R u57 Z3030 57),Z7198,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R u69 Z4400 69)⟩,⟨⟨(R (R Z1231 u72 72) u87 87),(R (R Z5620 u32 32) u96 96),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2407,Z6636,Z2407,Z2407⟩,⟨(R u126 Z3291 126),(R Z7586 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R u69 Z4724 69)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5124 u32 32) u96 96),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u1 Z1678 1),Z5790,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2677,Z6817,Z2677,Z2677⟩,Z3759⟩,⟨⟨Z675,Z5312,Z675,Z675⟩,⟨(R Z2052 u36 36),Z5910,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2890,(R (R Z6975 u70 70) u85 85),Z2890,Z2890⟩,(R u69 Z4160 69)⟩,⟨⟨(R u28 Z988 28),(R (R Z5519 u32 32) u96 96),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2269,Z6316,Z2269,Z2269⟩,⟨(R Z3092 u64 64),(R Z7298 u77 77),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R u69 Z4516 69)⟩,⟨⟨(R Z1340 u92 92),(R (R Z5638 u32 32) u96 96),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2472,Z6708,Z2472,Z2472⟩,⟨Z3375,(R (R Z7641 u85 85) u116 116),Z3375,Z3375⟩,Z4963⟩⟩,⟨⟨⟨(R u12 Z453 12),Z5221,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u100 Z1845 100),Z5816,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2746,Z6856,Z2746,Z2746⟩,Z3829⟩,⟨⟨Z758,Z5426,Z758,Z758⟩,⟨(R (R Z2131 u73 73) u97 97),Z6016,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u57 Z2936 57),Z7044,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R u69 Z4236 69)⟩,⟨⟨(R Z1047 u5 5),Z5564,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2316,Z6436,Z2316,Z2316⟩,⟨(R u62 Z3183 62),(R (R Z7432 u85 85) u116 116),(R u62 Z3183 62),(R u62 Z3183 62)⟩,(R u69 Z4584 69)⟩,⟨⟨(R u28 (R u12 Z1397 12) 28),Z5712,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨Z2504,(R Z6732 u77 77),Z2504,Z2504⟩,⟨Z3503,Z7779,Z3503,Z3503⟩,(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R (R Z5243 u32 32) u96 96),(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1888,Z5835,Z1888,Z1888⟩,⟨(R u126 Z2800 126),(R Z6893 u70 70),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3876⟩,⟨⟨Z882,Z5464,Z882,Z882⟩,⟨Z2189,(R Z6084 u70 70),Z2189,Z2189⟩,⟨(R u121 Z2962 121),Z7077,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4304 69)⟩,⟨⟨(R u7 Z1135 7),(R (R Z5598 u32 32) u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2367 62),Z6516,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨(R u126 Z3210 126),(R (R Z7506 u85 85) u101 101),(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R u69 Z4660 69)⟩,⟨⟨Z1472,Z5740,Z1472,Z1472⟩,⟨Z2582,(R Z6762 u116 116),Z2582,Z2582⟩,⟨Z3613,(R Z7841 u101 101),Z3613,Z3613⟩,Z5019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5055,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1568,Z5776,Z1568,Z1568⟩,⟨(R Z2660 u116 116),Z6795,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3716⟩,⟨⟨Z609,Z5295,Z609,Z609⟩,⟨(R u7 Z1984 7),Z5862,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2856,(R Z6937 u70 70),Z2856,Z2856⟩,(R u69 Z4100 69)⟩,⟨⟨Z974,Z5506,Z974,Z974⟩,⟨Z2242,(R Z6260 u77 77),Z2242,Z2242⟩,⟨(R u121 Z3045 121),Z7204,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R u69 Z4416 69)⟩,⟨⟨Z1235,(R (R Z5625 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2428,Z6652,Z2428,Z2428⟩,⟨(R u126 Z3302 126),Z7602,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5164,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u100 Z1750 100),Z5796,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2691 u36 36),(R (R Z6823 u85 85) u101 101),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3775⟩,⟨⟨(R (R Z700 u70 70) u77 77),(R (R Z5343 u32 32) u96 96),(R (R Z700 u70 70) u77 77),(R (R Z700 u70 70) u77 77)⟩,⟨(R u100 Z2067 100),(R Z5956 u70 70),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2908,(R (R Z6981 u70 70) u85 85),Z2908,Z2908⟩,(R u69 Z4176 69)⟩,⟨⟨Z999,Z5537,Z999,Z999⟩,⟨Z2274,Z6336,Z2274,Z2274⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7308 u77 77) u85 85),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩,(R u69 Z4532 69)⟩,⟨⟨(R u28 Z1348 28),(R (R Z5642 u32 32) u96 96),(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2485,(R (R Z6715 u70 70) u77 77),Z2485,Z2485⟩,⟨Z3386,(R (R Z7658 u85 85) u116 116),Z3386,Z3386⟩,Z4973⟩⟩,⟨⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z5229,(R (R (R Z488 u66 66) u73 73) u76 76),(R (R (R Z488 u66 66) u73 73) u76 76)⟩,⟨(R u100 Z1851 100),Z5820,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2771 u85 85) u101 101),Z6868,(R (R Z2771 u85 85) u101 101),(R (R Z2771 u85 85) u101 101)⟩,Z3854⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),(R (R Z5434 u32 32) u96 96),(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨Z2159,(R Z6036 u70 70),Z2159,Z2159⟩,⟨(R u57 Z2942 57),(R Z7059 u77 77),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R u69 Z4252 69)⟩,⟨⟨Z1079,Z5574,Z1079,Z1079⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6460 u85 85),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨(R (R u62 Z3194 62) u64 64),Z7458,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩,(R u69 Z4604 69)⟩,⟨⟨(R u28 (R u12 Z1404 12) 28),Z5722,(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u57 Z2509 57),(R Z6748 u77 77),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3519,Z7788,Z3519,Z3519⟩,Z5006⟩⟩,⟨⟨⟨(R u12 Z551 12),Z5262,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1897 u5 5),Z5841,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u126 Z2809 126),(R Z6897 u70 70),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3880⟩,⟨⟨Z908,Z5469,Z908,Z908⟩,⟨Z2207,Z6175,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7089 u101 101),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R u69 (R Z4320 u32 32) 69) u96 96)⟩,⟨⟨(R u7 Z1143 7),(R (R Z5605 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2382 126),Z6532,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3230,(R Z7516 u101 101),Z3230,Z3230⟩,(R u69 Z4676 69)⟩,⟨⟨(R (R Z1499 u77 77) u85 85),Z5746,(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2605,(R Z6766 u77 77),Z2605,Z2605⟩,Z3645,Z5030⟩⟩⟩,⟨⟨⟨⟨Z262,(R (R Z5102 u32 32) u96 96),Z262,Z262⟩,⟨(R (R Z1602 u79 79) u96 96),Z5781,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2664 u116 116),Z6807,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3733⟩,⟨⟨(R Z621 u5 5),Z5301,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u7 Z1992 7),Z5866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2874 u87 87) u103 103),(R (R Z6944 u70 70) u116 116),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R u69 Z4116 69)⟩,⟨⟨(R u28 Z978 28),(R (R Z5511 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2248,(R Z6280 u77 77),Z2248,Z2248⟩,⟨(R u121 Z3055 121),Z7260,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R (R u69 (R Z4436 u32 32) 69) u96 96)⟩,⟨⟨(R u121 Z1268 121),(R (R Z5630 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6668 u101 101) u116 116),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3322,Z7617,Z3322,Z3322⟩,Z4933⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5181,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1765,Z5802,Z1765,Z1765⟩,⟨Z2729,(R Z6833 u101 101),Z2729,Z2729⟩,Z3782⟩,⟨⟨(R u7 Z710 7),(R (R Z5348 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z5984 u85 85),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2924,(R Z7005 u70 70),Z2924,Z2924⟩,(R u69 Z4192 69)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z5547,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u100 Z2285 100),Z6360,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7331 u77 77),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R u69 Z4548 69)⟩,⟨⟨Z1384,(R (R Z5646 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2493,(R (R Z6719 u70 70) u85 85),Z2493,Z2493⟩,⟨Z3443,(R Z7668 u85 85),Z3443,Z3443⟩,(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u12 Z496 12),Z5234,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u100 Z1862 100),Z5826,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 Z2780 62),Z6882,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3861⟩,⟨⟨(R u1 Z817 1),(R (R Z5438 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2166,(R Z6044 u70 70),Z2166,Z2166⟩,⟨(R u121 Z2950 121),(R Z7064 u77 77),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R u69 Z4272 69)⟩,⟨⟨Z1088,Z5578,Z1088,Z1088⟩,⟨(R u62 Z2351 62),(R Z6476 u85 85),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨(R u126 Z3199 126),(R (R Z7477 u101 101) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R u69 Z4628 69)⟩,⟨⟨Z1447,Z5729,Z1447,Z1447⟩,⟨(R u57 Z2525 57),Z6753,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3545,(R Z7794 u116 116),Z3545,Z3545⟩,Z5010⟩⟩,⟨⟨⟨(R u12 Z555 12),Z5270,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1927,Z5846,Z1927,Z1927⟩,⟨(R u126 Z2816 126),(R Z6906 u70 70),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3886⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5479,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨Z2220,Z6192,Z2220,Z2220⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7143 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R u69 Z4356 69)⟩,⟨⟨(R u7 Z1149 7),(R (R Z5610 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2390 126),Z6584,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3234 u64 64),Z7532,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R u69 Z4692 69)⟩,⟨⟨(R u62 Z1510 62),Z5756,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2612 u116 116),(R Z6775 u77 77),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3663,Z5036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5044,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u126 Z1535 126),Z5766,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2623,Z6786,Z2623,Z2623⟩,Z3689⟩,⟨⟨(R u12 Z561 12),Z5278,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1971 u101 101),Z5855,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2830,(R (R Z6923 u70 70) u77 77),Z2830,Z2830⟩,(R u69 Z4068 69)⟩,⟨⟨Z952,Z5487,Z952,Z952⟩,⟨Z2233,Z6224,Z2233,Z2233⟩,⟨(R u57 Z3021 57),(R Z7173 u77 77),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R u69 Z4388 69)⟩,⟨⟨(R Z1207 u32 32),(R (R Z5615 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2402,Z6597,Z2402,Z2402⟩,⟨Z3259,Z7581,Z3259,Z3259⟩,(R u69 Z4712 69)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5120 u32 32) u96 96),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u1 Z1672 1),Z5786,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2671,Z6814,Z2671,Z2671⟩,Z3754⟩,⟨⟨Z654,Z5308,Z654,Z654⟩,⟨Z2030,Z5872,Z2030,Z2030⟩,⟨Z2884,(R Z6964 u70 70),Z2884,Z2884⟩,(R (R u69 (R Z4140 u32 32) 69) u96 96)⟩,⟨⟨(R u28 Z984 28),(R (R Z5516 u32 32) u96 96),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u12 Z2258 12),Z6308,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R u121 Z3060 121),(R Z7288 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R u69 (R Z4460 u32 32) 69) u96 96)⟩,⟨⟨(R Z1337 u92 92),(R (R Z5635 u32 32) u96 96),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2454,(R Z6695 u116 116),Z2454,Z2454⟩,⟨Z3352,(R Z7634 u85 85),Z3352,Z3352⟩,(R (R Z4953 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z405 1),(R (R Z5209 u32 32) u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1791 u3 3),Z5812,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2741,(R Z6850 u101 101),Z2741,Z2741⟩,Z3821⟩,⟨⟨(R u7 Z722 7),Z5408,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u121 Z2112 121),Z6004,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2929 u116 116),Z7038,(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R u69 Z4224 69)⟩,⟨⟨Z1041,Z5560,Z1041,Z1041⟩,⟨Z2306,Z6424,Z2306,Z2306⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7366 u77 77),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R u69 Z4568 69)⟩,⟨⟨(R Z1392 u92 92),Z5709,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2501,(R Z6728 u70 70),Z2501,Z2501⟩,⟨Z3458,Z7769,Z3458,Z3458⟩,(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R Z5240 u32 32) u96 96),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79)⟩,⟨(R (R u100 Z1870 100) u116 116),Z5831,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨(R u62 Z2789 62),(R (R Z6889 u70 70) u85 85),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3873⟩,⟨⟨Z875,Z5456,Z875,Z875⟩,⟨Z2185,(R Z6068 u70 70),Z2185,Z2185⟩,⟨(R u121 Z2958 121),Z7073,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R u69 Z4292 69)⟩,⟨⟨(R (R Z1126 u70 70) u85 85),Z5584,(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨(R u62 Z2362 62),Z6500,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R u126 Z3207 126),(R Z7499 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R u69 Z4648 69)⟩,⟨⟨Z1464,Z5737,Z1464,Z1464⟩,⟨Z2560,Z6759,Z2560,Z2560⟩,⟨Z3594,Z7826,Z3594,Z3594⟩,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5051,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u126 Z1546 126),Z5771,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2655,(R Z6791 u116 116),Z2655,Z2655⟩,Z3708⟩,⟨⟨(R u28 (R u12 Z565 12) 28),Z5289,(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5859,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2851,(R (R Z6931 u70 70) u77 77),Z2851,Z2851⟩,(R u69 Z4088 69)⟩,⟨⟨Z970,Z5499,Z970,Z970⟩,⟨Z2239,(R Z6244 u77 77),Z2239,Z2239⟩,⟨(R u57 Z3031 57),Z7199,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R u69 Z4404 69)⟩,⟨⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R Z5622 u32 32) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2413,Z6640,Z2413,Z2413⟩,⟨(R u126 Z3292 126),Z7587,(R u126 Z3292 126),(R u126 Z3292 126)⟩,(R u69 Z4728 69)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5125 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1712,Z5791,Z1712,Z1712⟩,⟨Z2679,(R Z6818 u85 85),Z2679,Z2679⟩,Z3760⟩,⟨⟨Z678,(R (R Z5327 u32 32) u96 96),Z678,Z678⟩,⟨(R Z2053 u36 36),Z5918,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2897,(R (R (R Z6976 u70 70) u85 85) u101 101),Z2897,Z2897⟩,(R u69 Z4164 69)⟩,⟨⟨Z989,(R (R Z5520 u32 32) u96 96),Z989,Z989⟩,⟨(R u100 Z2270 100),Z6324,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R Z3118 u116 116),(R Z7300 u77 77),(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R u69 Z4520 69)⟩,⟨⟨Z1341,(R (R Z5639 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2475 u64 64),(R Z6712 u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3382,(R Z7642 u85 85),Z3382,Z3382⟩,(R (R Z4966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u12 Z456 12),(R (R Z5222 u32 32) u96 96),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u100 Z1846 100),Z5817,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2766 u101 101),(R Z6857 u101 101),(R Z2766 u101 101),(R Z2766 u101 101)⟩,Z3830⟩,⟨⟨(R u12 Z771 12),Z5430,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z2136,Z6020,Z2136,Z2136⟩,⟨(R u57 Z2938 57),(R Z7054 u77 77),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R u69 Z4240 69)⟩,⟨⟨(R Z1049 u5 5),Z5565,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2318,Z6440,Z2318,Z2318⟩,⟨(R u62 Z3191 62),Z7435,(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R u69 Z4592 69)⟩,⟨⟨(R u28 Z1398 28),Z5713,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2505,Z6733,Z2505,Z2505⟩,⟨Z3505,(R Z7780 u116 116),Z3505,Z3505⟩,(R (R Z4990 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u12 Z547 12),(R (R Z5244 u32 32) u96 96),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1893 u5 5),Z5836,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u126 Z2803 126),(R Z6894 u70 70),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3877⟩,⟨⟨Z901,Z5465,Z901,Z901⟩,⟨Z2198,(R Z6092 u70 70),Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z7078,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R u69 Z4308 69)⟩,⟨⟨(R u7 Z1137 7),(R (R Z5599 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u62 Z2368 62),Z6520,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3211,(R Z7508 u85 85),Z3211,Z3211⟩,(R u69 Z4664 69)⟩,⟨⟨(R Z1495 u85 85),Z5742,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2585,Z6763,Z2585,Z2585⟩,⟨Z3620,(R (R Z7842 u101 101) u116 116),Z3620,Z3620⟩,Z5020⟩⟩⟩,⟨⟨⟨⟨Z141,Z5056,Z141,Z141⟩,⟨Z1569,Z5777,Z1569,Z1569⟩,⟨(R Z2661 u116 116),Z6802,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3719⟩,⟨⟨Z615,Z5296,Z615,Z615⟩,⟨(R u7 Z1986 7),Z5863,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2862,(R Z6939 u70 70),Z2862,Z2862⟩,(R u69 Z4104 69)⟩,⟨⟨(R u28 Z975 28),Z5507,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2243,(R Z6268 u77 77),Z2243,Z2243⟩,⟨(R u121 Z3046 121),Z7223,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 Z4420 69)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5626 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2430,(R Z6656 u101 101),Z2430,Z2430⟩,⟨(R u126 Z3304 126),(R Z7603 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4926⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5177,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u100 Z1752 100),Z5797,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2719,(R Z6826 u85 85),Z2719,Z2719⟩,Z3776⟩,⟨⟨(R (R Z702 u70 70) u77 77),(R (R Z5344 u32 32) u96 96),(R (R Z702 u70 70) u77 77),(R (R Z702 u70 70) u77 77)⟩,⟨(R u100 Z2068 100),Z5964,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2913,(R Z6983 u70 70),Z2913,Z2913⟩,(R u69 Z4180 69)⟩,⟨⟨Z1002,Z5538,Z1002,Z1002⟩,⟨(R u100 Z2276 100),Z6340,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7309 u77 77),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩,(R u69 Z4536 69)⟩,⟨⟨(R u28 Z1349 28),(R (R Z5643 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2487,(R Z6716 u70 70),Z2487,Z2487⟩,⟨Z3388,(R Z7659 u85 85),Z3388,Z3388⟩,Z4975⟩⟩,⟨⟨⟨(R (R (R Z490 u66 66) u73 73) u76 76),Z5231,(R (R (R Z490 u66 66) u73 73) u76 76),(R (R (R Z490 u66 66) u73 73) u76 76)⟩,⟨(R u100 Z1853 100),Z5821,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2772,(R Z6869 u101 101),Z2772,Z2772⟩,Z3858⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R (R Z5435 u32 32) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨Z2160,(R (R Z6040 u70 70) u77 77),Z2160,Z2160⟩,⟨(R u57 Z2943 57),(R Z7061 u77 77),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R u69 Z4256 69)⟩,⟨⟨Z1081,Z5575,Z1081,Z1081⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6464 u85 85),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨(R u126 Z3195 126),(R Z7459 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R u69 Z4612 69)⟩,⟨⟨(R u28 (R u12 Z1408 12) 28),Z5725,(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u57 Z2512 57),Z6749,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3521,(R Z7789 u116 116),Z3521,Z3521⟩,Z5007⟩⟩,⟨⟨⟨(R u28 (R u12 Z552 12) 28),Z5263,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨Z1924,Z5842,Z1924,Z1924⟩,⟨(R u126 Z2812 126),(R (R Z6899 u70 70) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3881⟩,⟨⟨(R (R Z911 u66 66) u81 81),Z5470,(R (R Z911 u66 66) u81 81),(R (R Z911 u66 66) u81 81)⟩,⟨Z2209,Z6176,Z2209,Z2209⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7090,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R u69 Z4328 69)⟩,⟨⟨(R u7 Z1145 7),(R (R Z5607 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2384 126),Z6572,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3231,Z7518,Z3231,Z3231⟩,(R u69 Z4680 69)⟩,⟨⟨Z1500,Z5752,Z1500,Z1500⟩,⟨(R Z2607 u116 116),(R (R Z6767 u77 77) u85 85),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3647,Z5032⟩⟩⟩,⟨⟨⟨⟨Z263,(R (R Z5116 u32 32) u96 96),Z263,Z263⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z5782,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2665,Z6809,Z2665,Z2665⟩,Z3737⟩,⟨⟨(R Z623 u5 5),Z5302,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u7 Z1993 7),Z5867,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z6950 u70 70),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R u69 Z4120 69)⟩,⟨⟨(R u28 Z979 28),(R (R Z5512 u32 32) u96 96),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u12 Z2249 12),(R Z6284 u77 77),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u121 Z3056 121),Z7261,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R (R u69 (R Z4440 u32 32) 69) u96 96)⟩,⟨⟨(R u121 Z1274 121),(R (R Z5631 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2450 u79 79),(R Z6672 u101 101),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3326,(R (R Z7621 u101 101) u116 116),Z3326,Z3326⟩,Z4934⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5184,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1779,Z5806,Z1779,Z1779⟩,⟨Z2731,Z6835,Z2731,Z2731⟩,Z3800⟩,⟨⟨(R u7 Z713 7),(R (R Z5349 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z2083,Z5988,Z2083,Z2083⟩,⟨(R Z2925 u116 116),(R Z7006 u70 70),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R u69 Z4196 69)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z5548,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z2291 u76 76),Z6368,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R u69 Z4552 69)⟩,⟨⟨(R Z1388 u92 92),(R (R Z5647 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2495,(R Z6720 u70 70),Z2495,Z2495⟩,⟨Z3446,(R Z7672 u85 85),Z3446,Z3446⟩,(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u12 Z499 12),(R (R Z5236 u32 32) u96 96),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5827,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u62 Z2781 62),(R Z6884 u70 70),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3862⟩,⟨⟨(R u1 Z823 1),(R (R Z5439 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2171,(R Z6048 u70 70),Z2171,Z2171⟩,⟨(R u121 Z2954 121),(R (R Z7066 u77 77) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R u69 Z4276 69)⟩,⟨⟨Z1098,Z5579,Z1098,Z1098⟩,⟨(R u62 Z2354 62),(R Z6480 u85 85),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨(R u126 Z3201 126),(R Z7484 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R u69 Z4632 69)⟩,⟨⟨Z1450,Z5731,Z1450,Z1450⟩,⟨(R u121 Z2535 121),Z6755,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,Z7795,Z3546,Z3546⟩,Z5011⟩⟩,⟨⟨⟨(R u28 (R u12 Z556 12) 28),Z5271,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨Z1928,Z5850,Z1928,Z1928⟩,⟨(R u126 Z2818 126),(R (R Z6917 u70 70) u77 77),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R u69 Z4052 69)⟩,⟨⟨(R Z938 u3 3),Z5480,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2222,Z6200,Z2222,Z2222⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7144,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R u69 Z4364 69)⟩,⟨⟨Z1182,(R (R Z5611 u32 32) u96 96),Z1182,Z1182⟩,⟨(R u126 Z2391 126),Z6588,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R Z3235 u64 64),Z7536,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R u69 Z4696 69)⟩,⟨⟨(R u62 Z1518 62),Z5759,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2613,(R Z6776 u77 77),Z2613,Z2613⟩,Z3665,Z5037⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21622 ok21622)
