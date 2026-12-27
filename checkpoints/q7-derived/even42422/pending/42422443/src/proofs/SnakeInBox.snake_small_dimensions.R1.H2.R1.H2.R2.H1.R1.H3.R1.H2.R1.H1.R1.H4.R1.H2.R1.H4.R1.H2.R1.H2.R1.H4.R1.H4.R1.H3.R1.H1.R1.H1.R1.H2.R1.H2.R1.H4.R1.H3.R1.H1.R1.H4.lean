import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s29607 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375461) (lf 57349) (lf 57349)) (node (lf 125906229469349) (lf 774711505487986718) (lf 125906229469349) (lf 125906229469349)) (node (lf 1597507) (lf 8707754990291166740488) (lf 1597507) (lf 1597507)) (lf 139104127393965)) (node (node (lf 1122313) (lf 1026927927625547800) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 806241099449761800) (lf 3288719399) (lf 3288719399)) (node (lf 1925325) (lf 7674737325460087685134) (lf 1925325) (lf 1925325)) (lf 2056371)) (node (node (lf 1220629) (lf 116561320181844) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1062947928283119636) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 107763951239216) (lf 1761367) (lf 1761367)) (lf 8523833455)) (node (node (lf 102815008792731) (lf 116561319559252) (lf 102815008792731) (lf 102815008792731)) (node (lf 68723839311925) (lf 1071965574978715718) (lf 68723839311925) (lf 68723839311925)) (lf 15906676933) (lf 3522857))) (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (node (lf 15503532199) (lf 7084360464600666636328) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172896167502018) (lf 81373255860236) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 110621361578709332299202606)) (node (node (lf 7379454317793297612932) (lf 963877533110681628) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131403519221903) (lf 1062947927477813256) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480269) (lf 96766955749396) (lf 15906480269) (lf 15906480269)) (lf 16980549813)) (node (node (lf 117110136316053) (lf 1026916381881040942) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515671) (lf 891811143516471332) (lf 1515671) (lf 1515671)) (node (lf 14362935448) (lf 114361826410556) (lf 14362935448) (lf 14362935448)) (lf 3162371)) (node (node (lf 103914386186381) (lf 131954482479200) (lf 103914386186381) (lf 103914386186381)) (node (lf 103915996946589) (lf 5239505895649074839560) (lf 103915996946589) (lf 103915996946589)) (lf 16040911015) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 1144006672785539112) (lf 11342766245) (lf 11342766245)) (node (lf 7896134315035445444742) (lf 7305793435686459179020) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1657386792661942320)) (node (node (lf 1216014783430770703) (lf 963877533244899358) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1369155862660497448) (lf 936847138179645452) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16040714383) (lf 96767358402586) (lf 16040714383) (lf 16040714383)) (lf 8523849851)) (node (node (lf 14429642887) (lf 1135014320561684532) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 1071955129416925232) (lf 8120705081) (lf 8120705081)) (node (lf 8523620383) (lf 130855172161606) (lf 8523620383) (lf 8523620383)) (lf 3244301)) (node (node (lf 1302685) (lf 1144040762276560998) (lf 1302685) (lf 1302685)) (node (lf 8523341871) (lf 7674512142180183867400) (lf 8523341871) (lf 8523341871)) (lf 131956832239784) (lf 3408193))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 97318390243469) (lf 7822284277342989189172) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512009) (lf 7231862345302922264590) (lf 13490512009) (lf 13490512009)) (lf 958563)) (node (node (lf 14027202701) (lf 954870334661230632) (lf 14027202701) (lf 14027202701)) (node (lf 1466419) (lf 936847138313863182) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 7674728330355460833316) (lf 14430150867) (lf 14430150867)) (lf 2072701)) (node (node (lf 101715094446217) (lf 107215269396544) (lf 101715094446217) (lf 101715094446217)) (node (lf 8254873627) (lf 13154803780) (lf 8254873627) (lf 8254873627)) (lf 59930162520101) (lf 3424537)) (node (node (lf 1351717) (lf 6862945485923151052828) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702584) (lf 7305703361494888349704) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906726115) (lf 3195211)))) (node (node (node (node (lf 155655) (lf 3506533) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 783720904437121064) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 811075) (lf 8781587002582412951560) (lf 811075) (lf 811075)) (lf 9298240007368015970476)) (node (node (lf 9740205143286557491204) (lf 1135014318682636312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 26941189316623) (lf 882803942382665736) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925327) (lf 114358739402766) (lf 1925327) (lf 1925327)) (lf 2007157)) (node (node (lf 46732801122323) (lf 131952939196528) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857885867424759972) (lf 806241100657721370) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134423) (lf 108863462883376) (lf 14430134423) (lf 14430134423)) (lf 17114816703)) (node (node (lf 8043618171440365453450) (lf 1135023667417153620) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11658900734477227950108) (lf 13959618640) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 15369543845) (lf 3309867))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 810740299956912168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 6493992581253686394892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9372026984762366017742)) (node (node (lf 1155085) (lf 1035935127148740636) (lf 1155085) (lf 1155085)) (node (lf 1071961176731410598) (lf 806222408020246540) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449747535) (lf 107762072190996) (lf 7449747535) (lf 7449747535)) (lf 1135041811574325428)) (node (node (lf 7822230220957885309074) (lf 1135014320159031342) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1466519) (lf 16577232932) (lf 1466519) (lf 1466519)) (node (lf 1007707) (lf 108864805060676) (lf 1007707) (lf 1007707)) (lf 3318163)) (node (node (lf 103914386137229) (lf 1035953271707844708) (lf 103914386137229) (lf 103914386137229)) (node (lf 9298023808194401697964) (lf 7674476113383164837896) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 9076870067985174806694) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 12416524453) (lf 900815594529030190) (lf 12416524453) (lf 12416524453)) (node (lf 1646665) (lf 8781532961585907662860) (lf 1646665) (lf 1646665)) (lf 1974511)) (node (node (lf 1171597) (lf 1080950779504255006) (lf 1171597) (lf 1171597)) (node (lf 106114751783081) (lf 9396215820) (lf 106114751783081) (lf 106114751783081)) (node (lf 12396716473473078771784) (lf 7674737332057157451802) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8523833435)) (node (node (lf 31337759285257) (lf 954870335869190202) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526453) (lf 12616958003) (lf 12953526453) (lf 12953526453)) (node (lf 8523538463) (lf 8781713142954398154832) (lf 8523538463) (lf 8523538463)) (lf 3162383)) (node (node (lf 1286297) (lf 1144046259834699888) (lf 1286297) (lf 1286297)) (node (lf 12953575583) (lf 7231817306008113594376) (lf 12953575583) (lf 12953575583)) (lf 131956697792680) (lf 3547567))) (node (node (node (lf 4764917767) (lf 878294296514854936) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 98415418466312) (lf 130304007577741) (lf 130304007577741)) (node (lf 1646789) (lf 8707601871202370748430) (lf 1646789) (lf 1646789)) (lf 1007699)) (node (node (lf 1712305) (lf 1035935127954047016) (lf 1712305) (lf 1712305)) (node (lf 417811) (lf 16577052686) (lf 417811) (lf 417811)) (node (lf 1744981) (lf 7674737337554715590692) (lf 1744981) (lf 1744981)) (lf 14020088513050675347516)) (node (node (lf 1515673) (lf 1080971125838446656) (lf 1515673) (lf 1515673)) (node (lf 1126004373065261234) (lf 1071964475467087940) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 59930162274341) (lf 3195163)) (node (node (lf 10773132748219717271556) (lf 783720903631814684) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953575613) (lf 8781442887394336833544) (lf 12953575613) (lf 12953575613)) (lf 1941613) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3457383) (lf 548899) (lf 548899)) (node (lf 8412526040113556504708) (lf 94569275064360) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1859779) (lf 6493893502061884063756) (lf 1859779) (lf 1859779)) (lf 62129856897071)) (node (node (lf 11342520455) (lf 107213927710748) (lf 11342520455) (lf 11342520455)) (node (lf 61026184060943) (lf 891787500996575240) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925339) (lf 130851414065166) (lf 1925339) (lf 1925339)) (lf 8121131061)) (node (node (lf 46732801187861) (lf 139651064365182) (lf 46732801187861) (lf 46732801187861)) (node (lf 516153) (lf 10335182874) (lf 516153) (lf 516153)) (node (lf 14430150857) (lf 8781587024572645507120) (lf 14430150857) (lf 14430150857)) (lf 17114833089)) (node (node (lf 33537051025429) (lf 1035945575126450262) (lf 33537051025429) (lf 33537051025429)) (node (lf 103916399665325) (lf 1062963869255565392) (lf 103916399665325) (lf 103916399665325)) (lf 1892455) (lf 3211569))) (node (node (node (lf 1089541) (lf 3539313) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 837761897721184296) (lf 26940786663433) (lf 26940786663433)) (node (lf 56630151012359) (lf 8707601870102859120652) (lf 56630151012359) (lf 56630151012359)) (lf 9372026984762097385646)) (node (node (lf 147336437276676) (lf 1144021518205829148) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071961176664227982) (lf 792710503654096908) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5302181903) (lf 108861583835156) (lf 5302181903) (lf 5302181903)) (lf 974935)) (node (node (lf 1237015) (lf 954870335466537012) (lf 1237015) (lf 1237015)) (node (lf 1368215) (lf 882803945067020336) (lf 1368215) (lf 1368215)) (node (lf 14698569883) (lf 8781587035567761784900) (lf 14698569883) (lf 14698569883)) (lf 3383707)) (node (node (lf 2080563215) (lf 125357412778084) (lf 2080563215) (lf 2080563215)) (node (lf 4362592315) (lf 6051171642093026263048) (lf 4362592315) (lf 4362592315)) (lf 16175128777) (lf 3440955))) (node (node (node (lf 11074117765) (lf 3375485) (lf 11074117765) (lf 11074117765)) (node (lf 12416524425) (lf 1135006073687605300) (lf 12416524425) (lf 12416524425)) (node (lf 44535120437257) (lf 8707800028486463782924) (lf 44535120437257) (lf 44535120437257)) (lf 1974509)) (node (node (lf 14026924169) (lf 1144021518340046878) (lf 14026924169) (lf 14026924169)) (node (lf 11879686313) (lf 806225706689396750) (lf 11879686313) (lf 11879686313)) (node (lf 16174948553) (lf 130852219371546) (lf 16174948553) (lf 16174948553)) (lf 16980599003)) (node (node (lf 1261038683667218440) (lf 1026927929907249210) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953526425) (lf 1071960077420576828) (lf 12953526425) (lf 12953526425)) (lf 6913040483) (lf 3326223)) (node (node (lf 1335331) (lf 774704908015468568) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 6936714436824497684488) (lf 17114325179) (lf 17114325179)) (lf 8255283307) (lf 3293509))) (node (node (node (lf 11208302727) (lf 878300893584719896) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884109) (lf 630578718045208584) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399305) (lf 96766553096206) (lf 14027399305) (lf 14027399305)) (lf 2023669)) (node (node (lf 5570207763) (lf 1135014319756378152) (lf 5570207763) (lf 5570207763)) (node (lf 1466515) (lf 806234503185203220) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 8707800041680603316260) (lf 14295916741) (lf 14295916741)) (lf 16980599021)) (node (node (lf 32437539397651) (lf 963880284506996808) (lf 32437539397651) (lf 32437539397651)) (node (lf 1548349) (lf 936857582130823238) (lf 1548349) (lf 1548349)) (lf 13134604253569890156580) (lf 3195173)) (node (node (lf 10773348927599102173188) (lf 1026915283510263836) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 12953559225) (lf 8781496930589865377800) (lf 12953559225) (lf 12953559225)) (lf 1639378441600868458) (lf 3391829)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 6862972514117985091624) (lf 6912548903) (lf 6912548903)) (node (lf 11953940559313576148996) (lf 8707502790911056789516) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 110621361578709332567834702)) (node (node (lf 92919001325701) (lf 878307490923020316) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026049777679) (lf 9127223304) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906513101) (lf 84672327663636) (lf 15906513101) (lf 15906513101)) (lf 7852564565)) (node (node (lf 83418980840616371454885892) (lf 900815592314437678) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93696104730989123072213014) (lf 806241101328810020) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14363033800) (lf 7305793462074738245692) (lf 14363033800) (lf 14363033800)) (lf 139654890127552)) (node (node (lf 10537361557) (lf 1144031966183538774) (lf 10537361557) (lf 10537361557)) (node (lf 106115557138605) (lf 15839158380) (lf 106115557138605) (lf 106115557138605)) (lf 13208400238163494748198) (lf 3391797))) (node (node (node (lf 4630585349) (lf 3506547) (lf 4630585349) (lf 4630585349)) (node (lf 31339370061833) (lf 9298023796645367906344) (lf 31339370061833) (lf 31339370061833)) (node (lf 98531217821732469624815622) (lf 8707655913298387664908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129856716849)) (node (node (lf 7527046286980775231620) (lf 878304192522305566) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 846775145632071692) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027448519) (lf 130851816718356) (lf 14027448519) (lf 14027448519)) (lf 206716307161204)) (node (node (lf 5838659603) (lf 1035935128759353396) (lf 5838659603) (lf 5838659603)) (node (lf 3825639449) (lf 12013928496) (lf 3825639449) (lf 3825639449)) (node (lf 8523620443) (lf 114362497499206) (lf 8523620443) (lf 8523620443)) (lf 3293449)) (node (node (lf 12819095707) (lf 1144039662764933220) (lf 12819095707) (lf 12819095707)) (node (lf 4228341807) (lf 78074452492296) (lf 4228341807) (lf 4228341807)) (lf 16175112361) (lf 3195197))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (node (lf 163834346455074) (lf 1080973873275338824) (lf 163834346455074) (lf 163834346455074)) (node (lf 110514274869385) (lf 8781713105571002810380) (lf 110514274869385) (lf 110514274869385)) (lf 1974481)) (node (node (lf 11879424137) (lf 878300894658461736) (lf 11879424137) (lf 11879424137)) (node (lf 12953460905) (lf 882803942785318926) (lf 12953460905) (lf 12953460905)) (node (lf 5704933395) (lf 96768029491236) (lf 5704933395) (lf 5704933395)) (lf 17114816699)) (node (node (lf 10268893321) (lf 1135014320964337722) (lf 10268893321) (lf 10268893321)) (node (lf 4228358203) (lf 1112497972765573188) (lf 4228358203) (lf 4228358203)) (lf 15504007331) (lf 3195157)) (node (node (lf 11208532131) (lf 810731503863889944) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 90169080578056) (lf 1581121) (lf 1581121)) (lf 909419) (lf 3227975))) (node (node (node (lf 13355835527) (lf 954870333587488792) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877965025420) (lf 806225706286743560) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1486246157188972610) (lf 7674728318260832927758) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 2007219)) (node (node (lf 14161191059) (lf 107214464712756) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025198314593337364) (lf 936847138716516372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295802005) (lf 8781713118765142343716) (lf 14295802005) (lf 14295802005)) (lf 16980484285)) (node (node (lf 50031738707987) (lf 1080973874818842696) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064504349) (lf 13288529990) (lf 33539064504349) (lf 33539064504349)) (lf 15369789605) (lf 3375401)) (node (node (lf 125906229436579) (lf 6641611578635998052380) (lf 125906229436579) (lf 125906229436579)) (node (lf 1581245) (lf 8707745983091911983112) (lf 1581245) (lf 1581245)) (lf 132507057823917) (lf 3162463))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 6641584558137745408030) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 8781541966586139164680) (lf 565315) (lf 565315)) (lf 9298240007368016167116)) (node (node (lf 40134925950983) (lf 1035935126880305176) (lf 40134925950983) (lf 40134925950983)) (node (lf 4228259887) (lf 792708309194244104) (lf 4228259887) (lf 4228259887)) (node (lf 1679499) (lf 108861181181966) (lf 1679499) (lf 1679499)) (lf 1859763)) (node (node (lf 15944596496403) (lf 125355869429860) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996881045) (lf 1062930883906732052) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839151175) (lf 8707746005082144538672) (lf 5839151175) (lf 5839151175)) (lf 8523735103)) (node (node (lf 6862900449933387776138) (lf 1026937276360065108) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723839311901) (lf 1071965570952183878) (lf 68723839311901) (lf 68723839311901)) (lf 15906676901) (lf 3162411))) (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 7379508369780556333096) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 7231817308207136849932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507192058031)) (node (node (lf 1155211) (lf 107212853477404) (lf 1155211) (lf 1155211)) (node (lf 131403384938639) (lf 1112518859460280328) (lf 131403384938639) (lf 131403384938639)) (node (lf 1695823) (lf 7231970434992514236436) (lf 1695823) (lf 1695823)) (lf 16443547861)) (node (node (lf 117110136348821) (lf 1035935128356700206) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023609) (lf 936847139790258212) (lf 2023609) (lf 2023609)) (node (lf 14228717720) (lf 129754989428796) (lf 14228717720) (lf 14228717720)) (lf 3195139)) (node (node (lf 10537312397) (lf 13087211616) (lf 10537312397) (lf 10537312397)) (node (lf 139100905971885) (lf 6493884492663606050824) (lf 139100905971885) (lf 139100905971885)) (lf 15503777959) (lf 3408183))) (node (node (node (lf 4630683653) (lf 3424633) (lf 4630683653) (lf 4630683653)) (node (lf 11879653543) (lf 9372080988917983051816) (lf 11879653543) (lf 11879653543)) (node (lf 8486430125394151096454) (lf 7674728317161321299980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175194349)) (node (node (lf 11745353871) (lf 107212987695134) (lf 11745353871) (lf 11745353871)) (node (lf 1369155863667154990) (lf 1112503466565697548) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1712209) (lf 103364428267546) (lf 1712209) (lf 1712209)) (lf 8389615723)) (node (node (lf 7895918115861830975622) (lf 1144021519816441908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 882808893070671932) (lf 3825541145) (lf 3825541145)) (node (lf 8523571287) (lf 8781713137456840015942) (lf 8523571287) (lf 8523571287)) (lf 3260685)) (node (node (lf 12953313437) (lf 131950724448368) (lf 12953313437) (lf 12953313437)) (node (lf 8523341855) (lf 81372987424776) (lf 8523341855) (lf 8523341855)) (lf 1080990369708572840) (lf 3440961))) (node (node (node (lf 4764803079) (lf 3473791) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577765) (lf 8412580087702768582708) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 7305649321597894688782) (lf 13490512009) (lf 13490512009)) (lf 958515)) (node (node (lf 1450121) (lf 963877533915988008) (lf 1450121) (lf 1450121)) (node (lf 434227) (lf 9529876494) (lf 434227) (lf 434227)) (node (lf 14698586323) (lf 107763145932836) (lf 14698586323) (lf 14698586323)) (lf 68727732019261)) (node (node (lf 10268876937) (lf 1026926277485690944) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124558541550665754) (lf 13154312260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 55531981545509) (lf 3473689)) (node (node (lf 29139809902627) (lf 7084306414808068325404) (lf 29139809902627) (lf 29139809902627)) (node (lf 1441187619047702576) (lf 7674638242969750470664) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 16846266603) (lf 3293515)))) (node (node (node (node (lf 286727) (lf 3359079) (lf 286727) (lf 286727)) (node (lf 8412526040113757855906) (lf 810742502201393192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1614019) (lf 129751499767816) (lf 1614019) (lf 1614019)) (lf 9298240007367613317292)) (node (node (lf 9740205152082650513412) (lf 1144021517937393688) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026184060967) (lf 1112496869227397128) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695883) (lf 8707800029585975410702) (lf 1695883) (lf 1695883)) (lf 8389599349)) (node (node (lf 29139004497941) (lf 131954482970736) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 882803943590625306) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430036119) (lf 8781541988576371720240) (lf 14430036119) (lf 14430036119)) (lf 17114718399)) (node (node (lf 8043618172539877081226) (lf 117660831187030) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11658900736126696718364) (lf 16577593424) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 130307497435301) (lf 3326251))) (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 9297969753449839362088) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 7231862344203410636812) (lf 1630279) (lf 1630279)) (lf 9372026984762366017710)) (node (node (lf 147336437276676) (lf 1080971123422527516) (lf 147336437276676) (lf 147336437276676)) (node (lf 1071953480082833550) (lf 806225706555179020) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465167) (lf 8707745989688981749780) (lf 5436465167) (lf 5436465167)) (lf 991351)) (node (node (lf 7822230218758660702340) (lf 878304193998700596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564839) (lf 1062947929356861476) (lf 1564839) (lf 1564839)) (node (lf 745499) (lf 8707755023276515573828) (lf 745499) (lf 745499)) (lf 3326211)) (node (node (lf 846763051944411276) (lf 1080989264223535204) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808194401697948) (lf 76974940848136) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16175128805) (lf 3522871))) (node (node (node (lf 11074084997) (lf 3539321) (lf 11074084997) (lf 11074084997)) (node (lf 11342749833) (lf 837768498280611892) (lf 11342749833) (lf 11342749833)) (node (lf 44535120453701) (lf 7674737324360576057356) (lf 44535120453701) (lf 44535120453701)) (lf 16175194321)) (node (node (lf 11879440525) (lf 1080971123556745246) (lf 11879440525) (lf 11879440525)) (node (lf 11879702697) (lf 16577036300) (lf 11879702697) (lf 11879702697)) (node (lf 1513262256791076936) (lf 108861986488346) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8523833403)) (node (node (lf 1261021641035644936) (lf 963877535123947578) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12416622761) (lf 12617932860) (lf 12416622761) (lf 12416622761)) (node (lf 12913288357932333449294) (lf 130857722298476) (lf 12913288357932333449294) (lf 12913288357932333449294)) (lf 3211535)) (node (node (lf 1581213) (lf 138551552344184) (lf 1581213) (lf 1581213)) (node (lf 17114341567) (lf 84671522357256) (lf 17114341567) (lf 17114341567)) (lf 1925227) (lf 3178821))) (node (node (node (lf 4765048839) (lf 107213927677976) (lf 4765048839) (lf 4765048839)) (node (lf 103915460010125) (lf 98416223772692) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 8781388847497343172622) (lf 13490495625) (lf 13490495625)) (lf 1007667)) (node (node (lf 936845489046913160) (lf 1080971124227833896) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 1482931) (lf 1062947927880466446) (lf 1482931) (lf 1482931)) (node (lf 46734814781461) (lf 108862657576996) (lf 46734814781461) (lf 46734814781461)) (lf 1711436586065756220)) (node (node (lf 12416393353) (lf 107215269593152) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150620029082) (lf 1112519962998456388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 64328208785445) (lf 3277083)) (node (node (lf 10773348927599102173218) (lf 810742501396086812) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12953575613) (lf 7231970428395444469768) (lf 12953575613) (lf 12953575613)) (lf 62129722712165) (lf 3244369)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412526040113757855876) (lf 1080958479844114472) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1613893) (lf 7231763265011608305676) (lf 1613893) (lf 1613893)) (lf 69826572574767)) (node (node (lf 13490004103) (lf 878297595318222876) (lf 13490004103) (lf 13490004103)) (node (lf 3154436111) (lf 936823494652878856) (lf 3154436111) (lf 3154436111)) (node (lf 1925259) (lf 8781713106670514438158) (lf 1925259) (lf 1925259)) (lf 8389566565)) (node (node (lf 83417800140907063963435012) (lf 878300895061114926) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 466967) (lf 12013748250) (lf 466967) (lf 466967)) (node (lf 14430150809) (lf 129754184122416) (lf 14430150809) (lf 14430150809)) (lf 17114734785)) (node (node (lf 33537051025421) (lf 1080981571400237142) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399599773) (lf 1112518864292118608) (lf 103916399599773) (lf 103916399599773)) (lf 61029808365639) (lf 3244337))) (node (node (node (lf 872488965) (lf 3359091) (lf 872488965) (lf 872488965)) (node (lf 31339370061861) (lf 9297996775047603634216) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217821735768226848834) (lf 7231916387398939181068) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1974385)) (node (node (lf 10537246853) (lf 107213927727134) (lf 10537246853) (lf 10537246853)) (node (lf 1450033) (lf 806241099718197260) (lf 1450033) (lf 1450033)) (node (lf 909391) (lf 114359142055956) (lf 909391) (lf 909391)) (lf 2089207)) (node (node (lf 1677910035) (lf 107214464090164) (lf 1677910035) (lf 1677910035)) (node (lf 2023575) (lf 1112496871911751728) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 129755526299716) (lf 16846119067) (lf 16846119067)) (lf 3178761)) (node (node (lf 4228112399) (lf 1135032459752079460) (lf 4228112399) (lf 4228112399)) (node (lf 4362592303) (lf 6493893499862860808200) (lf 4362592303) (lf 4362592303)) (lf 16175128745) (lf 3506491))) (node (node (node (lf 13221601413) (lf 3391869) (lf 13221601413) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 864793394579767354) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1477224663142154248) (lf 8781587004781436207116) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16175177937)) (node (node (lf 1450127) (lf 107213927809064) (lf 1450127) (lf 1450127)) (node (lf 132503030833321) (lf 806234502782550030) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080978823360118984) (lf 7231916400593078714404) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16980598971)) (node (node (lf 1261038683667202056) (lf 1035935129162006586) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12416524441) (lf 891820483057057843) (lf 12416524441) (lf 12416524441)) (lf 7181475939) (lf 3358995)) (node (node (lf 303139) (lf 7084252369413516525592) (lf 303139) (lf 303139)) (node (lf 12819226783) (lf 7231862342004387381256) (lf 12819226783) (lf 12819226783)) (lf 893035) (lf 3342661))) (node (node (node (lf 13355786375) (lf 878304192119652376) (lf 13355786375) (lf 13355786375)) (node (lf 846773498580074636) (lf 806221308240166920) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1646729) (lf 8707655914397899292686) (lf 1646729) (lf 1646729)) (lf 2056437)) (node (node (lf 82814444134824463330082835) (lf 1144021519011135528) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 806241100255068180) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 8781587017975575740452) (lf 14295916693) (lf 14295916693)) (lf 16980598973)) (node (node (lf 50031738724379) (lf 109964249792584) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738222026805) (lf 1112503470458011718) (lf 35738222026805) (lf 35738222026805)) (lf 13134604257418382180388) (lf 3227941)) (node (node (lf 95119098552483) (lf 1080958479038808092) (lf 95119098552483) (lf 95119098552483)) (node (lf 12953559225) (lf 7305793433487435923464) (lf 12953559225) (lf 12953559225)) (lf 1639378441399517284) (lf 3473749)))) (node (node (node (node (lf 1335429) (lf 3244397) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 7084333443002902364200) (lf 6912598055) (lf 6912598055)) (node (lf 97926681115941660810297348) (lf 8781289767206029213708) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 110621361578709332567834670)) (node (node (lf 11342651529) (lf 900805696709787676) (lf 11342651529) (lf 11342651529)) (node (lf 61027123585039) (lf 12013600776) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027432077) (lf 7674584206371291693076) (lf 14027432077) (lf 14027432077)) (lf 7852433461)) (node (node (lf 83418980840616371656237060) (lf 900827139535339566) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1515699) (lf 846775147242684452) (lf 1515699) (lf 1515699)) (node (lf 117661972889752) (lf 107764756545596) (lf 117661972889752) (lf 117661972889752)) (lf 17047716032)) (node (node (lf 10537361549) (lf 125353654517856) (lf 10537361549) (lf 10537361549)) (node (lf 139101174472885) (lf 15972810803) (lf 139101174472885) (lf 139101174472885)) (lf 16040911075) (lf 3424565))) (node (node (node (lf 1409392645) (lf 3539315) (lf 1409392645) (lf 1409392645)) (node (lf 10920724719606218145828) (lf 9371810772940340330536) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98531217821735768159698950) (lf 8781442889593360089100) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 62129722499121)) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 62126769446953) (lf 882803942651101196) (lf 62126769446953) (lf 62126769446953)) (node (lf 16040730831) (lf 6936714446720102334490) (lf 16040730831) (lf 16040730831)) (lf 1693419988264583224)) (node (node (lf 14429659287) (lf 1080962874132160564) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 11812134960) (lf 8120639541) (lf 8120639541)) (node (lf 6510305311) (lf 8707800060372300988486) (lf 6510305311) (lf 6510305311)) (lf 3326217)) (node (node (lf 10671546511) (lf 1080990367493259366) (lf 10671546511) (lf 10671546511)) (node (lf 4228341791) (lf 8707502788712033533960) (lf 4228341791) (lf 4228341791)) (lf 15369576617) (lf 3309885))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 163834346553390) (lf 126455380901990) (lf 163834346553390) (lf 163834346553390)) (node (lf 14027399367) (lf 81373390077966) (lf 14027399367) (lf 14027399367)) (lf 1974449)) (node (node (lf 14026907785) (lf 878304193193394216) (lf 14026907785) (lf 14026907785)) (node (lf 16174686377) (lf 1112496869630050318) (lf 16174686377) (lf 16174686377)) (node (lf 6107619411) (lf 8707655926492527198244) (lf 6107619411) (lf 6107619411)) (lf 16846250171)) (node (node (lf 10268876937) (lf 1144021520219095098) (lf 10268876937) (lf 10268876937)) (node (lf 4094124059) (lf 936856486645727300) (lf 4094124059) (lf 4094124059)) (lf 8634112179769926238370) (lf 3227925)) (node (node (lf 15235063971) (lf 7822284261949826400280) (lf 15235063971) (lf 15235063971)) (node (lf 35738356260913) (lf 8707601867903835865096) (lf 35738356260913) (lf 35738356260913)) (lf 876643) (lf 3342663))) (node (node (node (lf 13355901063) (lf 963877532842246168) (lf 13355901063) (lf 13355901063)) (node (lf 1062952877763625100) (lf 806229004821676040) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695949) (lf 107761669537806) (lf 1695949) (lf 1695949)) (lf 2056439)) (node (node (lf 10403111059) (lf 107214867365946) (lf 10403111059) (lf 10403111059)) (node (lf 93091568007182266614972436) (lf 936830094340128788) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443416725) (lf 103365904662576) (lf 16443416725) (lf 16443416725)) (lf 139104664527037)) (node (node (lf 10404368998033204142098) (lf 109964249989192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860085) (lf 16577511494) (lf 68723570860085) (lf 68723570860085)) (lf 130307497681061) (lf 3408169)) (node (node (lf 99517413531813) (lf 6862972507520915324956) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953526449) (lf 8781532959386884407304) (lf 12953526449) (lf 12953526449)) (lf 139104396091565) (lf 3318163))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 9297915704756752678942) (lf 125906229502117) (lf 125906229502117)) (node (lf 581699) (lf 114358336749576) (lf 581699) (lf 581699)) (lf 9298240007368016167084)) (node (node (lf 40134926082057) (lf 1080971123154092056) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719375) (lf 846775145363636232) (lf 3288719375) (lf 3288719375)) (node (lf 1695939) (lf 8707754993589701623822) (lf 1695939) (lf 1695939)) (lf 1728691)) (node (node (lf 29138736029715) (lf 125357413204068) (lf 29138736029715) (lf 29138736029715)) (node (lf 134702859460773) (lf 1071955127537877012) (lf 134702859460773) (lf 134702859460773)) (node (lf 5839052823) (lf 8781532981377116962864) (lf 5839052823) (lf 5839052823)) (lf 14093884496544902529086)) (node (node (lf 8043492070650799079562) (lf 1080980471888609364) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 13959299123) (lf 68723570810909) (lf 68723570810909)) (lf 16443547845) (lf 3195179))) (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 810740298346299432) (lf 11745419399) (lf 11745419399)) (node (lf 8412634141899923931268) (lf 7305604284502109274124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 140203907735727)) (node (node (lf 1171595) (lf 1026906486276390940) (lf 1171595) (lf 1171595)) (node (lf 131404458745999) (lf 1071955126732570632) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465223) (lf 103364025614356) (lf 5436465223) (lf 5436465223)) (lf 16443547829)) (node (node (lf 6641530511650192507012) (lf 1080971124630487086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564851) (lf 11006271524) (lf 1564851) (lf 1564851)) (node (lf 1794139) (lf 130854501072956) (lf 1794139) (lf 1794139)) (lf 3227907)) (node (node (lf 12684861589) (lf 138551552344160) (lf 12684861589) (lf 12684861589)) (node (lf 139100905971869) (lf 7231754255613330292744) (lf 139100905971869) (lf 139100905971869)) (lf 131407143526599) (lf 3424567))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 11342766217) (lf 810743601981456430) (lf 11342766217) (lf 11342766217)) (node (lf 8486466154191170060422) (lf 107761535320076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175194349)) (node (node (lf 7600842271574514024582) (lf 1026907585788018718) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1369155863667154984) (lf 9395658764) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 53331750412361) (lf 7674728324857902694426) (lf 53331750412361) (lf 53331750412361)) (lf 8389615707)) (node (node (lf 1253401) (lf 878307492936286266) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 1112496872717058108) (lf 8120639529) (lf 8120639529)) (node (lf 6107619359) (lf 129756331606096) (lf 6107619359) (lf 6107619359)) (lf 3293453)) (node (node (lf 1302681) (lf 131954482544752) (lf 1302681) (lf 1302681)) (node (lf 12953575611) (lf 8707529810309797806088) (lf 12953575611) (lf 12953575611)) (lf 126459139653800) (lf 3506497))) (node (node (node (lf 1543626759) (lf 878287699444989976) (lf 1543626759) (lf 1543626759)) (node (lf 103915728511117) (lf 1035926878395613236) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 7674584203072756809742) (lf 14027399365) (lf 14027399365)) (lf 974931)) (node (node (lf 1712265) (lf 1026913083346157608) (lf 1712265) (lf 1712265)) (node (lf 483379) (lf 12013649934) (lf 483379) (lf 483379)) (node (lf 14698602707) (lf 8707745998485074772004) (lf 14698602707) (lf 14698602707)) (lf 68727329366077)) (node (node (lf 12416393365) (lf 1026927930309902400) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 16577495108) (lf 105016045559963) (lf 105016045559963)) (lf 64328745918533) (lf 3490073)) (node (node (lf 55528088969251) (lf 756690507358601244) (lf 55528088969251) (lf 55528088969251)) (node (lf 1441187619047669808) (lf 96766150443016) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16040943843) (lf 3342667)))) (node (node (node (node (lf 548871) (lf 3408231) (lf 548871) (lf 548871)) (node (lf 8412490009117514285188) (lf 837764099965665320) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 130851011411976) (lf 1630403) (lf 1630403)) (lf 1957999)) (node (node (lf 9740205152083657170950) (lf 878288799225069596) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34637904994319) (lf 891787497708085256) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794243) (lf 8781587005880947834894) (lf 1794243) (lf 1794243)) (lf 8121131109)) (node (node (lf 46731190542357) (lf 13087637624) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 891811142845382682) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118211661586583) (lf 114361021104176) (lf 118211661586583) (lf 118211661586583)) (lf 1148555360443678910)) (node (node (lf 1286173) (lf 1026938372113596502) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 1062963868517138483) (lf 106115557187765) (lf 106115557187765)) (lf 134705543946405) (lf 3440943))) (node (node (node (lf 1597603) (lf 3457393) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 9371756729744811786280) (lf 26940786663461) (lf 26940786663461)) (node (lf 56630151028807) (lf 7674584201973245181964) (lf 56630151028807) (lf 56630151028807)) (lf 8855513644349823500462)) (node (node (lf 17985282052) (lf 107212853674012) (lf 17985282052) (lf 17985282052)) (node (lf 1071961176731410574) (lf 806229005090111500) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 647239) (lf 8781532965983954173972) (lf 647239) (lf 647239)) (lf 1040503)) (node (node (lf 7822230220957683957892) (lf 878307492533633076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564823) (lf 1071955128611618852) (lf 1564823) (lf 1564823)) (node (lf 6107586587) (lf 8781541999571487998020) (lf 6107586587) (lf 6107586587)) (lf 3514795)) (node (node (lf 1302559) (lf 1080989267981631588) (lf 1302559) (lf 1302559)) (node (lf 9298010295745849426076) (lf 8707493781512778776584) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 15504023753) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 12416589993) (lf 864790096044884020) (lf 12416589993) (lf 12416589993)) (node (lf 40136939708425) (lf 108861046964236) (lf 40136939708425) (lf 40136939708425)) (lf 16175194289)) (node (node (lf 1171593) (lf 107212987891742) (lf 1171593) (lf 1171593)) (node (lf 12953460911) (lf 1062947927746248716) (lf 12953460911) (lf 12953460911)) (node (lf 1513271052884099144) (lf 114359544709146) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 17114833147)) (node (node (lf 1261038683667218452) (lf 107214866743354) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12416622745) (lf 12617441340) (lf 12416622745) (lf 12416622745)) (lf 12913288354633530064926) (lf 3244303)) (node (node (lf 1581209) (lf 139651063988344) (lf 1581209) (lf 1581209)) (node (lf 12819325103) (lf 8781343808202534502408) (lf 12819325103) (lf 12819325103)) (lf 7449976939) (lf 3195205))) (node (node (node (lf 9597689991) (lf 783709907374686232) (lf 9597689991) (lf 9597689991)) (node (lf 130304812884133) (lf 98417297514532) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 7231916388498450808846) (lf 13490495625) (lf 13490495625)) (lf 679987)) (node (node (lf 1204243) (lf 92367030345768) (lf 1204243) (lf 1204243)) (node (lf 1532083) (lf 1071955127135223822) (lf 1532083) (lf 1532083)) (node (lf 64327135043605) (lf 8707755005684329529380) (lf 64327135043605) (lf 64327135043605)) (lf 1711436586065690684)) (node (node (lf 17044376608787) (lf 1135014321366990912) (lf 17044376608787) (lf 17044376608787)) (node (lf 1126003273486450842) (lf 936857579513495603) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13134604257418382426180) (lf 3490077)) (node (node (lf 10773348921001831055364) (lf 837764099160358940) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12953575601) (lf 7305757404690416893960) (lf 12953575601) (lf 12953575601)) (lf 68727060930661) (lf 3293521)))) (node (node (node (node (lf 1106053) (lf 3539303) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1144008874627416104) (lf 1368103) (lf 1368103)) (node (lf 55531042054213) (lf 7674485122781442850828) (lf 55531042054213) (lf 55531042054213)) (lf 61030076833839)) (node (node (lf 92919001325703) (lf 878300893853155356) (lf 92919001325703) (lf 92919001325703)) (node (lf 4228243471) (lf 936847137911209992) (lf 4228243471) (lf 4228243471)) (node (lf 8634058124478226382986) (lf 7231817312605183361044) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8389566549)) (node (node (lf 83418980840616371656237074) (lf 878304193596047406) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516135) (lf 16577151002) (lf 516135) (lf 516135)) (node (lf 14430052505) (lf 130853695766576) (lf 14430052505) (lf 14430052505)) (lf 16980517057)) (node (node (lf 33537050976269) (lf 117660831383638) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100906021037) (lf 1071971072536854608) (lf 139100906021037) (lf 139100906021037)) (lf 61029808136231) (lf 3309873))) (node (node (node (lf 1409359877) (lf 3391859) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 9371783751342576058408) (lf 26940786647049) (lf 26940786647049)) (node (lf 98530627489893313900199942) (lf 7674638245168773726220) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 62129856946257)) (node (node (lf 11610988677) (lf 878297595452440606) (lf 11610988677) (lf 11610988677)) (node (lf 35737416622121) (lf 792710508217499660) (lf 35737416622121) (lf 35737416622121)) (node (lf 647183) (lf 8707800032884510294036) (lf 647183) (lf 647183)) (lf 2023655)) (node (node (lf 2080579607) (lf 1026919680415924276) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 891811144321777712) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 137453652033690) (lf 130855037943876) (lf 137453652033690) (lf 137453652033690)) (lf 3211529)) (node (node (lf 10671579287) (lf 1135032463510175844) (lf 10671579287) (lf 10671579287)) (node (lf 4362592287) (lf 7231763262812585050120) (lf 4362592287) (lf 4362592287)) (lf 15503794345) (lf 3522875))) (node (node (node (lf 11074183301) (lf 3416479) (lf 11074183301) (lf 11074183301)) (node (lf 3959808035) (lf 1135009372222488634) (lf 3959808035) (lf 3959808035)) (node (lf 13490512069) (lf 129751768203276) (lf 13490512069) (lf 13490512069)) (lf 16175177905)) (node (node (lf 1712271) (lf 783718703467708456) (lf 1712271) (lf 1712271)) (node (lf 12953460909) (lf 806241099852414990) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 7305703376888051138596) (lf 5839167571) (lf 5839167571)) (lf 17114816747)) (node (node (lf 10268893333) (lf 1080971125435793466) (lf 10268893333) (lf 10268893333)) (node (lf 864792845361676440) (lf 891820490371940420) (lf 864792845361676440) (lf 864792845361676440)) (lf 6778806307) (lf 3391763)) (node (node (lf 319523) (lf 1080958478770372632) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 7305649318299359805448) (lf 17114325167) (lf 17114325167)) (lf 7449960547) (lf 3162439))) (node (node (node (lf 10134610055) (lf 878307490654584856) (lf 10134610055) (lf 10134610055)) (node (lf 1062952877965025444) (lf 630578722608611336) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 876623) (lf 7231970431693979353102) (lf 876623) (lf 876623)) (lf 2007267)) (node (node (lf 10134659219) (lf 95669055479854) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 882803943187972116) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 129753378816036) (lf 117112149942421) (lf 117112149942421)) (lf 16980549869)) (node (node (lf 50029859659795) (lf 1026930679290298440) (lf 50029859659795) (lf 50029859659795)) (node (lf 35738222026781) (lf 13288128563) (lf 35738222026781) (lf 35738222026781)) (lf 15906676963) (lf 3309861)) (node (node (lf 99517145063587) (lf 94568469954588) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953559217) (lf 7674728314962298044424) (lf 12953559217) (lf 12953559217)) (lf 1639378441600868452) (lf 3490133)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 9297942731852075089960) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910645915652) (lf 6493920523659648335884) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 110620845065368920025317422)) (node (node (lf 13490135177) (lf 900827138327379996) (lf 13490135177) (lf 13490135177)) (node (lf 91277957943850287122137102) (lf 9127780360) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15906480325) (lf 90169885884436) (lf 15906480325) (lf 15906480325)) (lf 16980549861)) (node (node (lf 99516339658901) (lf 954870335063883822) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564857) (lf 882795691481915428) (lf 1564857) (lf 1564857)) (node (lf 14363033752) (lf 8781532987974186729532) (lf 14363033752) (lf 14363033752)) (lf 17047617728)) (node (node (lf 12684861595) (lf 125357412614240) (lf 12684861595) (lf 12684861595)) (node (lf 106115557073053) (lf 15973376110) (lf 106115557073053) (lf 106115557073053)) (lf 15504007367) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 10920724715757726105608) (lf 1134999473396383784) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 127008023060679) (lf 7231970430594467725324) (lf 127008023060679) (lf 127008023060679)) (lf 1657386792662171728)) (node (node (lf 1216014782356905990) (lf 900827138461597726) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1369129474381430824) (lf 1112496869495832588) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16040714439) (lf 7674584209669826576410) (lf 16040714439) (lf 16040714439)) (lf 206716307161144)) (node (node (lf 14429642899) (lf 1080971125033140276) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 16577331248) (lf 4362543145) (lf 4362543145)) (node (lf 8523620439) (lf 8781587036667273412678) (lf 8523620439) (lf 8523620439)) (lf 3178765)) (node (node (lf 12819095695) (lf 126456924405862) (lf 12819095695) (lf 12819095695)) (node (lf 8523341883) (lf 8781289765007005958152) (lf 8523341883) (lf 8523341883)) (lf 16174882985) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 163834346553378) (lf 900815589428756526) (lf 163834346553378) (lf 163834346553378)) (node (lf 14027399367) (lf 84671925010446) (lf 14027399367) (lf 14027399367)) (lf 16174948529)) (node (node (lf 1450125) (lf 864783491928686632) (lf 1450125) (lf 1450125)) (node (lf 16174817457) (lf 891811142040076302) (lf 16174817457) (lf 16174817457)) (node (lf 5839151123) (lf 103365099356196) (lf 5839151123) (lf 5839151123)) (lf 16846119099)) (node (node (lf 12416393365) (lf 900827140743299136) (lf 12416393365) (lf 12416393365)) (node (lf 8254890043) (lf 1112503470323793988) (lf 8254890043) (lf 8254890043)) (lf 1876069) (lf 3375385)) (node (node (lf 15235080355) (lf 774711505353768988) (lf 15235080355) (lf 15235080355)) (node (lf 35738222010417) (lf 8781388844198808289288) (lf 35738222010417) (lf 35738222010417)) (lf 1007723) (lf 3375433))) (node (node (node (lf 13356032135) (lf 107212585041944) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488437388) (lf 806234502379896840) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679555) (lf 8707745986390446866446) (lf 1679555) (lf 1679555)) (lf 2056419)) (node (node (lf 14161207443) (lf 107215270019136) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 12013699092) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470204565) (lf 7305793455477668479024) (lf 134704470204565) (lf 134704470204565)) (lf 1139548161054703804)) (node (node (lf 10404369013426366930962) (lf 1135017070347386952) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570860061) (lf 1062958375723958342) (lf 68723570860061) (lf 68723570860061)) (lf 125909316706469) (lf 3424553)) (node (node (lf 95119098552453) (lf 7084360458003596869660) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581241) (lf 7674737322161552801800) (lf 1581241) (lf 1581241)) (lf 139104127590573) (lf 3490145))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 1080958479173025822) (lf 125906229436549) (lf 125906229436549)) (node (lf 680003) (lf 8707800026287440527368) (lf 680003) (lf 680003)) (lf 8855504637150434525356)) (node (node (lf 9740061028098481635332) (lf 107212585238552) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449485359) (lf 882780298319126536) (lf 7449485359) (lf 7449485359)) (node (lf 1794255) (lf 8781541969884674048014) (lf 1794255) (lf 1794255)) (lf 9224480056518695862450)) (node (node (lf 46730922074131) (lf 126456924831846) (lf 46730922074131) (lf 46730922074131)) (node (lf 6936804533563976614036) (lf 806234503587856410) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134471) (lf 7674737344151785357360) (lf 14430134471) (lf 14430134471)) (lf 17114816751)) (node (node (lf 8043618172539944263818) (lf 116561319755860) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11658630518499585720348) (lf 13960110160) (lf 11658630518499585720348) (lf 11658630518499585720348)) (lf 16443547813) (lf 3244331))) (node (node (node (lf 1204363) (lf 3309935) (lf 1204363) (lf 1204363)) (node (lf 15503581351) (lf 8855247895680004816936) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 84671790792716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 140203773452463)) (node (node (lf 1269899) (lf 1026927927893983260) (lf 1269899) (lf 1269899)) (node (lf 855780697969049742) (lf 1112519958971924488) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 663631) (lf 7674728321559367811092) (lf 663631) (lf 663631)) (lf 16443416757)) (node (node (lf 7822122132367603810436) (lf 107214061633582) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466535) (lf 12013830180) (lf 1466535) (lf 1466535)) (node (lf 745555) (lf 7674737355146901635140) (lf 745555) (lf 745555)) (lf 3252619)) (node (node (lf 12684861581) (lf 139651063988320) (lf 12684861581) (lf 12684861581)) (node (lf 139100905906333) (lf 7305541231908302716936) (lf 139100905906333) (lf 139100905906333)) (lf 131407143297191) (lf 3473719))) (node (node (node (lf 9463472261) (lf 3473785) (lf 9463472261) (lf 9463472261)) (node (lf 11879653541) (lf 837765199745728558) (lf 11879653541) (lf 11879653541)) (node (lf 8486466157489704943750) (lf 8707745985290935238668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 132507192107185)) (node (node (lf 9597722761) (lf 1026927928028200990) (lf 9597722761) (lf 9597722761)) (node (lf 11879702701) (lf 12013633548) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 107762474844186) (lf 62128917192777) (lf 62128917192777)) (lf 8389615675)) (node (node (lf 13745439023113) (lf 900827140340645946) (lf 13745439023113) (lf 13745439023113)) (node (lf 8120639513) (lf 891816092325429308) (lf 8120639513) (lf 8120639513)) (node (lf 8523571231) (lf 130855843250256) (lf 8523571231) (lf 8523571231)) (lf 3326221)) (node (node (lf 1581215) (lf 1135039060579942512) (lf 1581215) (lf 1581215)) (node (lf 12953575599) (lf 8781316786604770230280) (lf 12953575599) (lf 12953575599)) (lf 131956832010408) (lf 3522881))) (node (node (node (lf 4764852231) (lf 878288798956634136) (lf 4764852231) (lf 4764852231)) (node (lf 130304812916909) (lf 900825485033406528) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399365) (lf 90169483231246) (lf 14027399365) (lf 14027399365)) (lf 1007715)) (node (node (lf 14027202697) (lf 1026927928699289640) (lf 14027202697) (lf 14027202697)) (node (lf 417827) (lf 9530433550) (lf 417827) (lf 417827)) (node (lf 14430134419) (lf 8781532974780047196196) (lf 14430134419) (lf 14430134419)) (lf 1711436586065756268)) (node (node (lf 1253513) (lf 1035935129564659776) (lf 1253513) (lf 1253513)) (node (lf 855787295844221082) (lf 1071964470836232243) (lf 855787295844221082) (lf 855787295844221082)) (lf 64328745918501) (lf 3162395)) (node (node (lf 55528894308389) (lf 9297915703657241051164) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441187618913452080) (lf 8707655911099364409352) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 16846282987) (lf 3178833)))) (node (node (node (node (lf 286739) (lf 3424615) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 864785697729937448) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 8781713103371979554824) (lf 1728707) (lf 1728707)) (lf 69826572574823)) (node (node (lf 9740205152083657170948) (lf 878294296783290396) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 61027123601455) (lf 891811141637423112) (lf 61027123601455) (lf 61027123601455)) (node (lf 1925315) (lf 129751902421006) (lf 1925315) (lf 1925315)) (lf 8121131093)) (node (node (lf 46732801155093) (lf 138551552737404) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 936847139119169562) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108003719927611542) (lf 8707800048277673082928) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114833137)) (node (node (lf 15944730714125) (lf 1026938375871692886) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472891) (lf 1062963873282097232) (lf 139101174472891) (lf 139101174472891)) (lf 9003074083391570215076) (lf 3178801))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 7084387486198430908456) (lf 22542605918217) (lf 22542605918217)) (node (lf 56630687899719) (lf 90169349013516) (lf 56630687899719) (lf 56630687899719)) (lf 9372026984762365821102)) (node (node (lf 17985404941) (lf 1135014318951071772) (lf 17985404941) (lf 17985404941)) (node (lf 8781505959783715618958) (lf 806234502648332300) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 7449731143) (lf 7674737328758622568468) (lf 7449731143) (lf 7449731143)) (lf 974951)) (node (node (lf 7822230220957885309060) (lf 900827139937992756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023615) (lf 846775148047990832) (lf 2023615) (lf 2023615)) (node (lf 8255135771) (lf 114362363281476) (lf 8255135771) (lf 8255135771)) (lf 3547567)) (node (node (lf 2080595983) (lf 125353654681700) (lf 2080595983) (lf 2080595983)) (node (lf 9298023808193998979228) (lf 8781280757807751200776) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 15504023721) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 11879653513) (lf 900818893063913524) (lf 11879653513) (lf 11879653513)) (node (lf 44535120453641) (lf 114358605185036) (lf 44535120453641) (lf 44535120453641)) (lf 16175194289)) (node (node (lf 11879440521) (lf 1135014319085289502) (lf 11879440521) (lf 11879440521)) (node (lf 16174686383) (lf 1071955127001006092) (lf 16174686383) (lf 16174686383)) (node (lf 1513271053890756686) (lf 129752707727386) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16980599019)) (node (node (lf 10330428896601853558792) (lf 1026922978950807610) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526441) (lf 16577429564) (lf 12953526441) (lf 12953526441)) (lf 23623114832) (lf 3293455)) (node (node (lf 105563720745112) (lf 1144052856904466556) (lf 105563720745112) (lf 105563720745112)) (node (lf 12819325087) (lf 6493992579054663139336) (lf 12819325087) (lf 12819325087)) (lf 7315742819) (lf 3227973))) (node (node (node (lf 10134560903) (lf 878297595049787416) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 114361222750288) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712329) (lf 7674638246268285353998) (lf 1712329) (lf 1712329)) (lf 111830139851395718072385586)) (node (node (lf 1812111379) (lf 107213658980392) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 806229005626982420) (lf 1466531) (lf 1466531)) (node (lf 1531287650685304852) (lf 114360215797796) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 1711436585663037500)) (node (node (lf 32437673631771) (lf 1144021520621748288) (lf 32437673631771) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 936857586157355078) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13134604257418382426148) (lf 3178789)) (node (node (lf 10773348927598900822020) (lf 864785696924631068) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1581247) (lf 103363220307976) (lf 1581247) (lf 1581247)) (lf 1639371844329750628) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3178861) (lf 1138821) (lf 1138821)) (node (lf 3154452519) (lf 6641611585233067819048) (lf 3154452519) (lf 3154452519)) (node (lf 11953868501719538221060) (lf 78074720927756) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 69826438291503)) (node (node (lf 13490004101) (lf 878304192388087836) (lf 13490004101) (lf 13490004101)) (node (lf 7449468943) (lf 936823497270362120) (lf 7449468943) (lf 7449468943)) (node (lf 14027432133) (lf 7674539170375017906196) (lf 14027432133) (lf 14027432133)) (lf 8389566517)) (node (node (lf 83418980840614172431630340) (lf 878307492130979886) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 974871) (lf 1062947928685772826) (lf 974871) (lf 974871)) (node (lf 14295834777) (lf 8781713125362212110384) (lf 14295834777) (lf 14295834777)) (lf 17047716080)) (node (node (lf 1279055281468424212) (lf 1135024766928781398) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 139100906021021) (lf 1071971068510322768) (lf 139100906021021) (lf 139100906021021)) (lf 13208400242012121219110) (lf 3326257))) (node (node (node (lf 2483101701) (lf 3473779) (lf 2483101701) (lf 2483101701)) (node (lf 31338833158153) (lf 864783495485456424) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217785703672605851654) (lf 96766418878476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856946225)) (node (node (lf 11611119757) (lf 878300893987373086) (lf 11611119757) (lf 11611119757)) (node (lf 62125695688745) (lf 1112485874379390988) (lf 62125695688745) (lf 62125695688745)) (node (lf 7449731087) (lf 129752305074196) (lf 7449731087) (lf 7449731087)) (lf 2023639)) (node (node (lf 5838675991) (lf 1026927929504596020) (lf 5838675991) (lf 5838675991)) (node (lf 4362543157) (lf 11811577904) (lf 4362543157) (lf 4362543157)) (node (lf 6510305367) (lf 8781713136357328388164) (lf 6510305367) (lf 6510305367)) (lf 3227913)) (node (node (lf 10671579279) (lf 1144039659006836836) (lf 10671579279) (lf 10671579279)) (node (lf 8523358271) (lf 7305550239107557474312) (lf 8523358271) (lf 8523358271)) (lf 16175112393) (lf 3178813))) (node (node (node (lf 13221666949) (lf 3441021) (lf 13221666949) (lf 13221666949)) (node (lf 163831125229602) (lf 1135012670757371968) (lf 163831125229602) (lf 163831125229602)) (node (lf 13490512069) (lf 130851279847436) (lf 13490512069) (lf 13490512069)) (lf 16175177905)) (node (node (lf 1155209) (lf 878297596123529256) (lf 1155209) (lf 1155209)) (node (lf 16174686381) (lf 846775145766289422) (lf 16174686381) (lf 16174686381)) (node (lf 6107603027) (lf 7674638258362913259556) (lf 6107603027) (lf 6107603027)) (lf 17114816731)) (node (node (lf 1253527) (lf 107214866939962) (lf 1253527) (lf 1253527)) (node (lf 1531963) (lf 891820486345408580) (lf 1531963) (lf 1531963)) (lf 15504023779) (lf 3490067)) (node (node (lf 811043) (lf 7084360455804573614104) (lf 811043) (lf 811043)) (node (lf 17114325151) (lf 7674584199774221926408) (lf 17114325151) (lf 17114325151)) (lf 8255299691) (lf 3211591))) (node (node (node (lf 11208351879) (lf 900827138058944536) (lf 11208351879) (lf 11208351879)) (node (lf 1062946280693858444) (lf 806222407751811080) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 876635) (lf 103363622961166) (lf 876635) (lf 876635)) (lf 2007251)) (node (node (lf 10403094675) (lf 107214062059566) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 891811142442729492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416773) (lf 130852890460196) (lf 16443416773) (lf 16443416773)) (lf 16980549821)) (node (node (lf 50031738740763) (lf 1035937878545055816) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723839311931) (lf 13289021510) (lf 68723839311931) (lf 68723839311931)) (lf 15369789637) (lf 3326245)) (node (node (lf 99517413499043) (lf 1135001674567352348) (lf 99517413499043) (lf 99517413499043)) (node (lf 12953559217) (lf 107761266884616) (lf 12953559217) (lf 12953559217)) (lf 139104396091621) (lf 3539285)))) (node (node (node (node (lf 1138823) (lf 3342701) (lf 1138823) (lf 1138823)) (node (lf 11745435815) (lf 6862999535715749363752) (lf 11745435815) (lf 11745435815)) (node (lf 125908377182341) (lf 7231790286609372577804) (lf 125908377182341) (lf 125908377182341)) (lf 110621361578709332567638062)) (node (node (lf 13490266249) (lf 954870333855924252) (lf 13490266249) (lf 13490266249)) (node (lf 131404458762415) (lf 16577003528) (lf 131404458762415) (lf 131404458762415)) (node (lf 13758931085) (lf 8707601874500905631764) (lf 13758931085) (lf 13758931085)) (lf 16980549845)) (node (node (lf 117108525703317) (lf 107214061436974) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515687) (lf 882803944261713956) (lf 1515687) (lf 1515687)) (node (lf 117661972889752) (lf 108864268189756) (lf 117661972889752) (lf 117661972889752)) (lf 16913400000)) (node (node (lf 86322065875085) (lf 126456924258400) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472877) (lf 1071986465699643500) (lf 139101174472877) (lf 139101174472877)) (lf 16040911047) (lf 3522869))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 10920724719606218145800) (lf 1134999473396580392) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466157489772093634) (lf 103363488743436) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1657386792662171696)) (node (node (lf 1216014783430647814) (lf 954870333990141982) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 11216124835161333678120) (lf 891811141905858572) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 13893165199) (lf 90170288537626) (lf 13893165199) (lf 13893165199)) (lf 2056315)) (node (node (lf 14429708439) (lf 107214464286772) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 1062947930162167856) (lf 4362543129) (lf 4362543129)) (node (lf 6510272543) (lf 129755660517446) (lf 6510272543) (lf 6510272543)) (lf 3195149)) (node (node (lf 855771350710796430) (lf 1135033563021803622) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228243487) (lf 7305577260705321746440) (lf 4228243487) (lf 4228243487)) (lf 131956832239816) (lf 3375425))) (node (node (node (lf 1543577607) (lf 3408255) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511141) (lf 1080959575597514798) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646791) (lf 6936714440123032567822) (lf 1646791) (lf 1646791)) (lf 1007733)) (node (node (lf 1712269) (lf 878307491728326696) (lf 1712269) (lf 1712269)) (node (lf 8855301943827497320616) (lf 1112497969141694478) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6107586579) (lf 7305793448880598712356) (lf 6107586579) (lf 6107586579)) (lf 9372081034554964132026)) (node (node (lf 1253525) (lf 954870336271843392) (lf 1253525) (lf 1253525)) (node (lf 4228341787) (lf 13153894451) (lf 4228341787) (lf 4228341787)) (lf 59930162520133) (lf 3408153)) (node (node (lf 1017911383462019235) (lf 6641584557038233780252) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11806208975238779568176) (lf 7231916385199915925512) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16040960235) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 1026904287253135384) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 792708304630841352) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 8781532962685419290638) (lf 1794253) (lf 1794253)) (lf 2056403)) (node (node (lf 7748434236364146507923) (lf 109964250415176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 1062930883168067604) (lf 103916265447573) (lf 103916265447573)) (node (lf 1098995421161226388) (lf 7674728336952530599984) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2089087)) (node (node (lf 10404369013426501148690) (lf 1144024269602144328) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 35738221977629) (lf 1062958371697426502) (lf 35738221977629) (lf 35738221977629)) (lf 16443613413) (lf 3457321)) (node (node (lf 125905692598437) (lf 7822284264148849655836) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581233) (lf 108860778528776) (lf 1581233) (lf 1581233)) (lf 130307497500845) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p29607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a92754c03f0ad21c9a39fc73f015901c6037807106693a9e2e6861e9d4b20940448d7f868635fa751c6e10aba17d26d6cdad04753a863e785ee9d3b112c01f8e9d09993a7e0198e9e8e771ef439d4e9f9d363a763f48e8301553a6e22784cc9d33018c4124d89863219bc6c487a28427092419a420b8426006c1054e67895a399a74bc69d0df90d461a4835102493a56007817c906712b44194e9384a20cd2748c27f05791eae18c87c90f551da642787689d1f2184746c8430d71367e29185c91b3e16fa745c5c90b8e155c2d44e898096092c1094e878816125c2114e858e6a3a0e427873e969f2d2c5a783349d0313a42914e7f881601642124d6385da358a73ec1c70e390a9638582a50c5d0dae17683cf06d539ee46988fd056a23da73cc2ed06d51d6625687589cef1624107480f908a203a3cbc7bd0f2d39d62708686906b20d43374e738046083272ec2f30259206640c884f0fd11d667398e5c811f213c3ac408d811e00040464e7381aa399a6f7c6591bdd1d6e41e875a9ce303bc0be4e6f843e0aa21b4c2ed06d139b632487169cd71254734c5e70bca1a1a733c4a71a71399671b871e9cc70ddc12d4e61802a008c13c820c9cbf102c026846b084920ce25384b31a791fc641987f09cbb12d46414d859b0a206272cc4a71cb1396e0a281268ceb19d433e86fc911b22340e388989cb312d46404e578da60da272ac4110d0d1ee642787b89ca728cc1b98a2a9ca30bcc0f84e4f9b3a205a3a3c7bd0e8d393632487070c5d392e3c882c28f071e0c426878e9c93102c24f80530b121092723c03301593916240847b0b3e19343164e07831e381a721c2f3041d2096019808a8ed720943b54e41809a028271fc6f30dee1a1a71ec07308b2110a718ce31015938ee3708e398c921c7a71bc3ef07fa0cd271ac47d090638ce17882ef005d38c66b685f09c5f167c22b84429c5b1c7c312871a8f2b1fec3ca4dfb807e37ea715c161048a0cd20b0c25102c20282714c1bb037a0cd2713c21903f9389601d80b11ada17ba40ec7fb1039388e02c84269c430bac08e834d0615387e3a4884d0e65387632186028fcb1f9423c4e1b8f9a1fa270cc03f015a132c70bc7470f7a1fba70ac0ad0e82022c39bc83d0e6d379e15382270c51216e6f3885a9c271d2c708c84f1031383e2288be486c70b940b783629c1b0b941b14e0b90ba216a704c52b035e05ea703c0ef02f538166fc80ac9c071d2c3e6c84f0f99380632584d29bff1cf40554dfd82f61d9c39e4dfb8156105c6fcc7470f7a1f4a6fbc7d9107a1d323e3c7c70f9221623cdc8450f3537d608782f88f5b21743d646bd8d561af26f8c3c71be137ce2ba86869b9f373c17c4df1843e0b241534def88de134a6e8c2e30d2237426f6c167039d3746355833b1ba1009e01380171bd7057c09242b187aa189410f82b09bcb0f543164dd38146374a6bfc23b063235fc3bc479f87a23792397c72f0f3d0be617182f89bd321543f8476585d60e6c1a486a106151cb635587650e5a212435d4de790ba20fa6ecc6ab1bb11dfe417877e9bcb029c17686d906dd378e088816f193137863e18843908a210a6efc1511bbb36e4424430f85d60c3a6edc6250555376611f86bb1baf1dfc41788469bab0bac1a4830a9ba717ec13c4dd18d760bdc6e7c7991081373626a872d0fea13ba6e5c72f0f8d370e6e181508ec321143b04dc1826a3702408c82f102120ce42a875e8e631cc4419866e9b931d7c3ccc8550f311e8639887a10631371e3e1877d908a1df2405c85d101537160a683191afe1d726e1c761108a1f0a416c82f105937061a1823f02a21dfc41787629b631b34343401f803e005c6d84dbf88e636f60b380a09b77112c5474db98e5a1d926dbcbd708962f4a6dac2ed0d661b6434342ad8d5e1544156430985d60c22186c2eb061936ce0b180a09b6311cc0504daf901621743ae4dad901621743bc4ba98ba617c2217cba9174a112c5d342ad885e1662155c2ab06560ab26d5c1d9045119ee0dc81b503120bb41b4867b06690c1e175830693c7278c5108379145d0db617686d306d90d9e17683669b531a7c37e4da787ca0c646bf87be9abf0fec1f683348f9f206c3d2c83d0f9d1e360298d5e853b0a7418c878d108a1e92221c40d0885369601e8da3815a3686160873f109e1e426cfc3531ac9367642687828e4f02b43a087270f9e10626cdc4030ad210623c4c4030ad2011420c47298e521e226ccc5df0929365e0ad81248fa31f443bac7fb0ee91e1642787849b2b0a4405f4d939ae61dba6c8c0bf1adf35bc3c24d6b807a35ac0564d8f808a08d42268d8d80c6022a6c5c5d9050e09626c4c85510691f5642687d49b0f1dc46c2c84f0e69360e31b85ee9b03174c2f74d7f90ba1e826bec783109a1cf26bdc067017d35e605f8d7788ea09626bac73d1ae721343a44767909a1d9a6b8c7691adf213c3a54d6d903a1fec3a24d6b83da35a63a08773907a1dca6b3c6950dd51ff63ff87fc9acb1ad411083349ac70f4436c836a9ac313040624d5f893e10926aec3b507c9356e35986271ab3089c2d44a6386760d045314d578a1e04ec2914d558aa215ba6a9c2d11aa302dc13e4d4f849a090c19a4d4d866e0dcc1ef41fd8aa2165a0f9c1f303fa00ba35cc6ab0d71276619b833f13b1296e35586af14b5) (ReplayFast.packedGroup 6 0x10544b246db892a062436d83689f73108c2128fb78aee3c2a0fcc1f9005d3ed62c48e229f6708ac2e4411382261c827d8c5d904b13c4e24e8f128fbf1fd43ef4faf843236b66d688209f5b015c24e8fab89f2108a7d4c7a10ef208fa7d3c5d304ba35f40574fa59ade03027c7c40d1f1d36ce0248db29f4701f419a4fa1817a35d40554f9f8b2217127cec3cf0ffd3c4e2c58f129f3701740444f999bf202aa7cbc03f01593e5625e8e2a9f2716043c64d79850a074c6bc436186be0d846c4410583a607a408287249f231284137805101713e3e2ef8eb09f1b00fc7bc4f8b835e20ea79ec49d1e793e267ac8d7a9f0f12d40d780c083eb029c07b812503ea00ba7c2c1250d4e049a7c1c0ad1bf337e420c4f818bc21a1a7bfc125024e1a9c1844f7d81de063c7044f7b886e09fc2c8862c9ef33d0c0564ed98bb2074c76c4e5189d2105472881289eef157420c4f758816127424a4ef5896a3bd27b9c22b01153d9e24e8f669d8f177c25e86431d8d3dc67708e1f010d3dbe3438f6d8b3a16fa757c4b51d5d3dae0ed859d0ab53da6014820c9ecf162c73f4f65846a3d1c74c4f638b063d8612385c8825f10dc6fb8d7a825304bc00c81289ebf08d47aece471d0a20927adc0331eb31cfc3a54ed59daa105a7abc1b701893d5629886869ea7018c019873d0e821f5439b87a5086e3a6420c84170aa208642cb8699101a1fe42b74f51836e3b6a7a7c50f0a393d362c884369c2b08d470a4f4b879a1ffa789c5df04c63c4a7a4cd8f1e8f3a147234f459c8e1cf46b98f1e9e87353439e4f418dea1a1a6abc7450e7a1ca46b98d569e7f00f40e980b11afa362a79ec5811d6d3cee42e874b1d0602ba79cc7211bfd3cde2c08f3588d21e32799c45708493cc625684369e5f01642c584289e5b1c7c38e86cd0e193cae36886869e5307040624f2787a21b643864df38afe37ca792c56f1e47201c3d44f219aee3afa78fc4b71d813c7623d8f1b8912181a3abc8110ead3c6602b85811e2f13e42144f1588d21092789c6470c0d3b8625b8ee09e23100c031844d0e561f4c20b4f0f8bbe190c3034f0d9e0a178c2f08f0b89e213dc3434f09882e1f543e54f078faa1cca782c49d0caa16043034f0380a6127c22b858908493c060af85229dff35cc05e4efd8dc217ca77dc6a309fd3be60e982589def167c21f4ef584fe02fa779c073005d3bc628984409ddf0a14008874b017d00463c285d3050a11e400882589ddb174c0e9872b0fc93bae2e984789d533acc20c4d91850a36447544ee98f46205a773c5410c3d3b9612c8ee38f161f92770c05d1b293b160ed8ec49dbf11cc2914edd9006203276dc1991d9d3b6614b82589daf076401744f589ea1a1a76ac4e9024d3aee0cc8eba8afb15f42c686869da706c43d5466f9b9619ba75ac0551d693b46413861c9d9f03dc0c24ecd806602aa765c5d30f453b2625e8ec78b3e18b20aec05d017905560aa815d06693b162bc859b0ab53b0e02e8eae9d83017414b80be9d7f017405f47c78f8e1baa75ec4bf00f2031275dc0f7024d3ae60568001017d3aa62e9828504b53a9612580a09d3f1b641e883689d370a446bd4e57835e382400480bc9c9b1734148861e9c5f117c2214e2b8b3e110a713c0790f9137f602e873d1ae602fa6abc0bf001609626a6cd7310bb0a146bd48558a5620ea429c05d109f0a1405f484d80663a92422c0491c5519ee053867a8e4f00fc393483d8d6e355a41dc03b1bf920e62528e9e906f129474d483588063aa2152c4c1054920be2f38e4c82c301240b048218d5e389a0fec6af03f9166635785988b2f1abc2cb44178806105a20dc40308351076201841c8833100c20c46bb8d561aea382c6ad0e0910ee202843a886710142194439880a10e221bc405086d0bde17182f685f70b8c17d4435880a10d2402c3b11a991ffe1768e568f9312f471747b58f921ed23c0c7c90f011ef642288048e571ef4395478b8f7a1e2a3bbc7bd0eed1d463de875088f3213c23c4013909e004a3b8c84f0ee11d563ff87548feb1ffc3fa476d8ffe1db2403c82f100d200e42a88348e47215439147fb90aa214a3fcc85510051ebe42a87ae81e7217407947bb8ff61eea392c83d0e491f6641e87d88f4721343d14721909a1c823f1c84d10411f8642687f88cdf20ec33747df907219ba3d4c8370cdd11e63f084788f4f1f8c23c47a38fbe11e218cc7a906311d5e3d383188ea71e8c18c40f38ea603ca3aac75701e51c8e3aa80f280271c8c009472b8e56004a392c72500251c8639080129af712c46bd4eb7809a1092711c40b1c45061e05381868307029c0c14189814e06220c5c0a70315111e2068446887f103421f4d61814a3582062c0a5018927661a089d886df0bb41b7470d8d661c320c2c0a7030902e605180b88847102c21140ff85e203fa185c2eb0615356635a8d588b531ad42d44445881a1112220c40d0881156e208855a8843102c2104429881610a2213c40b084d1096205842483bf0bbc0ef450f8d6e143a3c6c40b0f1937f60c780ef1bfa02c275ac33502ba0c040924eb38f9a1cd2758c4bd09291d26019805d015a1cf442687491d5f06bc05e48278ff6209a0f1c5770b0a1a1a089c1e302253ab613f861c8e7f213c39f4eab80ce101439a874b0fae022404580bd017e10d409b83bf042e)) (q (ReplayFast.packedGroup 6 0x105a5a6cb4d03f942b60318436a157160c30250a98df2181214ec29d04b9409e22b8e7e8627115c7b341538672409a0a5c1530626052a7d1c07b1f45429e24f8422a14b00ec0558e1720d5428e72b873ca14314040a2851ca13f114402e84ab0e7a1d046b98737017e02f40459083026a0efc10b83431b8910a60298428a03f0174255901f011142760b18522a13720f428c509980c6113404450398476375c35d4a61816e09e24ebc2fb0f32275a4fec4d509dd275e420903893a727f44e9810d021629824e9c9d713a53ac62068eb093b70174255815d1c3e420a4ebc9d70222276a84bc079097e110277bc4bd1ded425616c85c8a1271fe4420509183ce0e2a847c4510995423625486390999422e02a812b0052083a4ffc4b1209d27f64e989fd021e27fa52ac4ab099529460ca80aa93ef1a3c35d474380ba3bfc045417d81de00ec3a1817c93d70bac52a89f714a20df44f550898b3e18b4153908780f238ba4fbca5506f60de44fb4a5795e60bd458c4a5585da0bac52a8a4b070a27b2529caad035e2aa2526ca4d14ae29441b98a54949b421c529837b1499421e1bb83811495421601c8ea9210541e60909078a107114401c8088a10312ac05f507f80ba018c56e507d8c92172283dc7e70999395e3b38d73096a395a7e3c6451f8d1cb61a3810f0e593e6601f8f988ed704f401747438ed61d0c05850798d4e0c32335ce0b0d5a0f04820866b0f411b461d982b5042e1b4205ac0b504fa012c07550778956030283ac4ab099941ce02184169c3b124423f8e1ca0e31a447e8506f88e61482836c03f1c0a105a835c4a5099941a635a86b30c51419e01b906580ba022a831c07b0885418602a81248e4f100c3934e039c0635ea801c2c30eb21e54801505f8322348282ec0ef0322416e7048f869da30154094812705d63b42038c07101414166287843d887a148a700c4bb1c01415e2e684a90f45415631d84cea0a718dc2f8505180ce10da827c06708690bfe17f8124a09b174c12e504b80c610d2824ce1b082d411e01f80aa8da30cf436850458efe1ea2821c2190479182e34686b88c0b1814240860a8da308fc6e383e482a304d40a846cf8d9e1b4424a504187821c1281fc28704b540f622584caa077100c2288726a0731a4435d50378d96383273cc3c51cf140d63608704a0671a5419f83811be91cb6347872d029940c634f8da9093a13fa817c3b707c140b61da83e0a0570e9471050298d423882813c10f02990dae0c0836aa0330ed4809c3410d7637841f0447588ea1fac26650058c7620da7f9c4ab099a403c05f4fc78bbe18227d7c6530932134a6cdc1af0a563fcc05e475d8e823a0c3d28d9b0eba106279cc03d01593c4632384c10c593b3e802883681e7348480980f317dd36be1eb870c9b5b019c05e40f381e6037467d4b4d83aa086c12c4b4983a61dee0eb81d502051d8e80c820c8ebb018c39a87d70112022c21b83431f5d19b676e882089bb140428e41499f8e3b3a081c23b0ef615ba079ccfb094e347c2248103187e040401c873f01e5040e61f8ca509ba040c7418ffe82072d345a4806300721cd43eb8089011610dc0a48f39021a040c78880d303a63aac63b4663829a36bc41040f380c600e420187350fae02240458437086a04dc1a1814d0d5e1d7c0798de905ce198c174866d09de3c4226ec063007202b439e87411d061f5439b87e9086e02240458837068618d46d6435f8922181a079c0630e6a1f5c3f48089011610dc21a8837026e0d0c0a682190eba1d8c3bf823b03a602b439e835f0e42137407950258aba408e2c8822b0b813ce610c8403015637ec3a084ed020e1e9479c8419047635543bdc7f90ef536b610c8403106a36b4393502189fa13d280fd009099540760b4815706693bfe77f8732a0371e1474185d308f202bc0568173000a09721afc03300c61d1439e87410e521f5439b8435086e3a641af8088a03307440094f818c16181c3678f8086bf04dc10c8343029a1d743b1880b0f421dfc1af823b03a6095c12e86110bb6165a79cc1d31e71405e3928740a02b1604787501388d2346a721c53f0869045e7218116a0233bfc3f3500f8ea21fba806c7a30fcd402e80387778eee207a804c73b0fdd1c8e3918752a00f074c0f650058fb21faa801c7ed0999400670b80ac9fff00ec0564ffd9ae61e3a7fdc2851ae636746ca8ff980163f52735c40d1cd53fde01080a09feb177c3174ff38ea21f927edc6a51fb53b4607a83348f4f3b443d34ff18016022a7f3c44d00723f9a7f7c4ad0f453fb63698e789fd715743c647d18fa207b214ec3b905393fa62ae8f0e9fcf363c2b48ea89fcb013c24f8faa9dd3174c77485ee9fc71eac4254fe1808a15a420e4fdf80ce12c405e4fdd8a16110272dc039082e02242748e5a9fb708141844f3d88da3cf27d5c4691f55088e27c82229cd712f47354fd9852203027ebc28504ad3f562e982589f3b06247ce81849fa7092c1074e9380e63a4a6cac4b71b293f4619d86ba9f9f0a5c6bd4fcd86620aa27e5c1d300253f2622f8f949f8f0f3c0c44e098e961da47044fc58ff61ba27e1ced91ade35ea2acc61d104e1d3a111c4550845077e01782230ab2077a7e0c5691b053a4e2318f949b0717346c1416b848a3a4a0acc16b02b20cd27dfc5d30be53ef61a6830a9f77) (ReplayFast.packedGroup 6 0x14ac3d14eb3828a08ac0464e438caa42aa6beceb3216111c632984710b91358622584cc85cb0b947214b11889641aa172d13b007e100c17382e9015a1cf4390805b0ece1d1439482e51afa362c12b8477173609fc6b081ad036e05fc588513b81a62cda721ce4315c544e632886069eab14cc7aa4d7d85ca0b9c01f8d7ca26f00740168208a26b1adc09f8334a2671ad42e051118c5e1c4416f4f118b3e3c423e8c0450fa1366e25a8d9a9f7311a47dc48618d36218275cc4ab1d713e9614b8fa4a10b11448424f8b8a563e2a0bec18f02f9406634590189c9b18dc726498d89622632528c04314a1443e34686ba9e230a84788475585d21d52853c33b22214146258905085f71a4417d4fab80ae3eaa81bc3bd206d088e02b82229d433a8420c439b8736443a83cc053214d10a624f8428a0570d3483c4ec58d4240aa2f2c5e51d8944c613386552151386e70d84cc9faf1c84399808a9f0b17647c24d7d815a35f412e4e1b9c361062721ce43007e100c17482e7153201747eb511b88e617227ebc7210e7a02b27c2c2e505ce0972721c0e3166e00fc88d8fd69b5b400484648459b5a390c52a42ff8c6e18720fac07308c236cc2068163009203dc0cc8f8503ea04940b08309224e0bfc28581b502850bfe0398161108a359435b844482cb059417f43c5833206e447283c5039d405e17482e7007e405c8234de59bca18a2863c055218d1fbe2018dfa8e5712ac20182e905ce01742288039099a1cac3f7512f88b23ada88dc729223544b624f8e5e9faf0b941738fd6a257018c8415129894a113c8565127833a0d940dc8182a24b0a446d2415982b2028239fc03f0e7d448e2f587a29a9b35343f351219b2a002c6c5511f88961e2288ec7e71ae61fa43c282851ff2213a885ceeb0fd14416742808ca1670efc10b81351099413e03c8fc89cab103c72a5029833e03dc72d4f4b88d23922797d0b3106d3c5e01b8ed7846a433a3d4c7a9100e15c273fc4a90c6a1332233c4670b1239fa746c0571e2d374e3ea85c30b2242b26c3c49d08ce16042124d79893a1154210c581084126de24e8f2e93671f2c3e987a51ae61cec3f580bf01160adc26649af9b0e07a23e8c7d1083126ae11a805d006e24d24cdc7851fa92636226904e92c712d405e494f809e02e249ac08b12431ccc6b987350f0a35e2318c3951e9518ae31884890c55240e25080b891cb03dc0c148c5881a01f476b48a5832a2fba43fc18f18a9218608889fc90bf1a9c0908fbc8f5f086c30881fc85a71a340dfc3450d7505be481816f06e21ebc4b189af037e2184421879f11ca0b4c88f479f868a1af20dfc0a7037e26cc0b7837106da253c1ff879e8f5f06fc4d9816f06e21ebc16b8dd28f5f06fc4d9816f06e2029c1b6894f06e624d41ba88a5205221fc19f82d311ca1ebc4db83bd13560aec1f287bf1c16442a3d7c0a7037e26cc0b7837106da253c388870f12c626bc4d583b106e61ebc1a08903126a212c1698dcb11ca0aec1f244938f86210c35e416f82de258c249894f07621ebc4d7884b0682444a3d7c9af071f0d0435e416fa23a06fc4d98711136e0e3c4a783bd0f3e217c3d79037038e072c0b788c4871f029c1c7836c8f3f06fc4d98711136e1c544d583bd0d960fbc382898d0c262482249c1bf1366441448141bf935e1a2c0df879f1d1a215a0dfc4930dc2120c0df899b12c61c4c30180a306e2240c1ff82788f3f06fc4d7868b0f3e253c6f3c6c70dd5266e0df879f129e0ec41bb9013135d06fe0df86e10e352636249848b014a379c15541bf936e029c052899b0a8214f4462898d079204fc0df511fa0e224d26e1c135067e370c816511d85aa240a88dc7450159446609b814c9fa31a447e851178d161aea88ac69705f1442e36583b1014a442c38289210c1a0b1c15551139b960f82888c69105ed443e1a4910d8d420c22418cdcb106105be0b788a4a217184c3659040a2131b1c70643cd879a0dba883c3cd0c5d3f466f08fd0a20b029c1ca836c9d2b36743b3825b04ae11dc74a51038d76440637590db8ff621027d2c4b71f4a3b626b4c4b721b507be6b481eea0271a2c809430d86961a94100830ca1ff11747ca4f218e7a35cc3a287291e413dee2588f7aa1fb074c0f442d38926120c051834b03f609cc13d830905a61a9435086028caf195c37c8608a1f71cdc04350f985820cf416150f789c2143a87ac1d31b1543ce12085a31b5543c611a82c4a1df112486250ed80f200ba872cee105224392875c84f20f735cc83d4ec3896a3b0a874c28521cf213c872cffd0581438e028826b017140fe2ec903e86a70d4c12950cf80c6113c8678836a1c33a0c3f490c2a1bf0d3418350dba1b602fa806d00d09913bfe77f8088a1bb06b40a281ce9ce7005473950db8e9e209c30f50d9895e42b286bc61d0f171e2c41450d580e6110a869c14501194346255805d099a433e804808aa19b113c41b90091d3136861488da1015d432e07d81b5030943261a58306a18f0c0c10450c580f23e521d7c1a507f20eba861c4a709990d7e23f835ea183013421342fb86760bea3d5c2e507761eaa85fc219217b15442cc50bb895218d42674e7f892e39fa85cc4a9099942de2e685d71e4942d62c184a104de3c3a7bdc0671ae61f547bd80bea16720642f750b18072114420b50af807e))) (q (q (ReplayFast.packedGroup 6 0x1d1439e87411d06209c3d287e921de129c26783010a9a09fc5518e4f17b915363f084bf00f2110c2c884410a02100c75e81ad036e07142a6853920ae2f747408fe0860312fc03c84430b22168c220850b0a02133c180827f154630325e3c6e117510c063f0876722963af40d681bd036e07140e3854d0a72415c5528bcd1c52084c703835506022f1a2a6c54d08ee14ac30c8bcc9a17112422580cd08a200fc53a8c0f097e01e422184a70b222a0e54180ac95230bf41aa4a8d8d6229fc22580cd08a23004685803f015a3a0c3f48745104e207439e8a91151a100c8a38c03099e173482b8d830be21b142b2855f0a72149c753861910060a2c40690bc9a1729fc228844b019a4662551c4a923852a0e750874494ff1ac40668aa31a264744319863514fe2a0c01f903b015a41b42ae874109d21cdc70c845f237e350c6854e198a463acc2e44a83894e00fc05686350eba413c6844a7f8c6a2fa482784a717c22a0c53f806b8c6a00fc2018727015a41b470c85650abe17ac39e87a30faa135c2948537100610d4219880d00d6165a6a1c03f015a41b439e874109d24702676c59122512f6e252875c95471ac4551863b0e7d2a8e35880cd154633b403c84bf23a218e48278bdb19f2468c717845f1e7211043a0906d0a16141c39b84e921a641625edcc0f17b63b748464ced99da350c39f4ced807e183460580ad0e7a1d043ea87370f4a42bc20c869919da3d2469f4edd9c2e3ce2551c6b1154601e425f914b209e1cfc3198639173e38bc22f85a30882142c71b871f0e3a1b343868daf07aa3af2551c6b11546466c8bd4aa38d62033439f8633154618340f0803f015a41b439e87410faa1cdc3d284190d323b7469f4aa395422a8c60084a50c1a078401f8403015a41b470c873d0e8213a43ea87a508321a648c985010a6e14743d181570b960a9480e821300ee456a6a1c63919f2350c7a48c0ea3a70d2419a517ba2f645128e8c6b10e7f430c39f87e8a39f43840565001a00241aa8e6c44d235d44ee259913a8d63032435851cb86b640fa8e4c15f238f068c09246b18d62313a8e2c6250c4e17028e1c5cd0c3946fe25484a51a153e7e1158f9ea2a713a428e4ead860204a2358c0c90d6129d68278c0094e30a1c2ec81d31dc91ac635884511d5a29c40668ba294e3114422591bf0892313403c84bf088616440668baf14e229d48a951bf8892104c86280cd085d3ab60668bac8d6330dc25386b100f231348da91bf18a91ac625391b518aa18ec20184cd0fda1f9c41386b1237e315c2e6913b189a309c71781b70b223ab28dfc63b099a1fa43e690b109d21fac39b91bf0fcd1ac6358904f18991ac630680390c7613343f487cd083242c43f587370fce1f5435851c18e6e46fe3ea90a0a37b13748254e2f897e38ba8ddcd8f23731cd439987cd0faa42c482584e909b946de09380f981f214722eac5d5216d46d60668baa8993187c29c84c8a36715a461751b181ea00ba8cbc637232d46be69c91ada09e351a8d5c5cd095e1e8a7f8c5cd095e11e23c4c0390f1215a411a87d30fa21cec7f84e5d81da3972863c30303520144094812d028a00a4046822b218d46a6044808b028a08ac845518d842617028c0c6352301423e3f5908e8d63433c82590ad225608e435881371042204c6dc918d029919be82586b11f0a19ba8c6c10700c600e43f487cd08321fac20185d30e4a0b9c8c651a78c9217028d2cff103d1468e11a904f19f1468617a81e899db3b74676519f8456433a8cec7cf1751428682590a12255466e31c8d4a9dbb129403190ad011608c46aa44db89b63b723efc4d50fbe27f28ccd04f17fd465e14382c2a32b041c3905193886a10cc0358d54a3230b4c8c7c811108d11d631d84748cdf1734143903f0f4617c416190f90c3e1b1c1bb84d70cde40ba843c4bf210d46362af8565007218ec2019005094a433c3f487e71c221f3423c87d50be242c426b86c50cda42b28c5c28f0e02187a8c4c6991aab35540fe880b1001461e23985c4a30b0e841074ea5809611cc7524fcd865a3f328c1cd9d1fa946062b4916ea2ff0bac177820ea2fb07ec1a583a1060d45ee25484a51a8545e62c8914ea2ef11cc6d95175841a083c1818278a2e7173489d415988e605628b8c5d31df13a86413914e88eb1e2402285690f4a11d4750516f8b9a3a828a7c5d9229d3ab67568ebc879345bc75e83c907ae1c6a8b7c3d5078e1c6a8a5c4bf229545b62b4900ba01636028b3d16719d145ae5eb80450ad2459640e85d322ca36028b4c44d1a71459e01c82350ad2401a8b2c7290eea401c15b8ef88eef174c80387770be5458e143861ea2c334ec2268c0681f303d407c850ea2bf11346024e4f8ba6393a863c26b218d084e120821281f703ec0c54e4f9c9e45428aed13b0fcd456e1518dab8b4236aa8aac28722a9393e7278ef8a2b338443c851578a5633328aacfb11c9e3f028a9c2870b9a18dc20184b30f4e18742938529104620a470887850f2e3f042f78d8b21f20b042b2855f03aa411411e51518ad217ba8a7c2870c39067e0cf88e49e231f8c3c742078bbe3c420fcc20703f13da600c8f68a29b0bac1778210a2971ad435b8079088d45260db8186a28f12a42528c02a28b00fc8a1d0010999450635a84469f63074c7d8513f895e412a89ec4a72277) (ReplayFast.packedGroup 6 0xfc53f8c0c80d7091c602803f0956450c393855d153a2a648d3859f00d62ffa426c2990cef038c5dc429981d20a6433b884d00ba112432d83ff0bd200fc2098e470e821cdc3d28b6d0e3a1c7c3668b830456021c0a285230a421a7c6d484e109fe06945cd4b8397061a742e44b6d889a1144224865b07fe17a42098e390e3a1acc3858b6d0456021c0a285230a4213a47f08ce91646142c6a74b6d97061a7483e484d87fe391c3a2881d16d919de14c845101d2322230dc65b07fe1c7c38e86cd048e17242e385570b0e168c34386fd0a0e097c29082df07aa407214cc0e90532186c41a805d007e100c723872720da1cf43a08e830faa1cdc3f48089028a19dc27485230a3a117c28089ff19d119de6b9884c8c370a6441a8c66853303a414c861b00ba091c32d83ff0bd200fc05484031c8e1c9c836873d0e823a0c2ae84e90faa1cdc3f48089028a38e483e91a70a3a1c74717845f0b221b3416f905104be1bf474f86770d4241648d4813d027e073c0d5818b0a4a34e4255912320e9186e14c860d048e03a4159803f015a1c9c2ae861b17b641f4643c45f1905186e306907d08be186a14ccc8700ba0784074865b056600fc723872720da1d042ae84e90e6e022414c808a9dbb161c350820a9d67167c2e34e67853e1c2c3154b9b9b5e073a5c1c5c90b8e155c2c74b6d8892196c123871f0b921b842ae8fbe909b12ac83a8a55017a17ac21ec53b0f4510e60d681ce853308ac0a2805d0e7a1f5428e85c10a02164421c843d00ba3a0c3f487410e6e1cf46b98299095639fc05e8ebf17362e0c859429980ba1d0439b873d1ae62db45b88d3d096e02f475f8135077e0a644264bdb807e2f6a30dc03f0c363202727c59f0b81321e393855d0cb6091c2e482470e4e157401f80ad1d061fa439e87d501d2196c22f85c10b22393c73f9129190d393e64690d9190138be8e2871c9c570d6c0c98e951bfd381e35686af0c31362632c85c89993196470c4caf8c6a45ba53fc63513a712a48a14809906a2f5a3afc18f227637fa3aec235220a3ce208bc00f03a2045a358c35b1d29186e256875c8603058c752417d860205f468644af9dfa1c7a0bec6b1007e29fc0568745104e1e5440e817d00f212bc2e6863720a61b843af827f05860f6471785910cc6186a3afc0791d7a071c7178591096619be30c86638dfe1c6a257c301235a05f21b0c3f9033a073a0bec30102fa34e212dcf9f0581095626a8137040705343af8de909dd05f640486b104061134393855f0aca00fc836817d08060954056873d0faa1d1439488270f2a207431b84af0cdd09561808d46840705f418080cd10121ac401f80ad0e8a20746048fc1152e2a4c2018bfd0e7a173425791ab1b06414c36285650abe18dc4138795050e453c16090f92086149c822417d901205f435883011c9e00fc05687450eea459c7f38cee82fb38ac0be860d060246bc358803f015a1d0439b873d0faa015408080a908061134031835d0e4e022411582390aba45d40e88e670e4210dc099866282fb1ac40668301007e02b439e87410faa1cdc1018c0502fa32bc2268e990e4e08ac2ae8e0682fb20243068301239a01dc02d8023002a0084358803f015a1d0439b873d060202a4201872720da2094044855d0aca157c2758ea1045608e41188eb3028e0434739820f05ce09e41c883a103060d8466682550a5605f2101c6b1007e202405687410e6e1d143948795103a13040668301040608ac602835d195e096c13f82bd05820f6431985d31faa002c71c871d104a1b8431384490be615742df435d889a3a62101c3011c5645a4101425b818a06b40db8cc884071ac401f80ad1c561cf43ea83010e4e15741018e07195d080e10186b1101241b4393855f0aca00fc7158301080613ac69c827f015a1d0439b873d0e8a1ca40318e9901123a8411c8231028e04341738b8906c2174c12d835713a60674690835d06b236224e9d1490a4a3fba1b0cccd17120d8474a42038d6241b4274803f015a38ac39e87d509820c0406281c5040632bc25691bc840736ac26080c5038a071c0db81ad1e521ac483684e90e4e157401f80ad0e821cdc39e83010152100c66480631d320224750810f021a07444e98edd04063aca76ec9e913f30ad44f749d393f20ad44e94eb3841a083c13c82eb05fa2e2c7144cc990aa3322750d1950111393e358803f06020334056916b0e8938ae18080cd1809381e8d385911b9b12b48564809819a0c043589161180e34ec7038d49007e12bc7a48b91171a100c723906d10121cf43a084eb09da1f543d290d90832154485b856f0f4620042948730901300fc7a48e4720da1cf43a087d50f4a436489f84190aa21a642b78dcd1011381e69d8f49007e183405684ad1ea5342e01f80ad0e8a20746858d8322ca33ca685c56919dd2f9e175812a951b175c29487a294ff0c046a24a75845641f2180c6b1007e100c53f844908a2112c18080cd17c22f9c03c84bf0886413c2c88be910b7129c2e68635015a1d1439e8e83104e415c3f486190a72133a180ca7f0896114418086390c76216c53a8c0e90b7216c53f8449060218e431d8a8d1a952f3634e858e951b12fc0368e2a90b729fc22583010c7634fa2a6c6bd10b61c12180c6b114fe1144224803f080603345468079097e110c2c88d0b015a)) (q (ReplayFast.packedGroup 6 0x435e3088fb0a13f38fc38f46fb893a160432a842109e21bea210c49d08d21082391c55d1f6504e609c8722a047408c856509d8b2208ac2e35075868a08ea81dc40b009a38ca745c5d922b933262ec90d71f6132d647c81e7120907be0ca82f503de02c240cc8191735321e0229180960732940c98c9895ff18cc8a14afb872a06223f9c5d90ebd19ee0f38dd08cbb4364745416d82da1fcc57f4477894a40f20b6c16d15fe00fc23b4317848e19720b6c317180a19ec18b803f015a1d043d284190e6e1cf46b9906d05ca05b40358403056617cc8328b0315f6332233dcc89062f00fc05687410f4a10642ae87450e522bfc32a82e500d60acc643877b062e2a6c54f8bff08be152c2e482470cf50c5e01f80ad0e821e9420c906d08062c0c18b4c8795fe19545dc803f015a1d043d284190aba1cdc83684e915be321c70c4b038d3202b43a0873716061cf257fc0e301d205b48b4806b007e100c15980ad20da1cf43a087370f4a106434c8aff180e32d4581c5f300ba41941a18b0295ff01ac1598c0b007e02b483687410f4a106434c87370e7a100c2f9805d20ca0d0c57f8b0396923a8257fcaff1606427a80bccb7032a348a7c0c7cd021a105a12ac4b920e905b612a87f302d909560b6803f04aa11de23b8f8105a236227c0c4990caa3c746f74e998932371625c8dee96e311bc291467b981a3b645ec425582da095433d906d16e2057c274803f015a1cf43ea8d4317fa13744ff4d4382be2e5e22f852296e319541728101007e17cc723873d0e8235cc3ea87370f4a419420c855d172e2dc46644b978456393c5cb8cc9896a05d61a1805d1d7e02f410b8174972f3c7c5cb4b718d5e41445b8467b84aa0b94080877b062e19ea5bfc0f70332062233dd06d09d2057c291845f17fd199633d8184862f41b401f80ad0e821e9420c86990e6e17cc832831906860c5c332820284ab05b412a87f3807e02b43a087a508321574127865522351bee13386050df63e0212ac25519922ee212ac16d19121fcc836803f015a1d043d284190d321cdc39e87d50202095256fc4a51a8509565dc8c83094a3a64895904b068609523f9cbb920da13a422f803f015a1d043d284190aba1cdc32a8e188fe32b7456f868682db05b483684e921391dee01f8755815a175e74187e90e7a1f546b9915b14a9158e6b987d522b5154e2ec903a82db05b48b4824d00d60acc01f85f320da100c723873d00ba07843a0873720ca1e9420c83430d321dec39084d90e8a1ca408084ef06861dec3f988070efe15bc11d8553042e096218cce47007e427a0b6c16d199209360358c0a82eb04d41df8dc482db45a40358c0b020201ac01f84031c8e01740b6901702ea35143a0873720ca08ac39e87d50826427c357905116fe117c1ff824c85371fc40a64175a0da00fc72387410f4a106434c85f30e6e41941a1873d1ae6017403584030c6619341218d4919e22e4425b822f03ca158c75f80bd0e420a6c09a84d906321d4c3aa880302ea175c3d1416d9c8e0404035816d22e910e62558439017945d601f87410f4a10642ae873720ca08ac39e87d50b8217242c8905108be34fa0b6c03f0be6391c3a0873720ca0d0c3d284190e7a35cc836805d00d6100c319864d048635246788b91171a12dc11781e51d7e02f4390829b026a13640b68722a2df0664092516b8aba3aa2220c463088145a60358c8ea2cf1be438f516582aa073a8b0c6551e3907460e891b0a2b727fc29f8fdea2930f2c317512380e645da882cad31af62c825f3c2f117cd4276239909ca07700fc81d50ef85d60bbc10450d98d6a171a869cd7b0c22414285bc55d1b1311bc6c450b39a9e172232ec65d08de1722664c03f015a1d0439b846f20da13a4393855d199141f617591d2a0eb11742694dab8faa1cf203bc0771b55416622f90498cb61722821c3f705bd40e63e68f7680d7034c0354fef8a4a062a3bbc1990eed3e0e37083a89dff116c2214e67868a40e271dcaa3104e1fb473f480980ba3bfa3f0c6b30c551dde07b8eb48be7391c7428f9a895f13a475d44778aba3e0a14cc6b30e39090e255914280d7038c03582990486196c0748bd708ee30242e6856907fe00fc0568745103a12ba23bc65b07fe17a401f841308ee11240748bd70ad238e412686e10eed152e32d84bd0b3e3fbc8318e671a9d11de0748808848701ac14c865b07fe410c224844b1c76090c2558449007e02b43a2873d0e8220743f087a50e3a1c7c37f86e1208a2f742b48fe10bea17cc27484c708ee1464280854aa08b173431a85f09737173431a85ee849b2e0c38f42438cb60ffc01f80ad0e821e945cd8243049a17a42098e390e3a1acc385904517aa2a3c7f0901d1d0141162cf8f950b7e3e8c34e86830b1d2e6e1ff8b9a8eef08ac3bb504380d60a6441a8bd8a07712dc7fcc2971aaf355c0564fef8cb63aca7dfc71d0e3e3d4e36683d50e192e6e0568745103a2e6a5edc5070a3101ae071806a8c373d540c5406b80d60a645ed80e9180a00fc0568745103a112432d83ff0bd2112c30d8efd8b9a18d42f88aa78dc21c7a30dcaa5154e186c6014e3b85322ee25edc06b048e0ffc01f80ad0e8a20742248b9b8ba641f42ae8e3b0be5213605687450e7a1ca46b9884c96db4124266484d9ff202fa035c84d053203a4071806b180a) (ReplayFast.packedGroup 6 0x3bca48cc327064a2afc7798e9323fe0abc13988f490db100c6fd8ac6812702ec5cc80d7064e0c9404982a7154221b45578ab3050a02ec48c844b157e3bcc74980a7159e294c7d2486d95420c9c05d8325054e0dc425580d7007e02b43a2873d0f2a1ca46b98aeb0892112c5668285017e030402d81670102028411582bd1b8621b44378e3295d700fc0568e830fd21cf46b987450e520c9c05d8325054e1dec566908d050a24648828e93165924663dd846312323bca566cb19166a3b647498b4095430bac74440939732024c52bc2ef05d6160c7e947bb8f762afc527d06d149713a4523c1671dbd1eee0228d7b0e961d343e687d9082e27fc274850102ce11cc28d40938176035c193832505d609cc15387bb014e3bcc523844b14962c645978af314ae293c47c80929497112c5754a47864e02ec19282a704e60bac59a8b21168e2a8457b47bb864e02ec19282a701ae09cc5258acd15d6112c14282ed05d6291452388f50f763bcc5a34a4b84e60bb41758b2f1612295c1ad8a4a95d70a1447b88f501262922566cb1b15e22c1c5578285008638aa550c28505ea29121acc0cf02f9005e5cc849d002e0d620bac49d02e929b68f38b3494d711a47b347bb85ea0d6c57743a98a020e260a2852086b3160478a41758b023cca00bc2ed05d6014c026801702ea0d64575838904ce0ea21acc04d002e05d41ac87bb1542017402c8b2b095600c400a81d3015a1cf47418f211ae61f543f48297017a2e7c3e48b7d089e29a64ff853f09951eee02680530b0244c41c4c4c301d50d66255817500b201340298acd14e62abc02e8359017e1d2c3c283891db22b3a1c4c58100a612740268a731e1e099c9064359852e0a145678ab30bbe07be1338f0482eb014c5638359002e015c02c803105c205d45698a6d15e22c6c25581951d9a1cf47418d731d7e0a1414b8b2d03de113c75541ef80b200543e48b2082eb005c5728359095600c4056873d1ae61d0439b87450e52015c00a82e103de29ac76c8b050f922bdc227906502ea17ca0f7cb4b006202b43a2877505ea43f40e98359046a08ac018801703de15741c49049167d0e2601881ef0aba08ac026805309860e2407586550f76115c2e447bb8d060c9c2d4915c871312742ae822b00b2014c787904904e50d6600b805700b201340298031002a130c1708a73154229dc53e8a6914f22a1424e82f5032a02b43a2873d0eea1ca43dd8d731602177c07582b30c8e074c0f781e90aba180c370838921220d6419e87c9151e35ec7ef821703623ea2580ca771db22a9200bc04d002e2a84026805914fa014c539803100ae29e40698a811e721d14394849d03a6362c5528b0104e62a147f481ee9603177c3219206883f127480a401780ae107c58080d300a6015c555803100b22bc405687450e52074c24e801715e608d46c58d6b160a15742ef84c11eea2c5c319835f0c06481637c8272962f016402b8af1046a00c400a90cf0f922bda20fcb1700a6107c02c8aaf009a0c9c18d9205159e034c1298ab3046a482c55782eb04e62ae417a8a0aa41b2acc905c0530bbe482c02c8aaf046a00c400a90cf0f922afa905c633240f1be49005205955e074c0698ab30c7208d46c5828715ff1e0c16043a987ea0ea220fc0d3240a481c210841f06360134193805904a600c424e8053002e1a0434282ed05e22bfc2ef864309823c3c7ba920104e614d41d381b703052bfe34183270b52129c57f915ca4130ca4287520786360134193805901a6094c22a9206a40b112418d804d064e01640698253240a481e6bc841f0ca21722902c44f16ed2c5e58b80d3167d2c5e0298acd00b22cac00a8f39046a1d1474187950fd22c5c9028639028a2e7c3ae8fc9089e2df2902c0591656014c5668f391d061fa43a287950636013419382b304a608d458b863308d2172420f8522962f20dc1608b7d04fe3af40d681b710aa2c5a901c4f90259025e0528096a3ff0a1c8ff40998e1a1c5a04ac099012a00ba812c0392049480624e85810c053ff67fe82bca3ff0a1457651fd8b06469a844c64521113a2613685831d1147ee328871ea3f324f41b98954a3ef112c23a51f588a211d28f9c5fd0b1d47c61bf8a1e875b1be41d651ef846a2c9a8f6cd6f22e147ae31d90cea3d32a9411a8b2ca3cf2a3c11a8b20808f028c02351e589f241e28f1c44b02d9011e0238ef2a147428c05543a98df20ea28f0c2970bb2355a3f8c6830d0219e434287f1157e154c5c04a4f85ea293a8efc451153539de17782eb1ced4776228816ca3b71d143948ed8a13b1cf43a087d50e6e11a421b909d104947666dd8a89089e2d526ddc4511b7540ee15084c10bbe191c3164ef385de0bc42068ef2812f01b481d40938126025c71951d78d2e379a8eac27112050d36093834d0259474e2c185c8a3a33ce46b6cd6d173547361be825c801b003482b51c38d4a1a1a8e0c3d71d7946fe0f38b9aa0b315741239058a37b00cc53f51b18b1246b28d7c5d90c6a3cba8d6c05709f211a42134f19893a3c62746c58b093a3a328d4c7851df1468e42086b89e6b157479a5199806602247428ffea32b091c824c469209146063f58836a2f7091c32d91758b1211a42e4502580c6112c3f487e70fd61f343ea8737083244a4812808aa2d33a0c7234f0d9e1a10828aec4690b85)))) (q (q (q (ReplayFast.packedGroup 6 0x362e3e4801502e935de11a91ea99db360c7098e9a97cf37941534b9f8b9a414a5ccc4890c052e5e2268f7a96fb12ec6f74b1780ae2c5a22ec45d1c012d2e25b8fd8968f37dc4ff4b3fa30a08321e9c3d322692cbe620806718252cae1428ffd109d2c5e23284f91d0d2c3601a8ea0909b0a144264b0982fa03aa583c2710df23f1a267c6390952133a0d0c1a121c51ede1ad8e950f6e0e1a336c6af0aa219b2580c5e10ab5266e4cd874a81ff139c09e80fe92c701744b14af1807a090a577cecf22511eee21c801700d62bc457780e3151200cc7ac8aef002e01ac0718a89048e3c7c5b4864d0f752bc600b806b15de2b6221cc439002e01ac5938b6115df01641238e76800f3a0c0568007203510e600b8aef0c6618d45728b9d07fe005c01e80ad0e8a1ca439e8d7322e209fc2f480a903c2038c54d85f300ba1d0439b90650456051421c82df04f60e9c71c4aefa1c23ce2575c079097e110a56fc04915bd0976771825c95bf0bac178815b22dd204e6b78fb0806308d44094017802e00c45b04ad585d60bc46f54aada11a18e43f491430f0a2a860028d8a951f09fc53dc4ab1d7d1cfe0248d96806300c439f83ad126b034c0b6473f88a2038c54d43ad81ba2b1a059c263048e160c10540319732005c018873f075a2ce431c89350b0602cc53d8ace81670bbc17580b294f742d4563493580622a6c49a822b173200c439f8633002e0eb422885830d0a0ca4723906d0e8213a439b808d1c32051422f8f4e926b2e64018873f0c66005c1d6858308a2172456f845f16ed02ce1378f9101660842409c05d12690eb654d845106360c9c1298633075a057c3f98b390c72204c5968aaf15be288c590481382be1fcc2288813159e288c55f84a52375288e22f8eb29027057c2288f4920da13a45cb8b76875b2a6c01c845106360c9c129863305da0bac409845f14f618e42e485c70aba167c20c91e9160a2cb43e98a230e8e0bd40568b51075a2b3a53dc45f0c6600e422885c90b8e15742cf841916821f2c3e984a91ae61d1c0568ab31d82032456a4813953600e4228831b064e094c3198683102616a453d8b41166a17042ae84190f961f4c6b987d50e8e434c0568ad501922aca53dc683064e16a401c84510c6618e45968b811b1e45ac2e04813953619e434284ff06360c9c12986850652143c28e814516ee018c89590850e6615743ea8ced234d1fce17582f1009e471a3ddc4491d66476239fc03117321fcc54d88130e7e1574228803914a610643dd8e05155d204e2c1873f85de0bac53d805513a60844115826f0e7e2a04539803f015a1d143ca82c104fe0a1c5528ec71b764004547473f88a200e486788130e7e2afa409d0d1064e0c9404982a715aa3b1c8ff881294f729ec53e845114a61cfc5574a7b808a294c8ef87ba94db1fb485c47bba39e29cc5598aeb046a204c14387bb159d294e17582f1009e47224e9c2ef05d60154107481385821e443c987950f0a1cdc3f6808b099a002c6bb47f38062204c3f98dbb13a600c440987f30192294c6dd8403159e29cc5598abf095242e414385d90fd21fb43f38479104e1f5430f8543227d1fce3f980c90806274c2288a81154a29dc8ff84a90bb229b42678a7b08f21d2c4118ee7018129ee2ec8a7b0e9e209c29c861e94f714ec0604a6d8bb21fa43f687e708f2209c6b9861f0a8e03024e9ca9b13a62bb45368b4093a712a485c87e71ae63b0457247f38fe6274c5678a7315662aa4513c451211a403c77049d3944e29ec22889d304862bb24e9c45113a529ee552855314ed1fce5138403064e0c941548ebd036e2a842288a7914e62a943f98a7a9543473c0db8403159e129c5568e8b2171204e0188a2717321eec4094a6d8956295e02e90ea944f00e40218a78902700c45cc8a5705da0bac5508aeb10260eb60d382710759204e0188b9914ae2a84575831b064e094c6dd82eb10262c8457b8a6d168e190c17a8a269027183401884a51ac21f9c6b98813150221740648a76902712946b087e90f9a105c20c86990fd61cdc3f387d50806018c8679129209644ac1a18821043214144098d551b720794750814c95d729cc5598abf1dae2aba550c0311b762e6452b860d03c22a841378a7315662aac55f90cf106e08c43f487e70f9a1f54858841922522b362768d5495430bac2c190b5041629cc8cf8abe94af1eec529cdbb0e7d246682782a71d911eee25e85df064e0c948444273846a3692049c0a505de0bc420690ec8063005c04980310092012c06687bb01ae09cc48c84490cf21a1427f81670a45293e0b38520923302b474187e9167242343bd8b771d262e723ddc0d704e6035c5578919149e3a4c5598aaf050a1eea527cab3159e42343f487851db12466255840305da0bc42258abf1d262b3c14b81d30bb23e9477281ad1fde294a47ac3290fe3143c290427395a62aa479c87450e821ca43d2827302ce11cc7498add08963a0420b427384e62b52049cb9901ae024c52b80cd15aa2b4c5548f390e8a1ca43f88add10db112c52747f19d2609ce57691ff1f61024e5cc80d70126295c0ad8be709d20bc41758125034a06640c6827316322acc5848045214509ce436844b0fe22c8474982728fe321b422580bb008a2464055873d04e63a4c72b8b0c84e702ec1938325055e09cc14287f111ea) (ReplayFast.packedGroup 6 0xbb417581e1050e2b3c582827700763e0c71847b1850e2d423c1c18d002e17a419383250f061ec45a88b1b1cee2d0c0be82af15ae28246d080b715711ec63c18327064a0fe415482ed05d6286c5048a19142e0cdc1d383e1143a1f0c34b879b05ed1e0e00b85e9064e0c940f08783034e0aa413b8a088f070c9c192831b06522d3a365c5d3002d0ef600b86cb0ba60ef2365c2ed05d628f44f18a050d960dec1be89de8d970bb41758a1f070a27821dec2ed05d628a41de8a2f143e1c4c38a8a35146228cc3608691220241c21deca29002e19243198a210f621e0c36583b9077a0afc3c887850f6a28dc3898a408f6b3be46e847838c661b8438a870f0be2237481b8a3a8d9728a43248a210f62005c2f482ed05d61ed419d90711ba220fc42087990d96283c51c83ab240d1b2e324863307f21c4c5a886cb1486481c50a46cb8d9643d43c182be8f6b19243198a3711da3f4451f83f90e2621443638b5114821b2c70682bf22761e3a3d8c7b10f6a210c42c90711fa328dc38a8adf147d28861758a2107f244f2514c2ed05d63f445148a1ea27b2d44193832505d60a1c1548a1694530ec451483410927124c1f04fd187b2005c31983371fa20ec41f087c30f7e210c3d6907123da1b8438785f111da290481bc817227a40da8f6c327064a0c6c19482ed05d647b2903c69705ee47c60f082749fa30f64193832506360ca417682eb1fa247b61d58b4e9fa30cdc3878a3514623f448174a3d85da0bac51e837523e128f617682eb13be0dcc4f04a2b80ce12c414890e6940b0bb417587130e2a290c5198a2b147a0de44f381c30a8228128f5c2ed05d628841bd8a2e8f270e143c94e5385da0bac72991e785da0bac1bb8381143d384e6c08e13109d477e6b79080a3af02b479c803f163d45661428d8122b20b028e8d1a90f2147266ce9170a38f01448bf51bb806e08d480551b38956439a8d5cad91cee2b4a8d2c4ab10992cd659a916f1501467e0199142a30b2a2455d8b5b16aa45be2278033200145ae14291ed10b945761428ae08bcf1f2400a84571dee12042f38423084a13840f15145877e04d43d041798f0a074c775801302f24132702c4511d65107601f8e05083944d6207840b09fd44c6205847d0c12163a88bc68f0d7144160688358a1fb12ac2288808a1f731548d98c44a1b7436c6f350ed8d8e0d14881487f996e21fc6674eb389563aca870c5c91aca16fa1ddc45122890d8e1dd8362913b0df46f3416f914e05bc017489b9136227401746058ca218126ebcdd7068a085c11e49f7868a27da860cd2117d6113c68c50a38942180a848c09b0b8942263288716a10b196438b505fa0be333264ccc991966316c65b852b09563bba833c1951941330e5e58bab03262fba0ecc1d904192c0e5818ca51986063c61f5053999a34840c98c4e9ccf085c7334ff9896e17347fc503d8b5217124e1c79f1bae41d20fcc9c3138a07e2581cb03184206446134b03832a2c0a733c68f1ccd1b6e24686da9cf31b4c73c5039a072341431a8cfea07318ec31b8d30a0371454221850e8d971b2c70582872081189631282a88db711fc36d5009893637ba6fcc0391bf2391a097c067096204ba534c4ab0f961e946b987d50fd629a47ef500783f61bb26ccc0a5098236627fecd6d015d3f1634890711f8a21023c9c0370f221e4c3b88737234907c601b808683d707c400281ea89fb13f4214467d8ce619f42c746418c261c14320882d10c5253e30886411056203c42185970cc21aea0d4c1a9129d1b6e1b3836901ee14cc36d4feb86560c741294031806e00c27f4cfdf201e11da6b8cf7d1ae23b0a7e9cfd31cd5206640c90ba9fb315a48e84fd78b3a2c0274ac4811d293f4e299853103c5253e2508271129d369e33e867f0a1e0cc42d446ed869644321e9c21f07a50f9e376865f0ddd0f8e357833d0432369a188c3e706220f8a7e3c6911b9f373c8384a1987660ec450c4e4d880a018c2278fd69b1b00dc11a8d8c95bf0dec8eb4077848201da0facadf03e915ee25b8e4c83b715ec0ed414981ee052273bc0591ced2c1e2508b069c87098c7214fa9868a445a5c7c017171d3aae2588eaa8227010408946db814e1b6a728c0451ca1364e3a58e831e7100c642e8d93006135ae11a80331e7235ac3a0800b21f53dee3c782c09c8301342c4824b084e082c42f8e409eeb1c1c3144f5987fe1c7a7a7c3a901113cce02b815f09f23aea78ac74b0fae456a784c50109d23c244ff412f8c5e18a413f8591025d3c162ae822b1c9d1d0e02e845100723c1489487430fd21f9c3f587cd1ae61cdc20c841721023a6c6c78699051235523a1c03908a23c1489485910956412c81e88370a7e18cc0ae87430e9608ac81c85c09e0b01743ed87d90e761d443f5808b21020adc41b4aa38c6a2a8a17fc5cd09660bfa778c40523553b9e01d884c8ef7112c3bd4ee3807e112c800445988b201cc12585891c8244bc860847b1de13b7e8bc8aea9daf00dc11a808a9d9f014c0ba41db83b616945804031806208d42248feb200d3b0611a90669d6713348048f9a9d4311a42e34e458f92193472280151d923a562f38fb89d1738c43708e8987fe3a1e32d871e9d0311446fdc4ab0c76447426642438c76090a6fbc06b02f9370e22f854a9b77157422f85be9b2f20942c8822b22b9)) (q (ReplayFast.packedGroup 6 0x122e59c806b158d0eae59c80e3075610e60748b3887572ce40698b3909162e1c1d6804705da0bc43dd843907561b2c055873d1ae62a6c2278ae516ee1a142558ebf035a09fc0c584911d923c7c5ce46cb85da0bc40c68183035a2a6c342cb2715ca3ce46ba896289172ce41d68b870916063417582f11626063c57e80572405122e59c83ad0f760eac055873d15ca395c589448388d2148a1d5c033007a29f20bcc0ef03a63bb40bc87250e961e1c05e817720990bbe24c8e00816b02d482242bf9bfa391a05ac81d14d9011e32d8046812f0a1c160407f806601fc0564095a1ea1ca43a78e9a808f19640234091852212dc8734047808e2e1a03fce8506b9011e023822b0c9218cc193831b002e16cc2dc85bd0122094c03f809515d602d404b91ad14f102d62f4817d15ea294c8c240978c6639248d68af7219a2aaa04ac097012a02d472480ea816b2cc45b48ad909520a4402e90e6812f2a945408a77052221447bd40958072114405a90d100b641fc5688443081a01542458e3280ff18cc32480470b6616e42de8091012a0c9c18d825304560ca404b80a300a2453415f91d905de032403f42ef80a2028c0f082ef05da0bac17881f3125e251c4bd80b71ba20de444d42bf881a2bac719805b07560afc01a80b4857f2cc45b482bf15b10eae5528a8114ee0afe25491ff21cd02d6228808b21a21cdc57687eb2171025e04b8aeb016a29cc5548abb006a070e22890d0816b00ec7ff873d0e8235cc39b80b516622da45448ee115b102d600b80b514fe1144540885114ed02d65528aed08a2419204bc01723b2461405a80431dc629fc5c04095864e011c18d86330c92005c2f485b30b7216f4048825303c208ac17584131c9201648a680eb15d6025413c85d306e202d401d8e310dc20eac0c681c9012d02d65398abf006a433a04bc03b1ffe389471887450d261e5416082c5076627641f090130f861ef43cd857105ee15445324095966a2aca048c2ef0d0a0ca41788091012e102c72f847b0906435404a87f0812f005c115824b012e035c06680b516322acc7ec8b30816b005c05a81c3057e2aa20e1c01703863ffa05acad9163e449455d40918456092c04b8091019a02d45298afc816b005c05a8ab315522aec15fcaaf055f23547e040b5802e02d48eb81c38e8a1cf440e882711ba1fca05ac01716322bcc59886cb0ad206347fe4091809a397c0488e34812f2cb404b803d01ae2b3a04bcb41002e02d45b48097225a2bb48d28ace816b45b400b40478c9218cc05a8b3903862e1c00b85e9057e011c157817d012e2da2157c01715da12ac06b8ee7159d011e00b82af019a011c73f87e91d061e144764047802e274c6b987e30f06011c73f87e91d063ffc46e8aa88f07005c3c187b5008632bc2ae87b093a71f9c85c47b5802e1e0c6438ad31d362c823c1cad91d362d52157c0cd002e17a41938325055e1ed440b881f1b3a1d1c47688d515b2112c56e80471ffe1e0a46ac4a9102e1f8c46a48ed9cee035c7ff8aaf1db22aa23dac017173615743d880d70f6a3ffc3a2873d104e1ca446e90f515a5237625488d59ae60a442bd8d950182151c00647f395a63f0456c47b5802e17a41758aa905222abc8df827714891ec6025917e857f19245c381c3167202d431982bf0f622a9453b87b50892214440b873d0fe63ffc53947f3802e2e6c2ae87f3238e29f2428cffb002d1fce00b8b9b1f8215743c68a888f6b29dc2548017223a39fa3d8c017006a08d43f985cd0f6220dc797844f20021f9c2ae8d731dc21ed23f9cb2d15da39dc02e8b6908a247fc7f947b1846a005c3d891bd1cfe1fa43f38e111ae62e6c770855d0f6b2aa48e38ad28f6308d400b8451010646ac6ca82910e961d3c7088827173641145518693217e0ef62a8880d0ff215c215fc649170e070c59c80b50c660afc8f480c923de005c2e684a90c9218cc53e8a73008229fc79c8e3108921d14370881d104e2e6c2ae83bd15d6164430c8aa30dfe09fc39fc71b0d07071c75e43bd88921a0c193903c857f005c2f4817d1cee2a245b482bf238e01442ae8093235e2d5215fc0170b9a12a42f4817d151200d405d8783230a391c53f84bf00f21d147418449104e1fa457590bb0b22186455185390a8209fc41d8f571615070e5c38b39016a192457e8327064a0c6c19482bf038606945a741c394a60afc0e186cb077a47a2365c2eb05e21cfa1dec017077a0eac3709045103e1d1c5638f39164d0ef658d823515090eae17682eb07f20eaa15fcb9d0d0219e400b85e906e21bf417682eb057e2b1c1de818d1ffa15744e9827d039629321dec6810cf20dc437e81c304fa27aa15fc1a30fe6070c0ad8b27046a2a6a0e1c05515a902d659c86490c661a0433c82eb170e005c2f483bd0d960dc405a81e1057e09f40d186fd1ca61ec48f5871303862bf417a8a2d144a150450147b19ca6281451c42bf85da0bac5068a0b06e60dec5028a0e816b2e741b8818d002e17a41938325095217343d88287057e2abc73b8abb0f0605f487382af00b6282446b88d5016a38ca15fc3710bd21a0433c86fd1ca60afc3c88e110bde2c9c2ae91c68f63005c0578745103a1e542f891e705891e0e554817d15751b2e00b87830d960a1c2f48b2d1cee2da40be91fe8d971e0c3d883f9034a069c36580170bd2) (ReplayFast.packedGroup 6 0x232a448c89106fa23ea463c1cb114522fe4638415117d325620a899c984726b420a898490f3102c20786a709fd21c64388931021621e260fcc1f031e30f40c88c22983f328c64a8193183d2a862058aa084cb063423e840b003a2a8405c90e304ca0324699840b081a34a46718d0122d631ea657c6a50b1d1cb64658885138a261449e81350e592bde016801d0d3a2bda5cec3c722912e062f6890496ab11f400e82d501712d4600e8025039a02825a7c47d003a2d3a550caa118892d3e0e580b896831a7c27f4623882210343118d58966b00740128dbe965b00b400e8583041d2c9e1a3910e8dcf1b9c14b828718d92c86680828518f52c7e00b8b5a9637071c0624b198d661b3472a42f7866e0bda58ac96b0e262732589c8eb03ce24f2585c40b17ee102c2068d2f089e34a2554c48d15512c166b987d521a52bfe11085a895ef1a841074379928a22645558379200e24b257ac92d06f62512579cfbb12bd2bb647e8377121d2b4e47e837311f1288647b88d311f222cc10b8a21121a2b4c4354add91f22b5e47d837b121d2b4e35583451f521eac4254ad1a322208240ac7db0ea2213a146c231047200e44d9841900ce12ac31d90050e562bbc7f987e70d5e20841468d73102a3b4c0ae4acf8c72358255fd1450ef208ea55dc00f03d12ae622789aa86ab40741aa4ab383a608d47264aaf92da25041b98958955722644a2837d12d911060398440955300ac0c2839303152a960e6851c9543063c65446ef831a2c0c2988f9c8dcf34141428c7e89df18dc04882910002368a183c8410ff637a442388070c6617b438f86ef0dce0d241b8866709de15bc08081e1060d29ce0878a72951f378453c4a0591aa41121b7c6d30df90b261648a04830306041b74a2b8ba628aa544c5fd1d2d2a163538522879f06041e7839695030e8c8034a7d83f6432253cc3b307bd1ece1a083e51bc2443a3b6c219047d065e88481970eda1eca53bcfa3088d1ed636387b494cb0d1c5324a73867244520a9c865111a2254457889f0672054c0878dc9222921c6088810d10e129c663c8d331a4e33fc8b58ce0911f223c44a81e7114d29b6357821b22891eae09a87aa94cb377c35d4a53808a2db2526c3790d22042c6e74a458bbe190c31445599dc20a4425b8558948719443788602909b0a1442685d3000a000412c8d6f109d290635b8520875f0c0c13686f9075d28fe1fc871e8907057c27c84829477174c7184a09827e143a3dec0ad1c2e4152121c7bd1e71063e0c7824314123302121c18f0486038c5e54a09831e02a40808b0304862f2c5048ccd007628f443f80cd147528f632888ec9477469462e4a098486063c0728bca8be71adc35a843e8487063c1218ccd0be6035462e45f3831e090c66685f3198200ec02e8a0908de02b439e8d731b2a334425d8e010902125c6638b9719963bd47644a0980ba063c1218ccd0be6330401d818f0c9633440568d751b2917ce0c7824301d23332121c18f0152040458182430be628246638a3788a224d2504c267162a2c4c78645f38152040458182431412129c2f94a098c6623b61fc91668be7063c2f983bb198d17ce0c78cc10be6317412180a902022c0c24e85811412332c6c58079097e115c8138cd1088632fc25486390b2223b2504c49d089e282c65f826d202a28dc66845f38486063c5048cc708d23d9c2f98cbf1416332a504c03b08a228222f9cd8b1ece334465f8639052209ca121c18f0152040401d887f0486331c2f98449089e332c51d8cc1015a1d14413863b234a317457590c50b223344253914e947702b439e8d73147633440698a0f18b928ee58a8b13209e39145478c5c8be7063c01d80a9020221fc581818d147618ec66083f701a617cc62e4a3b8076473a121c4c308a237dc0358c5d0486330251cc63b002d17ce056873d1ae612ac02e85f321ba02f251bc03b1b5928d631c91428c0b1be43024a3382220be2518c47d090a37ba517c33b1f8d28b637886f51ca928ae8e882c094531a8418547e5846a00dc3f24a25842e0adc83a4a21823a437a09dc13b2035287e10b82b5047528763ff8e9f0e35240e1d9901284d309a44814a1b800240420bcc04102f128661ff871c942f0a5c7e14a0f8b9a12ac14b8d57000a00048ef8fd48e8f360c40b881f1ae61d1c6ca80010159118e03984630141283611a87e29417113c7b24813852e204c8404a09936642c408685f293670174255803908a226ca29ac4e50a690d8e3638362940b0d3c10f82529407030c6ed49eb9c123b0a4f1c58908d2388a232c4651ecd277e0c68e5693a700e475490648b4f01f42d3844291db0a1c6644861a11a355489448519aaa3cc23fbc5431d4d1fd657f90f48993112c254863908060a1c87a85d914e21ca43c287ed104613223f9c63914551f9602e90651c3e36523f1c63721c91f1e24b8b7c8f7b1d1439490f48f772a84056414d821605346ee90708f3b0e14088879c8f6b0d1c3b5c68b22051cbe1a0902c8cd31f1c81742f78d2e0e0417b465f866e1a6c430837f0fee1cbc17c44ef8cbe19a4277414182821daa0a9c13502a50e5e1cb8fec8f3b1a5417c879d0e5e1fd442c84ef0cd21baa3d8c4ab0952306a3c1c3ab08722d82365c44d02d9122e22690ac887310e42458017170d1a162e684b70fc9122e24580dd1671))) (q (q (ReplayFast.packedGroup 6 0x24a446782b511e216cc4df8a6d06df0724444433d808e047c19e896d1dea0d8c579433d823e25ac355823f0dc21a2c1b78965082a182c4af88411092212c3cc87fb1b720e4c4a2833d0d4e379c47e83711556388409181c110ea29f445d86c102a21eac11888de8727259420a895f0822103c36c8db507a21a9c4968393214e0f362b483e686df1a2c37086b30822103c35c88410f321fec1e686d91b6a0f4472086a3125a257c19d879d11320dbc1c9c37106d10dbe15990a707ce07842f488fd0726354211fc047023e103411f896b06de16ac4b3836312da1a2c2dc865b11be34242268dd8879b25b43458945079a379c7e38aec879b24b456f894486df08fc08f896b008e10442078965082a1a344af8ef512da1924305884110921fec6dc836f0d4e36d44a288fd1bce0dc4555885f0382048c8be88751176237c04286c102a10dbe023841512be3bd430588410f3225b4793833d925a251457a86c7214e15a47e243118db23a7c1e682cf15510ab624988be847f011c08f823f13460d04156833d13021a3c35d884b1b960c421b1c69d16310c4618883e506e20ec474f894c867b268c1a08411081e3bd435189a51b6a1a2c4a686bb1bc20f7a156c9a30682011c4ce84150d1a260477a8ddf0d760c541da83b3107e230c48f880b19ae188c4c582ad133d08fe387823f067a0d04360833711de272c443893f05b6255c363837706221f043fd8d67130e40ac0fd890c85b71acc208840f0db236d472086a71f8508fe387823f062235741f2837107660ec416d8929116a24541c186d906d6224a16dc70f047e0f941d88d5d1c5a3c9c45c82b199ae0714290423f823e1f0c40788430efa1af411f811f13621044205840d056226f42d98d5b11de196c3288659124e280c36884511bd10ac616d844d217e0ac216dc76d056323bc16d840b0ca219640be82b1124e086c85e844b1d2e37a41258cd4847f1f0c42186bd0f8a1ff43be85ab137a16e44778219047e11442a7411f86c621dc08f895d12f60d04387897d06de0f3c35e884b1b96146445e902d06e20e0442f892e8a330d8c43b811f038a0dba249ccd70a310f3e207840d21350dbe291895d0e1e25f4208840f06de0e041bb892f128e1a9c6da436f92f62574387897d2032240c45e82cf1235047e4ae897f076e25ec38d8341092625fc023840f081a25cc08f836f1d8a24bc1b98947079e22f441e854912e10dbe1b8802d003a0094015889b06fe0dd449788ff128e1a842fd836e823f0dc4016801d004a00ac08f885f11360dfc4974973882200b400e840f004a00ac291869f14821a1c369894706e60dd44978f1f113521de1b1871d10ee0d8c38f487790ee0d8c4ae897b0532121423e84d30822103c58c8a2d1c7e1a844978ff1100b41c44258dcb06e620146918d2108ea374243bc36312ba25e44bd84110816103417582ed0cf210e4497894705720dcc48d88ff1ab637440f091f30b7d0d8e1b1871112fe25cc0e3854111790d8e4be8fd112f61a2c1fc81cd10ee21ec41f87ad091a00b400e80250056071c0e588bd113606141b18d63128d3fc674f89469fdb07342904fd192e625fc7e8897f12e6150466b88bc9fa314f44b84fc78bf23b627e1c9871f8325ec20a89b083ff07fc2c74fbb83fe47ca7cec2eb0d421a1a7c1c63b1a413dee3508b190e393dae00b8a2c9ecb18c44aa495b876e0ec44ad4e679cce23da798ccd70a393cbe208840b0bee163a78fc12322693c3642586bc86a3007401583509bd7102c00e840f005637ac27f411f823e3bfe34f91349deb1a7c58c4eed927e079c4d84dd79dda375c4e44eed8c26185c4dd4dd9868a08646ec4ee78a8214f44678cd7132d3a5e2268e969db30814657416f82de22ba769c48f08fa180c7ed86089d5717b40b7837d12a13aa610c90749d3b18d461d4e9788962f8a747c9c7127a0e044b446418c8223c2557caf5155d3a164da89370702259273bce770bda26c46e889369cef24f46e889c49ca723e46e8890c82df00b400e8025005605bc2f688aa995f10442058cae9c8b1c1c6f94e418822103c17591c295eb290c57a4e35a2ba2cc2719c287052e31ba70bc4c70c792bfe208840d15fd275e19d89d69bfb104420786b70d0e144435443d39106222c43e83d3110d21ee1a386ba8d830d1c19f896a8d2f1a5c345893e87a71a2c74786c10a82219c6fb886f07a614f443d4df78c2e41026fac9cb221e26d26f4ccff0ad2343a6efc34107ca1f0c42186bb0d161a344da4cd7881e10345044cd58816103466b8cd50896334a5c0c90f1702242a6eec41108161a24349868b0b1e26c26edc8b906f622da4ccc53f1331375e30889c09b9f07842f4858e94870e041bb892a87bf0ec41bb83de8c8323641c088de8c4b0f0432043d587aa1892519c0392131287e2f18a428d371a6c5194a03867a287a32bc2670cad0b3e1678a028cbf0ce46fa41118222197a6e4c347223135be2618d6e9b7f00fc20c45798af23daa6d1c589204d368625c8efe86c70df41b14077854601da6cec07d21e5169e25e85a6966310e4598477380663aaa082c77302091d7e01d875e9aeb129474e4d6f8bd237da6b0c46d1c8129fe01e8a7e951b12cc5464cc9880a3fc2593cb27010a375a65accb511a5325664a8980994700ac2468189127a255445589851bc6) (ReplayFast.packedGroup 6 0x47408f81ff1dea1c4457941ff823e044c08e8411081a0c9c33c871120e225844b48af312ca211c42084c7226a20b43cc85bf020216a417d860d0ad218f208ec113023a08fc0ff871112d107fe08e836305da044c11f89550d661b34720893d03fe1a7423e848506e60b3c26982ac859f104420580171b9e374211fc11303fe04741b184390d661b34720869d08fa10442058485047e0aec2698a39059e23e47dd88d8859f0bb4156837106e62a2447d42ad8d3a10442058dd11a42078437c858e847f08fc08f811303fe04741b182ed0d661b34720869d08fa103c242840d125a2514348833b20e2210426989610f32131c5b7844d152a0ab489a909a855b1a74208840b004a040418082f90b1e17f4569423f8e2204720ffc11d06c610e4089811f06c60bb44ab86b30d9a390449f89c50d3a11f4208840b090a1c4426989a312d6131c15d83731a4223bc48686f903fd0816690844b1a3d047608e81130e3e0bcc00e802b027707340e58125061a148a08ec113023e047409d893d0d2e24cc49f84c70d72060642487fd0a9d04ee08981810d66390438383f9069210347ed813b1b4e3fb2100c31f069619720c0c1130e3d048e3458341151e1aea08ec1130d66104420689c713962504720811d12da1c24383834102460dc40c08d5b15fe24a447882b914f237843cf418186e2272c1a089c7091e11f44df813b1db217a432b85c71cde24a415c861114f220c431f4123824604ec7ed834b0b8d04ee352848f082244c410085c682471acc720870712da1b644ac89c7082210346ad85a915fe24a418f82b91fb60b7c5768cfa823b0d2408e83711fb6243a08ec113138e047c23e8485134a134c26383f91a41044e389811f06de0cf4089838106ee0e0c08e823f06e21c3c0918a4311f20b6c36c83d1062220fc489880b056a19042d98939043604ec0fe85b91d0904ee306870c8247103c206818102761a9c091885f0a310606359840b1c821b64156820511f504ee08f840f081a325409086d906d622fc09d84150a7e20f44c7413b9ac62404188891d056a23840cc917c823b1acc208840f112a225c36c8db51c821a9c09d411386de0cf4319811d0d2e044c16782f711460604499430d8d4644d20c0c34120e21e7442087990ff6060217bc33d023e0dbc08e8113059e0d0438786970c66100420686bd107e2104424880b0ff61ff417b90131206153c37583151226112c26286670d861b1471685990f4e350217bc11f067a0dbc08e8113059e0d0435e88410f320bdc35e88410ff61a5c38780470c661acc2088401081e103437583e70d7e1b0c362868702e64544274879d102e1aa43d185ab098a22a432c842d1a710b3e34b8633115a24fc19b830d205a0f8446683b3059e249a186c3370f861f043cd87fb0d36060617b86eb07ce1b0c0b9411386de047434b833d0822103c089830d127e0cdc1c989571b6a1a8c4d88181071e0f843e1879b079a0bda0c0c3d10db20cf41da818111990e4e1d88de7071f0cdc8898858861b0dbc08e8697067a0d0435d8841067a044c274836f023a1fec3cc86970c661bac1f38de70d8605cc17b892b1ca60c44481891282e73f843e7915082270dbc08e8697023e0cf4387823f0822103c0b9841502261aa47e08a631b6a1af486d8120822708fc19e836f023a05cc08988570f36210c16d903320e2072444342db871e24fa089c11f008e0cf41b7811d047e05cc20a86970d661044207840d0dd60f9c35f85e90d0e044c32c858719de112c67541138b561a5c2dc811311b20ad46f388f912260c4449541138c660cdc08988ef056a2b7c48689270622255a089c1e1031a0acc20086bd145e20fc087810910162b7c37583e70cce1b0c36291511c4a205c40d87670eb639c416d890711a6086408987a30862166216dc0b704fa067461341738d2e011c38782b30d660074012898712620d0435d88410f321fec17b817305b616e432c8901016e2c240e480a085b717e448042ad8ca219f20b9c6970822103c35489830d0e15a435f86e88243252420a8950823b04741b7833d02e60b6c4ab8fc113620ec44c386931bce048442c88871b961b041f04173867a04741b783410d161aec4258dcb02e62a1402386b30822103c1ef868682e70d0408f8121205a0ab209dc89f082a229a08ec36f023e0cf431986b30b56390435f86d9023a0e4c09d4121824221e209dc6bf0aba10044d188ad12ae0ec409d88870d820f843df87c10f8a1eb43fd87fd1c1a0f9c2a78173098a3ba209dc40f004a121409d8995038a14fc466411d867a1acc72087070db21afc352836f047e188c186811d1f7a0e84486430d92ae0ec4159840f081a221c36083e10f821fec6b3898702460c3429088ef0a1e0ad47e689268c471acc72083df8d7e0e4e1a0876a86df0cf4387823f13960d0435e884110961e646e583930c460dbc1ef895886df0d0438786b30822103c36c8db51c821a24351894113121a6c32f836f115d188e38783710c4625641e88a1c8c470dcc5768fc712810e4e08f870f13960d0435e884b1b9620fc208840f081a26d420a8989072625043538db512b20f7c1b8837510be22bc09185198616124e19087f087bf0ec41f0439386821c3c487839307c20ecc1d88929062225621c9c2e306820dc41bf8373115e256436c831106d6)) (q (ReplayFast.packedGroup 6 0x17f421c8017152a06ae11a88d2825717a435986cd055a0074015812b03560d8c2fe801715f2240447c810f10d506ae35985e91ed606aa0fccb13135906ae0fc86b30d9a0ab465a802b003a04ac0d5888f10e22be451641ab8d66123401583a7016e06ac0e0818b05da28b20fcc6b30d9a0ab459685e9029f047c516413b88e6042a08fc0171645047644688c70a8222c2085c14f023a047c32d810b0bee04ec76c869d0cb211f400e8b0901723b1478f85228277047c08e865b021617dc34e86590b723cbc016801d0412053c58480b70275053e08f811d0b722cd209dc11f023a196c085869d081e10346f5909a821711f42428def021604740a7801d005604ec38d414f823a053c6578ed90216009438d81cd1d4a07e20a7c651023f042c38b823f091e0b6c08e869d065e44dc8e985c7023e053c0858025090a1034113862f04020c2c8bb82f6844f11f42428def02fa089c15383c70e390cbe16d85c721b2047c11f814f0216123c246847d0822102c242802b081a2e0c2f4832f145a0bb419380170b5218bc15380c3031637bc6908b0f06b623ea197c32f064a28b218fc1cb1bd50b6e18f811d029e042c38b869d0e3a1bb416d431f823e08fc08e810b0b06092c17bc71d08fa121426981f9969e2c2208fc2b3087211f411f848f023e182451690d902160b6438e411f856610e411f811d02161044207840d063e0ccc17b86a5195e43642e381e10d0e1afc08f82df1ab2183448683451e1a1e04488834520ea0c542a6411f823a0ccc17b86a5056610e4208840f02160c7c86c86870d7e32bc0f085c7023e123c00e8025090a00ac20682cd0c5e16a410a81cd0142270c0fc89cd124e221c3098625010a112c60143338216047418f823f11a50c7e208840b05b21c6434e82470b1d0bde115840b047e00b400e820902162e0c38b423f821608fc38e42e3856e0aec48b423f823a08fc34e85fd1db20b6e0e681cb1bd6148a11fc10b0e2d054644b8de7115d053e08583f90e39052e208840f06520ccc71f4121852200fc7c4411d823a1964242811d08fa134a08ec3cf0216047c23e840b003a103c015840d023a1b8434f812102961c7431986510c92196c11f817d161213fc0af81a3024a02e454085c50b22053c2e985f102a211446408d3d0ab2341a0a8cbe117fa300c46a8bb6829f11342258c0482970734520811d0216123c24287150b92044c16c862f05ee28b416d412185c60c7c040814b079e047434f810b0822102c00e840f004a00ac34386bf0da6054438e8a2d1c7e192432d910509fe04040b08db302c60c047bf85b30a420c246a982ab066e256c4ec890d19ae103c20681210262143a090c60b107e21247058db90242053c382886f0c2e220a19bc96b128a24b45698a2e82a30f3c08e869f081e102c0a884fe863f011c2e4809b05ef0ca4207840d0fe1052e1e7811d0d3e102c207814b09fd0b8e35a909114810b6e0be8df08297047423e801d00560b6c0a587150b9216fc16c86b5039a072c0928ad5150228b405c8b088297047c16d8101021626c44b283410d7a21244258db91b96057c44089b112ca0d044dc83b7081a1c740a586510c92196c228844d010a0f940be823f1a7a1f8c64042db820226c4040815112ca0d0435e88491b72052c0b1888082a3047400e802b0e2a172404d824b0736072c092411d823a042c08f81510e350b3e4e689b9128619ec4794289840a269c4cc88d0840b0814461853d118108162a085491315054620683f904090486445831f11a1047608587170e3604744d28ee7139d0476206840f038e0734290850f06620f64090811d162a268c2a088cc8243123401581cb038e06141fe83ef05ba0dc40858411081a19443248b090b522d3c2e2825303f60d9c6ed812106fa0e14495412191621504451411d87fa011c0408b510b661a2c206840f02160734290850f026229941e941138b922bfc2df410b8216044c090871f039a148a085c11d091e044c23e81210c061acc08f8411081e121420684d30e3e0b3c1e582db02fa0bdc1a781cd0b7e43846ad8aff0c1a1c1c34386890d4e042c11f8521010204fc0a889a3134224cc48f88c310fa1aac35c82e3067620fc4239145105a18f431f844b051232120a8c337138a24fc46688871c2e0ce40a8876110550cde35c8847109220b46dc8e17110a232c18fc34702a106064d88a651101042e359812102260b3c208840f05ee04742df8aff0e0e1a1c344871f039a047c08589ad136222044ce887b098e0602085c10b023a044c09086b3059e104420782f70b7e2bfc38386870d4e1c7c2b485ed1cee24f417dc385039622aa085c11d0226048435982cf0822103c17b85bf15fe1c1c34386a70d121c7c0e689cb136a22244a0856913ae042c17cc1cb115d0bde08e81130b910b6e08981210e3e047484a423f847e11342258c06847f30042288d3a83ff05ac2e4412183fe047408986b3023e11f4208840f090a134c11f82cf1dea38fc6118c95098e34841b98e9f02410b3e242811308fa134c08e811f0816103c20683290b92143c1678a4f23b10b3e08f840d16de113454a809b0a4108fe0ff86b30d9a0ab408e8113023e10442068937127a10544988ef508720ae42df8d5b122507fe35986cd055a08fc0ff871112590ab6208840f1f3908fe388896a83ff) (q (ReplayFast.packedGroup 6 0x71c14440b98396047408585170212053438b847d082200742078485005610340a886a3061a36d4092835104023b4c7ed8891017237bc23980f305662c22100c48f08220e64181913082a3042423e811d0216145c288814d0e2e123c301820107f2348c10488a1115a2194345887b109236e41138d63112e0dec0a88894844f12340158e9f03110826246802b0412071c0c242099a460df46b1894b129a071c29f88b88403047408585170a2204240a68717091a00ac13d81c707f206146b182010bda26844c9853f119508064d689b112a23aac3da415385aa0e74530414d8212272c085811d0212145c44483470d7a042408e810b0a2e22242888997109236e40a6894102a321e40808dc8829b0424085811d0a22265c28b8889026e0be409dc3470299047608e81090396054c09d8989130e227c34586b910821fec44e8949071a3a7a09dc11d0402082408481cd0276072c0a982eb044e104420784ed051a22bc45688ab222e210418387fb114e1a946da8dd506e20542146c10d110e221488b888910821fec208840f0d2a0c1c440889d0d4a36d44394227821611243598109091e11f42078485081a32c46508def08e632cc5e19025200a423414641538396047410481cd02120804113815285030a0444f422786e204ec246847d0d66123c20784850056071c39681851ac6089c1408afd194237bc659863b0c720a3665b8cb91c8a180a140c87110ca043c44a41538396073409d810907b20fe4652887102a504ee00e802b027509ee44285ed1101089e4c4889f06fa2522104c201023a042423e848505b20b3416a81c5039a0fdc6f782b302161034104847301e5082674f810905662b741048caf03c224344808e6711a50826084890f005a3a7c448801d041a3774798801d005a083456e8ad7144225544a4895112ae236c18389f684031c4c08e41c5891e11f416e82d50c11047608581cd038a1124084848d003a00ac206871705ba0fe40e581c7024e061410486511cda20cc08e8201044d04760e583d90239080682f804302121c5c3198b6d021a080443e422782fa10345e18cb11942018c64c420987b2123401580d707f2072c0e38185160604720e2c10909a21c5a09dc1cb024d0426084846f021504464b3837512a5042608481c50e3a04440858411005a007420780470b7a16dc09d83a7074a2cfc71f8cb5165104ee08585b70b7a0714088802d003a103c2068651027605c405b81a30392066c1068eff0a3a143c1b683211452089c65a8cdc8403222c2a08866838b072c088c40f081a071435b8111241228b2088c10b0222071428a801d0a22037423e80b9021200ac00e8127091a335c0c281cf07b204741cf876510e2328473c8715194632dc31d8cb2838b042c08880d70192042422486e10402082414484a7035a071473e8633099a14743f487e709d238443e68d730c922db48588001017a2ef48228bba847f0a3486742098212044423e801d041202e2100c109022211f400e80b9040208262fd8e7d051108066a2811101ae301401c8109051207140e3810b08921b8428e871d09d218cc8ce841682230444085865108e605c632d8b08822304241008a1902221be437a871d039a071c0b88a2d0d6e0a220b8c01d05d610e456a8deb160605c2100c48d005639f40c24171805600740928047113e225445588651472043c57c41118402042a084c70f0222042435986cd055a042c23e802d003a05c404f85bb0422082411f82b316123fac05c819b039207045a783971b521cb41138f831a4508fe104801d02221acc36682ad005a042c0b885bb0422027c084847d047e33ec5848feb0172066c5a78397044d08fe04f840d05b23a7c079822795a623ea104c10b02e2027c08881090d6610442078209056610e471f420988fa007458481a7017108062398b0882e3044420684110e1e042435986cd055a44dc09585c11ab632d438882df1cf63362095c41108162f32088c70f0221047e1d38a608223042435986cd023e044405b813b16120acc16884391caa2bdc13d4111823e1c4408486b30d9a0ab4085812b0d3e04420a7c14f112a0dd4495414f86fe0dcc44b4111803a00ac0968449091a04e428a81c5030a358c0a78171127e26544b58111115905c688b884b1b9605c41008895125a22dc1ba872e840312340158185100a22ec6f1889882e322e44a6853f1295053e4988987129220144af4139881e103428e8a09039d04ae08486cd0df9047e38881090d661b34156810b0822103c71f86f7074e10e4159817d05660c9c192831b06e211f4208840b08e603ac871858f04a60a9c08f8a3905c638d446b411f938a24f40fc8dd082131acc08482b3087228b2084c6b30216123c23e8109013e16ec2de8607145a08ac2f4840d06360c9c00b8b6f152a094c137807f15810426085810908e6042c28b85e91dea005c2068b6f0d661b341568b2d023e10e4208840f0d3e36d454a82011e9208d465a8ac111b6236443488ef016e0ce4526888e82131acc36682ad165a17a40a7812b0216103404e85150bd21acc36682ad089210441008cb50bf617046ad8a2d0872005c65a80450802103417682e114de2dbc54a80631e923b5c11a8ac10e6a236c46c88e311c223bc46b81d3016e004c19d84d505020ee4447810902e204e2100c5e906c6) (ReplayFast.packedGroup 6 0x48e04d82db147e16f416781230cb606040e282dd05f2196c04d85bd03c217a41a082f7107e202c70582fd11ce23c446b81fd042a0c541ea903511e50bf631982191042165c2e785ef2392205a16ec2db147e048c04d85bd136223bc4e5890d0ace2084776880d07420e443fd88ad113a255a0e2c2dd038a23ba16ec2dd05f3259456888de85bb086c15a834111ce443c8c781fc82470b3c04d8a3f0b7a0dc416e827f05f2243447e890f1cf6048a17cc2d70172102c1438d0085ef37d46ee86ba85bb0b6c51f86330bd20b7417b82f9081a02e4205809b09a2349c15981e1089229c47d880c70f0e2fd439b8d8c85f302e4205809b09a218cc6218da5046a11cc5fa42f78c1a0be216ec2dd0136134405c840b0cb633fa16ec60d0c660be2167c09b05b628fc2de84d10c6602e420582dd0e26192416782f7030233fc30b82f985c20be43f442f787b202e420582fd1a620b843f487ed1d061e5479c82c3058a08d417b42fd87b2185c161879105f31e147d842cf86e224441cc82ce85ef02e42058c4917f6031c37342e18136112405c840b081a39fc26684a51a590b6e1b882db17020b84171c3990e3d0b8673b89cb1ba2250216dc65b0172102c1708cd305b619241438ce685c300b4012809b0b7a164417b822901721234205801d090a00ac106820f167e0c0c17e826b07320c141c881890c920b8c17086170dce031417c86b3166623cc15a896e85f3011c71442f7813616f4246802d003a00ac13f82db041a083c59f830304d60c141c8818905c21924171c09b09a218cc22480b9081610346968cad189234c40c790a485c3026c31984490b9a0b8c25482e121710b8e04d84d10172102c2008ca718861d7c66242e18816011c31980b9091e12343f487ed1d06209c75386ff0dbe2a8472a80af15790b6e04d84d10c661abc22480b90816103466f8b1d19c2334c32484a519ce13342c985950fd21fb43f38e110f2a209c3ea8b9b208a0b0c87c8ea70d260edc2b888010f4201a4282843485b302e42058d3285630b4c2a890930ae10a9e247847d22710a362db860884a31044205801d0cf243bc2c7422781721be42058b43168a28b2100c0b9081631120e2c2b512d505462e688d50bdd026e0a8809b038319641004151813602e420586511a66054405c840b0c9234d20c0c0b90816192468241518c1a026c31980b9091a102c01585cd0562196c6808151198e3b6c0c581851e4e07240e585231dfe1c6a0a8c40d081602e469484a709861004295913b08f21f9c3a584cd1d362c2c08ec0cd18f50426171810912d1044e05c840b1a01026e1e780b9091e11f4205809b12f2044c344869f0d461a9c27d897d12f6180c4ba892f06761aec2f68847108232ac40387fb0ae615b417a86670dd1044e04d897902a2042c08e81131ca9054623e848509a5044e340814b013625e408e80b9091e11f4205848509a634bc0898a2d1dea34cc31a863b1a6a3404097882f054231ea089c0b9081609ec69a86390c6a34040898d32829702e4205840d1a51044e0e2871e813711f4242811309a6026c0a88b35029505462e486a3081a047472a81510cba0cac0e68f2c813711f4242811309a6026c0e041518e0e073438e411388fa121426981130381052e05c840b081a47645ad411388fa121426980b90822102c00e8025014241bc752825102a2044c2c785e9163e0a3489a4113823a103c20681130302143c00e802b0652052c77a8eff1efe072c38e4181881e103413d92091ca9054600e8025014211f4113825101720204247840b0cf21a2434f86a30d4e1c7c38b86030b7e0f2c6b28131030234cc38f847d091e180c0a88b8102a604ec26385ed134904ee4e2893d027622aa146c11d09f63954012841108160c040b0858f0de21c7c18f828987f23b4a13dc7071cd9089e23e848509a6080605c840b1a5d070605c8b0a823b2904205840f0ce213fc08e840d01722d6423e848502c6134c545844f16b905c610781f919bd054613d8888823b25e405c848f0816121435a86b320d225dc4bf860f16d5042e05c840b16b628e43c140b981720542084c2b5124903ce1c186688173042405c864902161344206883301e6196c328817d0b7a1124319871b0dfe3c9c2398171023a13343f687eb104e1cdc1008139016e069c0e04201881a05141008c8314662ee2100c201041300e47024201981a302c2bd8be4823b02e40858449023a04e41008c88823b02dc0d3811d1a410806246802b028a07240c48c05199a00e40d78808838304741558e7b19f503ce05c810902161c6c268865108e605c432d851709d205f432485bd089218cc246847d0822103c015840d01e6073c0d681c109f636d40c48833044e438c1048b6d040200e45dc420982fa0aac6908d471c6608244494227881a20cc0be822714a60a247d28d111a921e24604428982fa3234647915518dd089e2068833044e31945d8803916d9089e200840d040233c46748cbd17ae33cc2e680631b3508062668a1b16d9070605c81090e36073c1eb91350ce61c32079c201005a00740e080b70336069c0d1820d1ac621e407988b3196a317c0d78cba841302e408489290706245a100c1510b6e042a0a8c10901721c7a0a6c8eb1d5226ea08ec0b902122bb447d40f38172042455740b9823a02e408587130a22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41443eb8e831e7202bc7ff8ce1031a4184653410b8172102c0858bf4813f027c20680b90816349c012809b089204e45fa810b1886048c85687db0ea2042405b840d0172102c6938b5519fe21740648c788247103405c840b095a349a085c40d0172102c693809b0892391c39e87d51b99027e085809f02120fe413c409f85b23b64012809b089202e4205840d016e027c06e8cfd0c7627144d689bb11561a342da88eb0c1611cc4238bf3100e08d466f857104d6173c2aa8d190eb213343f48e110f0a47342f8409f8272027c089810b85aa04261758f7b0e3d027e25280250136112405c840b0c762bbc26687e70faa41440648bb4804b042404f809b091e11f40918651013e00940858ed306921c7a085c02505c6027e01282eb0b22042437c8a2d064644343288583054e2a042e040258212042c04f80250ca2049451681cb0531049605c847d081612146f78b1e82170424328810b013d048e14682a68217072c38f4109804a0b6204fc09f016b026c00e802b025a145c092409f813e02e42058ca8813f102c01280b91a66102c2078651013e02d427f848f08fa1a7c3518602816b21c4140409f8ca211f4205840f090a027c37a84ff1bde026c05c840b163e2c6428a8aa50e39027e32881cd0e3d009604d809f0b6e027c2f48411081600944e2890b1db224f419d907110821e6405a812b0b1e271c3518985021229cc34d8885039222aa084c9c7127a0dc4747838505aa354445540b58b2217a404f8025138a242c76c80b511d6086449e9071108e1dfc41f8e0b101615740f08dd1029a042c37085f5103e1e5c091896902120dcc7b241238b220f6438882c31392375c6fb86670b2d042e49e89c705f63a3a05ac5bb0135009604f809b0b76027c2c880b9091e11f42058485016a0094085847d090a0b741b1410b8c52087a012c09f0bd202d401282cd058e09441b1871c804b0acc04f85e9016a04ac0f0869d0b2202e4247840b090a18b40128ed905aa097c13081230216236446f88d720e23744308821b107e0dcc1bf8c4910163e9c0eb85968247123c2c884850c5a02e4205896b127e249c30882db1a3a2da472a83730da6255a085c21920ea1de43c0880b109641c40df89130cc218442cb4025805a00942c88229013e17a405a812b03c22434469825111ee0b7c1a2821906c6184451283ed07f6244416d8779066a04c433540b5816a0acc08584c30e3e0b3416a890d11a623dc1a28219129d042e05a86af0b2202e4247840b005a0094242810b0e2e1c7c35983f7059a0b543168229121a243c46988f71abe3ea41a282190c223a7c098883f16ce23ec1dc87a0816b28c405c840b1a0202e4205863b1a5d027e2c88123016a027c31985c10c662e042f482d104ea18cc5c082d1013602e4247840b004a121401581fb029e042c81c90690c523794383918d1caa37f4354871f0a2e071c0a1414f970217a405c848d08160074015871f02a6073409280df038e061460f816e813f02e40c089c5135a1a342a8809f0ae21fe48d1409f830216442e08181016a2e0409185e903c2053c159827d016e22ac4e3809b089202e4205822b013e1c7c1ec8d1b17ee1e4c162414f8172102c0a78d008303060404d81390c92053c2de81230bd2070417087e91d063ce4089821503c202e4205827d03562e920c0c0b90816026c268840d027219240a785bd016a048c0e282110dca1b8c0e082e1055a1fa43f38cfd03021f542528264855b1034091809b09a21d6405a85bd038a053c05c86490272084437186e508160b843f487e71d061f5410a826517f6391c62442659c221abc04d84490172102c20085cd173615442b888010ff2202c42086b911de268c23c90bf0a4e14dc398913f150d085605c864905c21fb441387e70816032469a88dd18f5084604d84490172102c67d8d211a3a2fac17091bd0fda1f9c61e88270192237463a41c58172272c4da88f10d1a0ac209cc473013502d609c80b5029f164432d8215121502d609180b90816346c51880b502721b8409185e90b22026c224840d0422053c2de870f0e2a06040e28759200613341ee83db0fd21fb470887950be217d416085d11042202c408883f10c6443c38289cc829f026c05c89c5135a242c2a8868d0d7220fc423880b100e20840fe857111d6086c0f0809f150224946a982c90c62053a108c0b9091e102c2428b5d1a62192431487070e223a7c15691f912d102d609c86e10422070404d84490169084609c81230bd216444e289ad121615442e0868d01722a0449e9071108e201c8f88570827302e423e840b090a18cc09c860d0c22084410fcdef207108462c88211042b0b442e042118b2223dc16585c08273164431980b908161704518813920720b44165890d120a23dc305918f0f5d04e604d86330b22048c10a85c1013e0b6c2f4848f005a00742078485081a18a4383862d1bca3bd438882ad043e0b2c80e851d0272143c190825314c2084210ac47d090a0b720a7c14f06f1048e2f4847d0822103c2428123042a099416782db1c7e0b766f7810a85b702e4247840b090a41a45b542cf842a10442078637059e0fdc14c87831c7d0b3e05c84110816103c5998b311c7d099605c8371091a00ac4e2890b07460e9c1ca893d11560624517810104c9085605c84110816103c0238b651c7d) (ReplayFast.packedGroup 6 0x22c635822b109e17043a685910fb244a2195c44f094a46e2191c06319ce31fc4908024829b00e457790cf046a053218fcf3d04f23582180c44b089e0c0463d41718c1a1294202818516c62d7c5fb8d010c7605c20c2c5e9098605f45738ae3177231c401c863b03090c5662e817d198d0c460be8d32861b44ec62e430794d63152182cca103f6316a17bcc5905ee2eba0a6c039089e1294867821902990c060638bf685ff0a1c3fb8eea85fb023c3c282db022f001408b42fb8942127c69942f99a6a18e468042f79e7a3122170c2e110b90bb680282e98a56442a16cc1fb0b9a129431a844b1cfe1fb44138e07190e00e439582d885cf00dc6bb42e38c763a72170c28523521d2a09dc09f02750b7621484fd09e90b6e1438fd485b3019c73f86350fce3fcc6b981ab1fbd0b5e01285630e650b5601c823f8c7608fa169c4c302fa323c8fb8c7085a300647fb42cf8b362c02166ccf719b207ec63342c78c723c5a158c50102610ab6606863917c90a9e61b863918ad0a8e67d8d8f17dd050661b8c2f1b1e2eaa00ec01d02810a8600e8d98853b00743674295803a12520f9c01d03e500be00e802e850711ac7b34197a2f2461a003c7851c222ea40038fd5209a0a0c0cb428d80ce12943a587d70fd221120efc63b228507466bd827f208501b600e82a500da029402481d122ee15740b585bf01ea077a0e8c01d009201b41529177045605ac0e881ec851309b42c186048503092c2c18643223509d684687e904cb3a0c3c287ba84c309fc715425f8496446a128c06d060108a6033881282ff18e40bf42279c123aba10fc285001d07ee25581fa842b19b482842119ae61f547ef854513fd083e7e7900f1cfd05fe1488ff2801f0d6c29581af1f0e1d2c3b48785001e05fa106c7e90fce1e146b99120840b129483d885c8403129422580450fa2386c20c82b71c05003e007825683f73a6c8078ace83f3208c8a741d7850e173431c908d20061fa470887851cc641120dfcd730faa06fc7ef41c98d6a1f820e2ca69223d070601b87e90fce1fac3e687370832105c04581e5161906fe29f904a83572bbc10d844f219e3acc1a18abe830b12942278405106e2bbc70d8b6d219e1fa42a8856510423bac40684d70a52200a08ac1151c850606252844f1c362db45888aef219e154434c87eb04321cdc0818343146505c68028aef0fd21f9c70887850faa174c5d48d811dd62d3482586c50d26154426d416f806e054e2279000829f018c252844f080a20dc8678e1b0fd208ac2ae8762829b386c8c48b6c82973d748a1810b045618cc2c88ea08277074c2e9829d22e104e608d8836826b08c443041318c86177c2608a450c5a0a8c8e283530a3904b66c787330e6e158c847412b80ba12ac01b90d11d6613347f9822f046e1fa43f38e110f0a35cc05e8135077e1d4c0e985d3209a17c42f786c70d26158440184070026137c77541258c72044a091c6f11e81047e29180690a41046e02e84ab0fce1fac6b98737017e02f48328f9b052a0a4c09a8d7e822b130432185df0542098c123911082270a1c11a87f482230bfc78882c08213189c7a940b98332239205ac32d0a1d027e17382e90e4102761df813507c5026e05385331cd501a63518e74805b173431b85588057046c0018114804b113c6c6401d804a00ac8fd801c804b00ac00e8025044e00b44b3806905d60bb449c837312a501a6012802d133e007437a8a2d16321adc4e0853d132100b600e85e900d100ae00e85e9005600b4034c6b500d100b60158711004a270400e85e9005a01a60928a2c805b1adc0e38204805700ac23e848f003a1c4c301802d003a17a4012809b0822103c2bf85ad1b6a26f44df893912a61b1c1bd8fc4805b0d24144402ba112007604d801d0b6202e4205801d0136134431980250892103448382d7005633f467f84a515de13345ef87e70faa414421b8c6d0002031c8008c32805700944de802b137e1a2c00e809b0b7a23a41a286ab0172102c26886330892103401683d90e2627046948d2f16be129426687ed0fce1e543ea82c3086e1aec10b83c100d23f8a016c025137a00ac4df868b003a241c04d85bd11d2259c15a89230e360c444a9837721d900ae00e8025120e0b5c4de809b0b7a23a41a285b70e1e1c544d489c105a6212c6e5802b023e22a2015c967076e40bc1f28111056a18c4491401d804a026c015801d0b6a241a00ec02b004a026c00e85ad120d0076015801d17020b6200ec02b003a00b4106809d0736042204ec02b003a00b410680b9081632d4671402b9462009404d84490172102c206809f005604e404e8d2b17f244a403187d70fb63a0c39d87511c8e311c05b80b5195600d40458089028e0374064813b1a0631f415b8d7a813b04e4015809d004a052c08580b908162fda085d129019736ac723409d88161034015809f004a02e404e8c41019618ec06e8cfc8197026c05c840b005a007420689bb0b6a16b40b8409d8816026c09c802b013e009422480b9005a007404e87e70faa44a48288ba5176a032c5ef863b137616d42d6820f03f22f4a04ec02b094a026c22484cd0c76080406e81128057027c012840d0172102c693809b089200ac62180d701ba03245fa8cff18f2018c258881520a100ae20680b90816349c04d84490056042c04e80cd18f2)) (q (ReplayFast.packedGroup 6 0x5e2078c0f1029f035c79b8c0a81e3035c5f280d718162f6458380d717ee075c306804315322fbc0a7885d05c2074c17a80f10e961d342ee82010ee21f642b5821503d1075e0078bc28323158c0838733146505e60e0821c829f1014033819110ba053c5e9413181ae04c20b8cf3d19e904c606e8171026205e46608bcb05ce3d2c65f417982e204c40bc81d71e9633620ebc4a5080a0b5a0bcc1d7094a1014102806305ce05e41a0420597ca45ac0648bb883af003c252840519420bb45e1417181ba04c40b88f37199d061601a81d3030905c6098817101de075c6058d13006a2acc7a58cf483af3cdc0984171801e32845e18cb702e2032462d4171893e003c0188205193a18e42c5826f1e1e32e2098c0d702622fdc0eb80dd0bd204c45fb84a51a02401431d87e91c2244746c08ba902e21a4c16c8d3483af04c469980dd0262003c6548035198e03bc6808ab319c6032463d8205216a0be20e2c1a723a9061611a802505ea26ba0a7c74b00823f2a098c0dd038a04c42f484130986053c6608dfb0629053e2f484c302fa0144007830518b631c402180ef0c76035c0cf8185029e09ac0eb8c76860b0ba46fd80d706662f92174c00f1bf632820e2c13101ba0712169c0d318cd07ee0718bd8838b17a4261817d038a0b4c63341c59bf605ee0e28cd88263037409881e1098605ec0fd817d1a260b3464741fb826205ec17480c9060a330462e81fb216a3342182c26f00720144077814f066631c431c90b519210ba60078cb701920c1485a8cb882630374174803900c60204252833b1982333c65f8d8f046a1cd43998737219e1f346b987d50fd618e48588419086e10d423b8cd109d215748ad85910a0204c462e433b85d20cec17d833d068b0324633433d867a0d060648c70867b03bc01c8ab286770ccc17d43398072018c2028fcb1e290cce0778039044e29a40d790b1021a43f217dc03900c6020400784a5196e32746508d8f046a1cd43998737219e1f343ea87eb0c7242c420c8437086a11dc65c856309d215742c885010262316a174c0dd02f5089e033822682f705ec16ec0d717c905ee064817a8323010c0fd8067080a21743a5874d0f9a004c3ec90730832074c0ea8acd20a105ee14d81fb02f62f2c0b3885d0e9a1f644ff850120dd05ee033800f035e3abc295874b0ed2035c6058bc3181a03bc583817b03222fba16bc63b05d21332166c0391366217485884190e9a35cc34c87370fb21f9c09a9064843b0b5c23b420d9bf634020cfc4c302fa2f945dc8dfb181503e67568ed0801f035c06e80f9059a112c22782dd089e112c2248333041a130c85a8f9317be21743a58785050a06a4224842b02be3cdc6db90c103a6003c290852304ae2f24270850f06ae04fc0cf40f981f2083485a821d0666040417d8a9d15322f945ec885d05c2074c022874b0e9a176c2ee82010f9a1f642b584170fbe27fa17dc04f0856068c10e833314d242c40af84e9236d03e610e833300ce0b3421581a3009e302c68989b31a9a42c423b84e90ac61ccc8418e5b028a03e216ecfe517f1087619982cd05f60ce410e8fab0645087610682cd002e087439990b505f63eac680802519c508760d186430bbe02ec6b987d51fbe35ec82881ad04fe2c842c88581240218ac36686b305ba1704580870b0e2208748b24339859a0bec7d58d3286670ce406482cd041a068c0278c8f177231c419990b500721cd463387710f9a08d40e990b11c9a07a42748e5c867303247f28c7a866f31cc5dd802518d10cce6478bb918e242d40128c66859b035c06e82cc865f2ecc0be8bde8657432c3bb42cd841a3f9402782cd060237ec6808be50ba6019c2028a691b3642c4660815f095d0c06225844f17ed0b36180817084d337ec5f2420d81ae0b34106826918150b3610682cd01ae3032166c20d1fca0b34225832381ae2fda16ac22b0fe50b3610780c90537035c5dc420d81ba3f94166820d09860a6c16a817d1a690b561668fe505360b520d5c03900c6113c25284cd1fe606ac3f385631fd10b562278d1519220b5469a429b81920a6a16cc63515de164c357844f1cfe1fa4261831516be34041738cc90ae214b42978f228537040422784a51cfe1f9c3ea904b0fd61cdc3f487cd0c6a0b646388c7b0072105c20c912b219e1a644fe813704720a6a16cc44f1cfe1f9c6b98ee105b234020ebc42b03ad0b3610682cd01920c8c06e8d128647113c84687e71ae63a6c64742cd9a9608362f4820c84d3013c0d180c909423e44134820d1f560c8c166832f06562f4a197c22909922ed2195c1fb17610c8e2028be917f62ef45ee81d310ba112c022806702be1d2c3a687250f9a03b476a42cd979e08a45d9420d809e068c1348f910192057c79b82cd0aba0c8c1068cd900c6204c63843238192068c7c8804f04d2057c68a844f064600e41958419004a26cc63542cd80c6013c0d182691f2203240af832f041a0b34636881319a50b360af804f034609a47c880c906560b34031844f0072022c115815f080a0ccc31985c10b2244a43eb87cd1cb6106407681e500250cce01c8063089e12942028b111c362db43f581e509d2049c0768724841b113c31c833302263184106908c86670cac01282cc865f057c02781a304d23e440648d1500c6113c252832300720534319832b004a) (ReplayFast.packedGroup 6 0x5e4227803d094a02b48a187450e7a1ca43ea90ad0b22435c69a903b18f502f60718bf700c6113c01e84a5080a02b43a2873d0e821ca43ea87371eba42b48258089046e08bc35781371a660acc01e8a7f027502562608c7a80570bd40ca802a808b00f43aa4025804a01140078c36808b025401281531dc6112c252863317ca3e5c3a087a51b7e157439e87d5204601fa012c00f017a30bc04a80bd03560804319817b040a003c0128bab089612940964025841a112c02282150832157420b84e90bbe11d400b800f094a05045658c1717561ccc15280250faa05c41584215801e1f4c39d8140841b003c62b4205889611d400784c3175a04d4812821c82f7025405e804502f6112c0b38a471e1241ba0bdc00f02f5080604a80bd001e2c443f5873702820254252844b008a292c5b641ab8992025209ac17d183102f605e8153012a2f64079cf971d061fa43a087370e7a1f54225906d0e4e1a64252803f03be04d41ae40bd812a1dec0a980bd094a112c01f81df1e721d0439b80f30e4e15748a1863320da13a439e87d50e8a1ca43ba87951416005c6068bb90bbe0a942608a9f089612940b8862d234e09fc164822b1c720af40e9825703d20dcc37c82a282e316442d08433203a13720a9c86d012903ce261817d066d02f62528095089600fc51a4095801e02f404a80f302a630a40b88ba3006e018c227800f094a11a40d58c390b02080431985bf0b92164411590ad1e0e022a100c4690b0200dc5778f9f219d06ae01b8063089e003c61d8e7f0fce1fac3ea87371e9e44fa0b8c00f187630a40668a171821054e04a80bd1a2a025466c809502e203cc0d5803d1a2611a42c08be5089e018c0a986331f663d720d5ca7f089e2f920b8c0f3012a3cf468980cd141e31c2079cd01012b0254079824302e202f469a4171812a03cc121809501e602f40b88f3d1e721cf46b981ab019a217464941ab819a45ac648417194163032079c0f319c5053e3708a3e81e7025405e8cf701e618e48b7817117b103ce07980cd041903ce63385cd0c72019c74d829119da1d2c3a78d691d0638446648795015e411436482c321f21a4c0794095812a052e0078c44812b02540a780bd001e0a9c62b80cd02262eaa04ac0bd0296053c05e800f03560204100809505ed06ae00781ab18360b1c5d041ab88d2003c03381ab02fe113c5d685810ca20b542e441ab801e2ae417b414b801e18ec62b8c170b9a3a6c14880670e9635cc6b48cc90fce047629c84ce804b12940128f07209502f605e81ab029604746808ce314162fda0e6c20517ed052e0d580bd0296005c10a8469167a31c40e68d12842b02f40d5814b042a3cf40668c8e842b02f40d5814b002e11a410a8a0b18162a7c0e68bb8842b11a467a8b2918ce07362ef8643084212742c09201014a13040e6414b842a052c0668c708297129466c8be5007a113c031814a842b0854114842b1e721d1440e879508d2059c52080cd009a18ec57285210a4613c42878321065a01c411582c507b22f1c71c4229819a319a10ac20d1e721cf4252803d0f7a081431d800f080a08542f4864909062f0c11482770ba610f45034229835a06dc42a8bca842b08145dc420d97b20816252844f0066077a0d5c0bd001e311400781ab186d073614e8425040a3c2a0d5c1ab0399081600d82ce84033cf40668c18839b005c234800f0382177c3218421093a160490084f709e2109400d82cf0399075e50f8686839b305c5658f2b054107060078c548357003c0a782e701e205ee0668c16829f003c61740bd82f602f403380bb094a053c6718f390e7a35cc59080be829f053c66c8f390e7a35cc2528067017e09fc3ea8067094a06420a7c14f1e7a12944268cf4833f0d5c0768fee832311b40b38a410856192429085230a02138421d85910c5616fc383920903c505ee0078c37017a003c6228c2f1e7a45ac62a414f9e863ce2098cf0b084103c60078baa817b130c00780bb01d5010e1888c8e801f035c021800f026203c40f0819b019203747c88c8f1a26302c7a582cd1a65010e07880d708923924180400f81ba17a4261814f02fa003c25280bd18e2316c31d8043099a2db43f387eb09d21f5439b80d72142067a05ec0d7029e03c41748043094a019c2f481e1080a067c6fd8b37167606ac3199025099629a420c85eb1e2a11e429d8537168e02f20a7c0c901e2053c7a58c7a829f08340788e49089205ea078c0f1089e112c19180f1089e053c06e80d701e2113c5f2863b01e2113c224878d0aba12940648bb900ce384a0c2d0f70a4105ee7a580f181ba0324078829b01e20324638817b001e316c1738025191e1cdc3f5908d19222c1c0c28c7682f70d14078c0dd01e105e60718bf681e303c40bc817b02f2064407881c11a2a3cd48d741c18262066c029849f02f21e0c0c880f108562cf459d8b3719b204ac3198fb908d219fc29987070e3a432c0e687f0832305e416e417b82f634020bccdfb01e303c4033817903223cdc66d88131a2d064679b8067038105e607881791a2a08a466c417982f20b740788190838305fc6a5419180ce035c0bf8c0c81e306440788f371a2503c60c880f11e6e00c467a419181e205e40788067001e12942028d0119b232840e08a69099642c40c8833882f305e44d58ce282f30bec1668067080a))) (q (q (ReplayFast.packedGroup 6 0x25436d818281e701140968013026603cc009844f00c63b343a08737104a08ac252873d0faa42b42c88839008a009469991fd05f103ce022812d17ed011600984a5089600fc02281df1ade31c2022c045002600940f080f3017901160228013007e112c085812d094a130c08385e903be0cba083c013025a229422580250986041c5e18f9720da3b8c39e87d5002e015431984e917722fbc15685df00ee130415285df153e00fc22584a5203a05c475d862d04c22f2a083c17d17750116009803f0896129426180450bd2041a022c013208e00940f084c30086011400b8013208e1cf43ea8d750c66112c7cc87ef0d3213a4096802503c212945f28bb9153e0ab431c85df00ee0a9480e851d0a02464a085c12d002604bc0858133839a3402085c10b025f00942618289008503ce009802503c203ca022c0f3008904b6012842b00dd047618181a520c1043613281f8821717a400984a50986112c01f810782fa077c63840fb89e2108a07cc6390bb20a1c05787450e7a3a0c41387a30fd2047430f40f18b12092c730831e813b092c8ba4089832a3cea015c26d0055004e00780f901e2113c00984a5080a0a34775808914aa08443f340898a7614dc04e4013801e3154012808904c6004c2ef80f1020e07841598039030218cc22580fb14d210642ae8f1d172e04bc399906504560ffc8e282de820f041c0e040fb801e03e604480d3182d0226009860d001e0224078844f01f230dc6228039047e1d0a07cc00f011203c42278013004a01642f28a6b0b1211a44f191ad084a13c427b80f91bf6315207cc44f004a07840078b39156e2ac455a8c1d0d0e00d409c848108f618cc383812e81e310ac012800f175601be025824b02ce11cc050806f01db11cc0b38185148d02260078c1701da17a400784c302fa3114076808900260094007858908d246b461b8c210c7600d453a90ce81db003c60b80170112018c22780130c1a009400784c300ee130418380ed0bbe160c3219069186e31140a6803911da0a9461f901d01f61f5c3ed80f10f9a1cec610841701160154274822b05760adc75d908b01f2309c179818d0f6d03ee01c8063089e1294856904b0b2214048d3851d045613a46be808a81e3003c00980250c86177c01c84c120d2160c03b8063089e1f5c3ed87b90f9a1cec839912b0116043408782bb056e0e2c3db83870dc2309c1ab8e1d1cca06dc07d40ed826a311a044c00f236a305a009c00f18ae004c04480d3038218d407180f1001e04ec60b4097a2f60092044c013001e02242258c450112113c22480f1004a162402c84270856059c2788ea500de1fc2044c089001e025c076820f182103b673f87e71ae6003c74d8c16812f003c60c8067187205fc60c4089801e022422791b4811303340078c37001e07041718405094a2eac73f87e70faa412c3f6882705fe1fa2009c00f18ae009404b85e903c2101409680ed089e018c09982b3021602240a58039225606040458343160a1f2c3f390b10832295434c8f151692004a085c097021504ce04b80ed00c6113c0078133021503b6007812d01da003c0128583094a130c2158141089610bc5978c131866092c31c8d950e9e209c0cb4141801e042c033813382fe30da096ca6b0049025e0078c5701a6025c2f48107001e0a9c01c844f004a078400784a5106e2bbc0c090cf16da386c3f687e7158a2b242c9859504721a6441387d50ade412c40085050a061cc43d085d52315041e0128a6b0295040e2ec9162812f0334012800f0b062ebc007802501a62e8c21584c3020642343f688270f2a18e4252914f0b22034c5d186510b8208ac04b410388923d9c217409f851e1c0c310409d968e3f7a015c64521510096007802b004a30ba044c44f0e661cdc5829180804b040c0968025006e018c22784a5080a29a420c80891ae61f5404f81bf1af63f7c856904b08ee06cc0d886af043615143f487eb08f21cdc30a808b03fa08dc3ab4089889e00dc534841921621a6403184050e661f9c895808b08ee08dc0f28f150027004c099810709b2080a012c12d02060094015800f013a311432a8088813b052c0a08633011311a401b8063089e0acc3c1800f094a027426581bf15961ccc1ff8f590e3a022404586cd028a08ac2918fb72091027601b8063089e0acc25284050fce1fac6b987d5013e06fc39b8d7b1fbe42b480f808b07fe02745334141806e018c227800f080a2bbc41b86af0fce027c0958c548277113c252840515de20dc3f38d730faa35ec7ef904b0c2a14fc2a2900c825b009401580d30217003c60b4103804a00ac00780ed81c62eaa05ecf97008b112c252873d0e821f5439b87a5215a0d7489590af1b7e08641a185510d32040a015c0250056112c49a402b8056011401281fb004a0acc019844f00ce1014723810b0e7a3a0c357809f0ee5011601282d3005702f402280bd025a0094071803d015a1cf46b98fdf1af61d043ad87450eea0acc1d58a9f01da108478c86fb09d22f0c5f781d305260bd40158dc103d103b6071803d015a1cf46b98fdf035a1d143948067094a101460581d30ba6413439087a306ae05dc076852503162f2a096c0bd025a01162278044825b05e401240bd817a04b40b786331c8e018c22784a5213904b60968024826f0ffc796412d81a619da05ec025017a) (ReplayFast.packedGroup 6 0x428a087c1d3050a3c8207cc10f01f20402087c0b9209e043c0754127897a177c32190690afe15d42ff8f551f1d043e321859f1d8e0b2c22f85c6821701e47ab40f9817203e45ec80f9000633ac617810b024e319a085c0f90006413c67540f9817203e4087810b097a3b1c2cf827f094e04a422490c508862ee402d8d93017d04a66c58bf70b3e190c6dd87268217043c07c810b024f3b1c13f8128821703e4099810f01f21144097810b18e2049c7af4133a09e362c63d412f840e4772094cf5b14f5049e02d8fc8821f03e405c8bab006e042c60b805d1d8e190c6c5827f188a4204228874b0e9a1f3439b84191e0a4192085d04f01f1041e25e85df0c8e41a42f480171d92167c22f810a80f73f2403d810682170a7c83181079a9e288a07cc0b90006041c07c803d17fe034c68482351e721d1439e87410eea1e940938d2908a2105c3ae8f5d09d20514005805b03d20bcc0878cb1025206342608f29034a066413f810a824f03e4001810701722ffc0698d091e721d043ad87450eea08d401e86451e3210844768cb109d2033c68f41078bd2005c05c80030bbe049c6268f390e7a1d046b987670e6e2ffc6418b7b09563b040ae844908a206b43218d2924023eb40838cb11efa332a093c0b9000631340938003025e2ffc8ee8d08825f129c001803d0bbe2ffc6418d09199634a402e81af1f42064c0f78d1e824f049c0018d09000647745ff412d8456021a093c0031a12000c2f4801716f604b4694410b9a3e1ac466540b9819a02e2080c0031a7103e60018c4c8173035c749800319d6000c79e864311da02e2076c1271ca208ac16840b9989a34a46418d1f1f2e1d043ad87450eea1cf40b38473007e190c523852101da13a4190813d083a157488d822b019e32c402480b91efe277c66540cf85ea065455d81188197138427f40258aba106a001c00301ba0092001c007189e009400181151e26001c07180f88007001c62780030196000c05d802504ce107c00380f9004a001c1278cef1b260094323826703a1032e0128267083e033c0038c0501960402067c025000e033a07cc0f91a5d000e001810a825b177c32392010b0211a408381b5037242ca085c007189d040601280071a5e301464484ad00c611347a6903a819f033c64440038006001c01280d31911000e00180071a42040408581951e3232ca085c0af0bbe0094323920105661e0c39e8d731fbe35ec0d6827f0392041e2c0849d084211a4212801900360b3c34f8f0b0da6186a080c025000e34bc07180bb01f3457c0b64003800e333401280d3000e313c0038d210006001c64440bd807a00ec64d40038326089c72b80031bfd02e632188ed01ee058c02481991d7613cc239809789263dfa036c0370179015e7578cbc806306dc05c4025800e34340128c4f216a33bc0648c8901ae30140338007006224846c78d2e804b001c686802500ae32240038f8d1e3234ba02bc0071a1a009405284c100da30140038b8b170e190c2ef85e90c1a015c67785e501f234bc2268f9700fe37e4836873d04621a6404b40f9893a48044db829d2041015e0198063000e3d24697849d00ae160421284491c2901b6003802500da0944677406d804a001c79e8d2f007e3ce43a2877517162e1c32185df03c211cc03640bd846a213c49080bd0e99009600380f91a5e190c2ef920114d6107c01280a9240903e60038d0d004a03e47c68c8881f300940038cb3007634342f4860d019a3014031844d1e9202b403f8df920da1cf411884ed0faa2142063c16b02b1025e3ea8d551b99009600380251a1a313c85a8cef01ae301404b80311a5d025e00390b519de035c04b8c04817b04140434097889a26aa022ca1f1e15009632185df000e34346598c4f191242d46778f37008234bc0638c05089a363c11a87350ee21f347bb80410942181c13881d323423482009c1a31f21003e5f3862c800f004c0038033012e02b43198025008a1624009800700c6113c252800e812f004c8b78006801f1cf43a087d50e6e365c8564007804a01148d88025008a001c2c49195002604b45e1803b001e303431a85cd17ca02b471887450e52004c00784a5080a03e405e4007804a01148d88025000e45ec0224007812e1d1440e8025025a003c0038449008a16242f28e2315362f9454f863b1e162ea4370827a812f04b40098fff1785001e04b8101000e04b41344101808a00948d88013000e04042eb8ffe82030114096802514d62f1204bc0970089001e0228097025a001c74187e920d6003c31d8be4801f0094096804514d6302a003c12d0026003c2528405020e001c05780ad1ffe00140808cc3177206347a880f7036e14940c183570ba60972080c12d1785001e0838013020202b47ff8005025a2f941b88013094a18ec83580070fd1041e0968c0b004a004c09680451ffe3a345e14101815e004a07cc0f906fa40fa05ec635002600940f084a504ca0a1c3c888231d4e2a8c16090f90586165411e8dc7205d011602280bd089e004c8b4828c81e7040418c40bd808a02ec096801317ee478c009812d1f1a2f92022c0bd18f6034c02240bd808a0acc009802503c201ac05e8045025a02560698bb8808b04b400984a502160114079818d1a0231ec68d8bf7060206540c98033146a32a46638d3501ee06dc7a8815f078a)) (q (ReplayFast.packedGroup 6 0x2a545ca802d15c1060e2f98687030604ea0a7c04108ae01c4602814f158230b45618159046a314c31b87e3182a421c84b85a30b3a141c2858e3703023cb413e8feb1425053e60284831c8e1d043ad87450eea2074019845719de2e1c6598235032205642748d47019e053c5cf4041890601c40208c050b1211a48ba85bf045616446278d390066391c25680630e7a1d043ea873708760ea40434169864205a43f8404180e201020a7c14f1a410646291814502ae35ac2ae85c91fd6367a0c7c5010317143c21d83210662164412985c6827b2134644409d9e16148a020ccef189e34e46028cb3046a391c20280630e821cdc02081f080e3035c04e8071027a18dc7498d46827b313c0b38071009a11b409e801f0142008c523801d89e20074290413d8c6e11b41158a4709e213e405e80ad0e8a1e540c58e5f08f612046a390690b7e23d42cd8f0b0e0e20bc09e871c831713e405e84f1045618dc2d78d470aee11b405687450f2a14840c58a412412047a0c5c7070e3a18ac09ec3d91d2101c604e80cd00e2059c236813d1582031c290413d809a05041158e9302ce11b424180bd015a1d142908795018e0b0457082911729031e523804d0282091403986b70a16031c71b871f020a3ee46d4847b027901c60668070830b12d4426407182ce11b4523852109e2059c026846d0d6e143c1908329065a01c41158c4f19de34e46448da51e7212b403384ef04fe1cf46a387d50321060e71b81058e121c72014c029020902e622f859f144616fc115855d017106061fc909e82ff38dc77e417b88be055c285852082f3017470941779b46115c2d38a2304a60c6c0ac41099c6e1c7c38e8f2d021247020b8ce37154d05be277822b05221d1c2ae85c30b222a8c41188291d061d4475c41638096092c0a040698146127c25f845720f21e3403c84430b3a425c03485130b0a053614e87170daa053414a413d88be17cc22090d50a0e168c2ce8e3f0e3e0fac1f9813c82b311a43e48ef70b3e12f400a86b70a0e16fc74a8f7503c5055631b85cd052212dc3a384ef1b2a15ec74d8b4b21f2187410c90bf00ca0f0c3ab415394963f820a1cb4b02731d44342411d82b60472098c5e10bc604c2099ccb9031e315a097c28704ca392a094c03908a2386a08ac265104503d62ec80f521e9041e11a90e881fb017440940f58f16187a065c4b703a6176414b8ee4818b148c0658a4e816f117c099813a8167141c21f4077833a061a03ac12906ce029c14a402b88f62e62001c1070bd2000c0a9802b0de2190c2ef80b3098241a405b85e50dea1a1c0978b9d00ee0ff407e8e368057177c32180b70b06387485581070bd2000c0a980b3022a42d401584c1025e2e741ec906900ee0ff471b8e2900ea072c06290cb04fe39b48e2822b02c603d45818d1f1a120af43c8878f1d0602bc3588c24825f041c2f4800302a6055437a86430bbe02cc2609069016e179437886870b0600ac09782a500ee42d40ac81430c020a8480e8138828701dc0b78249042603f6714807501fa40740a1416f80ee13047b48e73238a031479481bb1d6a1bbc4fa89ef13d227b44f989f107620ae43d94163814a084c03a81f282b3190c38e41558c861c7a0a5c8a51785027e259809e820b00640a541018d660402034c6b700d102e622889d28083010408240b3816e160c321825f016e42d40758159016e160c1319161017202dc05985830c86091c89982631c861d9402a81d920fa3b742f285e90006041c0a986f10d0e055427985090a39056605b8281016e42d407580b704c6190c12382df0b0638ba0a9c01716dd050e2848142829b1acc36b868709ca138c28f414b89ce007600e850e820f02dc2ef84bd0c86167c6f2814b020e0bac19380b31231041e32184bd0bbe167c6f28a4520d2160c76381db0e22471408382490426143453b414b8c86177c05b85831c8612f42cf904f001e0904727414180e611846de413d80e604cc230813b9f463f7419a40f981f2348209cc4e509c6147209ac37713c20ad44fd41338d6e4502083c71f0e0e3d02080c69f1b6103e66278195196502e6323829f0e163fd205bc0b9020203e458380f9097a167c32185df1bca41a40838643097a177c2cf8de5016e0c9c48c410785661e0c03d40b981f22c1c05c8003020e33aa094c6dd06d102de05b8133026902de05184a11f1e01e405b8128817303e458381070172000c5ff8139020e03e4001813b1a12320c09e8d291f2611244d5413d88a226aa09dc0dd01f104e606480f8826b028c2508f8f097a177c7638643027104ce05184a11f1e14c429984bd0bbe190c8348df3026504be74f910706d102de05184a11f1e14c4299914b0bbe190c6f9835f2146028c2508f8f016e19142ef812e824f01f400741078c8604d4093810701f2028c2508f8f097a177c76381398b3e04a4112800e826b03e405184a11f1e049c03c8129897a167c52284470dae14d2093c643097a177c83480f9014612847c785310a6617a400b81271be6181a093c0f9014617a400b8127025203e425e85df20d2028c2508f8f020e17a400b8133a14604cc37a8f54826712f42d2855b03ba003a094c0f9014612847c785e9002e177c05b8129025f17f437a84bd20d23d5415285a50ab61ffc31680290186060a094c0f90146177c2f48017024e) (ReplayFast.packedGroup 6 0x14ec4b140cf96762cdc08d8c708173033c0148d01029a3434253817d1c1e2f9463880b9007218d473f812916da1fac2ae84e902a105360bf8d0c819f035c04140c78aee060205cc0b91a29020e01480c7010605340c3845507f20a643c180cf01d5061e014808316123402063c187005205fa041c029030e020c3c180c702fd020e3c1808302fd061e0148d0c829b00a40a6818683131ad42224187986e34343c1818719f6001c6808d0917ca115c7238745103a120c0ac817b194234540ca90451ffa1b842ae871f012217242df83fd1ac9061e6868783000e34040638d088307154c688414d80521e0c686814d02fe104c041414d805234340be878302fe060c0a68c1105c602e45d1414d8c6a383c41a8cd9029a34520c1cc37094e0eec5f2417f800e34220b8c4490b222baa0b7c795104e35cc0aa41438a5606bc0a1414b8072070a020c24b08c5002e70988170016460a014c0410052052c69941659dc2403c267414b80522e3c02080431a8a001c69f814b1816289c05c8d4a8297001c0418d3e816700046ca408388c2059c290817b148e2904283808308c2059c5208a4702f63a4c891824502d638dc0488105020206946d440839682024477d81fe8053010404180290166052a0a9d04f1a69052e0a580d717ee054c0648c7a82a718ec2538dfb00ba46cc22487231c25052e0648b20816702cc0be80290c76129c04180d7000e052c5dc8c83007204a42288b6d0aba133427487eb02a31cdc060414b800e3a0454d8a9f17fe05ec0a68c0d055628146ce81708183117c70c40b382fa00a425380c101662f647408c668167001c31d91f508ea2a6c54f8bb917fe11241578c0d02f63e5477b85a70b3e288c71b805b0a0e16fc115871f21ce1a7413f8e691d9100a60208d2f008203040be8c89096a301402e8b870106028c05988531dde36443a5874d0a4a455c1ab87cd0e6e066c0c38189037200a40a681c71e5900a601c8d39005211345198417028a454a059c17d180a2e1c5c58cef032e3f9c3c48d390892167c25e8f950b4e418c0598021002a38dc38e871f0296288c383870b0d3a094c80e86fd0a46069c0b28b40829b167c25e85e508be05ec51180b30b4e16fc1248587030504e620181391dc1025e0af8f010a4213cc01480968183035c04140af80220a143a580c081231c7c1e58716810701040488083029a02bc0418091000e313431d84a707762ffa057c08301220104057814d800e34a2057c083012206c431d84a7007e001c7cb91430e8211243d281670a4613a47f0806f19d5024604880830c760104057817d029a054c87d8c1702a23a4c62b415382c602420a6c0af02fa0244041863b094e00fc8a1844902c63e5c3a087a51d2604f47ec816e827b054c67b40af8082311404880830082129c066884d18f5024658480eb008231140418041229618ec2538b6117ee391c0198745228620742248aeb209e05ec2d1817f1a69020e09e804102fa34ba020c091010601040038d3e812302bc06b8041010602bc24f817708ae3924064919b1816323c67a8d4b00ba08d404840af815e020c5c780c682031c7479683d7039d033e57590970b3a141c0c040af81062e3c62a8c0b08aa00cc2418159196e352c0808d23202e02bc3a2873d0e821dd46b9875b1dc2323c0c78cf5046a064427480ce82030fe438f871d0de63d4c6d78ebd01d5020e08080d7008204040418f4b000e18ec5ff8ceb08d200dc11a81a30f19020e0d5814d0202010422b878d0aba127c31d84a702ee360440b881d1ae61fb426681b501062ee47fd8c0c8107020c11a884f18cd06d66c0881f0f2e0b048ac8287192106ae0348100829b3c0c080c041020205340d581b1800e31320b7cc6702de33da0d5c14d019a001c253884d19050536026863b08b2053477980c683471574805414982920caa080c041036204040038c4d000e120c31d81a30e8a33ac5ff879521e20f6438f86e1035506c6020810102f6120c22a863b036206d413e80eb2296389c8438c2f17562b1c2d182351c6e284c7f58f2c836b11541fc82990e3e052c3798577158e06047858bda836318ec0d18745103a1e540d883d9058609fc34180ea83631c7c751814a83473ce47ff8c9c829717242df8feb0b3e3cb2080c1a30906278c27891750456001c0d88c4d000e18ec0a587450f2a0b141ec8b770e3e1c7433a81008363001c1fc871f0dc231340d5c007035600cc01d8bbe835718ec51d414b9c8e052c05741a388aa16246d1848313c605ec23d848109ee13c48ba85bf0af20924120859f03060c943408f2d0e1a0fe48188716818f059c063906e808301046a2418f9b4612042bc847b0b12115c7118aeb02f613dc27885a322ea09240c14071a296024c038413d991212d409e414f850a28aa03bc1b906ca01da0a6c277121104f609e8c4e80e312fc84b8aeb0a26155c0a6811e808301c4020818f029d065e6778d47141a32220c7cc05093e05dc0c7406980a6024c034418f893e368c6778b871a8e08d403487e31911053e0208f4b00e2010423491e50f1a15742bb907909e230146778d3917162e1c6598235006e12b403181811a420bd40f5876f0eea1f5439c818f0712021a020c04100e2053c6d184810af2278c27884f708f6162402c845702f645d42df8249048216442cf81830126)))) (q (q (q (ReplayFast.packedGroup 6 0x127c05187830bce3ee4758829d0dae39b2062c02b000e342404b849f018a368c66c40c59a2a03f463840978056025c0158c3718e23d1468a40418626344a015c04117ee010401580948173001c6004095800e2ffa015c0dd0f06010401e80950056302a04acc0d012a283c5d54065933602fa025c053093e12f422a80570f1a17cc032404181ba010201ac037006a327a020c0410f06012c00380271a51012e020878300950106069804118f631147a28d348083034c02040ab8e8a3a0c41387e9154605c473f4041808206c40038c831e8a3502020c783008202aa026cd6d1c8d01063c1804d0172010464885cd0c6a0fdc0198e310dc23a1a020c04d0172031431a8e470e7a35cc761804119a1031602680b91c8e1d1440e8bc71d1102e660b805d18ae18d41fa85cd0cb60104744871d184e1bcc6d781af1192366a026c5e908aa02e401980c50c6a3244723805d0e821cdc02640c5817200cc0628c910b9a3a2a062c0b900ba00cc2f48f47009902e660b8c5700ba17a48bd8e89185e1b8401b804d1b0a411205ac6b7031102ce2c08d7908aa127450f85bf0d6a167478540ab894e00ac6a58c55191e00cc8f0402b8caa00ac2c08d7908aa0ffc37882991eda3c2a015c58108aa480401585f30261028660b8c5701fa30ba04ec9d514b20214509409b8c9205da04bc4c300f7000c00e4073898601be319807080cb15f42c6809a80af115407d40418cb60fd4744813705321bcc020404d9d12196c1ff871d0d9a36a437e85230b0a05140969048808301dc893847f0081012e32783ff053211a438e870b0e0e012c2bb811f02ae40746a785a11d41012e32783ff0e3a1c1c3858469053242cc2df81570b360272020c0191f7100f625e84550be619342cf85e71bca01ea013c4bd08be17cc2a54023807a476c05640218caa117c7b1401f952204ea00ec64900e10026025800908da01340b3802104963a947da801f00460072010c009019a012c06b80270c66010405c80071a120084626404181ae313c004804b0172291c278816720de143c02083f9027e37b40c683610906033405e80ab0e8a1cf43948d731a8e015c87a8d0c804301340b3802080830334020804b80120134013804b02810106020814c809716cc2dc8e3d08f644ba020c009009a009c2358041028216cc2dc8e3d08f63ada020c0d7008206c462740418012009c31980410172012a02dc0c71ffd012e0b3806f009a0082020c0091e7a02a407880091e7a02e405a8d4519122e245c280c71a8d0086003805a8013009c328802106b2002468040218012340406b80c5001230dc0b3802100120194025804102fd0196010800919b2001c6848e931a2a3f646894021801230d40048c6f0012009c32481828013035c0668009188a31ec01080831a690086032800918f612ac6228003109a34ca004c065004e002460b8167004219440038c4d00e6315475280b28043001c7498c4c8013009c32880a100ca001c01080270c660024648804319063f640b18c66801300fc00380090096092c0a08097015900267cb80ed0e821e943ad873d1ae61d144138795007e12ac8a1844902ce291c29084e909c22d0477d8101083a41dc84082c1058606b4004822b07b2073c8c3871b031a164437f81190c42079c67b40978e7a35cc3a288270f2a2dd404b8d3e81db32e465b8fd91939028601f8065000e000c7498c83234a34fa024c0c7015900860ad804900ca009c0038021189a305c74980410166194462a4021804e1944076802100ca001c0d2815b0092100c01386331f2e1d1439e87410f2a1e9405081f502823a4c11582c10202129c648804322e63172080c291027a352a050cd3f014233aa02dcc83000e350402d8cea81db03140ad804900ca009c0768e930082448c13e822b0b66291c52d84e9020231540598c168203009c3198f97083a04040218cf5224a352a080c7410f4a15a409e8b25018e319a076c0070eb23134641884d1a7d019606b8064818f1d140b7873c80cb0194062c651004d019669780270172291c0b384e90c6601946288c530b9a05cc616804b008201ba032c359004e02e452384e902ce18cc04080c5085601cc7528d0b171a2e446458cf11a923ce4892873d20da08cc1168d7308a636545a587dd00ca06cc3d040c581720d640378d0b191634ec0908d4881731924013405780ae319205acf3919dd016e578844900b502ce61782af18ad02867cb87410f4a1d143ba8049106a3f8422484e901d9015e02b806719d100860b38ea50042047202dc2910c723ce46d2873d045635cc050805b1b29025e5bc809681330fc41f48334812f05546a0409198c2339c041c291096e17641328d570e9602ca013c0711e7a009c230807302ce01c40018a410a4205ec2918a3d1d4a141c041912302c213ec04b82f1064a02447964097848a05ac71b81051be63dba048c04903963dfa013c0710006009c041c16708e6148c06286730d3e024404c402782ce000c01381cb08e614842918f2d09c202d2013c04902ce000c239806f0a4628f4080809709f60ff4184802680e300a46898083005202e4029849f1a1a028c3c180d702fe11545f2878d20f213dc0388c7108aa41e427b84f10f1a157424f822319422cf47a58159018e33641878d1519f60bd431a8b9b103224ec40b8d7320ae) (ReplayFast.packedGroup 6 0xc741e48e3f04f20c2c10540358082115c5758043001a00ac15984c3006a01162d98070806b00340158043003e129c020845715d616441598277008a00d403982350b4601e425f8a1100ea3ca4085887f13b901d600f823514260acc06183d51402150450a407398622a0c67c4045a35a057c2d785ab0139010e02084c30006005c22b809715d501060068043008201146998051001a00ac7c881c5033631ec68d821f198d01160648041801a00ac02084c3056603aa020c00d0056005c0228c471c8e1d14413804100c312a431c80c1155901162618003012e421a021c00d0056010c022806119ca31f4142823500ba007c8d94061801a338c006802b00c208d401b82b30986000c37384a118fe12ac02e908103a62cac874874b0c661dc43c281ed03d23be412b855d0b960dcc30382711a390186006812500550116261805f0006311c672804518f9017e02f80911855017e0928c7f189201160878f3880870034015804319ca007c089804080870034015804319c6130c00181131a69010e261800305660be2020d04f1a6d00c60928aad185500a60148e47185500a679c811318910086006802b003e129c8cf8c5480271944059400d8042003400984c300620acc00e8c0c80430084014805d0956004c228801f21d500a6010801309860acc0be800d003a3242013c4c30039007e15984c30c6600a2006c043008a112401880070082004c26182b302fa0034013860d00be066c5ff8a9f15360abc5ec806117de0684155847b08fe367486580770132084c80e801e80c32a6c54f800717fe0a4431c82b30c1a235482286e102f60aac6ce8ffb1c6e1e3c38d919705823c9c1c1822b0269017e0188043008200342018143179501160208dfb0061010e01882b30026130c0be800d1771010600680131815003601380130042130c159817d144e01040038a271906010c8fa8451211a1fa43e68039095218e45b684e90fd61cdc3f382b3144e1834633800d18b613ac22f804518ee09ac155828714910116228908d0fd2289c57187ed104e12a431c85cd1c0e04a42af803916da1a6427487eb0e6e384400385f10dc6148c4018145101a420c046806100be08e485f809f0ea50036028819b08a2028c02280f7218e00341a688c50a4a1992021c5cd08a242343f38a2708060c32020c2b30826010a013c01300e6009c5d5801300e6130c159802702fa0102013ca2709860acc0be863909520eec60b4013800e009c5ff80130986000c0504013947a009c5f780310c720acc25480750986000c20180c917720a440098bc320ba2f2c0cd8f9117b219441558a5f019614ec7d2401397720a440098bd91f4a032c2a380f48183112476f409788be025c84b40758986000c03a80a1804e303203ac027175601d4013804108922bac84b85e9002e130c00180978a16452c2d18651021101d60188027175600fc6d64027804e008400384c30006025c6a0402780ea008426180030142324401380c108a2295a060c451007226cc20c855d216213a431980c11c3e214a03ac0a100ea130c00180c918ad02860108097807211442f48403095218e4846812916da1fa43f688270f0a43d434c85d9012e135c23c40978f0a0a1c7c280a080eb008403a8097000e130c0018d40814302842ea84790c3e187436485511e49028635686af0c41025e228827480eb114425387271c8e41b41dd855d0e8213a43198150806301cc06e803080e701cc0188021005609345d54073806203740108bab0056130c010803101a6000c60680418aa62ee2018cbe5004300842538b3b166e00ac01c8451098600c40be8d1318e201cc04b84cc80630084018802b0986000c68a80751942032463880a11982066c7c88040814300e42288ec301de06bc3a589eb1f02276a03ac031019201d204bc12b019d01d601084c30006345463880310026010607e8cd88063025c51e8021186e008467d802b0142129c0038d090082064c6609067097e057c7a88031078a11fc24880748083001c6848451208e1fbc7cc87411d0613a42ae87370fd2010426640a1812e00840158a3d000e31c46848c3705ca33ec2288b3b01e6328452881950e821fbc7cc873709d2157432880c0812f008401584c300e218cc261817d1a26114463884ab00ba08247f9814b0e561334094821706861f9c2b4823b1ae61de40ae8b3b228901160279028804303740104027895612a46484021805628dc0108783004e06c2010c0d30041010631980c0804300ac228802102da06c2010c02b08a205b40208c5500420282020c02b008201ac0d8404181a600ac0358c57005601ac3d880390082114431a90591c350106015806b18ae11446438c2e805700ac5f2804100563402020c041012e00ac0038d090986115c767878d15d616ac0384041812e00ac0038d091c4e00ac0038d09008a01040158d150b9a18d402281e1186e001c684803316762cf459b80970f06368c22b848115d63ed42bc85911e161afc0268e3110b61a4c20484070f5101160158d15012e33640628d13093a001c6848b3d0f06115c2c08d7915d6167402240c58952025c0158c37000e342425f86350b9a29fc79c84490e8a3a0c055804d15d6209c3f4827f0aba164485d810b1d7a46b430c8cc1035a328429c883a812f025c01580c5000e342425e8b3d00a6)) (q (ReplayFast.packedGroup 6 0x2d45d540b7803e02d607280e300f5006e004801a806b12d43a48034816702ec25a8b21057d02be325845d090212ec2cf812721fd02ae68a8f8d1a8101963c882c0800b017c014916b0029000625b82971ff2001400080648107020c5ef40a985de000a04dc199029101265f28c0b153a2a6402440178036005c04d804900f102966c98e9a806f00dc02e82351ee1023e0478785022e0962050cee10e9e209c09c85430af5001e0039052813f001c07c409d800e02f204dc007152502660038b92812f001c5c54095800e3482049c00718a102460038b88811b001c5c24079800e301a03bc00719e101d60038d3a80e7001c6874069800e3432030c007189d017e0038d4480b7001c5c34059800e34ba026c007196501160038bc08087001c6044041800e351a01ac007192d00ce0038ccc8063001c5fe402f800e33a2015c007189500a60038d38804f001c6834021800e2dca00fc0071809006e0038be2802f001c54b4015800e33ba009c007158500466448007800e130c006c0e30011001e006800717ee007c00b8015001a00ac00880070026120c5dc8a99153a016c5e14015802a003401580170036004200bc007181900460088015800e0252008c00700222eac2538013001a00ac31d801508aa1e342ae800a802b001c5dc400b850a002c6c04011800e010c5d54007803e130c00b800d00560acc0758015002e001c6268015002e129c008800d00560acc00985e90986115c5758591004201642c48fb509d246b40388c57184216cc006802b002618ec143914f022238ec411808505f90086006802b002618ec00a801718ae044c6174017801a00ac00982b30bd2130c00e8017004e0324014805d0192129c0f08027001a00ac15986e7017e1d2c3a78e110f0a209c0038013001a00ac31d80211a6900a60068c7a802f00340158013056617a4261801d0192009c0148013001a00ac31d805d094e0acc37380170b9a05946b485410a7202ba014c0c9004e003401580130c7631840898c7e804f0324006802b002618ec01384a708d23d2c3c6855d237600340158007002618ec0bc8c62804f127c006802b0566026c22b878d0aba3c0c064800d0056004c31d84a7004e044c006802b002618ec0bc8c66804f032422b84a70f1a1574006802b002618ec0bc8c90802f003401580130c7631fc00b8ce6804336045d4869305b6453c0ea8020802f12ac08340158026003401580a9002a001c00f8d41050e005a00fc00d0056007c00940178c7609cc0184015801a00ac15984c301d6004400b8589001a00ac009863b002a391c74187e9218646b422b90970a1601640498aeb0b4601e425f914b1c4e0294013827f1d7a042c7948b1b037a38a409980ff04260d5401781f70069009e2c4863b235a115c7da84e900b2389c72387410eb61d143948795058208ac0428cb9022e3f5200bc015002212fc7138013001a00ac72387450f2a18ec67b823504e643c413f83b302163af422b8aeb0b4601e425f914b1c4e3ca40de83d90bd20acc261848300e2011c2d981331c5227744f2835504fa0e8c1b8901313cd0056008845715d61644009800d0056391c3a28827103a18ec25485cd00522e7c30c827f0dc21bfc39f4011801a00ac0038013002a07840088c411c8e1d14413881d0066001c5a98b570c76007c2538d2d0b9a01340188b9f05161a4c010885b0c32102420387010f510046006802b0026005c013801f1892304c02e84ab0c761734770829102ca35a43a585390021009e009800d0056130c1598017002a17a400e800d0056004c69a8e470e7a35cc3a28827103a0784003863b095217340268b9f1dc21b843498ad915b605ec018827f051636740108026806301347238745103a2e7c34988270f2a001c31d8aa3058208c40104017801a005c0a940298156391a00bc00d002e3112013c6191c6e198a010c3bd2179005e00985cd095201e425f800d005618ec0198e47237a38c43a280ab08921b84413827f15d62c6c2c8866e802b003401580070026005400b8d2d003f17a41598026802f003401582b3098603ac00a800d02a50056006802b000e004c31d8017001a00ac009860d0c7600a43a28827095200c42248edf00bd004e00980150172001c00a8013001a2fcc79b84c3000600540098c03001a2fcc8a3802b174e007c5ea8f6708922ab200fc01500262e9c00684c30006300c121802a802b001c0098d3f002a003400380131e6e34a200bc11319bd005600a8a6b0986000c00380131a82004c006802b000e049467540158026003401580070986310400a8cdf0066000c69686390952160c8cf8265050e2a0c224879104b500562618003000e04946964013802600546054013802e0054009800d17ed006e08a8060802b010400d849f1b46010400d849f001a00ac159809b001a00ac00a801f1a96044c67a401b8986003401582b3004203aa00ac04108aa127400b81750b0235e400a801b09ee13c405a8fd703ad008602080210087115c3c68aeb0b5601a2010c04100f21f24010403593f22772010c04108ae2bac021800d00560acc2618045001a00ac1598041006a115c84b8fb50a2612fc03c84f70b1246b4283850b03c22bac2ce85a30086452c00b8e3700e60aa405b8f2902162a4413c8021160627c44f489dd13a22c9c4fa4073a296) (ReplayFast.packedGroup 6 0x22021c28b04620b0201ec28704ca019201bd009004d008e32884690842160401185c8806b194438e4031819200be06f80088043452c01040018002323a016c00118b900ae0008c70804f000460b402580022b9a00fc00118b5006e0008c828033000464840138002319a008c00118f5003e0008ae8801b0004571400b80022b92004c00100210016004801b00090026002800b000a0acc00480d10009002e00080e500210016000801f01aa2ee2000c02701be001402080130bd20004159800d0b9a01c40238ee10e9a1f64506800b004e013c051805d0102025c0078015080604e40508d9b0a4a2634019802901ee231404d40018032000403080e90056006606f80dd00d1003600680250032007c06c8068804b0064070800d05b900660068001005e021461b400d85660064012800c8033037c006c01f056602a2005c02701be009c002800b01ba01a4020800d001f004c00f8059141a3d2c00a400b804e00b400680dd004e006425a8013000a01a4020801f141a173409c8ee10142003c00a85390e9a01443ec898d0052117c0098005008201a414880bb0556002c52e402d802617a431980dd00e1009e000806101d200960098005000230dc62b8ac7159618dc2e68025189a12e422d80a9175600b400785910dfe3684831807d1c6e009a012c013000a000462b8c3701522eac7708a0d185e119c2378c450cb20092013c6590e390066026800101be3082009c01301be0062009c00118aa0064074802b00320394002801303c2000462b8bab096e017401b87e51dc20514224874d0ca63a643ec8027189900ae0008c36803300bc00980050082037403480a921ea006400f4013802600d402f802b005f0004030402b9f2206342508005008200ac04a81a90342013401980ef052e416a015c02b01ae007a015c00500820a5c25b8f9100ba02fc3a5878501ba066c03491cb0065004e01a8013005e00ac009849b1b8a34fa015c01301b6302c32c801301c2119c0158d4b1a66344c770846f004b1d343ec80670962113421b898d0b22140401c874b0e9a1f3439b8f9b011605140124013800231540008465188a001462b803d186e160c0098bab00ba00e4770874d0e6e3a646c48c4d045600c201ec583062d00d600a800101be30ba012c51b045613a401285c2805f09bc0174031889a022a017c46f0079009e054852116e21404270818a804716fc278822102d2094a00cc7290e9e3b82007c05d052235a2000c00f000a006402080190002008c00a4001803200042a9828300b1006607380a88027160c1258470801f003c7a280128003000402f400f803e003c2a98012801f2fdc0078b171785004e0178005096a004c68a80e90081004e14282be801f003c7a28035008600c401382b3000a11bc0078faf1d32128c0228ebf0e963a0c0098d251ae233440ce80ab003234d2022c2850061010e0188027000a352c0c2803181d200c40028d14807b12647d786530b063c6a018cf45001d009e007805d1eb6365200cc4991f5e194c2c08d87090e122478e860300322bea009c1951d99003e01880e5001e00c401e8013008a06540748043000a009a021c0051e762fa2009c013007a00c400780e908ca010c0248bcf01122f42024c0a517c9010e0078031007a0124021804b1d322fb2021c03101d2010c5f0404b832a3cfa024c00f002600c4232804317a901160028bf0808700c474c800e8027004c01880e90056020c5fd403d947a003a018c00d003d003e018803d0076183400780e3003d00f60188035800a0102018c03b01ca03a4024802f800a3032009c5530025005e07180a88027004c00b801b81c6039400d40178026104c015804301d22fa2009c41300560acc00980e5002e3e34013ce991805005e209802b0566004c0728185181d004e0048042801f002400b8042800b00ac3e38005090600aa002c005001e003401380130065009e01a804480273e2c007c01300f50016001801d005611a4001805f00560acc1d5803d011e00140158f33001e02740148015080a019c79c87450e7a1ca46b98fdf035a074c7658721033e4132007c02b0c9a16247b040058056029c0018005004e02645c7809300ea12d4029849f01ae037425e84550b4e015c025807900e641e403b805d09ee08d47348e6b1eaa16940074027800a004c030802b08d200ac004907909e213dc7a5802b0f1a127c0018027097a17cc02d80a71fa5009e037802f004e00c411a814e8027001406e83ad00250016030802b01ba000c034842b1e960012059c0e9015d02a60728008811f02ec2588e58801f000c03980bb050a439c319800e80db01b42e1408581ce2eaa015c02b000611bc054402b810a02d4015805901d202ca042c02b00b2037c622402b810a02d401580bd011e03a401c80bb1a2602bc7bc8d3e811f00ac62a40858056017a036c591091500ae05a802b096a01b4035884d0976192c23784d3090202ec0578d09172e1cf4723406d816a00ac07480df0c9612ec01c80bb08de380424080af189a11345cb87330f96419420c822b216d00ae015806b0039002e201805d0ba60a14036885321d2002c00a874b045602142ae8415011d00ae00e80dd00c1004e01580131b8502d605a8bf7016e02d460540b7816e061405b80b500d62f9205bc0b7017202f624d8b7c8173))) (q (q (ReplayFast.packedGroup 4 0x8a00ec0090039007e004806e8037425c0004019800200240be4013a10e0002008cebd0001003e0048068801b0354000400b836e0002004c0d30003002c0048b17002200047cb80468003003c015800b00122c5c008800d0002100c3a2873d103a004c00c84b30b9a2e7c89d87a30dc200b42928b7f1e4e4212009c00b0012037c013800508de2c5c00880b30c96006c256801e801f03a4004400d8016002458b8011005e009c0068049000900360058009162e00440178027007e194c237802b000a012c00d84ad089a3d240098583015a01fc39e822b1ba5002e006800b004a003c0578008801f002422d800f0a95009600d803d00220034002800908de192c25684bb006e007e2268e470e7a01fc6fc87d504561574036400d807a007c0088005003200bc0138045001a006c22680631c8e1cf483691990faa13a40a284dd227d0036215802b002200bc0138005003212cc201800d004a012c0008e470b9a18dc3a2873d0f4620743ca8a8d0a4e360c02185650abe200c40690bd0219012e74c8008808b00bc0138009000a0114024ce990d96006a022c06b000100f601e8009092e006c0228254807b00243e3803d008f00bc013403d801210ac07280050032011c00980e9005600f40118000807b08d431b803c808f119c00440458cb2) (ReplayFast.packedGroup 3 0x18c5468527010e200c19f81470ea5002e00381ad001621540194009802e0022000c001013d001e000804c8007000c00e40018002001c01440018032117c00d850b0a0e004c2ce85a3000e000432880208033350c00c84f900b1008602d8e3702461c7a003c00700420092003c019000a113401c8027004a0ebc018805502be3aec003842b000620cc00280630a3a140421a87d71d0602c4030402780320094215800310660014226803900c613a420b87cb0faa122c00c8591000a00e420b87d30e7600142c186511ee61702012c00f0906016401180051e920052011c03100c100868d880588003008400040098012)) (q (ReplayFast.packedGroup 2 0x12cc007800507b2002c72387450e82209c39b80070ca200d47df86ff002200a400982bb06ba016453580088027040c0074007800a003c72387410e6e1d144138795103a1cf402084b3000e00ec048808d07b2007c02f80430b9a360c5cf86930dc21c6c37f861f0c3209fc15a83b30aa2004401484051de2) (q (ReplayFast.packedGroup 1 0x1840048a3d000100260038651001e0a1c7668f3f0e8a1cf400a87950faa160c53582bd00b208ac2e091d30b22117c2458028800f003401180030082) (ReplayFast.packedGroup 0 0x1a001c0078003000a0104259803100c2000400f812e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29607 : (runProg 6 (evenMask 217) (s29607,get4 s29607 0) p29607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [24, 58] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h47 h52 h72 h80 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s29607 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3775,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z924,(R Z5193 u22 22),Z924,Z924⟩,⟨Z1659,Z6853,Z1659,Z1659⟩,Z2799⟩,⟨⟨Z141,Z4100,Z141,Z141⟩,⟨(R u21 Z1149 21),Z5982,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1892 101),Z7137,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z459,(R Z4336 u22 22),Z459,Z459⟩,⟨Z1347,Z6222,Z1347,Z1347⟩,⟨Z2170,(R (R Z7646 u46 46) u110 110),Z2170,Z2170⟩,(R u47 Z3225 47)⟩,⟨⟨Z647,(R Z4596 u112 112),Z647,Z647⟩,⟨Z1513,Z6594,Z1513,Z1513⟩,(R u116 Z2579 116),Z3515⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z5341,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1759,(R (R Z6911 u46 46) u110 110),Z1759,Z1759⟩,Z2831⟩,⟨⟨Z191,Z4160,Z191,Z191⟩,⟨Z1184,Z6018,Z1184,Z1184⟩,⟨(R u101 Z1941 101),(R (R Z7232 u46 46) u110 110),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z501,Z4398,Z501,Z501⟩,⟨(R u91 Z1381 91),Z6366,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R Z7706 u46 46) u110 110),(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3317⟩,⟨⟨Z705,(R Z4660 u112 112),Z705,Z705⟩,⟨Z1543,Z6713,Z1543,Z1543⟩,(R u116 Z2627 116),Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 Z1019 116),(R Z5416 u124 124),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1813,Z6992,Z1813,Z1813⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4224,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1224 u8 8) u22 22),Z6070,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z2000 101),(R (R Z7337 u46 46) u110 110),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u91 Z558 91),Z4464,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),Z6486,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u47 Z2392 47),(R (R Z7785 u46 46) u110 110),(R u47 Z2392 47),(R u47 Z2392 47)⟩,Z3375⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z4708,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u27 Z1571 27),Z6756,(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R u116 Z2695 116) u124 124),Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1133,Z5599,Z1133,Z1133⟩,⟨(R u108 Z1853 108),Z7085,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u72 Z395 72),Z4280,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z1254,Z6138,Z1254,Z1254⟩,⟨(R u121 Z2093 121),Z7523,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z3158⟩,⟨⟨Z605,(R Z4528 u112 112),Z605,Z605⟩,⟨(R u21 Z1467 21),(R (R Z6546 u46 46) u110 110),(R u21 Z1467 21),(R u21 Z1467 21)⟩,Z2548,Z3434⟩,⟨⟨Z883,Z5076,Z883,Z883⟩,⟨(R (R Z1629 u16 16) u64 64),Z6820,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u101 Z2732 101),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3782,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,(R Z5313 u22 22),Z930,Z930⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6861,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2803⟩,⟨⟨(R Z163 u8 8),Z4116,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1154,Z5990,Z1154,Z1154⟩,⟨(R u101 Z1896 101),(R (R Z7146 u46 46) u110 110),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2946⟩,⟨⟨Z469,(R Z4354 u22 22),Z469,Z469⟩,⟨Z1355,Z6246,Z1355,Z1355⟩,⟨(R u108 Z2200 108),(R (R Z7654 u46 46) u110 110),(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u128 Z3241 128)⟩,⟨⟨Z669,Z4616,Z669,Z669⟩,⟨(R Z1525 u22 22),(R (R Z6607 u46 46) u110 110),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u116 Z2583 116),Z3524⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,(R Z5349 u124 124),Z985,Z985⟩,⟨Z1763,Z6947,Z1763,Z1763⟩,Z2853⟩,⟨⟨Z247,Z4172,Z247,Z247⟩,⟨(R Z1196 u85 85),Z6030,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1961 37),(R (R Z7251 u46 46) u110 110),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2998 u124 124)⟩,⟨⟨Z508,Z4416,Z508,Z508⟩,⟨(R u91 Z1385 91),(R (R Z6380 u46 46) u110 110),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),(R (R Z7735 u46 46) u110 110),(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3326⟩,⟨⟨Z714,Z4676,Z714,Z714⟩,⟨Z1548,Z6723,Z1548,Z1548⟩,Z2646,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1030 116),(R Z5421 u22 22),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1818,Z6999,Z1818,Z1818⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4239,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1232,(R (R Z6079 u46 46) u110 110),Z1232,Z1232⟩,⟨(R Z2032 u38 38),Z7362,(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z3117 57)⟩,⟨⟨Z579,Z4480,Z579,Z579⟩,⟨(R u91 Z1421 91),(R (R Z6509 u46 46) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2401 47),Z7815,(R u47 Z2401 47),(R u47 Z2401 47)⟩,Z3382⟩,⟨⟨(R u80 (R u72 Z814 72) 80),Z4720,(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u91 Z1585 91),Z6769,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R u116 Z2699 116) u124 124),Z3620⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4060,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,Z5875,Z1137,Z1137⟩,⟨(R u116 (R u108 Z1858 108) 116),Z7092,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z4296,(R u80 (R u72 Z399 72) 80),(R u80 (R u72 Z399 72) 80)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6148 u46 46) u110 110),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2117,Z7531,Z2117,Z2117⟩,(R Z3180 u64 64)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4540,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1495 u85 85),Z6562,(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2560,Z3443⟩,⟨⟨(R Z904 u22 22),(R Z5088 u22 22),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u80 Z1635 80),Z6827,(R u80 Z1635 80),(R u80 Z1635 80)⟩,Z2753,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3789,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z934,(R (R Z5320 u22 22) u112 112),Z934,Z934⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6889,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2813⟩,⟨⟨(R u72 Z173 72),(R Z4132 u22 22),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1158,Z5995,Z1158,Z1158⟩,⟨(R u101 Z1901 101),(R (R Z7161 u46 46) u110 110),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z478,(R Z4368 u22 22),Z478,Z478⟩,⟨(R u27 Z1363 27),(R (R Z6269 u46 46) u110 110),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2251 108),Z7665,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 Z3294 128)⟩,⟨⟨Z677,Z4632,Z677,Z677⟩,⟨Z1531,Z6619,Z1531,Z1531⟩,Z2594,Z3546⟩⟩,⟨⟨⟨Z35,Z3832,Z35,Z35⟩,⟨Z995,(R Z5360 u124 124),Z995,Z995⟩,⟨Z1784,Z6956,Z1784,Z1784⟩,Z2857⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z4188,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R Z1200 u85 85),Z6053,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1971 37),(R (R Z7259 u46 46) u110 110),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z512,Z4436,Z512,Z512⟩,⟨(R u91 Z1390 91),Z6454,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2320 101),Z7746,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3341⟩,⟨⟨(R u47 Z742 47),(R Z4684 u124 124),(R u47 Z742 47),(R u47 Z742 47)⟩,⟨(R u27 Z1554 27),Z6734,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u116 Z2679 116),Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1035 116),(R Z5441 u22 22),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1831,Z7013,Z1831,Z1831⟩,(R u128 (R u116 Z2896 116) 128)⟩,⟨⟨(R u72 Z386 72),Z4252,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u72 Z1239 72),Z6102,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u72 Z2056 72),(R (R Z7386 u46 46) u110 110),(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4492,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1426 91),Z6526,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u57 Z2490 57),Z3390⟩,⟨⟨Z830,(R Z4906 u22 22),Z830,Z830⟩,⟨(R u91 Z1592 91),Z6795,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 Z2708 37),Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4072,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1141,Z5953,Z1141,Z1141⟩,⟨(R u116 Z1863 116),(R (R Z7112 u46 46) u110 110),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z415 1),Z4308,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6178,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2145 108),Z7543,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 Z3186 128)⟩,⟨⟨Z624,Z4560,Z624,Z624⟩,⟨Z1500,Z6571,Z1500,Z1500⟩,(R Z2565 u52 52),Z3489⟩,⟨⟨(R Z909 u22 22),(R Z5096 u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u80 Z1644 80),Z6837,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R (R Z2777 u22 22) u38 38),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),Z5328,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1735 u38 38),Z6898,(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2827⟩,⟨⟨Z181,Z4148,Z181,Z181⟩,⟨Z1167,(R (R Z6005 u46 46) u110 110),Z1167,Z1167⟩,⟨(R u101 Z1934 101),(R (R Z7182 u46 46) u110 110),(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z484,Z4382,Z484,Z484⟩,⟨(R u27 Z1377 27),Z6354,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),Z7688,(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,(R u128 (R Z3312 u124 124) 128)⟩,⟨⟨(R u80 Z698 80),Z4648,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨Z1537,(R (R Z6662 u46 46) u110 110),Z1537,Z1537⟩,(R Z2618 u52 52),Z3564⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3840,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1006,Z5371,Z1006,Z1006⟩,⟨Z1789,Z6979,Z1789,Z1789⟩,Z2869⟩,⟨⟨Z298,Z4208,Z298,Z298⟩,⟨Z1210,Z6058,Z1210,Z1210⟩,⟨(R u101 Z1985 101),(R (R Z7281 u46 46) u110 110),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨(R u27 Z528 27),Z4452,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1397 27),(R (R Z6470 u46 46) u110 110),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u47 Z2385 47),(R (R Z7770 u46 46) u110 110),(R u47 Z2385 47),(R u47 Z2385 47)⟩,Z3357⟩,⟨⟨(R u80 Z753 80),Z4692,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u27 Z1564 27),(R (R Z6742 u46 46) u110 110),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R u116 Z2686 116),Z3599⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5469 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1848,Z7034,Z1848,Z1848⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u72 Z391 72),Z4264,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u72 Z1244 72),Z6130,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u57 Z2074 57),(R (R Z7506 u46 46) u110 110),(R u57 Z2074 57),(R u57 Z2074 57)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u108 Z600 108),Z4508,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u21 Z1449 21),Z6536,(R u21 Z1449 21),(R u21 Z1449 21)⟩,(R u121 Z2529 121),Z3413⟩,⟨⟨(R u65 Z859 65),(R Z4988 u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1606,(R (R Z6800 u46 46) u110 110),Z1606,Z1606⟩,(R u37 (R u21 Z2716 21) 37),Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4088,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1145 u85 85),Z5962,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z7129,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z441 65),(R Z4320 u22 22),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1330,Z6202,Z1330,Z1330⟩,⟨(R u108 Z2158 108),Z7564,(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u128 Z3199 128)⟩,⟨⟨Z637,Z4576,Z637,Z637⟩,⟨Z1506,(R (R Z6579 u46 46) u110 110),Z1506,Z1506⟩,(R u116 Z2571 116),Z3508⟩,⟨⟨Z918,Z5102,Z918,Z918⟩,⟨(R u128 (R u80 Z1648 80) 128),Z6845,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,Z2792,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z926,Z5195,Z926,Z926⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6854,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2800⟩,⟨⟨Z151,Z4104,Z151,Z151⟩,⟨(R u21 Z1150 21),Z5983,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1893 101),(R (R Z7139 u46 46) u110 110),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z460,(R Z4346 u22 22),Z460,Z460⟩,⟨Z1350,Z6223,Z1350,Z1350⟩,⟨(R u47 Z2181 47),Z7649,(R u47 Z2181 47),(R u47 Z2181 47)⟩,(R u47 Z3231 47)⟩,⟨⟨Z665,Z4600,Z665,Z665⟩,⟨Z1516,Z6595,Z1516,Z1516⟩,(R u116 Z2580 116),Z3517⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z5342,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,Z6922,Z1760,Z1760⟩,Z2839⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4164 u112 112),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1193,Z6020,Z1193,Z1193⟩,⟨Z1958,Z7238,Z1958,Z1958⟩,(R u121 Z2980 121)⟩,⟨⟨Z504,Z4404,Z504,Z504⟩,⟨(R u91 Z1382 91),Z6370,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R Z7720 u46 46) u110 110),(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3319⟩,⟨⟨(R u80 Z708 80),(R (R Z4664 u112 112) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1544,Z6719,Z1544,Z1544⟩,(R u116 Z2630 116),Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 Z1022 116),Z5417,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1814,Z6993,Z1814,Z1814⟩,(R u116 Z2886 116)⟩,⟨⟨(R u72 Z334 72),(R Z4228 u112 112),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1225 u8 8) u22 22),Z6072,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2011,(R (R Z7347 u46 46) u110 110),Z2011,Z2011⟩,(R u57 Z3110 57)⟩,⟨⟨Z560,Z4468,Z560,Z560⟩,⟨(R u27 Z1402 27),Z6494,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u47 Z2394 47),Z7794,(R u47 Z2394 47),(R u47 Z2394 47)⟩,Z3376⟩,⟨⟨(R u80 Z806 80),(R Z4710 u124 124),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u27 Z1572 27),(R (R Z6758 u46 46) u110 110),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u116 Z2696 116),Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3884,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1134,Z5602,Z1134,Z1134⟩,⟨(R u116 Z1854 116),Z7086,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4284,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6145 u46 46) u110 110),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u121 Z2096 121),(R (R Z7525 u46 46) u110 110),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3167⟩,⟨⟨(R u108 Z606 108),Z4530,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1470,(R (R Z6547 u46 46) u110 110),Z1470,Z1470⟩,Z2551,Z3436⟩,⟨⟨Z885,Z5077,Z885,Z885⟩,⟨(R (R Z1630 u16 16) u64 64),Z6821,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u101 Z2734 101),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3784,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z931,(R Z5314 u22 22),Z931,Z931⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6871 u46 46) u110 110),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2805⟩,⟨⟨(R Z164 u8 8),Z4120,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1155,Z5992,Z1155,Z1155⟩,⟨(R u101 Z1897 101),Z7149,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z471,(R Z4356 u22 22),Z471,Z471⟩,⟨Z1356,Z6254,Z1356,Z1356⟩,⟨(R u108 Z2205 108),Z7658,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3246 128)⟩,⟨⟨Z670,(R Z4624 u112 112),Z670,Z670⟩,⟨(R Z1526 u22 22),(R (R Z6608 u46 46) u110 110),(R Z1526 u22 22),(R Z1526 u22 22)⟩,Z2586,Z3525⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,Z5350,Z989,Z989⟩,⟨Z1765,Z6949,Z1765,Z1765⟩,Z2854⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4176,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R Z1197 u85 85),Z6034,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u37 Z1962 37),Z7254,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z509,Z4424,Z509,Z509⟩,⟨(R u91 Z1387 91),Z6390,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z7738,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3327⟩,⟨⟨(R Z722 u110 110),Z4678,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1549,(R (R Z6725 u46 46) u110 110),Z1549,Z1549⟩,(R u116 Z2674 116),Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3864,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1031 116),(R Z5431 u22 22),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1819,Z7001,Z1819,Z1819⟩,(R u116 Z2891 116)⟩,⟨⟨(R u72 Z382 72),Z4240,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1233 72),(R (R Z6080 u46 46) u110 110),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7364 u46 46) u110 110),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4484,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),(R (R Z6510 u46 46) u110 110),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2403 47),(R (R Z7840 u46 46) u110 110),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3384⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4724 u124 124),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u91 Z1586 91),(R (R Z6773 u46 46) u110 110),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2700,Z3632⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4064 u22 22),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1138,Z5887,Z1138,Z1138⟩,⟨(R u108 Z1859 108),Z7093,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2925 57)⟩,⟨⟨(R u72 Z402 72),Z4300,(R u72 Z402 72),(R u72 Z402 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6158,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2126,(R (R Z7533 u46 46) u110 110),Z2126,Z2126⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u108 Z611 108),(R Z4544 u124 124),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1496,Z6564,Z1496,Z1496⟩,Z2561,Z3446⟩,⟨⟨(R Z905 u22 22),(R Z5089 u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u128 Z1636 128),Z6829,(R u128 Z1636 128),(R u128 Z1636 128)⟩,Z2754,Z3691⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,(R Z5323 u22 22),Z935,Z935⟩,⟨Z1712,Z6891,Z1712,Z1712⟩,Z2815⟩,⟨⟨(R u72 Z174 72),Z4136,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u21 Z1160 21),Z5997,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1903 101),Z7170,(R u101 Z1903 101),(R u101 Z1903 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z480,Z4372,Z480,Z480⟩,⟨(R u27 Z1365 27),(R (R Z6270 u46 46) u110 110),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2253 108),(R (R Z7675 u46 46) u110 110),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3299 128)⟩,⟨⟨Z679,Z4636,Z679,Z679⟩,⟨Z1534,Z6620,Z1534,Z1534⟩,Z2606,Z3547⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3833,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1000,Z5361,Z1000,Z1000⟩,⟨Z1786,Z6972,Z1786,Z1786⟩,Z2859⟩,⟨⟨(R u72 Z284 72),(R Z4196 u22 22),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1201,Z6054,Z1201,Z1201⟩,⟨(R u47 (R u37 Z1972 37) 47),(R (R Z7266 u46 46) u110 110),(R u47 (R u37 Z1972 37) 47),(R u47 (R u37 Z1972 37) 47)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u27 Z515 27),(R Z4444 u112 112),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1392 91),Z6456,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),(R (R Z7756 u46 46) u110 110),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3351⟩,⟨⟨(R u47 Z744 47),Z4686,(R u47 Z744 47),(R u47 Z744 47)⟩,⟨(R u27 Z1558 27),Z6736,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u116 Z2680 116),Z3595⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3874,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1036,(R Z5443 u22 22),Z1036,Z1036⟩,⟨(R (R Z1843 u44 44) u52 52),Z7014,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u116 Z2897 116)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4256 u22 22),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1240,Z6114,Z1240,Z1240⟩,⟨(R Z2058 u112 112),Z7502,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4496,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1428 91),Z6533,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u57 Z2493 57),Z3401⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4910,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u91 Z1596 91),Z6796,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u85 85),Z5954,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z7115,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u121 Z2931 121)⟩,⟨⟨Z429,Z4312,Z429,Z429⟩,⟨Z1307,Z6186,Z1307,Z1307⟩,⟨(R u108 Z2147 108),Z7544,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u128 Z3188 128)⟩,⟨⟨Z628,(R Z4564 u112 112),Z628,Z628⟩,⟨Z1501,Z6572,Z1501,Z1501⟩,(R Z2567 u52 52),Z3491⟩,⟨⟨Z910,(R Z5098 u22 22),Z910,Z910⟩,⟨(R u128 Z1645 128),Z6839,(R u128 Z1645 128),(R u128 Z1645 128)⟩,(R (R Z2778 u22 22) u38 38),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3813,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),Z5329,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1736,Z6899,Z1736,Z1736⟩,Z2828⟩,⟨⟨(R u72 Z184 72),Z4150,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1168,(R (R Z6006 u46 46) u110 110),Z1168,Z1168⟩,⟨(R u101 Z1935 101),Z7207,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z485,Z4384,Z485,Z485⟩,⟨(R u91 Z1378 91),Z6358,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R u108 Z2271 108) u112 112),(R (R Z7691 u46 46) u110 110),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩,⟨⟨(R u80 Z699 80),(R Z4650 u112 112),(R u80 Z699 80),(R u80 Z699 80)⟩,⟨Z1539,(R (R Z6665 u46 46) u110 110),Z1539,Z1539⟩,(R u116 Z2621 116),Z3566⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3841,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1011 u52 52),Z5372,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1791,Z6980,Z1791,Z1791⟩,Z2875⟩,⟨⟨Z300,Z4212,Z300,Z300⟩,⟨Z1219,Z6062,Z1219,Z1219⟩,⟨(R u101 Z1987 101),Z7309,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R u91 Z548 91),Z4455,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),(R (R Z6471 u46 46) u110 110),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u47 Z2386 47),Z7773,(R u47 Z2386 47),(R u47 Z2386 47)⟩,Z3359⟩,⟨⟨(R u80 Z755 80),Z4696,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u27 Z1565 27),Z6745,(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u116 Z2689 116),Z3603⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R Z5500 u22 22) u124 124),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u108 Z1849 108),(R (R Z7047 u46 46) u110 110),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R u72 Z392 72),Z4268,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u72 Z1246 72),Z6132,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u57 Z2076 57),Z7509,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u80 Z602 80),Z4512,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u21 Z1455 21),Z6538,(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2537,Z3415⟩,⟨⟨(R u65 Z866 65),Z5003,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1608,Z6803,Z1608,Z1608⟩,(R u37 (R u21 Z2719 21) 37),Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1146 u85 85),Z5966,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1889 101),(R (R Z7131 u46 46) u110 110),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z443 65),(R Z4324 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1331,Z6203,Z1331,Z1331⟩,⟨(R u108 Z2159 108),(R (R Z7637 u46 46) u110 110),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3202⟩,⟨⟨(R Z640 u5 5),(R Z4580 u124 124),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1507,(R (R Z6580 u46 46) u110 110),Z1507,Z1507⟩,Z2574,Z3509⟩,⟨⟨Z920,Z5103,Z920,Z920⟩,⟨(R u128 Z1650 128),Z6846,(R u128 Z1650 128),(R u128 Z1650 128)⟩,Z2794,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z927,Z5206,Z927,Z927⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6857 u46 46) u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2801⟩,⟨⟨Z161,Z4108,Z161,Z161⟩,⟨(R u21 Z1151 21),Z5986,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1894 101),Z7142,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z462,(R Z4348 u22 22),Z462,Z462⟩,⟨Z1351,Z6226,Z1351,Z1351⟩,⟨(R u47 Z2188 47),Z7650,(R u47 Z2188 47),(R u47 Z2188 47)⟩,(R Z3233 u64 64)⟩,⟨⟨Z666,Z4608,Z666,Z666⟩,⟨Z1519,(R (R Z6605 u46 46) u110 110),Z1519,Z1519⟩,(R u116 Z2581 116),Z3519⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),(R Z5345 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1761,Z6923,Z1761,Z1761⟩,Z2841⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4166,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1194,Z6022,Z1194,Z1194⟩,⟨(R u37 Z1959 37),(R (R Z7242 u46 46) u110 110),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z506,Z4408,Z506,Z506⟩,⟨(R u91 Z1383 91),(R (R Z6377 u46 46) u110 110),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2276,(R (R Z7721 u46 46) u110 110),Z2276,Z2276⟩,Z3321⟩,⟨⟨(R u80 Z709 80),(R Z4668 u112 112),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1545,Z6721,Z1545,Z1545⟩,Z2632,Z3575⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1025 116),(R Z5418 u22 22),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1815,(R (R Z6995 u46 46) u110 110),Z1815,Z1815⟩,(R u128 Z2887 128)⟩,⟨⟨Z352,Z4230,Z352,Z352⟩,⟨(R (R Z1227 u8 8) u22 22),(R (R Z6077 u46 46) u110 110),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2016,Z7354,Z2016,Z2016⟩,(R u57 Z3111 57)⟩,⟨⟨Z565,Z4472,Z565,Z565⟩,⟨(R u27 Z1403 27),Z6496,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u47 Z2395 47),(R (R Z7805 u46 46) u110 110),(R u47 Z2395 47),(R u47 Z2395 47)⟩,Z3378⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4712 u124 124),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u91 Z1580 91),Z6761,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R u116 Z2697 116) u124 124),Z3618⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4052,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1135,(R Z5644 u124 124),Z1135,Z1135⟩,⟨(R u108 Z1855 108),Z7087,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u57 Z2921 57)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4290,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6146 u46 46) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u121 Z2102 121),Z7528,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3176⟩,⟨⟨(R u108 Z607 108),Z4532,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1476,(R (R Z6548 u46 46) u110 110),Z1476,Z1476⟩,Z2558,Z3437⟩,⟨⟨Z887,(R Z5085 u124 124),Z887,Z887⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z6823 u46 46) u110 110),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u101 Z2738 101),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3786,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z932,(R Z5315 u22 22),Z932,Z932⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6872 u46 46) u110 110),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2806⟩,⟨⟨(R Z166 u8 8),Z4124,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1156,Z5993,Z1156,Z1156⟩,⟨(R u101 Z1898 101),Z7150,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z472,(R (R Z4360 u22 22) u124 124),Z472,Z472⟩,⟨Z1357,Z6258,Z1357,Z1357⟩,⟨Z2211,(R (R Z7661 u46 46) u110 110),Z2211,Z2211⟩,(R Z3263 u111 111)⟩,⟨⟨Z671,Z4626,Z671,Z671⟩,⟨Z1527,Z6617,Z1527,Z1527⟩,Z2587,Z3539⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z5351,Z990,Z990⟩,⟨Z1771,Z6951,Z1771,Z1771⟩,Z2855⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z4180 u124 124),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1198 u85 85),Z6038,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u47 (R u37 Z1969 37) 47),Z7255,(R u47 (R u37 Z1969 37) 47),(R u47 (R u37 Z1969 37) 47)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z510,Z4428,Z510,Z510⟩,⟨(R u91 Z1388 91),Z6394,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2294 37),Z7739,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3337⟩,⟨⟨Z724,Z4680,Z724,Z724⟩,⟨Z1551,Z6728,Z1551,Z1551⟩,(R u116 Z2676 116),Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1033 116),(R Z5432 u22 22),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1822,(R (R Z7003 u46 46) u110 110),Z1822,Z1822⟩,(R u116 Z2892 116)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z4244 u124 124),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u72 Z1235 72),Z6090,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7371 u46 46) u110 110),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4488 u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u91 Z1423 91),(R (R Z6511 u46 46) u110 110),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u47 Z2408 47),Z3385⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R Z4728 u124 124),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u91 Z1590 91),Z6777,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 Z2703 37),Z3633⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4066,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1139,Z5899,Z1139,Z1139⟩,⟨(R u116 Z1860 116),Z7108,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2928 57)⟩,⟨⟨Z406,(R Z4303 u124 124),Z406,Z406⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6162,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2137,Z7536,Z2137,Z2137⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z619,Z4548,Z619,Z619⟩,⟨(R Z1498 u85 85),Z6569,(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2562 u52 52),Z3456⟩,⟨⟨(R Z906 u22 22),(R Z5090 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u128 Z1641 128),Z6830,(R u128 Z1641 128),(R u128 Z1641 128)⟩,Z2764,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3792,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R Z5326 u22 22),Z936,Z936⟩,⟨Z1726,Z6893,Z1726,Z1726⟩,Z2819⟩,⟨⟨Z175,Z4140,Z175,Z175⟩,⟨(R u21 Z1162 21),Z5998,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1904 101),Z7178,(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z482,Z4376,Z482,Z482⟩,⟨(R u27 Z1371 27),(R (R Z6272 u46 46) u110 110),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2258 108),(R (R Z7676 u46 46) u110 110),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 Z3305 128)⟩,⟨⟨Z688,(R Z4640 u124 124),Z688,Z688⟩,⟨Z1535,Z6622,Z1535,Z1535⟩,Z2613,Z3550⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3835,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1001,Z5362,Z1001,Z1001⟩,⟨Z1787,Z6974,Z1787,Z1787⟩,Z2862⟩,⟨⟨(R u72 Z285 72),Z4200,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1206,Z6055,Z1206,Z1206⟩,⟨(R u47 (R u37 Z1973 37) 47),Z7269,(R u47 (R u37 Z1973 37) 47),(R u47 (R u37 Z1973 37) 47)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z518 27),Z4446,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z6458,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2325 u110 110) u111 111),(R (R Z7757 u46 46) u110 110),(R (R Z2325 u110 110) u111 111),(R (R Z2325 u110 110) u111 111)⟩,Z3352⟩,⟨⟨(R u80 Z751 80),Z4688,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u27 Z1559 27),Z6738,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2683 116),Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3875,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1053 21),(R Z5452 u22 22),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u108 Z1846 108),(R (R Z7024 u46 46) u110 110),(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u116 Z2898 116)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4258,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u72 Z1241 72),Z6122,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u57 Z2067 57),Z7503,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u80 Z592 80),Z4500,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1446 u124 124),Z6534,(R Z1446 u124 124),(R Z1446 u124 124)⟩,(R u57 Z2497 57),Z3403⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4962 u22 22),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1597 91),Z6797,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u37 Z2712 37),Z3642⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4080,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1143 u85 85),Z5955,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1880 37),Z7118,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z434 65),(R Z4314 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1324,Z6194,Z1324,Z1324⟩,⟨Z2152,(R (R Z7554 u46 46) u110 110),Z2152,Z2152⟩,(R u128 Z3195 128)⟩,⟨⟨Z631,Z4568,Z631,Z631⟩,⟨Z1503,(R (R Z6577 u46 46) u110 110),Z1503,Z1503⟩,(R u116 Z2568 116),Z3495⟩,⟨⟨Z911,(R (R Z5099 u22 22) u124 124),Z911,Z911⟩,⟨(R u80 Z1646 80),Z6840,(R u80 Z1646 80),(R u80 Z1646 80)⟩,(R (R Z2779 u22 22) u38 38),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z964 91),Z5338,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1737 u38 38),Z6905,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2829⟩,⟨⟨(R u72 Z185 72),Z4152,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1173,(R (R Z6007 u46 46) u110 110),Z1173,Z1173⟩,⟨(R u101 Z1937 101),(R (R Z7209 u46 46) u110 110),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z497,Z4388,Z497,Z497⟩,⟨(R u91 Z1379 91),Z6361,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z7695,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨(R u80 Z700 80),(R Z4652 u112 112),(R u80 Z700 80),(R u80 Z700 80)⟩,⟨Z1540,(R (R Z6666 u46 46) u110 110),Z1540,Z1540⟩,(R u116 Z2623 116),Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1013 u52 52),(R Z5401 u112 112),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1799,Z6982,Z1799,Z1799⟩,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4216,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1222 u8 8) u22 22),Z6064,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1996 101),Z7312,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨(R u91 Z554 91),Z4456,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),(R (R Z6472 u46 46) u110 110),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u47 Z2388 47),Z7774,(R u47 Z2388 47),(R u47 Z2388 47)⟩,Z3372⟩,⟨⟨(R u80 Z758 80),(R Z4700 u124 124),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u27 Z1566 27),Z6746,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R u116 Z2692 116),Z3613⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z5544 u112 112),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u116 Z1850 116),(R (R Z7062 u46 46) u110 110),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2904 116)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4271,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u72 Z1247 72),Z6134,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u57 Z2080 57),(R (R Z7516 u46 46) u110 110),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u80 Z603 80),Z4516,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u21 Z1456 21),Z6540,(R u21 Z1456 21),(R u21 Z1456 21)⟩,Z2541,Z3432⟩,⟨⟨(R u65 Z872 65),(R Z5073 u22 22),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1617,Z6804,Z1617,Z1617⟩,(R u37 (R u21 Z2720 21) 37),Z3652⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4096 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1147,Z5974,Z1147,Z1147⟩,⟨(R u101 Z1890 101),Z7134,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z447 65),(R Z4328 u22 22),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1344,(R (R Z6210 u46 46) u110 110),Z1344,Z1344⟩,⟨Z2163,Z7643,Z2163,Z2163⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z643 u5 5),Z4584,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1510,Z6590,Z1510,Z1510⟩,Z2577,Z3510⟩,⟨⟨Z921,Z5116,Z921,Z921⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6848,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,Z2797,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z929,(R Z5218 u22 22),Z929,Z929⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6860,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2802⟩,⟨⟨(R Z162 u8 8),(R Z4112 u124 124),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 Z1152 21),Z5989,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1895 101),Z7143,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z463,(R Z4352 u22 22),Z463,Z463⟩,⟨Z1354,Z6238,Z1354,Z1354⟩,⟨(R u108 Z2198 108),Z7652,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3239 128)⟩,⟨⟨Z668,(R Z4612 u124 124),Z668,Z668⟩,⟨(R Z1521 u22 22),(R (R Z6606 u46 46) u110 110),(R Z1521 u22 22),(R Z1521 u22 22)⟩,(R u116 Z2582 116),Z3521⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z980 91),Z5348,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,(R (R Z6926 u46 46) u110 110),Z1762,Z1762⟩,Z2850⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4168,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1195 u85 85),Z6024,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u47 (R u37 Z1960 37) 47),Z7249,(R u47 (R u37 Z1960 37) 47),(R u47 (R u37 Z1960 37) 47)⟩,(R u121 Z2982 121)⟩,⟨⟨Z507,(R Z4412 u124 124),Z507,Z507⟩,⟨(R u91 Z1384 91),(R (R Z6378 u46 46) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),Z7733,(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3322⟩,⟨⟨(R u80 Z711 80),(R Z4672 u112 112),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1546,Z6722,Z1546,Z1546⟩,Z2639,Z3577⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3862,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1028 116),(R Z5419 u22 22),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1817,Z6998,Z1817,Z1817⟩,Z2889⟩,⟨⟨(R u72 Z380 72),Z4232,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u72 Z1230 72),(R (R Z6078 u46 46) u110 110),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2028,(R (R Z7356 u46 46) u110 110),Z2028,Z2028⟩,(R u57 Z3112 57)⟩,⟨⟨Z567,Z4476,Z567,Z567⟩,⟨(R u27 Z1404 27),Z6498,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2398 47),(R (R Z7806 u46 46) u110 110),(R u47 Z2398 47),(R u47 Z2398 47)⟩,Z3380⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4716,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u91 Z1584 91),Z6762,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R u116 Z2698 116) u124 124),Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4056,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1136,(R Z5710 u112 112),Z1136,Z1136⟩,⟨(R u116 Z1856 116),(R (R Z7089 u46 46) u110 110),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u72 Z398 72),Z4292,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6147 u46 46) u110 110),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u121 Z2106 121),Z7529,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4536,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1494 u85 85),Z6561,(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2559,Z3441⟩,⟨⟨Z898,Z5086,Z898,Z898⟩,⟨(R (R Z1632 u16 16) u64 64),Z6826,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u101 Z2740 101),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3787,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,(R Z5316 u22 22),Z933,Z933⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6881,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2811⟩,⟨⟨(R Z167 u8 8),Z4128,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1157,Z5994,Z1157,Z1157⟩,⟨(R u101 Z1899 101),(R (R Z7160 u46 46) u110 110),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z475,(R Z4364 u22 22),Z475,Z475⟩,⟨Z1358,Z6262,Z1358,Z1358⟩,⟨(R Z2222 u111 111),Z7664,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u128 Z3292 128)⟩,⟨⟨Z676,Z4628,Z676,Z676⟩,⟨Z1530,Z6618,Z1530,Z1530⟩,Z2592,Z3545⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z992,Z5352,Z992,Z992⟩,⟨Z1773,(R (R Z6953 u46 46) u110 110),Z1773,Z1773⟩,Z2856⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z4184,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1199,Z6046,Z1199,Z1199⟩,⟨(R u37 Z1970 37),Z7257,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z511,Z4432,Z511,Z511⟩,⟨(R u91 Z1389 91),Z6450,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2296 37),(R (R Z7742 u46 46) u110 110),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3339⟩,⟨⟨(R u47 Z739 47),(R Z4682 u124 124),(R u47 Z739 47),(R u47 Z739 47)⟩,⟨Z1552,Z6729,Z1552,Z1552⟩,(R u116 Z2677 116),Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1034 116),(R Z5433 u22 22),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1825,(R (R Z7010 u46 46) u110 110),Z1825,Z1825⟩,(R u128 Z2894 128)⟩,⟨⟨(R u72 Z385 72),Z4248,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u72 Z1237 72),Z6094,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7385 u46 46) u110 110),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z589 u44 44),Z4490,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1425 91),(R (R Z6512 u46 46) u110 110),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3388⟩,⟨⟨(R (R u80 Z826 80) u112 112),Z4732,(R (R u80 Z826 80) u112 112),(R (R u80 Z826 80) u112 112)⟩,⟨(R u91 Z1591 91),Z6794,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 Z2706 37),Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4068,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,Z5923,Z1140,Z1140⟩,⟨(R u116 (R u108 Z1861 108) 116),Z7110,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z411 1),(R Z4304 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6170,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2140 u44 44) u46 46),(R (R Z7540 u46 46) u110 110),(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z621,Z4552,Z621,Z621⟩,⟨(R Z1499 u85 85),Z6570,(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2563 u52 52),Z3488⟩,⟨⟨(R Z908 u22 22),(R Z5091 u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z6833 u46 46) u110 110),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,(R (R Z2776 u22 22) u38 38),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3810,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u27 Z941 27),Z5327,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1734 u38 38),(R (R Z6895 u46 46) u110 110),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2824⟩,⟨⟨(R u72 Z180 72),Z4144,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u21 Z1164 21),Z5999,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1932 101),Z7180,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z483,Z4380,Z483,Z483⟩,⟨(R u27 Z1376 27),Z6282,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u108 Z2264 108),Z7685,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4644,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1536,Z6623,Z1536,Z1536⟩,(R Z2616 u52 52),Z3551⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3839,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1003,(R Z5370 u124 124),Z1003,Z1003⟩,⟨Z1788,(R (R Z6976 u46 46) u110 110),Z1788,Z1788⟩,Z2863⟩,⟨⟨(R u72 Z287 72),Z4204,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1208,Z6056,Z1208,Z1208⟩,⟨(R u37 Z1974 37),(R (R Z7280 u46 46) u110 110),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z522 27),Z4448,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),(R (R Z6469 u46 46) u110 110),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u47 Z2383 47),Z7766,(R u47 Z2383 47),(R u47 Z2383 47)⟩,Z3353⟩,⟨⟨(R u80 Z752 80),Z4690,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u27 Z1560 27),Z6739,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2685 116),Z3598⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5462 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u116 Z1847 116),(R (R Z7025 u46 46) u110 110),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u128 Z2900 128)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4260,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u72 Z1243 72),Z6126,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u57 Z2070 57),Z7504,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),(R Z4504 u124 124),(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1447,Z6535,Z1447,Z1447⟩,(R u121 Z2516 121),Z3408⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4980,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1598 91),Z6798,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u37 Z2714 37),Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4084,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u85 85),Z5958,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1885 37),(R (R Z7122 u46 46) u110 110),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z437 65),(R Z4316 u22 22),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1329,Z6198,Z1329,Z1329⟩,⟨(R u108 Z2157 108),(R (R Z7555 u46 46) u110 110),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u128 Z3197 128)⟩,⟨⟨Z634,Z4572,Z634,Z634⟩,⟨Z1504,(R (R Z6578 u46 46) u110 110),Z1504,Z1504⟩,(R u116 Z2570 116),Z3496⟩,⟨⟨Z914,(R Z5100 u22 22),Z914,Z914⟩,⟨(R u128 Z1647 128),(R (R Z6842 u46 46) u110 110),(R u128 Z1647 128),(R u128 Z1647 128)⟩,Z2790,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3817,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z967 91),Z5340,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1758,Z6907,Z1758,Z1758⟩,Z2830⟩,⟨⟨(R u72 Z186 72),Z4156,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1183,(R (R Z6008 u46 46) u110 110),Z1183,Z1183⟩,⟨(R u101 Z1938 101),Z7212,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z498,(R Z4396 u112 112),Z498,Z498⟩,⟨(R u91 Z1380 91),Z6362,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u108 Z2273 108) u124 124),(R (R Z7699 u46 46) u110 110),(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z702,(R Z4656 u112 112),Z702,Z702⟩,⟨Z1541,Z6702,Z1541,Z1541⟩,(R u116 Z2626 116),Z3570⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1014 u52 52),(R Z5415 u124 124),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1812,(R (R Z6986 u46 46) u110 110),Z1812,Z1812⟩,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4220,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R Z1223 u22 22),Z6066,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u101 Z1997 101),(R (R Z7314 u46 46) u110 110),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z3105⟩,⟨⟨(R u91 Z557 91),(R Z4460 u124 124),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z6482,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u47 Z2389 47),(R (R Z7784 u46 46) u110 110),(R u47 Z2389 47),(R u47 Z2389 47)⟩,Z3373⟩,⟨⟨(R Z776 u111 111),Z4704,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u27 Z1570 27),Z6755,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R u116 Z2694 116) u124 124),Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3882,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1132,(R Z5568 u112 112),Z1132,Z1132⟩,⟨(R u116 (R u108 Z1852 108) 116),Z7084,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4272,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1249,Z6136,Z1249,Z1249⟩,⟨(R u57 Z2083 57),Z7522,(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z3155⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4520,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u21 Z1461 21),(R (R Z6545 u46 46) u110 110),(R u21 Z1461 21),(R u21 Z1461 21)⟩,Z2547,Z3433⟩,⟨⟨(R Z878 u85 85),Z5075,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1628 u64 64),Z6819,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u101 Z2729 101),Z3661⟩⟩,⟨⟨⟨Z139,Z4098,Z139,Z139⟩,⟨Z1148,Z5981,Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z7135,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z455,(R Z4332 u22 22),Z455,Z455⟩,⟨Z1345,Z6221,Z1345,Z1345⟩,⟨(R Z2168 u110 110),Z7644,(R Z2168 u110 110),(R Z2168 u110 110)⟩,Z3211⟩,⟨⟨(R Z644 u5 5),Z4588,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1512,Z6591,Z1512,Z1512⟩,(R u116 Z2578 116),Z3512⟩,⟨⟨Z922,Z5139,Z922,Z922⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z6850 u46 46) u110 110),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,Z2798,Z3763⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29607 ok29607)
