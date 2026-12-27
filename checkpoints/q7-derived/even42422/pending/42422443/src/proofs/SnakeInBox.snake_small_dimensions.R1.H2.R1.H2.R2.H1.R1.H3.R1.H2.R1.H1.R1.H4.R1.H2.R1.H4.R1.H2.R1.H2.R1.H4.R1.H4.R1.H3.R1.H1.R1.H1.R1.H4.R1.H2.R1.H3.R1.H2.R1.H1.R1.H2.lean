import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s23596 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144021519279570988) (lf 57349) (lf 57349)) (node (lf 11745419407) (lf 9298113870836938735660) (lf 11745419407) (lf 11745419407)) (node (lf 68725987057749) (lf 1062926485121712140) (lf 68725987057749) (lf 68725987057749)) (lf 9445872510601273245884)) (node (node (lf 87420906365063) (lf 1144040762276560998) (lf 87420906365063) (lf 87420906365063)) (node (lf 3825541145) (lf 140754065293320) (lf 3825541145) (lf 3825541145)) (node (lf 59930162274341) (lf 8781641052375011262484) (lf 59930162274341) (lf 59930162274341)) (lf 3227913)) (node (node (lf 981886983818403986) (lf 1117024658647875696) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 139100905906333) (lf 15838666860) (lf 139100905906333) (lf 139100905906333)) (node (lf 1957999) (lf 999920069864292420) (lf 1957999) (lf 1957999)) (lf 3260743)) (node (node (lf 125905692565637) (lf 9372062967922403770396) (lf 125905692565637) (lf 125905692565637)) (node (lf 1843345) (lf 10334978056) (lf 1843345) (lf 1843345)) (lf 16712114357) (lf 125357412974692))) (node (node (node (lf 873787397950718084) (lf 1135014320561684532) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1369155863667130408) (lf 9150593972437638709312) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 1008927827197329564) (lf 9530015758) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70927023841377)) (node (node (lf 29139004497941) (lf 1035913685866692636) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957909018) (lf 1153057303689166860) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1108016365720846502) (lf 122056797306916) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424537)) (node (node (lf 103914386186389) (lf 6420223628153316507676) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575599) (lf 103366106071100) (lf 12953575599) (lf 12953575599)) (lf 1144046262788374758) (lf 3162463)) (node (node (lf 11745419399) (lf 7084360464600666636328) (lf 11745419399) (lf 11745419399)) (node (lf 12544308438262509879316) (lf 120952453627912) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2039929) (lf 1135014318682636312))) (node (node (node (lf 1006706695) (lf 1080971125838446656) (lf 1006706695) (lf 1006706695)) (node (lf 103916265447589) (lf 9298276029010826690656) (lf 103916265447589) (lf 103916265447589)) (node (lf 1144037465621479638) (lf 999877188910628878) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926620958785)) (node (node (lf 7822230220957885309060) (lf 1134999474738790440) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 33539064438813) (lf 1112492471986126868) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315742819) (lf 17180917828) (lf 7315742819) (lf 7315742819)) (lf 3244337)) (node (node (lf 122606218076303) (lf 8264916049926136627228) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115624304824) (lf 130853897093190) (lf 106115624304824) (lf 106115624304824)) (lf 16175194349) (lf 3309935)) (node (node (lf 15772115117) (lf 9298113868637915480104) (lf 15772115117) (lf 15772115117)) (node (lf 16711868629) (lf 666609715362562060) (lf 16711868629) (lf 16711868629)) (lf 17114816699) (lf 878307491057238046))) (node (node (node (lf 1206980094170578948) (lf 1135024766928781398) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1564851) (lf 98415820259336) (lf 1564851) (lf 1564851)) (node (lf 1843421) (lf 120956211920916) (lf 1843421) (lf 1843421)) (lf 141304224555201)) (node (node (lf 12416393365) (lf 864793392700719162) (lf 12416393365) (lf 12416393365)) (node (lf 139101174472891) (lf 16577232932) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429788193594314408036) (lf 846766894463025188) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309885)) (node (node (lf 55528894308389) (lf 8855392004271011168284) (lf 55528894308389) (lf 55528894308389)) (node (lf 12027736546106338197510) (lf 999876089398525960) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1728691) (lf 3539325)) (node (node (lf 59926403915789) (lf 9150666016837537234984) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376104027) (lf 120955675049996) (lf 6376104027) (lf 6376104027)) (lf 139105067049149) (lf 1026913080728420363)))) (node (node (node (node (lf 286727) (lf 1080971124630487086) (lf 286727) (lf 286727)) (node (lf 16040452239) (lf 8412724198492798189612) (lf 16040452239) (lf 16040452239)) (node (lf 12839492374438441861204) (lf 9445723834631716569100) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 115457138711704186634616894)) (node (node (lf 95668115996815) (lf 1135043458626453624) (lf 95668115996815) (lf 95668115996815)) (node (lf 12416622761) (lf 12013633548) (lf 12416622761) (lf 12416622761)) (node (lf 1099008066820260004) (lf 10335322138) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244301)) (node (node (lf 33537051025429) (lf 1144050654458658936) (lf 33537051025429) (lf 33537051025429)) (node (lf 9298010295745849426076) (lf 17181335680) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 69826438291535) (lf 1071986461069115460) (lf 69826438291535) (lf 69826438291535)) (lf 3244363)) (node (node (lf 8412490009117514285188) (lf 8412490003615593103390) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839167571) (lf 12616957960) (lf 5839167571) (lf 5839167571)) (lf 16443547861) (lf 138551552508028))) (node (node (node (lf 2483101701) (lf 963877535123947578) (lf 2483101701) (lf 2483101701)) (node (lf 483379) (lf 8855473088855513284672) (lf 483379) (lf 483379)) (node (lf 1826911) (lf 129751902421006) (lf 1826911) (lf 1826911)) (lf 70927023808577)) (node (node (lf 83418980732527781374738436) (lf 1144000076923781148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001394393243) (lf 9530433550) (lf 138001394393243) (lf 138001394393243)) (node (lf 8121098343) (lf 12617023548) (lf 8121098343) (lf 8121098343)) (lf 3244315)) (node (node (lf 121506572181645) (lf 7822176177757792567324) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325087) (lf 16576462916) (lf 12819325087) (lf 12819325087)) (lf 1974385) (lf 3440993)) (node (node (lf 2751766537) (lf 7084387486198430908456) (lf 2751766537) (lf 2751766537)) (node (lf 121510330785941) (lf 140746078846984) (lf 121510330785941) (lf 121510330785941)) (lf 17249018041) (lf 878300893853155356))) (node (node (node (lf 4764852231) (lf 1008922877850550356) (lf 4764852231) (lf 4764852231)) (node (lf 134702859460773) (lf 9150621013826612281444) (lf 134702859460773) (lf 134702859460773)) (node (lf 1144036915530088606) (lf 9445795893325266255886) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304359002337)) (node (node (lf 5838659591) (lf 954857688666898476) (lf 5838659591) (lf 5838659591)) (node (lf 68723839311925) (lf 135799618715668) (lf 68723839311925) (lf 68723839311925)) (node (lf 16846266603) (lf 15972810822) (lf 16846266603) (lf 16846266603)) (lf 3424565)) (node (node (lf 999886538786652302) (lf 6862999529118679597084) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922744) (lf 1112518865097424988) (lf 140750441922744) (lf 140750441922744)) (lf 958547) (lf 3252619)) (node (node (lf 128655344124076) (lf 8855446054063609479208) (lf 128655344124076) (lf 128655344124076)) (node (lf 1843413) (lf 9445399575458545303564) (lf 1843413) (lf 1843413)) (lf 70926889607277) (lf 1080971123556745246))) (node (node (node (lf 95117487743109) (lf 1080987068958376032) (lf 95117487743109) (lf 95117487743109)) (node (lf 1564823) (lf 417800) (lf 1564823) (lf 1564823)) (node (lf 6913040483) (lf 140747421515796) (lf 6913040483) (lf 6913040483)) (lf 9482770506747171700960)) (node (node (lf 85232590831888008332066826) (lf 1135012668878323776) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916399599773) (lf 1466436) (lf 103916399599773) (lf 103916399599773)) (node (lf 139104396091627) (lf 1062939679261245476) (lf 139104396091627) (lf 139104396091627)) (lf 3440961)) (node (node (lf 88255274378863047984037892) (lf 9150548916650155622428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12175328519692063621130) (lf 738668406630367240) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 8121131109) (lf 107212585435160)) (node (node (lf 11611185293) (lf 9372062974519473537064) (lf 11611185293) (lf 11611185293)) (node (lf 14832853203) (lf 140746884644876) (lf 14832853203) (lf 14832853203)) (lf 141304224653533) (lf 1116999921246863400)))) (node (node (node (node (lf 1335429) (lf 878304193998700596) (lf 1335429) (lf 1335429)) (node (lf 4362461229) (lf 9298185928430976794668) (lf 4362461229) (lf 4362461229)) (node (lf 123709890977949) (lf 81373390077966) (lf 123709890977949) (lf 123709890977949)) (lf 9445881521099734106334)) (node (node (lf 1204243) (lf 756690508969213980) (lf 1204243) (lf 1204243)) (node (lf 12953526425) (lf 98415686483980) (lf 12953526425) (lf 12953526425)) (node (lf 134156258156708) (lf 130852219371546) (lf 134156258156708) (lf 134156258156708)) (lf 3162383)) (node (node (lf 51131384569883) (lf 7084360455804573614104) (lf 51131384569883) (lf 51131384569883)) (node (lf 4362592287) (lf 135800692441124) (lf 4362592287) (lf 4362592287)) (node (lf 110621361578709332567638062) (lf 1071977664975962182) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3391829)) (node (node (lf 1368103) (lf 8412490009113151242280) (lf 1368103) (lf 1368103)) (node (lf 8043744303020015894674) (lf 14898937864) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 991351) (lf 878300893584719896))) (node (node (node (lf 4630618117) (lf 1116999922454822970) (lf 4630618117) (lf 4630618117)) (node (lf 1532083) (lf 9298276011418640646208) (lf 1532083) (lf 1532083)) (node (lf 69825364418591) (lf 738668408912248846) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590897)) (node (node (lf 99516071190661) (lf 774711504548495400) (lf 99516071190661) (lf 99516071190661)) (node (lf 1548349) (lf 98415820718094) (lf 1548349) (lf 1548349)) (node (lf 7584129065) (lf 129754989428796) (lf 7584129065) (lf 7584129065)) (lf 3490077)) (node (node (lf 990878240020267148) (lf 8486258964412544385052) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 17114325151) (lf 129754385449028) (lf 17114325151) (lf 17114325151)) (lf 8657969263) (lf 3309929)) (node (node (lf 101166412513444) (lf 8412580081105698816040) (lf 101166412513444) (lf 101166412513444)) (node (lf 134705007206549) (lf 1062970465587003400) (lf 134705007206549) (lf 134705007206549)) (lf 8389615675) (lf 1008913529384468508))) (node (node (node (lf 1188963496369373188) (lf 1117009268907638868) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 9002839869819446395028) (lf 9298276037806919712880) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1585337444088922204) (lf 693635711173345300) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358969537)) (node (node (lf 10671546503) (lf 1080958478233501740) (lf 10671546503) (lf 10671546503)) (node (lf 68723570810925) (lf 1071955127537877012) (lf 68723570810925) (lf 68723570810925)) (node (lf 1958123) (lf 130856648556636) (lf 1958123) (lf 1958123)) (lf 3424567)) (node (node (lf 1335331) (lf 8412553052910864777244) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 666609712007053320) (lf 1728707) (lf 1728707)) (lf 2007251) (lf 3449251)) (node (node (lf 4094009381) (lf 8486529186987256873000) (lf 4094009381) (lf 4094009381)) (node (lf 1745049) (lf 693631313126834188) (lf 1745049) (lf 1745049)) (lf 68726792364093) (lf 774711499381112872))) (node (node (node (lf 85771571798148) (lf 1035953271707844708) (lf 85771571798148) (lf 85771571798148)) (node (lf 9076653869361316282518) (lf 103366105989128) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15504007331) (lf 846758098370002964) (lf 15504007331) (lf 15504007331)) (lf 9482770504547611443392)) (node (node (lf 102815008792731) (lf 1035951069262037088) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557138589) (lf 2023494) (lf 106115557138589) (lf 106115557138589)) (node (lf 132507057823917) (lf 8781713118765142343716) (lf 132507057823917) (lf 132507057823917)) (lf 3195205)) (node (node (lf 99517413499043) (lf 9150593952646429409308) (lf 99517413499043) (lf 99517413499043)) (node (lf 15705260226) (lf 1062927584632881160) (lf 15705260226) (lf 15705260226)) (lf 8389566549) (lf 107213927612460)) (node (node (lf 15906218125) (lf 8412526040109193527340) (lf 15906218125) (lf 15906218125)) (node (lf 16846151899) (lf 8117414146134136815628) (lf 16846151899) (lf 16846151899)) (lf 139104664527037) (lf 878304193461829676)))) (node (node (node (node (lf 1597575) (lf 1026927929504596020) (lf 1597575) (lf 1597575)) (node (lf 7583670313) (lf 9298239972726016966702) (lf 7583670313) (lf 7583670313)) (node (lf 123709890928797) (lf 8707529813608332689422) (lf 123709890928797) (lf 123709890928797)) (lf 9408965512754617893054)) (node (node (lf 14161191059) (lf 864776900026302492) (lf 14161191059) (lf 14161191059)) (node (lf 16711622809) (lf 999897532962947084) (lf 16711622809) (lf 16711622809)) (node (lf 135255904018658) (lf 103365099356196) (lf 135255904018658) (lf 135255904018658)) (lf 3227925)) (node (node (lf 51131384569869) (lf 8264852999531353325596) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228243487) (lf 1062947929356861476) (lf 4228243487) (lf 4228243487)) (node (lf 132507192058031) (lf 9445732885811436437596) (lf 132507192058031) (lf 132507192058031)) (lf 3408215)) (node (node (lf 11745435815) (lf 9371720700947792756776) (lf 11745435815) (lf 11745435815)) (node (lf 64327672045637) (lf 990882084149297160) (lf 64327672045637) (lf 64327672045637)) (lf 2040055) (lf 1026927927625547800))) (node (node (node (lf 10000375941) (lf 963877535526600768) (lf 10000375941) (lf 10000375941)) (node (lf 33538661720085) (lf 8855473106447699329120) (lf 33538661720085) (lf 33538661720085)) (node (lf 123710025162911) (lf 846754799969337358) (lf 123710025162911) (lf 123710025162911)) (lf 70926889525313)) (node (node (lf 7822122132367603810436) (lf 1026913083681701928) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 68723839311931) (lf 9932529684) (lf 68723839311931) (lf 68723839311931)) (node (lf 1621361844068073512) (lf 14764703812) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3326245)) (node (node (lf 1302559) (lf 6641602571436743295004) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 120958292295750) (lf 4362575929) (lf 4362575929)) (lf 925805) (lf 3260781)) (node (node (lf 12349415588) (lf 9371810772940340330536) (lf 12349415588) (lf 12349415588)) (node (lf 14967038163) (lf 5682263784414951669772) (lf 14967038163) (lf 14967038163)) (lf 16980599003) (lf 1135014318951071772))) (node (node (node (lf 106507) (lf 1026938375871692886) (lf 106507) (lf 106507)) (node (lf 1564857) (lf 2023475) (lf 1564857) (lf 1564857)) (node (lf 15101321437) (lf 90169885884436) (lf 15101321437) (lf 15101321437)) (lf 141304224751841)) (node (node (lf 1261038683667218452) (lf 1008901983707070510) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 95509714816837451367415836) (lf 16577151002) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68727060930661) (lf 140752387571806) (lf 68727060930661) (lf 68727060930661)) (lf 3440955)) (node (node (lf 1859747) (lf 9150449837458353291292) (lf 1859747) (lf 1859747)) (node (lf 1459221259480481796) (lf 846753699786227720) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 2056403) (lf 3375485)) (node (node (lf 7315365933) (lf 9371972902526925963304) (lf 7315365933) (lf 7315365933)) (node (lf 16711950489) (lf 90169349013516) (lf 16711950489) (lf 16711950489)) (lf 141304224768221) (lf 878307491728326696))) (node (node (node (lf 1171471) (lf 1144039662764933220) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 122057803939848) (lf 3825639449) (lf 3825639449)) (node (lf 7852630117) (lf 1062930883168206868) (lf 7852630117) (lf 7852630117)) (lf 3547567)) (node (node (lf 120409073901723) (lf 1035953268285292644) (lf 120409073901723) (lf 120409073901723)) (node (lf 139101174472861) (lf 14899634270) (lf 139101174472861) (lf 139101174472861)) (node (lf 1080994218402152620) (lf 1153024867290349628) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3342661)) (node (node (lf 125906229469349) (lf 8855473069064303984668) (lf 125906229469349) (lf 125906229469349)) (node (lf 7449862223) (lf 9932275720) (lf 7449862223) (lf 7449862223)) (lf 7852433461) (lf 107215269789760)) (node (node (lf 130304812884109) (lf 9298023798844391161900) (lf 130304812884109) (lf 130304812884109)) (node (lf 9224371956933029675162) (lf 1071933684510654476) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345131196) (lf 1035935128222482476))))) (node (node (node (node (node (lf 286725) (lf 954870335063883822) (lf 286725) (lf 286725)) (node (lf 16040452263) (lf 8265105209906579554348) (lf 16040452263) (lf 16040452263)) (node (lf 53332555767837) (lf 1152998479011299340) (lf 53332555767837) (lf 53332555767837)) (lf 2089087)) (node (node (lf 96217938927759) (lf 1117024662070427760) (lf 96217938927759) (lf 96217938927759)) (node (lf 8120639529) (lf 806222408020246540) (lf 8120639529) (lf 8120639529)) (node (lf 130307497681061) (lf 9445723839029763080212) (lf 130307497681061) (lf 130307497681061)) (lf 3326217)) (node (node (lf 981886983952621714) (lf 1135039057157390448) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7084401006900703232156) (lf 16577822828) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 69826572574823) (lf 1062970465587003460) (lf 69826572574823) (lf 69826572574823)) (lf 3293511)) (node (node (lf 125906229436549) (lf 8412471989217083588638) (lf 125906229436549) (lf 125906229436549)) (node (lf 1974417) (lf 84667093172232) (lf 1974417) (lf 1974417)) (lf 16980549861) (lf 126456924602470))) (node (node (node (lf 1089541) (lf 1144021519816441908) (lf 1089541) (lf 1089541)) (node (lf 1369155863667114024) (lf 9298167925027583557696) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1135030266232520860) (lf 9530032142) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70927023841345)) (node (node (lf 46731190542357) (lf 1080949682140479516) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819341499) (lf 806229005224329230) (lf 12819341499) (lf 12819341499)) (node (lf 7584145509) (lf 129753378816036) (lf 7584145509) (lf 7584145509)) (lf 3522841)) (node (node (lf 103914386186381) (lf 6641584557038233780252) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575583) (lf 1112510066856788028) (lf 12953575583) (lf 12953575583)) (lf 1080995317913796782) (lf 3277151)) (node (node (lf 15503581351) (lf 8412526037910170271784) (lf 15503581351) (lf 15503581351)) (node (lf 12544308434414017740820) (lf 122052099473416) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 13872528070710259515448) (lf 1144021517937393688))) (node (node (node (lf 1543577607) (lf 1116999922857476160) (lf 1543577607) (lf 1543577607)) (node (lf 103916265447573) (lf 9372063005305799114848) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008928926708973726) (lf 1062927584633339918) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926084087873)) (node (node (lf 2080579607) (lf 1144006673993547816) (lf 2080579607) (lf 2080579607)) (node (lf 68723570860061) (lf 98416223354900) (lf 68723570860061) (lf 68723570860061)) (node (lf 8255299691) (lf 14764703814) (lf 8255299691) (lf 8255299691)) (lf 3309873)) (node (node (lf 122606218043535) (lf 9297933718055750565916) (lf 122606218043535) (lf 122606218043535)) (node (lf 1153027620231151800) (lf 140749501890630) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 17248952559) (lf 3359091)) (node (node (lf 15772115119) (lf 8855401018067335692328) (lf 15772115119) (lf 15772115119)) (node (lf 16711950551) (lf 8117234002149041668108) (lf 16711950551) (lf 16711950551)) (lf 16846119099) (lf 954870333990141982))) (node (node (node (lf 1206988890263601156) (lf 1144031966183538774) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1466535) (lf 135799215603720) (lf 1466535) (lf 1466535)) (node (lf 17248821469) (lf 122055723565076) (lf 17248821469) (lf 17248821469)) (lf 141303956250817)) (node (node (lf 101165338640532) (lf 1008911879311720512) (lf 101165338640532) (lf 101165338640532)) (node (lf 103916399665325) (lf 12616958003) (lf 103916399665325) (lf 103916399665325)) (node (lf 13429734148749317144620) (lf 990882084149559332) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3326269)) (node (node (lf 55528894341157) (lf 9150539909450900865052) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 1152998479010824200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9224480056518695862450) (lf 3359103)) (node (node (lf 59927477723149) (lf 9298239969427482083368) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241869851) (lf 122055186694156) (lf 6241869851) (lf 6241869851)) (lf 141304224719085) (lf 1026927928699289640)))) (node (node (node (node (lf 286731) (lf 1116999921649516590) (lf 286731) (lf 286731)) (node (lf 131404458745999) (lf 9298167914032467279916) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839366271999406669852) (lf 9445732841830971326476) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358985967)) (node (node (lf 95668115988614) (lf 1144050657881211000) (lf 95668115988614) (lf 95668115988614)) (node (lf 12416622745) (lf 16577036300) (lf 12416622745) (lf 12416622745)) (node (lf 129757741858980) (lf 10335338522) (lf 129757741858980) (lf 129757741858980)) (lf 3260685)) (node (node (lf 51129237069845) (lf 1144052853481914492) (lf 51129237069845) (lf 51129237069845)) (node (lf 9298023808193998979228) (lf 17181892736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69826438291503) (lf 1153051255569743940) (lf 69826438291503) (lf 69826438291503)) (lf 3293515)) (node (node (lf 8412526037914533249156) (lf 9371720695450234617886) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14698586323) (lf 557064) (lf 14698586323) (lf 14698586323)) (lf 16443547829) (lf 139651064135806))) (node (node (node (lf 4630585349) (lf 1008913531397734458) (lf 4630585349) (lf 4630585349)) (node (lf 417827) (lf 9150666030031676768320) (lf 417827) (lf 417827)) (node (lf 69825498701911) (lf 130851414065166) (lf 69825498701911) (lf 69825498701911)) (lf 70927023743073)) (node (node (lf 83418980840616371454885892) (lf 1026907586123563038) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819325083) (lf 16577052686) (lf 12819325083) (lf 12819325083)) (node (lf 7584145449) (lf 12617039932) (lf 7584145449) (lf 7584145449)) (lf 3277083)) (node (node (lf 121508719730837) (lf 7895963154052764991516) (lf 121508719730837) (lf 121508719730837)) (node (lf 17114325179) (lf 120952453627955) (lf 17114325179) (lf 17114325179)) (lf 7584211053) (lf 3490145)) (node (node (lf 335909) (lf 8855274917277769089064) (lf 335909) (lf 335909)) (node (lf 16443482325) (lf 120952453644296) (lf 16443482325) (lf 16443482325)) (lf 1153058410315284664) (lf 878304192388087836))) (node (node (node (lf 10134610055) (lf 1026937276360065108) (lf 10134610055) (lf 10134610055)) (node (lf 6936804533563976614036) (lf 9150666049822886068324) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1843297) (lf 84672327663636) (lf 1843297) (lf 1843297)) (lf 141304359002305)) (node (node (lf 10671562903) (lf 963864887921655852) (lf 10671562903) (lf 10671562903)) (node (lf 35738221912093) (lf 990890334245060628) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941739) (lf 17180917830) (lf 1941739) (lf 1941739)) (lf 3506485)) (node (node (lf 999903581552459926) (lf 7084360458003596869660) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441906360) (lf 1071986465699643500) (lf 140750441906360) (lf 140750441906360)) (lf 111830139851395718072385586) (lf 3375481)) (node (node (lf 128655344107682) (lf 9150593959243499175976) (lf 128655344107682) (lf 128655344107682)) (node (lf 16711950549) (lf 84671790792716) (lf 16711950549) (lf 16711950549)) (lf 70926889492573) (lf 1116999920575774750))) (node (node (node (lf 95118293082253) (lf 1117015865977405536) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023615) (lf 1466376) (lf 2023615) (lf 2023615)) (node (lf 15504023779) (lf 738671707312914452) (lf 15504023779) (lf 15504023779)) (lf 9482770506747171700928)) (node (node (lf 85232590957989897477251082) (lf 1144019868133081152) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 139100906021037) (lf 2023492) (lf 139100906021037) (lf 139100906021037)) (node (lf 139104127639781) (lf 1153011673150832676) (lf 139104127639781) (lf 139104127639781)) (lf 3522881)) (node (node (lf 88255274414891845003001860) (lf 9371909845535072895004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1794243) (lf 846754799297871880) (lf 1794243) (lf 1794243)) (lf 8121131093) (lf 107212853870620)) (node (node (lf 15906218149) (lf 9372080988917983051816) (lf 15906218149) (lf 15906218149)) (node (lf 16846135515) (lf 738667309266403340) (lf 16846135515) (lf 16846135515)) (lf 141304224653501) (lf 1135014319756378152)))) (node (node (node (node (lf 1597573) (lf 878307492533633076) (lf 1597573) (lf 1597573)) (node (lf 4362461225) (lf 9372026947921477763116) (lf 4362461225) (lf 4362461225)) (node (lf 121510733455517) (lf 666610814739972110) (lf 121510733455517) (lf 121510733455517)) (lf 9445881521099734106302)) (node (node (lf 1812111379) (lf 774704907478728732) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 135799081828364) (lf 16711688377) (lf 16711688377)) (node (lf 1892455) (lf 140747824168986) (lf 1892455) (lf 1892455)) (lf 3211535)) (node (node (lf 33537050976269) (lf 7822284261949826400280) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523358271) (lf 98417297113124) (lf 8523358271) (lf 8523358271)) (node (lf 140203907735787) (lf 1153051255569743942) (lf 140203907735787) (lf 140203907735787)) (lf 3424597)) (node (node (lf 3154452519) (lf 8855211866882985787432) (lf 3154452519) (lf 3154452519)) (node (lf 1744981) (lf 15838576648) (lf 1744981) (lf 1744981)) (lf 1040503) (lf 878307490654584856))) (node (node (node (lf 2483200005) (lf 1135014320964337722) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 9372062987713613070400) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424664121374) (lf 8707601871202370748430) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889590881)) (node (node (lf 117110136316053) (lf 810740301567524904) (lf 117110136316053) (lf 117110136316053)) (node (lf 35738222026805) (lf 990890333842407438) (lf 35738222026805) (lf 35738222026805)) (node (lf 8120999977) (lf 130854501072956) (lf 8120999977) (lf 8120999977)) (lf 3195173)) (node (node (lf 990895282651873428) (lf 8855193845887406506012) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9371810785588751483038) (lf 130853897093188) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 925807) (lf 3178861)) (node (node (lf 101166412513444) (lf 8855301938875533361192) (lf 101166412513444) (lf 101166412513444)) (node (lf 1098999269653364884) (lf 1071977664975962120) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 8523833403) (lf 1026927927893983260))) (node (node (node (lf 1188972292462395396) (lf 1135023667417153620) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 9002857884217955877012) (lf 9372063014101892137072) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193522637217886) (lf 8117261028144852451348) (lf 193522637217886) (lf 193522637217886)) (lf 141304358904001)) (node (node (lf 14429708439) (lf 1116987275252531244) (lf 14429708439) (lf 14429708439)) (node (lf 68723570810909) (lf 1112519959777230868) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925347) (lf 140752253354076) (lf 1925347) (lf 1925347)) (lf 3522871)) (node (node (lf 1351843) (lf 7822284264148849655836) (lf 1351843) (lf 1351843)) (node (lf 1859779) (lf 693631310173929480) (lf 1859779) (lf 1859779)) (lf 2007219) (lf 3506553)) (node (node (lf 3020201997) (lf 8855464068462118993960) (lf 3020201997) (lf 3020201997)) (node (lf 16711852185) (lf 8117261023746805940236) (lf 16711852185) (lf 16711852185)) (lf 114852675792889672658419772) (lf 878296496611885096))) (node (node (node (lf 94567664820356) (lf 1080989267981631588) (lf 94567664820356) (lf 94567664820356)) (node (lf 1515577) (lf 12013043720) (lf 1515577) (lf 1515577)) (node (lf 8634112179769926238370) (lf 846758098504220692) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9482761497348356702400)) (node (node (lf 120407194837147) (lf 1117015862554853472) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472885) (lf 14764703795) (lf 139101174472885) (lf 139101174472885)) (node (lf 139104396091565) (lf 9445795905419894161444) (lf 139104396091565) (lf 139104396091565)) (lf 3227973)) (node (node (lf 125906229436579) (lf 9371954881531346681884) (lf 125906229436579) (lf 125906229436579)) (node (lf 6375989319) (lf 1071934784021839880) (lf 6375989319) (lf 6375989319)) (lf 8389566517) (lf 107214061830190)) (node (node (lf 103915460010125) (lf 7084387488397454164012) (lf 103915460010125) (lf 103915460010125)) (node (lf 14967070875) (lf 76970512121868) (lf 14967070875) (lf 14967070875)) (lf 139104664395965) (lf 878307491996762156)))) (node (node (node (node (lf 1335443) (lf 1035935128759353396) (lf 1335443) (lf 1335443)) (node (lf 7583834153) (lf 7084387492795500675124) (lf 7583834153) (lf 7583834153)) (node (lf 139103322218653) (lf 84671925010446) (lf 139103322218653) (lf 139103322218653)) (lf 2105473)) (node (node (lf 14161240211) (lf 954848892573876252) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1062947927746248716) (lf 1531963) (lf 1531963)) (node (lf 1108016365720846502) (lf 11006410788) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277077)) (node (node (lf 10478164998020038606868) (lf 8412426952121298173980) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 1071955128611618852) (lf 8523341871) (lf 8523341871)) (node (lf 140203907735727) (lf 8781713149551467921500) (lf 140203907735727) (lf 140203907735727)) (lf 3539287)) (node (node (lf 15503532199) (lf 8412499016312405999656) (lf 15503532199) (lf 15503532199)) (node (lf 51132995510293) (lf 1153011673150554120) (lf 51132995510293) (lf 51132995510293)) (lf 2089207) (lf 1035935126880305176))) (node (node (node (lf 11074117765) (lf 1008913531800387648) (lf 11074117765) (lf 11074117765)) (node (lf 93091568025198314593337380) (lf 9150666047623862812768) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862815) (lf 8781496933888400261134) (lf 140202833862815) (lf 140202833862815)) (lf 70926889394241)) (node (node (lf 7822230220957885309074) (lf 1035920282936459304) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33539064504365) (lf 12013699092) (lf 33539064504365) (lf 33539064504365)) (node (lf 1621361844068057128) (lf 14898937924) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3375405)) (node (node (lf 52228882915343) (lf 6862963500321660567580) (lf 52228882915343) (lf 52228882915343)) (node (lf 8657575997) (lf 135804450734150) (lf 8657575997) (lf 8657575997)) (lf 8657969261) (lf 3309933)) (node (node (lf 12550791341) (lf 8265096200508301541416) (lf 12550791341) (lf 12550791341)) (node (lf 14967038103) (lf 81373255860236) (lf 14967038103) (lf 14967038103)) (lf 16980598971) (lf 1144021518205829148))) (node (node (node (lf 122891) (lf 1035945575126450262) (lf 122891) (lf 122891)) (node (lf 1515687) (lf 135802302988339) (lf 1515687) (lf 1515687)) (node (lf 141302345490653) (lf 103364025614356) (lf 141302345490653) (lf 141302345490653)) (lf 141304224751809)) (node (node (lf 10330428896601853558792) (lf 1116988374764159022) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115557187765) (lf 846761396367941658) (lf 106115557187765) (lf 106115557187765)) (node (lf 62129722662957) (lf 130857722298476) (lf 62129722662957) (lf 62129722662957)) (lf 3506491)) (node (node (lf 1351717) (lf 9298023790048298139676) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 76970377445384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2056371) (lf 3416479)) (node (node (lf 7315234829) (lf 8855473075661373751336) (lf 7315234829) (lf 7315234829)) (node (lf 2039961) (lf 103363488743436) (lf 2039961) (lf 2039961)) (lf 141304224768189) (lf 954870334661230632))) (node (node (node (lf 9961593097067773902854) (lf 1080990367493259366) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8120639541) (lf 129754385448968) (lf 8120639541) (lf 8120639541)) (node (lf 7315693637) (lf 1153002877057794068) (lf 7315693637) (lf 7315693637)) (lf 3383707)) (node (node (lf 837756402579759250) (lf 1080989264559079524) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103915996946589) (lf 16577708126) (lf 103915996946589) (lf 103915996946589)) (node (lf 1135039063399415980) (lf 120952453644356) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3162439)) (node (node (lf 125905424130181) (lf 9150620974244193681436) (lf 125905424130181) (lf 125905424130181)) (node (lf 6375989263) (lf 81368424022024) (lf 6375989263) (lf 6375989263)) (lf 16980582645) (lf 116561319952468)) (node (node (lf 1062952877763625100) (lf 9371810775139363586092) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1810525) (lf 1152998479011282956) (lf 1810525) (lf 1810525)) (lf 9445872513900345000124) (lf 1080971124496269356))))) (node (node (node (node (node (lf 90119) (lf 1008913530592428078) (lf 90119) (lf 90119)) (node (lf 12819226767) (lf 8412679162496524402732) (lf 12819226767) (lf 12819226767)) (node (lf 68725987057693) (lf 8707854071681992327180) (lf 68725987057693) (lf 68725987057693)) (lf 70927023726687)) (node (node (lf 86871083442310) (lf 1135039060579942512) (lf 86871083442310) (lf 86871083442310)) (node (lf 8120639513) (lf 1112470481216372748) (lf 8120639513) (lf 8120639513)) (node (lf 134706081079461) (lf 90170288537626) (lf 134706081079461) (lf 134706081079461)) (lf 3178765)) (node (node (lf 1286173) (lf 1144046256412147824) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401697964) (lf 15973376110) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129856897071) (lf 1071977664975962180) (lf 62129856897071) (lf 62129856897071)) (lf 3162443)) (node (node (lf 6641602578041397330052) (lf 7895981169550786134046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16175079569) (lf 1153006175592333320) (lf 16175079569) (lf 16175079569)) (lf 16980549845) (lf 131954482741360))) (node (node (node (lf 872488965) (lf 878307492936286266) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 9371954901322555981888) (lf 1466419) (lf 1466419)) (node (lf 1135028616763703452) (lf 120955809267726) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70927023808625)) (node (node (lf 46732801155093) (lf 1116978479159509020) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685107355) (lf 9529876494) (lf 12685107355) (lf 12685107355)) (node (lf 8121016421) (lf 130852890460196) (lf 8121016421) (lf 8121016421)) (lf 3162395)) (node (node (lf 121506572230797) (lf 6862945485923151052828) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114341567) (lf 1071960077420576828) (lf 17114341567) (lf 17114341567)) (lf 1144046262788374702) (lf 3318163)) (node (node (lf 15503515783) (lf 8855247895680004816936) (lf 15503515783) (lf 15503515783)) (node (lf 14832804051) (lf 129749620391944) (lf 14832804051) (lf 14832804051)) (lf 17249018101) (lf 878288799225069596))) (node (node (node (lf 2617319431) (lf 1135014321366990912) (lf 2617319431) (lf 2617319431)) (node (lf 101716973625493) (lf 9372081019704308629600) (lf 101716973625493) (lf 101716973625493)) (node (lf 1144037465621479582) (lf 1152999578522927118) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304359002361)) (node (node (lf 5838675991) (lf 837764098355052588) (lf 5838675991) (lf 5838675991)) (node (lf 35738221977645) (lf 135799618699284) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040960235) (lf 14898937926) (lf 16040960235) (lf 16040960235)) (lf 3375413)) (node (node (lf 122608365592719) (lf 7084333436405832597532) (lf 122608365592719) (lf 122608365592719)) (node (lf 1153027620231151800) (lf 140754065293382) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 17248952557) (lf 3391859)) (node (node (lf 102266259734690) (lf 8412724196293774934056) (lf 102266259734690) (lf 102266259734690)) (node (lf 2040023) (lf 8191020978444014092300) (lf 2040023) (lf 2040023)) (lf 9372081034554964132026) (lf 963877533244899358))) (node (node (node (lf 1206988891270258698) (lf 1026943873429831776) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1466519) (lf 98416222961672) (lf 1466519) (lf 1466519)) (node (lf 17248821469) (lf 129752305074196) (lf 17248821469) (lf 17248821469)) (lf 141303956119745)) (node (node (lf 1269787) (lf 1080969473349779520) (lf 1269787) (lf 1269787)) (node (lf 103916399665309) (lf 12617932860) (lf 103916399665309) (lf 103916399665309)) (node (lf 13429788193594314407980) (lf 1062939679261229092) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3350935)) (node (node (lf 88253503491431971867082756) (lf 8265105201110486532124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 876623) (lf 666610811518697480) (lf 876623) (lf 876623)) (lf 2007157) (lf 3383707)) (node (node (lf 11068532865973856010252) (lf 9372026945722454507560) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6376087579) (lf 129751768203276) (lf 6376087579) (lf 6376087579)) (lf 141304224719069) (lf 1035935127954047016)))) (node (node (node (node (lf 1106053) (lf 1135014320159031342) (lf 1106053) (lf 1106053)) (node (lf 1071961176664227982) (lf 9371954890327439704108) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861148) (lf 9445795892225754628108) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304358887647)) (node (node (lf 9731956877) (lf 1144052852273938499) (lf 9731956877) (lf 9731956877)) (node (lf 16711622837) (lf 806234502648332300) (lf 16711622837) (lf 16711622837)) (node (lf 134155788370084) (lf 120956614574106) (lf 134155788370084) (lf 134155788370084)) (lf 3293453)) (node (node (lf 33537051025421) (lf 7084252369413516525592) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592315) (lf 846775147242684452) (lf 4362592315) (lf 4362592315)) (node (lf 110621361578709332567834702) (lf 1153052355081388100) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3342667)) (node (node (lf 8412526040113556504708) (lf 6641602578033813061672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698602707) (lf 573448) (lf 14698602707) (lf 14698602707)) (lf 16443416757) (lf 878287699444989976))) (node (node (node (lf 1409392645) (lf 1035935129162006586) (lf 1409392645) (lf 1409392645)) (node (lf 417811) (lf 9298239982621621616704) (lf 417811) (lf 417811)) (node (lf 53332690001951) (lf 140747018862606) (lf 53332690001951) (lf 53332690001951)) (lf 70927023743041)) (node (node (lf 99516071190675) (lf 1080950781652107294) (lf 99516071190675) (lf 99516071190675)) (node (lf 16845856923) (lf 806234502782550030) (lf 16845856923) (lf 16845856923)) (node (lf 8121016361) (lf 120958896275516) (lf 8121016361) (lf 8121016361)) (lf 3293467)) (node (node (lf 121508719730829) (lf 8264898035527627112476) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819226783) (lf 120958292295748) (lf 12819226783) (lf 12819226783)) (lf 70926084202605) (lf 3514795)) (node (node (lf 2751766537) (lf 9297996775047603634216) (lf 2751766537) (lf 2751766537)) (node (lf 14832803989) (lf 129749620408328) (lf 14832803989) (lf 14832803989)) (lf 2056315) (lf 878307490923020316))) (node (node (node (lf 11208351879) (lf 1035944475614822484) (lf 11208351879) (lf 11208351879)) (node (lf 9002857885867424759972) (lf 9150666050922397696102) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 70925010329693) (lf 6936669407425293664276) (lf 70925010329693) (lf 70925010329693)) (lf 141304358969585)) (node (node (lf 10671546515) (lf 1008900884195442732) (lf 10671546515) (lf 10671546515)) (node (lf 68723839311917) (lf 1112510064172433428) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943843) (lf 122060555403356) (lf 16040943843) (lf 16040943843)) (lf 3522869)) (node (node (lf 999903581552459918) (lf 8412526031313100505116) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 565315) (lf 1112519965682810988) (lf 565315) (lf 565315)) (lf 2056437) (lf 3408249)) (node (node (lf 128655344124066) (lf 9298167911833444024360) (lf 128655344124066) (lf 128655344124066)) (node (lf 15101239449) (lf 6936669403027247153164) (lf 15101239449) (lf 15101239449)) (lf 70926889492541) (lf 1135014319085289502))) (node (node (node (lf 95118293049477) (lf 1135030264486920288) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368215) (lf 2023432) (lf 1368215) (lf 1368215)) (node (lf 15772459235) (lf 738671707447132180) (lf 15772459235) (lf 15772459235)) (lf 9482770506747171569856)) (node (node (lf 85232590957988797898440714) (lf 1008922874427998292) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021021) (lf 1466438) (lf 139100906021021) (lf 139100906021021)) (node (lf 139104127639725) (lf 8191345250811324891172) (lf 139104127639725) (lf 139104127639725)) (lf 3547567)) (node (node (lf 88255274414894044026257412) (lf 8412724189696705167388) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1925315) (lf 78069889089544) (lf 1925315) (lf 1925315)) (lf 8121131061) (lf 107212988088350)) (node (node (lf 12684992653) (lf 6862999537914772619308) (lf 12684992653) (lf 12684992653)) (node (lf 14832853147) (lf 8117306059743079727116) (lf 14832853147) (lf 14832853147)) (lf 141304224522429) (lf 1144021519011135528)))) (node (node (node (node (lf 1204359) (lf 954870335466537012) (lf 1204359) (lf 1204359)) (node (lf 7583686697) (lf 9372062976718496792620) (lf 7583686697) (lf 7583686697)) (node (lf 139103053766813) (lf 666610814874189838) (lf 139103053766813) (lf 139103053766813)) (lf 9445881521099733975230)) (node (node (lf 10134659219) (lf 783712106733486108) (lf 10134659219) (lf 10134659219)) (node (lf 12416524441) (lf 98415686500364) (lf 12416524441) (lf 12416524441)) (node (lf 6913024071) (lf 846761396904886298) (lf 6913024071) (lf 6913024071)) (lf 3244303)) (node (node (lf 51129237020685) (lf 6198817663272125448220) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228341791) (lf 990890335318802468) (lf 4228341791) (lf 4228341791)) (node (lf 132507192090799) (lf 1153052355081388102) (lf 132507192090799) (lf 132507192090799)) (lf 3490133)) (node (node (lf 6912548903) (lf 9150359772062875484200) (lf 6912548903) (lf 6912548903)) (node (lf 51132995625029) (lf 15972810760) (lf 51132995625029) (lf 51132995625029)) (lf 974951) (lf 954870333587488792))) (node (node (node (lf 4630683653) (lf 1144021520219095098) (lf 4630683653) (lf 4630683653)) (node (lf 1466515) (lf 9372081002112122585152) (lf 1466515) (lf 1466515)) (node (lf 140202833862875) (lf 8781388847497343172622) (lf 140202833862875) (lf 140202833862875)) (lf 70926889590849)) (node (node (lf 117110136348821) (lf 837761899331797032) (lf 117110136348821) (lf 117110136348821)) (node (lf 35738222026797) (lf 1062947927880466446) (lf 35738222026797) (lf 35738222026797)) (node (lf 8121098281) (lf 140750105870396) (lf 8121098281) (lf 8121098281)) (lf 3227941)) (node (node (lf 990895282651873420) (lf 9150341751067296202780) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1581121) (lf 135805658841156) (lf 1581121) (lf 1581121)) (lf 8657969263) (lf 3195245)) (node (node (lf 11342758052) (lf 9150449844055423057960) (lf 11342758052) (lf 11342758052)) (node (lf 1761367) (lf 1153051255569743880) (lf 1761367) (lf 1761367)) (lf 17114833147) (lf 1080971123422527516))) (node (node (node (lf 1188972293469052934) (lf 1144030866671910996) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 93696104730989123072213014) (lf 9372081028500401651824) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 193522637217884) (lf 8781343814799604269076) (lf 193522637217884) (lf 193522637217884)) (lf 141304358772929)) (node (node (lf 7895918115861830975622) (lf 1135001673762045996) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 95507501207548606221221916) (lf 10335182874) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 2056427) (lf 129757271130206) (lf 2056427) (lf 2056427)) (lf 3359035)) (node (node (lf 15235063971) (lf 8265006121918684200988) (lf 15235063971) (lf 15235063971)) (node (lf 1459221260487139394) (lf 9395339272) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 2023603) (lf 3187075)) (node (node (lf 7315234853) (lf 9150611973642008690728) (lf 7315234853) (lf 7315234853)) (node (lf 2040033) (lf 8781343810401557757964) (lf 2040033) (lf 2040033)) (lf 114852675792889672658288700) (lf 878300894658461736))) (node (node (node (lf 94568470151309) (lf 1117018065000661092) (lf 94568470151309) (lf 94568470151309)) (node (lf 4362543157) (lf 16576446472) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 8117414150532183326740) (lf 1876069) (lf 1876069)) (lf 3252619)) (node (node (lf 120409073885339) (lf 1135030261064368224) (lf 120409073885339) (lf 120409073885339)) (node (lf 106115557073053) (lf 14765416540) (lf 106115557073053) (lf 106115557073053)) (node (lf 139104127590573) (lf 990895278289092668) (lf 139104127590573) (lf 139104127590573)) (lf 3260741)) (node (node (lf 99517413531813) (lf 9150611967044938924060) (lf 99517413531813) (lf 99517413531813)) (node (lf 7449731143) (lf 1152999578522468360) (lf 7449731143) (lf 7449731143)) (lf 7852564565) (lf 107214464483380)) (node (node (lf 130304812884133) (lf 8412553061706957799468) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569883) (lf 990868890010025996) (lf 14698569883) (lf 14698569883)) (lf 139104127525053) (lf 1008913530458210348)))) (node (node (node (node (lf 1597587) (lf 1080971125033140276) (lf 1597587) (lf 1597587)) (node (lf 1369155862459154472) (lf 7822284277342989189172) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 139103053717661) (lf 90169483231246) (lf 139103053717661) (lf 139103053717661)) (lf 70927023841401)) (node (node (lf 7748434236364146507923) (lf 1008892088102420508) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751533025091634) (lf 1071955127001006092) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135255434215590) (lf 11006427172) (lf 135255434215590) (lf 135255434215590)) (lf 3375385)) (node (node (lf 10478164998020038606860) (lf 9150296715071022415900) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 103366106054716) (lf 8523341855) (lf 8523341855)) (node (lf 140203773485231) (lf 8781713150650979549278) (lf 140203773485231) (lf 140203773485231)) (lf 3277149)) (node (node (lf 11745419427) (lf 8855220874082240544808) (lf 11745419427) (lf 11745419427)) (node (lf 64327135043605) (lf 103358791122952) (lf 64327135043605) (lf 64327135043605)) (lf 2023655) (lf 1080971123154092056))) (node (node (node (lf 11074183301) (lf 1026927930309902400) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337364) (lf 9298240000213807661152) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 140202699612319) (lf 78070023749646) (lf 140202699612319) (lf 140202699612319)) (lf 70926621089889)) (node (node (lf 7822230218758660702340) (lf 1080956279210246184) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33539064504349) (lf 16577101844) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925227) (lf 15838576708) (lf 1925227) (lf 1925227)) (lf 3178801)) (node (node (lf 87421577519247) (lf 7084324429206577840156) (lf 87421577519247) (lf 87421577519247)) (node (lf 11806492703664705601592) (lf 122057803939910) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 1056881) (lf 3342701)) (node (node (lf 15772016813) (lf 8412670153098246389800) (lf 15772016813) (lf 15772016813)) (node (lf 1108007568553951382) (lf 6936642381429482881036) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816747) (lf 878294296917508126))) (node (node (node (lf 221195) (lf 1080981571400237142) (lf 221195) (lf 221195)) (node (lf 1515671) (lf 98415686025224) (lf 1515671) (lf 1515671)) (node (lf 1843423) (lf 9932668948) (lf 1843423) (lf 1843423)) (lf 141304224686305)) (node (node (lf 1261038683667218440) (lf 1144009972528431150) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 106115557187757) (lf 98416626008090) (lf 106115557187757) (lf 106115557187757)) (node (lf 68727060930605) (lf 140753327095916) (lf 68727060930605) (lf 68727060930605)) (lf 3522875)) (node (node (lf 29140078370853) (lf 9371810766343270563868) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736550504854511682) (lf 76970511663112) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1859795) (lf 3441021)) (node (node (lf 33538124849165) (lf 9150620980841263448104) (lf 33538124849165) (lf 33538124849165)) (node (lf 1117015867253227672) (lf 9395798028) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139105067180253) (lf 963877533915988008))) (node (node (node (lf 9961593105863866925062) (lf 1117019164512288870) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362543129) (lf 130853897093128) (lf 4362543129) (lf 4362543129)) (node (lf 7315693605) (lf 990873288056553492) (lf 7315693605) (lf 7315693605)) (lf 3178761)) (node (node (lf 981871590655615122) (lf 1117018061578109028) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 139100905971885) (lf 15838576691) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135037413930598572) (lf 129749620408388) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3211591)) (node (node (lf 99517413499013) (lf 9150666010240467468316) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731087) (lf 81368558239752) (lf 7449731087) (lf 7449731087)) (lf 16712114405) (lf 117660831580246)) (node (node (lf 1433647) (lf 8265096202707324796972) (lf 1433647) (lf 1433647)) (node (lf 53332555817045) (lf 990868890010042380) (lf 53332555817045) (lf 53332555817045)) (lf 9445872513899808129212) (lf 1116999921515298860))))) (node (node (node (node (node (lf 155655) (lf 1035935128356700206) (lf 155655) (lf 155655)) (node (lf 16040583343) (lf 9371909854331165917228) (lf 16040583343) (lf 16040583343)) (node (lf 68725718556701) (lf 8781641047976964751372) (lf 68725718556701) (lf 68725718556701)) (lf 115457138711704186634747966)) (node (node (lf 95667176464518) (lf 1144046259834699888) (lf 95667176464518) (lf 95667176464518)) (node (lf 12953526453) (lf 1112473779751305228) (lf 12953526453) (lf 12953526453)) (node (lf 134156258156770) (lf 103364428267546) (lf 134156258156770) (lf 134156258156770)) (lf 3195149)) (node (node (lf 15944730714125) (lf 1135043455203901560) (lf 15944730714125) (lf 15944730714125)) (node (lf 9298023808194401697948) (lf 17180917811) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69826572574767) (lf 1153042459476590660) (lf 69826572574767) (lf 69826572574767)) (lf 3195211)) (node (node (lf 8412526040113757855906) (lf 8264916051025648255006) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16107962512) (lf 11006148616) (lf 16107962512) (lf 16107962512)) (lf 16980549813) (lf 136352529252472))) (node (node (node (lf 1409359877) (lf 954870335869190202) (lf 1409359877) (lf 1409359877)) (node (lf 434227) (lf 8855464081656258527296) (lf 434227) (lf 434227)) (node (lf 1135030266232471708) (lf 122055320911886) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70927023808609)) (node (node (lf 46732801187861) (lf 1134992877669023772) (lf 46732801187861) (lf 46732801187861)) (node (lf 16845873339) (lf 12013649934) (lf 16845873339) (lf 16845873339)) (node (lf 6913040425) (lf 140748495257636) (lf 6913040425) (lf 6913040425)) (lf 3195163)) (node (node (lf 103914386137229) (lf 7084306414808068325404) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325103) (lf 12013060164) (lf 12819325103) (lf 12819325103)) (lf 1144045712696983726) (lf 3375457)) (node (node (lf 1384489) (lf 9297969753449839362088) (lf 1384489) (lf 1384489)) (node (lf 14295916693) (lf 130849266237448) (lf 14295916693) (lf 14295916693)) (lf 16712114361) (lf 878294296783290396))) (node (node (node (lf 4764803079) (lf 1144021520621748288) (lf 4764803079) (lf 4764803079)) (node (lf 103915996881045) (lf 8855473108646722584676) (lf 103915996881045) (lf 103915996881045)) (node (lf 1144037465621446814) (lf 8781713106670514438158) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304359002353)) (node (node (lf 5838725143) (lf 864785696119324716) (lf 5838725143) (lf 5838725143)) (node (lf 35738221977629) (lf 98416223371284) (lf 35738221977629) (lf 35738221977629)) (node (lf 15906726115) (lf 15838576710) (lf 15906726115) (lf 15906726115)) (lf 3391797)) (node (node (lf 855771350710796430) (lf 8855220867485170778140) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140750441922748) (lf 1112511168515915868) (lf 140750441922748) (lf 140750441922748)) (lf 140753663541484) (lf 3539315)) (node (node (lf 128654538801314) (lf 8486511172588747358248) (lf 128654538801314) (lf 128654538801314)) (node (lf 1761433) (lf 8781316788803793485836) (lf 1761433) (lf 1761433)) (lf 2072701) (lf 1008913529518686238))) (node (node (node (lf 9887652997285959254020) (lf 1035951072684589152) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564839) (lf 135799618306056) (lf 1564839) (lf 1564839)) (node (lf 2105569) (lf 130851816718356) (lf 2105569) (lf 2105569)) (lf 141303419248833)) (node (node (lf 32437673631771) (lf 1116998270368809024) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021045) (lf 16577429564) (lf 139100906021045) (lf 139100906021045)) (node (lf 13429788193594314358828) (lf 1153011673150816292) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3408193)) (node (node (lf 88255274414894044227608610) (lf 8412679153700431380508) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 876635) (lf 9529573384) (lf 876635) (lf 876635)) (lf 8389599349) (lf 3408255)) (node (node (lf 12684992677) (lf 9298275998224501112872) (lf 12684992677) (lf 12684992677)) (node (lf 14967087323) (lf 130851279847436) (lf 14967087323) (lf 14967087323)) (lf 141304224719037) (lf 1080971124227833896)))) (node (node (node (node (lf 1204357) (lf 1144021519413788718) (lf 1204357) (lf 1204357)) (node (lf 3154485289) (lf 9150611975841031946284) (lf 3154485289) (lf 3154485289)) (node (lf 12839492372788973043740) (lf 9445804899425009385484) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 140203773386943)) (node (node (lf 9731948684) (lf 1144052856904466556) (lf 9731948684) (lf 9731948684)) (node (lf 12953526441) (lf 1112492471449255948) (lf 12953526441) (lf 12953526441)) (node (lf 1099008066820260004) (lf 129752707727386) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3326221)) (node (node (lf 51129237069837) (lf 8855193843688383250456) (lf 51129237069837) (lf 51129237069837)) (node (lf 4362592303) (lf 98417297096740) (lf 4362592303) (lf 4362592303)) (node (lf 110620845065368920025317422) (lf 1062970465587003462) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3375445)) (node (node (lf 8412526040113757855876) (lf 7084324435803647606824) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14430134419) (lf 14764703752) (lf 14430134419) (lf 14430134419)) (lf 9298276040562678857908) (lf 878294296514854936))) (node (node (node (lf 2483134469) (lf 1080971125435793466) (lf 2483134469) (lf 2483134469)) (node (lf 1482931) (lf 9372026958916594040896) (lf 1482931) (lf 1482931)) (node (lf 69825498701855) (lf 738668408778031118) (lf 69825498701855) (lf 69825498701855)) (lf 70927023611969)) (node (node (lf 99516339658901) (lf 1116979578671136798) (lf 99516339658901) (lf 99516339658901)) (node (lf 9224227824150620029082) (lf 98415820701710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8121098341) (lf 122058407919676) (lf 8121098341) (lf 8121098341)) (lf 3326235)) (node (node (lf 846763051944411276) (lf 8412471988117571960860) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17114325167) (lf 135804450734148) (lf 17114325167) (lf 17114325167)) (lf 7584211053) (lf 3539297)) (node (node (lf 335881) (lf 8265006128515753967656) (lf 335881) (lf 335881)) (node (lf 16443416725) (lf 999920069864292360) (lf 16443416725) (lf 16443416725)) (lf 8523849851) (lf 954870333855924252))) (node (node (node (lf 91269532598407) (lf 1080980471888609364) (lf 91269532598407) (lf 91269532598407)) (node (lf 9002857885867424759956) (lf 9372026979807314968678) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1585337444088922204) (lf 693635711039127572) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 141304358969569)) (node (node (lf 14429642899) (lf 1026915282704957484) (lf 14429642899) (lf 14429642899)) (node (lf 33538661785629) (lf 1062947928283119636) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846282987) (lf 129757136912476) (lf 16846282987) (lf 16846282987)) (lf 3359031)) (node (node (lf 999903581552427150) (lf 7084387479601361141788) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 581699) (lf 1153057310265835630) (lf 581699) (lf 581699)) (lf 2007267) (lf 3424633)) (node (node (lf 1417261) (lf 9371954888128416448552) (lf 1417261) (lf 1417261)) (node (lf 2040021) (lf 693631312992616460) (lf 2040021) (lf 2040021)) (lf 70926889361469) (lf 1144021518340046878))) (node (node (node (lf 774704907479523460) (lf 1144037463741677664) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 2023591) (lf 98417296834568) (lf 2023591) (lf 2023591)) (node (lf 15772475619) (lf 8707601874500905631764) (lf 15772475619) (lf 15772475619)) (lf 9482770506746634698944)) (node (node (lf 85232590957989897410068490) (lf 1135023663994601556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557138605) (lf 974918) (lf 106115557138605) (lf 106115557138605)) (node (lf 139104396091621) (lf 8707854084876131860516) (lf 139104396091621) (lf 139104396091621)) (lf 3178821)) (node (node (lf 88255274414894044227608580) (lf 8855446047466539712540) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1925339) (lf 999877188910170120) (lf 1925339) (lf 1925339)) (lf 8389566565) (lf 107213659177000)) (node (node (lf 15906349229) (lf 7084360466799689891884) (lf 15906349229) (lf 15906349229)) (node (lf 14967070931) (lf 846753700323491852) (lf 14967070931) (lf 14967070931)) (lf 139104664527069) (lf 878300894926897196)))) (node (node (node (node (lf 1335431) (lf 1008913530995081268) (lf 1335431) (lf 1335431)) (node (lf 7583834159) (lf 8855446057362144362542) (lf 7583834159) (lf 7583834159)) (node (lf 139103322218709) (lf 8191020979543525720078) (lf 139103322218709) (lf 139103322218709)) (lf 9445881518900173848766)) (node (node (lf 10403094675) (lf 810733704497758236) (lf 10403094675) (lf 10403094675)) (node (lf 16711622825) (lf 1112510063635562508) (lf 16711622825) (lf 16711622825)) (node (lf 7449927751) (lf 8117414153830718210074) (lf 7449927751) (lf 7449927751)) (lf 3293455)) (node (node (lf 51131384569877) (lf 7895918118056491204636) (lf 51131384569877) (lf 51131384569877)) (node (lf 8523341883) (lf 1112510065246175268) (lf 8523341883) (lf 8523341883)) (node (lf 140203907735783) (lf 8707863122861712195676) (lf 140203907735783) (lf 140203907735783)) (lf 3359063)) (node (node (lf 6912598055) (lf 9297933724652820332584) (lf 6912598055) (lf 6912598055)) (node (lf 46734814781461) (lf 17180917768) (lf 46734814781461) (lf 46734814781461)) (lf 974935) (lf 1008913529116033048))) (node (node (node (lf 4630814725) (lf 954870336271843392) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 8855464099248444571744) (lf 1482805) (lf 1482805)) (node (lf 123710025195679) (lf 846754799835119630) (lf 123710025195679) (lf 123710025195679)) (lf 70926889525345)) (node (node (lf 6641530511650192507012) (lf 864783497096069160) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35738222026781) (lf 1071955127135223822) (lf 35738222026781) (lf 35738222026781)) (node (lf 1621357445350457384) (lf 573508) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3309861)) (node (node (lf 990895282651824268) (lf 9297915703657241051164) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592317) (lf 140749501890628) (lf 4362592317) (lf 4362592317)) (lf 8657969261) (lf 3244397)) (node (node (lf 12349415590) (lf 9298023796645367906344) (lf 12349415590) (lf 12349415590)) (node (lf 12618104422856248672278) (lf 78074720927756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980599019) (lf 1116999920441557020))) (node (node (node (lf 1188972293469052932) (lf 1008923977362178134) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1515699) (lf 9372081032898448162936) (lf 1515699) (lf 1515699)) (node (lf 15101321437) (lf 9445426601454356086804) (lf 15101321437) (lf 15101321437)) (lf 141304224751857)) (node (node (lf 1253401) (lf 1144008873016803372) (lf 1253401) (lf 1253401)) (node (lf 95509714830349899919622172) (lf 12013748250) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1941613) (lf 130856782774366) (lf 1941613) (lf 1941613)) (lf 3391803)) (node (node (lf 1368227) (lf 8855301932278463594524) (lf 1368227) (lf 1368227)) (node (lf 1459212463387459588) (lf 738667307118723080) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 2056419) (lf 3219847)) (node (node (lf 4094009357) (lf 9298185926231953539112) (lf 4094009357) (lf 4094009357)) (node (lf 1843353) (lf 9445426597056309575692) (lf 1843353) (lf 1843353)) (lf 141304224768237) (lf 878304193193394216))) (node (node (node (lf 94568470126724) (lf 1135032463510175844) (lf 94568470126724) (lf 94568470126724)) (node (lf 3825639465) (lf 135804450734088) (lf 3825639465) (lf 3825639465)) (node (lf 6778806341) (lf 990873288056537108) (lf 6778806341) (lf 6778806341)) (lf 3318163)) (node (node (lf 102815008776339) (lf 1144037460319125600) (lf 102815008776339) (lf 102815008776339)) (node (lf 139101174472877) (lf 16577691740) (lf 139101174472877) (lf 139101174472877)) (node (lf 1135039063399416036) (lf 1062952873400762428) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3293509)) (node (node (lf 125905692598437) (lf 9298185919634883772444) (lf 125905692598437) (lf 125905692598437)) (node (lf 5302181903) (lf 693635708220506120) (lf 5302181903) (lf 5302181903)) (lf 7852564533) (lf 107214867136570)) (node (node (lf 130303739076749) (lf 8486367059599694495788) (lf 130303739076749) (lf 130303739076749)) (node (lf 16846119067) (lf 1062926485121695756) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131228) (lf 1026927928967725100)))) (node (node (node (node (lf 1597603) (lf 1116999922052169780) (lf 1597603) (lf 1597603)) (node (lf 1369155863667130412) (lf 8855446067257749012544) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 1135030266232520916) (lf 103363622961166) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 70927023841393)) (node (node (lf 1220629) (lf 1026906486611935260) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665754) (lf 1153019920293822476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 135255904018598) (lf 120957285662756) (lf 135255904018598) (lf 135255904018598)) (lf 3408153)) (node (node (lf 86322065875085) (lf 9371657643955939688476) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575611) (lf 135802303053884) (lf 12953575611) (lf 12953575611)) (node (lf 140203773452463) (lf 9445804952201567518828) (lf 140203773452463) (lf 140203773452463)) (lf 3342685)) (node (node (lf 15503515811) (lf 6862999535715749363752) (lf 15503515811) (lf 15503515811)) (node (lf 12544308438262509879364) (lf 4698177544) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2023639) (lf 1116999920173121560))) (node (node (node (lf 1105927) (lf 1035935129564659776) (lf 1105927) (lf 1105927)) (node (lf 93091568007182266614972436) (lf 9372026976508780085344) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 140202699579551) (lf 1062927584633323534) (lf 140202699579551) (lf 140202699579551)) (lf 70926621089857)) (node (node (lf 7822230220957683957892) (lf 1116985076229275688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 68723570860085) (lf 806234503185203220) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449976939) (lf 15972810820) (lf 7449976939) (lf 7449976939)) (lf 3211569)) (node (node (lf 105014032031887) (lf 7822194192156302082076) (lf 105014032031887) (lf 105014032031887)) (node (lf 141300197744829) (lf 129754385449030) (lf 141300197744829) (lf 141300197744829)) (lf 141303419363565) (lf 3285391)) (node (node (lf 12550774947) (lf 8855392010868080934952) (lf 12550774947) (lf 12550774947)) (node (lf 1761493) (lf 666609715228344332) (lf 1761493) (lf 1761493)) (lf 17114816731) (lf 878300893987373086))) (node (node (node (lf 1155085) (lf 1117010368419266646) (lf 1155085) (lf 1155085)) (node (lf 2023609) (lf 135799081369608) (lf 2023609) (lf 2023609)) (node (lf 17248821471) (lf 9932685332) (lf 17248821471) (lf 17248821471)) (lf 141304224686273)) (node (node (lf 10268893333) (lf 864790094165835828) (lf 10268893333) (lf 10268893333)) (node (lf 106115557187741) (lf 11006271524) (lf 106115557187741) (lf 106115557187741)) (node (lf 68726792429613) (lf 140753461313646) (lf 68726792429613) (lf 68726792429613)) (lf 3277117)) (node (node (lf 55528357437477) (lf 8412670146501176623132) (lf 55528357437477) (lf 55528357437477)) (node (lf 12027664488512300269574) (lf 990868890009567240) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1859763) (lf 3506557)) (node (node (lf 59927477723173) (lf 9298194933431208296488) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794139) (lf 9395814412) (lf 1794139) (lf 1794139)) (lf 139105067180221) (lf 1008913530189774888))) (node (node (node (lf 9961593105864873598986) (lf 1135033563021803622) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8120705081) (lf 140749501890568) (lf 8120705081) (lf 8120705081)) (node (lf 6778560549) (lf 1153002877057810452) (lf 6778560549) (lf 6778560549)) (lf 3211529)) (node (node (lf 981886983952629915) (lf 1144040758854008934) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 139100905971869) (lf 15839158380) (lf 139100905971869) (lf 139100905971869)) (node (lf 1135039063399366828) (lf 140746078863428) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3227975)) (node (node (lf 125906229502117) (lf 9298275991627431346204) (lf 125906229502117) (lf 125906229502117)) (node (lf 1974497) (lf 990873288056143880) (lf 1974497) (lf 1974497)) (lf 16712114389) (lf 123158389719136)) (node (node (lf 7449468943) (lf 8412670155297269645356) (lf 7449468943) (lf 7449468943)) (node (lf 68725987057755) (lf 999876089399001100) (lf 68725987057755) (lf 68725987057755)) (lf 9335178535360133824700) (lf 1135014320024813612))))))
set_option maxRecDepth 524288 in
private def p23596 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc433f4e8587d63a123a0c7250e813a462dd81ca9d1f0d64746c73709c51a0e37286829d171744206418f808e37fa0c3c18f0022061a744c287052202da743c13d04e13a161f485628da7095437686d28d4f1d5c3534e83851e0d0271bc4d31c6d3a06138804d0402022a737c3f3028239ba73fcbdb195a043c6434e7d835e015273dc67f0d0f1d5c3434e7982ee06d273bc35106e133e667a85cb19f139d60128e4c949b08c45264e739076211c31388428e3b1c7439f86f49ce30cec7334e6f81fa39b600a80849cd716fc30a4e698ba21392733c025035e018c6b682229ccb279c4e6862713d5398e10282709c8f108c21085bb0b0a391a730c1af116d0abe1188329055d397e104808a9cbb397408c8111179539765f0810d1919396e47588e30c4e239a72cc231055d395e10484d1038d39560158bf8838307041b84e5383d239460a981ca9c9f13440e44e1588ae3852726c1af1a9527e64fc895a9c9700e408f8e49812e02fa71fc01703111cd610484d11c7d087e39a8757043d391e1d48e459c82158a703c03108f619d202bc1411c0d015602b800100a9390e13483409c27010470946998e921a62352c6a50eaa1bba720c35309a60dc270bc2091c2d38fe0e68017011538f614383409b3b005c0e647119b3a1c426a0cd410e6938ee00e83709c730fcc07f4e3782b2073271ac54f0aae17fa719c5430c1a149270cc03b1c3138c61a985629c5f13440f4869a9c5b054c0e249ad82a606124d3c9ad0566269a715c291068138a6226840c9c4f0a3c1a14e25848a02f2711c0171c11388600781009c3f07a46ba4e1d8076383e0a98e0e9c3702346ba46df8e7e1b7a347c6e50d1d38660f48076843f1afc10f4dfb89a207346fd81c89c2f13442924e15875a1082709c1af00a5384626883709c1f07a40c24e0d8412134434d4e0b8536382626881cc9c0f025c1f980fc93f327e403588e89c0b00940314e038b3e166c2204e01828a0cbc0454cf188f611fc678449b84c6157c24d47318e620d626ffc02500a537f605c82f101791aae39f86aa9bf7054c0fd4df982a607322edc5db0bce158a6b8c1ab1ae137de0a981889beb08d411980209be734c42724d6f804a06bc6b74df18412021a361c7250d85374e0188dd29bdf00b40338d3109c51cee392873a9bdb0dbc22145138a260dc26cbc59b0656365a30ac59b0c2937ae14b81b69bd308bc057828b049d379e2a183868d231a443aa867c8e1b1c341b44daf8d12014c340c7490d011d8e6d787629bcb1d5c39a4de3864a194c1a4429f8452039c14f4de184520a7a3b2c7650ec516ae2cc82970b55377e1f2813b01d1377613483489bb7374403146f18eae1bc26ecc6fb0e65375e0748dd59a6a1a126e9c06106ae374634786e50df11d8637f87490d291bae37586ed0ec11b263a886c89b9f029411e46d58eca1b52627c10f189d37360878b809b970a240db4dc983361272126c583051e08bc17981790499371e2cc85aa9b2316646c84dc5874a158a6e1c58309de17da6e0c599052e36426dfc5590bf536f619785229b770a3c6dcc325068536de05984208e2f36bc38b46cd822e2f4a33cc6790d9908f6113823c9b6b166c2da86109b671d6c3884db1821632226ccc59d1b3136be3b2874a9b5b13cc2fe474f8ea21d3a6d5c5830bf5094e11782529b5316d42fc414d8d8e1d320a4c14904d205326d3c10b179531d62ab85f6989b31340878c749b4b161c2fd4da388c2107a350c7510d4136862cc857d1b32096c2d54d9f8b32160414685aa9b3b1d6c34f47438d3a036233dc67b0e86152a6cdc6c70d3d3666235849c8d8f1d6c3634d978b821852367c67b0d9e09526cac0d91a77095469d869c8e8b0e243a28d2a9b27068c28c849e9b2315ec2d54d8f8b6a158a6c6cbbb1b17043c6304d898462166c2e085629b0f08bc1264251845e09426c2c5b1053b08a414e4d838eca1c5a4d4c5b50c252686265869b82a6071a300c73f0d35092e117824a8bfb18042a685fc8923249c4d082bd1351122e2c285fe8697122c2a78490868f0d2c12c83469b03289451f863f148529465158a510c46294a6bfc09701f935f62c484869af70a540db4d79807201c2398c6f7096e19de33b87309aef07dc6bac03b00e51cde39b86f38e921bca6b9c267068506e601c812900e106d60da825b037135c601781d31adf018c10e8d6d8d0e1d5c35f44398872052a6b3c5391acd35ae08284249ad30d3423d802b06b119d603186890cea1bcc1ac4d6788f6138a6b2c68b1ac71cfc38e4d61869a120401b83589abf00a40d680529abb132c1b84d5b898a0dc26acc1f109f1355e37b86b78e4a1ada6aac3ef0ac5354e2a084c509f135460ff807c9a9f0fcc1b84d2f805e34bc031c05900c535360d48d4b808e014a6a4c0111a8f07c4039407d80b601f26a2c2910691350e1db87458a961c643ad87448df71d5437d4d418eae19fa69fc52f09c534f612a86c51a771d943674d39809201f2694c3310b6a34a269bc7550d2134d63aa86a49a671a9c3ab86929a631cec392868c9a5f05a4696c6890d6b1d2435a472b8e5a1caa695c389076d34a62cd843b0c921852526c32b0b820aba250c1a3094127766948a4d09622772694c4a3094e2782693c19b0935349603581369a4701ac0fd4d2184ea089c0b182c50475) (ReplayFast.packedGroup 6 0x110a7d9c04906c13ec604680709f5f0dbc07c81cc886718142194df39be6019a1afc04906bd3ac61f18eb09f5b07c47d5c4cb03953ea638e840e8dc71b8c38f4fa786ae1c742054243848602da7d2c02d022a01827d1c10f1f4300c4030469f854a040234ecd9f030915260cc81b2876f031413c80d90d3a1a7c6c186c7076e152411e419d804237d40ce827081bb030c06e46078b6e16e41b8431b8636181a7cfc00d002e06327cec5b50c9217da6f0c5b31bc13e6e2b8827d0592373a7ccccb91f2f172c65e4f958c8e0cbc28d89a89f27161c2dd8e5904b20c9c4d08d869f23188c189833c9f1f144c3094f8d85fe37a27c5c0c31f13029406c4f87898a13ea7c2c5b50c2938a61f08e289f070f9c1b841e183c2018a697c47d1a5d3d361a78f4c8e07125c25bc4b70cee1c0a7c0c3310c313dc62318f709eff1b4439984e49e8f37b422083310c2535fe7a38d7e9efb0dbc27c4f7b87da10827bcc1fd1a713dde1b784209eeb00e409480769ee70e941d58f009d5b3ab433e4eff89fe13e42db8efe8d731ae439e4f4d9bbe12fc7a64f718bd2107a7b7cde509c53db669880628e0f0f8c3834f6b9a6e1af27b4c3f3029d3d2e2c58f4a9dd713447754f6781c202e27b2c3590dee1be435b86831ec705a47b0c00900a53d7e29c8dc89ebb16ec72c470583aa12fc3828f3c9eb7355c0b44f598d06014a7abc14301093d5600b81c69ea711ac2b14f4187e23d02382c73b0e093d4601b848106b53d3e024837700f53d3637f83689e5f19ec7974e1587ce04a470a4f4b82fe361a6a8c37d1aa13d260ff8d390d2a1bfc6ef432b8b820cac3094f4786520402767c0351d9d3d1633e8f438df6377a7a0c4d506e13cfe37f86a89e7b120469f4f3b88ae107a69fc4bf1a7d3ce61f38d5c9e6f0de43684f358516093a799c3a91e013b9e0a98ee69e630f9c22b84209cc708047314dd38cfe1a1c6e94f2f8eb2174a0b9c17300411b7636e854a9e5b09640a54f2b88c6107a712c0e11c493ca6025804d04e13a1e09f8e868e330e241db83a11b661c62793c01703153c9607080df04e13c8e1dc83909e4313146a74f1f8082014278ecf0500c13c6e2688d4e9e33071c0e58199064e083278bc44d08113c560fb803b00ed3c4e0f880769e2337447034f0f83a6018a786c15908e53c0e7818d3880ff0dec09d807e9e1702dc2c680b886bb0dd424b835c9e1300c40e9847f1e0f018c782cdd106b13c0e349868700c53c062648eff898e158a77ec0b7017216346c34efb89f60dc42e383df081d3be62c582529def024c08387149deb05642464ef3830a0624242824e9de30d840fe8eef8926148a25dc67709753bb6742856309920dc2775c20903993aee1ba8eba9dd30fdc15681008ec30dec3ab40c186c21d8469c40bb8182003c05d4ee783d60622772c3eb07da3962771c1a91c0a3b8673d8dfe9dbf073c27c4edd89d60dc276dc3f50ac53b6610489a09cef17bc2ee8e851cee158a76bc49306c13b5673a8e7b1c093b4e08a839b0e8d3b462f484f69d9f0e6c1ab4ecd8512093a765c32b0b821862764c0471bbf0dd46ef4ec78a6635ba74bc37d1d2d3b160d780531d260d5a761c3e301d93b0637c8ebf8d1e018275dc47f1d753af623f83589d770d6424b86ef0df60d8275cc3271cb13ade37e868700c13ad62c285fa9d671bec33e4ea79d4e3ac274dc0351d353ac6049810b01d10abe2e182ae9d5f09c4068c0cd01a20082756cd3700f53aae2c483b29d53172c29d84e69d4f1a947034ea5846e392a751c5cb0a761392750ce530d3607f414d807d1a6603b274fc1a902d13a7674983589d3300ec74c4e9b89c61cdc7034e9983d201ba74bc0411aa10d8e293844709260ed41b14e8f87c21c32723c3e301d5381e1cd835a8a1f1d042874def87c6024c0764ddf892e0d826ebc50f0e821c0a6e9c02500c1362e1f287249a57010403d475b83b638123abc04100f91d560ff8d388ea301043428d3700f91d261188e468e630d34398474780b2374a396c0591bdd19d601886748e4b00b46eb4721869a381a38ac05d1bbd1c4e0838d8a86af0d341ab435b869a0d6a1aac34d06a90d661a68358854308a415043b78b2e0eda376c5971a55168e2c885a28c13164c30446078b26181a1b1c34f06c503be02e80ee81db017407640eb80ba03aa1aec34f06b90d861a7836081d30174074407f80b601fa11dc227047508fe113823e80f7016c03d435f869e0d7a030c05900c1019602c806480cf016403346dd8dda1b72351c6ed0d4509563a882548dcb1d4438946e38dca1b8a35cc6e50d711abe37286ae8e0f1d5c38346b38eae1aca385c72d0e291ac639686b08daf1d6c36b46e18e4a1b8237fc7490dfd1b463aa86d08e131d54390454b8e8e152a1b4c70906d11c1e38383688e0b1c2c1b446d18e0a0da212ac6d104a937261a6847b00563a3a69cc37700b634e26ddc59d1b9126a62cd89a89b2716746c94d278ca636ea308c59b0c2118662cd86188c27166c309439186a20e4230bc59b0c2d027611a809c849f08bc127449d8b3a1272250c59d094112662ce84989a4315dc69045558b3a349a24fc59d093d11ce1a98472877b167c1de449b8aaa126a74ac6571b8126860f589a08e7f0e4c21047238e7e1c8a6ebc059020e024c6eb8066837f006c0df81009d27)) (q (ReplayFast.packedGroup 6 0x89626584f681db03b40f5907115bd05b60a9908281db05b416c80ed08ea3c74082900514b22b8c56a811307da1d2455c40ed85b205b411482270062417c2a28af300c21a3437080ed03ae0b5419d8b0681db00c403086851a6a08b4112822914b6132c27e85dd0bde38c41b883df07da03b456d4af382da0b6482f8545068e401456a8ae3160e0fb40eb833b0fe6357216cc16d15e6375481a803100c21a34370822915c6075c16c82d70b8e2c1c2a284fe9bab0464571416d9f46375423a816d15be120c242822514b23a147fb8d5d054e0d447ff4dd59baa3e8c23a816d21093e8e7d18dd520e24212843c3f71db542168008adea107072c75c81c69f273e4c27e5081899613f283fc36f09f90b6611482270062075c08c82d8922300f41238910a0fb004c00f8184a0f7025c08150798b16361a83bc54d0aae123283ac5eb1f0941ce27c848d0b0613ea6eacad51baa2bca833c4cb03963fdc77a4a4f892e14c43028a4e9faf14c430289049eb700dc7ad45d38c46174a753c0331fad27be01a8ea685830b044f749ed820e27b27c5c2791f153aee01b8eba9f77098c7dd4ed3869a3b4a703c0351c0d410e0f79066a06f09ec8214fb386ee3eca7fec317206d15b62b68ffc9feb079c7fa4f9385ce3e4a6f0c3171bc13c8e1f78f229bdf042c6f74e8d9d1a0d627fbc4cb1fed3c362698f0c9fa30a2c7e84f8d8b0e3e32838c47f02d941be69980ee82db00c40b6506d921223ac31a890aa0d70fb46ae5005821a2b8a7d1c4cb1e1f17d427e416d9e1e074c34686b702d910ce26584fa8487113421940e181c2090a788c58b090d37560878fa31baa08b41148ec29b7b36f4290473f807a4012115c0311e223e920b6c22b044e00bc0b643b5876a1cfc7d04747869a1d1a834c54509f53cf60ea8f3c9e770f9c79d506789960a8c0e4506583f201ca831c459070d3d260248f48a0c3125c398505f899613e23a4c097020211843a4505d8cf61d642ea4e3186a238c282dc1db0e4141660158e12a0af129c7f84fb1835e3d646b441c1824a0fb40468fb100ea003c00981c1020141560fb84fca0a71b7c33e48b1835222c27f7c0251cea39ec7f742af8996071a07cc0f9055d3d6e7ad835880f70dec03d5051807201da7accf590df13cde1f08f36a09f074c033504d812e03ea7c8c51d06e1174e2d785d31f2139fe2d885d49cbb397473f4f35885a031a2c6c58d01663cd2825c285143541261d6824ea08f159c2d15045875a107a375c5730479174e37585d2a08715b411d50418b0e361a81fc0af025d36562b68d94a07b0cbc30b503b85fa17f20f0c03103c237447a84d2d9a5a05b281cc32f1f0940de2d986089ba700940208dd300a540d623a8f1ca0670a341274ef1851a16046c346df86ee3bc216cc06705b21b7c34550318bd613ea817c5f509f540b63bf80209b730a4c3288db8a057068c10650298afa16aa813c2f5068d33de67b81d717ed4096096900ca047049403b50218be6158a80fc2711cc60a8c0e240458086011280ec11f1af1406e0fe8e2ea0330e145114d2b86f634aa7b5cf6b0439405e0f68074a01b00ec80650158072404e0f68076a023023470f500f807607cc039452786da149a806c1f300ed0b5e19d82d6a0170a2c125475789a2149a140c0491bbd01463ab8193008201ec012805101860c64140500986da008271fc00d1c7d35360148d4ca00f0dd47f84dd786ea375c7f84f45808e3d146a542d78b9e0b5a750c1e91d4140161238184a0073594032500183ea132c7fa4fff890a120c2b14ffd84f608fa7fdc2f70bf93fe615281c89c770fdc1548e3a86bf0ddc1af4ff783d63942778c0491a6e1bec778807c888707e403a43b580620d5a1afc6fb1a6e01241af807b076a110a7fac153054a072a7f9c36f09d210927f8c04706c13fbe0ed80629fdb3a1420f473f820a1cfa7f5c28f036d10261ab871d08113afe69e8f9a8e3f103475f871e86ab1bcc1aa4f898bd613fa7b8c3e71ee13dee13c8f88818f031c3764d9584f6168a50ec1251ef5254e14a80e292270504081428185023652022c0450d9d24460a9818c87430e241d0490d92a6243405180a1143924364868911014e244a38cc0c70e313fa6452889f0966224271dce3b02013c9e0068f269fcf053411f4ebd806e3af24a9c90d129602944a94d2b827634aa7e9c5f50be6121a756c12b0175286e2b585a2927b105c2c285f6927710ec1988616859f0b3c617847b18650b3e23f847d187d0b2e096807685830b2c16782c1143524e649d89ef12720acc49e49ef92760adc15e89ee93e70104756805293db024c0168fd301d924ee49d89ed058e27ca7e8c0b31fa13f9601880629fc72ab40208a6e9fc3080c10382709fbf06ac4e94fdd890e07ac2464fdb8a7e3e1a7eccd5702dd3f5e11c81ab02dd3f562cf859907b93a4e7498d4a9e3b00c478e4fd38d561a2c0334fd18b1a09427e7c3cf0ce53f3619683291c1119e61d58e848a9719e42a54fcb8eca1c9a0c0c1810695254621583b6929b25dc4a682bf12a13f261b7853f09ed25e625689789f8f00c46ed83569f8b0dbc7e1c59d0b3614827e0c04100a53efe1b780770022072a7dec03d016d3b160158ec48ceb0d3433a4fbb86d609940278df49f7311ec23e8b0e9f6f01fc69987149f6b1a1403144438272) (q (ReplayFast.packedGroup 6 0x62289ec51b22770cbc30951398b0631d42474cef83a6076c677513783b632f289ad12f14a244ce8979132a26344d4528912f226144d6312862d0c3e28c2899c63914ad44be31f8629225d44c6312861d145944be31a8a54a25b18743138a22a1370a3c84d4ec180623b041ad512b997a07545f54f6b9ed601f27a7c13b1d6234cc7a7412187ee0482894c1f11f0d38e656f8e38859707e4165512780723c4a7bfc4591efd449626584d30911405e0969016a247049c6bc5121897e14bc73444458282111288fc0730022420a7a9c3ef07e20dbc306853f1fb613e429085e31ea52fc62a08386929f0094033494b82464032238c19f08e2127207bc15301ed252611e811b0d621b2a11fc279014a08fa49cc38309f50b0649c82c1129e252415a894a929f0b1415d894e979b2f345f88a210c5a290a5f8c62b0c8628ca5e6c63f0c7a18945124bbd97e22ef40858bcca23b1874474511b91e623da239c4c708e54466043832d01090a762d9829c871f043c03040cf871e033c04e5117811a437a03dc04100f5445635380e8a223098c12b81b72221444e119822f007a062a888c233045e00ec0fb8184a21f13147c1510983fa07fc88450d78996435a854c1fd2151443611c898ca21708cc1188eeaa21308cc1188e091695441e0798134a20b073c7d5510383de3eae11982311f5544061cd88c8a1ff0b1c4cf50fd83d223827b4c1231ed123861318261046608c40e281cb09a2083246fc231045e237c47082bf11d143ee53e81a916353eb611982311f5942c6118823521613da61308265046208d407d8f6905a927c626b855f0aa608bc0ad823903be120424789f0a1f307f47044e6d87e639b216cc12d0bea07e416c50f788fa11ec5f542a98062019c346873b1acd048604b82a902413d0e7468d6700023d0c399509d8516427287ac45707723d1a25bc47f092e06b425b50f3812e04827a6c04706ea3d32878c029035a3d1275dc0471d7543be24b852b035a11f425bc4b7200d43b62c382529e033c0478750eb8fde05843fb4d2d822608e46968066a1d31bbc75e507386a60db4839506188fe41827eccebd08fe3f6264bc107192d2d365a58b4d04e136fe2a88dbe989b3134086811918a5408657f8b0304e117862f09020a11f322c0838c5e86af091c01e8356a10b0bec05e435786b20d5c23a8393211d3fc623f8cee9e4708dc0b5419d833a06841384ab99e46158a27fc4ff15723fc42114e919d22420a56dc45921091a8e018811915b6439a06cc6a301b1439e2e78e28a1cb0dbc212503582ae07327f8c105206937366e68b8e9d673acc7f850e39392273c31689ae94b717d452d50e1864a149285ac2352169437e2308386a1bb117c66650ab845e42aa86dc0cb01c523ce3018e5b0c5218bc47950d980623a3286bc23104660732746c4bf08f614ac74650c9a192139a272c5cb09c943566cf818a9edb3db427350d38ab217da868c4bf0a5613827adc2471eb5433e00d8011017d4336089811919053d6e7ad873ea10b0f9c1af4d61890242146b0452d8b9a044c6f944e58a5a1392783c4751e0d432e2cc859b0ce143260188f6ca18f12fc2958dc8a18b421c08143b58d0e1bc41da50c3883e37161d58dc4a18300c420f8423072604141dd504588c2411285fca4d0e6942f60cc8deaa17704ac2134d67897e359a85cc3e513d9389601e8e24a16f06bc7a2415586a6055401050b5845e02f2859c1a3093d42c61f681029f97160c24744518c123f2c22850af83a633a2856c4d5038d42ae1438270a15308c41198e0893df0f8c4f7470586f21c12853c6f31d793a4e0158d69035e3a4a852c59f0b36111a851c1d90ba2139a850c5d10222103284fc64b135142762c6824f0b0e109a84dc3210685426625f8f369ec3171c2134f5b80363ef26a1c4bf06ea1b421ccc02b1ac212040ea81a90df23d6c3418f60872b0e641ca8d428ccf199c1a34f3d83b2174479e5097874e026479144b9a09612e2846d08d0cfd05967b08164a12b0bf405d509382aa11ca848c5e5083d401601d900489cb12fc2724df7807607a46fb508f817e006c0c6508d8de23af2845c15303ce09040c650898b3616743abc2090ead143e1ba850e9c17006c0488e0a8a1f125c287473185f6062a287c47b0a5e12fc1ac8e8d0e621bdc107850ea10b1bdc39d84e6a0f70c8c17a8340a0e300dc24081d51d19415e1178233031540160f9812700dd3fce25989009f4708bc11985530abe121c0c5412182420402731c1531f4503de01080951cc5033606680f69f47079c39f4f7f825610827abc1e71c1924460f389109cd307647344e6d828239b40814e0b9c1603ba79ec4bf0a5e3dfa710c1291c311c161a687049bab054c6ea4169806e120479e86b902d1375615281e7038937460f682a502463efc71080769acb025c08f80b8960f12040ea84e295e7121c2c5818481ef0ca407b814a95c719e421085f31d0919e62118679084d1c4e3898ae3022a3232571c713189505ce0c1817295bf04dc83d813495b735940334ad580963d5a55cc36f09f5296e27f8ff309f9296652c8119022a316a52cccad022631821ddc0671ba20d5a0a1cecf0d4a3ac206ac04b02860eec04a80df01a91d2634486810d0a1bec1b99057031d0b66117823106110b5611a8231020108b664f810f1909) (ReplayFast.packedGroup 6 0xe7a48ac0af05161d7e12380e28bab28444ff89f5141e282450285b10ad60e8431985d50e161d7a476c28b0162038a395c72b02ae06840e24667927e23b43338a0a91db101c20289fc8e3323b438c8405080224a2476c9c1139a100c49b489b8c66188450a475399de30140ea8bec824343cc0908eda8e57055c80481ca8e3326ec4964667880628022dbc8d5118a234c2b38e7e8ad30dac010409d87da0fa404e445188c202bc17882f3084e3f4417882f305b6108c1b78e50872302bc17982ef21010c76476889a862b0c54087810b17910c56604810719050a7e31988a482e70db427e40af851602bc133834082ab16bc217831d08a103fe18a829e815f0f6c6bd80ff015e40fc2db866702aa0e0c7f4415581fe15a43338a4712ca0c8c1358c4d177224640aa83830112013a0aac28b0b1641e40c1858d045e05cc0aa836b06da0f1c1c846678ad22ee41eb8669068d15a66bd8c4d0b6e03fc057903f089e24644988e370939113e32f834685071d947fe40af949602bc2c68347089e0a0c32d8978889f197c3338426850702bc2db834711de3dd4141858d08c6109c2a48568850702bc1fd85b712ca0c8c5dc858d0516112c84e842708423dd41f48f4b0a920d1c30d865b0cbe2454141892f126a12bc49942838e32113c141897d096225d2141c2831435113e3a9872b089d1c664b184b512c115a64b8896f096a24b2057c0af1f1a0a2c8208f150bfa197c32d8e350ad21c6248ac429077a245a38cc5b7093a24c22b4c28b036d02be47780ff12ca02bc2db8323177235ec1ed809f0b1a254c23a83d7078e25b448b856912c624744bf89690aea1c622b4c569096624a448a89370e3224aa4a9c0b1013e0a2c2c683d7078e245c4a98f4b00ed254e4ba891b12be25dc4b689670ace1c662008718815f02bc09940ff92ca0c8c48c858d19ee0dbc07f8f8d1bd202bc1a3858b20163cac4ee89531bed33de626891919f202bc67b4f7987da107a6fcc7631ff925b64b8896d096624b267ccc4d12322594191904d19ef37e480545b787ae16da64bcf4b09f516de08289650646313448c858d051623bc82685b71cba109c7bb8c968b6f04142db88ef068e2ee46bc838307b619a22dbc8ef0516410471081050516410478a8587123217fc2db8e5291df0a2c07148ed820a23b447749bb9376101c4e64c979bf24102626c28b06420d02523c28b015a291a525c28b14952ef60868c888d9b1b345de8c4d022a325a5dec6cd177925ee67a8bef022a31c2063c431018d25e633284268b9f173c67c8cb08b9f173c2e68d02926325ec4bc8931095224ca4bcc4b512f125ee49a897d095625ea5e1c447122e32ba1c8c3910b8a158a5dcc59b064a42aa525c0af01c52776057813693b711d44ee89da8d9b292c3668bb902222f0a366c1090d99292e0898c4c949318744e74a47849e154404e49dd896612bc3f349db8fd2220c258887492d7276c4ee8a4b148e29224b2c28b0681250e20384051091247e026808691db101c20288ec92330a2c18f8340922f245c48c8965086225ca48cc42f085a25aa48bc919122e10ac48f489b91de2274200889a91df229c477840311e923ee7f988fa928333dc0ec81db17dd24fe4a08943080224fa0b9c17320f10146015837b1ba63b4c03086890d021a1469b80508a3b0dbc2248ded0a3a0cbc22f86129e0b3de434d47499f421d2478e48a1899607ac7fb815309f213ec24284831d2216ec7188563112b0fd41b8489380563c1470240c180920ddc060454982ea455a126c8a5049a227c2b485a2849b22948b788a50b1622848b982890a92361c2d188950ace229c12682fd1132084444948a182f222448b688a5095a228423591711afa13bc82388a6a2e345c445251738b16224445284ad114211ac24651719436226a8b6c8a5114645b425a8890a2db45b4452516f9b2a225a8b6c4a91142066c6cc516b8b7a184252dc12b14b53dc61f385e91ee2108c1c981050e8d1b060cc820c82df17a4213416580521afc36086b30d0205920b3c4cb0391000e0b7800302cd45a62e19082973306ac0d78b98a2cf15742ab83f8a2cb10ec0a54a47895627524edd165148e274c25289da948f12cc2568a46a2cb12d425484af13a1458e8b18ca308fe32f28b1c47b08fa326a828c12720a141660f88f749a8f33045cb803922be351c0468c2d20b219f469b8e9719be150426286df199541660469059185945860208fb180563ec28afccdd19822e5c7498ccaa2bb047c70c4eb7804a3adc7d9515b8a4a14840d1849c9def1b5414e4d339dee34cc695416d899605b28acc20b011541460fc9050a11b42347e0515785124102824c28d209144be117828904e1361618a8d84940f193489e4a03889a32b24c5c62d1489261e314862d13c126164c28a03130e10c45064985940e2614215898a940f10b42178a0694a344c4528912f145d44c63019130a25b18a48964d7f812e35fa11fc579047d0a7618b829ca2ab16f41b851538d0a3e828a8c0411d89453e3058520a29b012430680c18a4a14840fe84930181452e04681b89a870d3c6a1514983e213f2853d0a70d11451e74884fca28b07dc27c51438a4236f473540f99be21344104801700320dc404480f91c1142be0ed90ae9ca3079c72851418a7214f4685513f85ea0b7c0e547318e62)))) (q (q (ReplayFast.packedGroup 6 0xc620e4c001039e098c12b81c9043e0c7422382d31519111e00081d9039e157c2a9826304ae15840db816505e22c3424488e1011a01d4891812d161e3ee41d98abf162a0e6c4de431d8002073c131825706332c64169c1b702c9087e8828000839300040e78fab04c6098412b82652042075400041658abe154c1178487030d01b63a88e0480030e0c12b80010a8a154c6e381650936098c1188ff71f5606cc278821e800300040368a9b02ca2d2c59f8a7b037b009485b406d80022a245768fef14d50006000808d0a52098c12b82330462387c0d8806d03da448c0e58075097a04b40e481bd116229ea0e4c5530ac20ecc55f8b0f22022c520ded071116229ca036c2630002095c0468e1f0362157c2a98233046201b403981cb0072123c25e81bd0392111c5868b1d090226420e4c26304ae06c40de855f0aa6123c29481c914de372458741c9839206a453289f114e507261178991131a120411c8ac2837b08bc53d8b1919622b3c0d4910c80db098c0008257011a387c0d8855f0aa608bc0368d79091e06f453d8b1919622b3c65e81a9047211fc4d141bd82ca00041318257036202346bc81bd0a5212fc0e48a711b922c720e4c55f0aa6123c131825703620bc41308257046208bc18e84910686197c24d8fb90632253416989a2837b157c2a9848f04c6098412b8265045e43ec5a68b1b164a2b4459982390902268a036c00104ae023470f826100da00642288089037a0dc41a0852d04c6000412b81b1011a07242718447116d138e000808d11bd0726296826304ae06c427182f1039114b62ad8553082a17fa271c165164a29c42968cb088a30594000808d1c3e098c12b81b120f6157c2a9848905e2138c45b82f1046208bc45c88b5116611441598b250a5b2c848778b0c89c729ec5a58b3f21e22c62036c06d04c6095c0d8808d1bea0bc43b74063804a16dc031400184c609840b2820d0002138c86b8ab489c70004131826102ca0834294825704ca138c0d780411176435c5a644e38002098c1308165041a156c2a9825714fa29ec0ff85450c26371c53f837f0706236446d862711b900060b2852911da14b44778a7d08a2297425f84e30e661cf469b868f1aa2000403148ef835e01047d888bb166514b655b8a610a5a2a0c7028d311a7d23b60b288ed04c6098410690fd02ca14a417888ef122a11f458d8fe3117524560b288ef09ae154c2af848905e208cc118899b03fe073453e84bd1ebe2cca477cab714c22ab48778ab091db095c46ac263036d22ee0ff837d1ed516de73d818e888f2c340d48a70863b08c4117831d056e43fa18ec231045e248c1598924863326dc4eb89df0cc612944f341c9846208bc4d38231045e0ae4164899e82cb07247d681c90abe154c1318257046608c40b283190a8606dc6e381af063a12247048519070610fa18ec22f1c3905960e485430706095c2a98dc704c606dc2ad8261045e0c7480783430bf205940d788bf116622dc46082c90c6a32d218ec55f0aa60bc42448fb91171087e178843e82cb29fc0b28a708393150c2a0910b0a52072454d8319156a44246b741c984ae098c0db821f088e297453f90a91ae207245378a7103ce0c72223c233046216dc2238a828b6f01041198231035e43e47b5821d06ca3dbc35f421f8a5a087c228c47b14e5087e0208233046206bc2288365043d14b623d8aae88a311d4117847d08f611440c390572226008c5618a91166e14b40f38b1c88a308cc1188a8d088f43e46b7443f917e22ec25288b8863b442c47043198a8229ea178c1af035629ba10fd0f91ed507262e6833b043e139a0b2c33b11bd02c634688cf0e760e4c7b084e6815f10fc19880d30c2a15641de40ad8632030c367406f851602bc179816507b60f5c03780e3016202b412381c904d6166c22340b38a46184a037c0af05de0bc414580e3016201bc12380ad016611441eb83db02ca0b6c17982b1063a16dc0e4c58b05de0b6c39590ab064207222dbc59f0b362a5c58b81d30b6d233e0188ddb06b5232e1a884230765072689281c89193171471848c584ce0d2244dcad9020e2af23afc61d11851d7627d848e8eb34394817475386420d2238cc077011d1b9619286510691083e1078bdc867f1c4c19f8be08ccf16fc6aa45d5979e2fd40858bbe82cb059405988ee880b36c462e43919a0611f4671433f9b4e2eea107ccb9022a31720b2c3db07ae02bc17782f105b60bcc14586e511da038c12381650cce0e440d88719041e086419f834906420e0c50b8947080a286219fcbb9015e0bcc19f4391815a1caa0b2c0af0dca0a2c0718247013e23b41e383d708a20e4417782f105b60bcc158816504ce0d243ac865300ee1d4c2ea81b51732264c25789948eb30a2c133844786920cfe1c1866882cb0bbc17882f3066a08dc5dc875906460cfc0b280770ea5059622389851a2e34645d78ced0a7606a40b2475997720cd411b90ab069229dc5a48b170cd207540d4852902cb059411146e5815e0ac417982db05de0f5c1e382f1063a1b945dc85b708a20e4414588ed00de1d7c3a945b79196235446288cd113616dc46b875908560a0a372c0af05e60bc41eb831d078e11441c882ef05b60ac4145826711da0d24037861b122a1d4c46788cb11aa231446485b70b2e0e242b782290b621d7482e86e508ee) (q (ReplayFast.packedGroup 6 0x1cac0fe82010332024403b8c29028e398c0828fb7019e147466a41d3a04a333c0a9803b1ba208841858911031a074c632430b853611d465e9025199e00ec6e882211c360cb463281270e32401214ed025199e00ec6e88221061611d414e829b197a01dc196812718c90cb66f786a51c0d0a768128ccf02a600ec6e8822105622bfc58181cb038a12f41b6836f09a207f4248807719b604140938c6501264044614820d06fa3edc1978cd50892033c010803f1aa21a4c34b86a70e8237bc14e85330a210c2e0db8df683a7042c0498237053637bc3548cbd0d320e6c01a80aa805b00b40ed81d31946073c5c98cc7004a42dc73a8cdb0cfa38342688d371e0a30a2116c4d5054e394203fc099007a04ac12383a9017d00b60e78fab099600b40eb81d3045a326c34d8ff7090a120c0fe829b19522bac7fa82a704423ffc718824d19760dc47428cb900fe308476c8cbf17160ab601290b7196d01fe087807f02761a4c3538e46849b0fbc1b8422d839e3eac265802d03ae08b47fb8485049a3fd41568ae71ffe38c444a424d8996120c242815308ea3c74110810f020e0c2c12685eb20d10c2e7d584cb195a2b9c7488c5b1d0a4112126c4751e3a08840878ff709961a6c2418485020a3eac153824d1cc6091c1858fd315ee1cfa185c30b04e70a3c3a9424d9f561c4c44d8e851c623572116c02d08ea073c0e981d71e3a04142658c99045a160c2c5858920d20c2c184831f054a0d241108291020e02ec62c422d88ea00c478e84cb20ce0a94116902f0a8232945c390b7193904861c68ffe805b073c26584fd039e074c0eb85dd049a327c33a8fab0996171c2ef85f10bd6329c01682af1ff2088411683e304e622c462c402d849a074c0e781d70bba19d42f58ca70be2177c2e38c9f15c23eac265802d18b20484110822d07c622c444b871f065a158c2398d9309f122c657081590ac60cb438f88978062326a196c44d212e3282090c2a503960564090402d8bd6329c7d585df15c217c42e384cb005a04541398221054a072c00d815902ae431419680610d16358c7148ca10282354c1064273822a00b457083e3071e1c7c342868b089a34d46b18ca11bde103c14d83930396006c0ac8ab8849b073c0e981d70bba19d4265805f0d3624447fb90010e2604c44588187033223642f582e11dbe3e5474a81b704e609341c28897113f227c4ac895d0c4e255244fc89f130218bc4b8489f8c5219044b948979982334c7698c68849b227c44c88a5112e22a469086290d8e1d3412648d983323fac18548b1839e074c0eb85dd0cea40047fb84cb1f2519d62658c9909fa054c6548cad0cea063401e8ed318b519d626584f91fee16ec2a28da48bdf3b340c645dd89963eac27e8f0f0bba17bc64c8ae71c62054c8358e9088b7116c7b84221970219d41108c4b116232140e981d503a22f2c6479051190d22c61108c4b191206bc33a81cf1162323c0ed8fb111ba2f2a458c675039e2b6456b88b11796075c39f8c86916300ac4584221991200ac0d7867511b22f2c1108c8703b207446478c85116335dc04688b11835088646c8bcb191200ac0d78675039e237c64281d508fe323c26588e100ee004415781fd11da40bc2fa85291d7a1bdc37c86c30d6e1a0c1108053066a0024791830a91db19d446f8c8503aa323c0e788d91796238403b80130996322423f81b5013e00ac0d78c8d1d9e0e6c37b86f91d8a1adc341800902d60154050892f12520dc42c4838b0765238646c8bcb191204b4646839b1d8a011c64548df91b22f2c6448675039e4094646839b1d8a23760208e1b183523666448675039e2b6456b905b03a6075c7698c8f190a321c64684cb1fee3c3c2fa82a708ea12142418fff1e3a3a141d28d6a8e7f3fdc15381531342244439f824708ea3ffc0cc8f1d013235ec0828fbc916322c46454675991219d4647847b11b2306c5c088931796023470f83991909236664488d900562e0246ccc890cea323c23d83590df21a0c7098b808ceb322446c8c1b191623746488541098a228c33a8bca914700c445146758cea237464881f11aa5237646c8c1b1e92322a46dd1190295236633a8c8911b22f2c46d81eb190a11fc4498b8091b7132c33a84f90a52236c4d081fd1ade2e0246dcc890cea32140d5847f036a264246cc4cb011a07c46a484fd00ea072c22382a31d2119d664486751796236c46c8c1b011a35dc6429077035600dc0da81f1099635240398075223e1f4c0e58039020a04b41b882df05da312c64683df131e41a44cb839b192618ec7d348d9970211d464481af0056236246dc67517963224647834b03d2386c5c09161183519d664484750ce922c67e086911161236674e8fc09177096410648b58a821492459c1f1055d22c669c875503fa38bc64848a38dbe3ed2448c0411f821a446a844bb89761bda3a8c04720a6014a38bc8911146086c44c40f7807a03da0aac4010c4205522b5c6451f09031e2b580c70e2e168a2dbc27f0ad63e2c6cd8dce8a5b0a4c6e344e3864a39aa248c32d1d5d08ee2b982c9047512261c480a5074511462c0903284a31604146825081b7031406d444785da3d7218ec12d08850c66118823507e6244a169c4a90f09087e1318257036e3e8a0e4d131226a28d2000c001039e3eac0e48001039e098c12b81db03a6) (ReplayFast.packedGroup 6 0x4c01184eb09ea13bc204811900c21a2434586811ac63bec0d781d71ba601544c680a5182510264bd8c37062b06bc6e9411d842229d4539811c842308ac76984751e3a13d4275894d1f5608ac00785eb007a00ec00981190d9a2b04108422b801e17ac4a6803d09de08ac5668acb114108ae4a6822b165a2cbc08e422b88ea3c7427a84eb129a3eac00785eb0026041c0898b2304231a5c1b8411d801e17ac27788a0801f11d427a84eb023a3eac007803d00263c741b88315042204540878a670d2e2dda108c94d007a29dc5bf8697020d047608e894d007a004c2c18607045617ec1088a748457004c27584f506e208ac7d58696845713ac009837107be0474007822b129a00f401185c712e20c545d0896517450c5601e894d0b06004c30385fb04220472115c94d007a05ec01d801309d613d4277837107e608ac4b883151f56258218ac59d0b3204c4498422b89d6004c1b883f3007a008c27a84751f560d6478e896312c21bbc08386fb14ce2b247648ad2801f003c4a6803d0076004c27584f508ea3eac115896106e2429454b8a8515260fcc09c89ef150d08ae1158583129a004c30389590bf508ae2c1894d062a16e42fd8953023a00f401d8013004613ac27a84ef0b8e11d41ac86ef0dea1bec6b1822b1c523bec1cd8bc4862b004c76e422b849a00f401d84eb09de08ac5a8896d12de2f02115c11d007a00ec01185c70736045c1158b61042232ba115c3e1089a102208ec94d007a00ec01184eb0b8e11d408e8a9f17f62a845e48c090736258460583e112d2102418a811712263fd465a411d929a093401e803b004613ac277847512e63c7418a90cd196a08ac7fa811c845708ac7fa8c5692e731ec6838ba9022a018434286fb12da33fc7648d0c8d2f16e434b4971820e25c2007c4ef09ea13ac7d5800f049a120c3a44971989e31da3a4c96d0931003e22e844b129a00f40bd803b0026008c007848309d6160c27785c706e2181c1ef85fb07aa25c4498813101e60bb48628a8b0e3e2d1c53b8b2f0e922cea4b8c33f07ea3ffc5458af7022a2af24b7cec9178d25b60d18d990a41258e12684eb09de258c29049699f52381a4b3c9e50856270a4b2c44d0e3d258e2ce8961802613ac1b8860707de3ffa4afc3f11ffd25760eb8cb4929b13d427580130bea00441b883ed1d21093627a8fab0b6a166c00984eb09ea160c2778fff049a25346cb906692b300f401d8bfb04222d6a4a9c03d007630245af82118a7a08424a6c59b0bd62282487c267093a36f2108c5df09d613d4277902f02f606bc4c981830076120c0ad85831f56243c4a982f9136608444a6899d065e25624a9c2b1134a004c499895313660b8429689ab13c240dc36286d512ba2794192895992b23e124aecd8d1bc12566009859b0cce0dc24a9c993066a0844181899d064e25343098f911f0a0fbc6c4494d866a27944c3862f07aa438a487c4ef035e05ec27a8183134a160c48789bf014e24cc1769066921f0f3c1e883c913c2243c4e480a10c8224cc17c89b28243167c2dc81209293127424f846f0a4b183c292493f817a1aec778493784121e42103c20709a207340e382a303f524d611281fa925b13cc32b85fc925716d42bd86450bf11c4652c87111776045c5f049298b7617fa492c57d090d1c4652c8bda888b0fcc222435586aa0da21d1c32306420222188c0c306221b3a06dc38901b61c441d1492385260d0248ec65b0a59111e14983488653107424540f181e20ca4223454985fa152248cc28705de0d0248bc1af13e524568aa8f8e9227113462b810717ad0476629810717a5046e08d810702391e46794808a8147029c051879091df31740838bdc91db023419f48df8b2a237a470c2931bc5237e0cb80ac91bb0a1c1778342834714840d1852491b33d0472248bb88e212741a980208e4f151427c469b82ee1a6a141c2830e4d22c60a389a0897712ec1ad489b83ea3c0244bc22d1ffd19b630c866c912b145c33647598356418233cc49f1b2606940434107820e08821d2c67915c60e942f0473f899607bc817472b8bea17b42a347199486291431a8a248e27029c20189488de317d43ac46bba10a02e2354c5eb03de3f6a352c127201917be0f481530bde37da34cc4cb1fee0a6c176832d08ea415234bc3f51ffd19d617281ca8bbb14440fa81728a3b175c2f18e308a23177c2f88e3089c31bd46b186f70e76045c2e8840f06ce1382248c3e10b963c5a224c02b1ec90abe0ab8201055d093e2c3824e8753099c12c81b6861700c42fa902f09ee073c783429d85d24202120ce9109f5080e08f912683cb020c04741d3827634ac1f2906e828f066445d81b6812300b40e78be5012232c40e88ca3197a2e4c0158d75011a30a40a9803b035e3f0433f867d0de234dc1ac8e9708ea336c6fb818d1c5e080c6e540cf9a5604ec1f28093222a1a4a048c02d17ca024465181cf019e30a465e8b93035200dc7e0867f0de2458c1ac40cf9ba20884046807300ea448c006812d18ca32f40428ccf0272050a048c2b1005a2f940e7815b03ca1aec36a9025199e00ec6e8822101220a7484582411726383c14780cf0536051c6328127200a386c38c414788ea0cb465e40cf82a6072c18184d1024e336c6328027216e331a048c22d02a600ec6e8822104da099c0e981cb038a))) (q (ReplayFast.packedGroup 6 0x270417a852d0afe0dac21283090812007416e81010026367c05f85d50ed52706296857d1b3e0c241a384090166007c009818d1382270e89b912a93830c243b8490f86a6243a4dfc8b50f0526f618480b322821e12184c34706da007c89f830892e321cc26f888489df276c277424986a6007c009834b090e09240c2430992e202cc1b6801f22820c244de89630ea6071a4b1c35304b60a3c24e8962937b25c40598547070a26ea184cd9f05263644184831f069126ee0b9836d003e071c0e587530a360b8414989a492e302cc8a089710166450400e836b05ba040417b82ef002626ec1c28885103a26f405b879d11de02848068c6b18f20d2c23e8872937b05cc1ec8d4511060c9430e8886937700741b582dd02020bdc1778173002626ec05b80bf07a6351419289a4937707b4477497187061ed22eac9710ba926ae1b6801f227d269e1b6801f03de072a4d2c9a5134e21bc30e886c934f189c319888e934b2224445862110d514662c283b289430d4c28c84a09033039c64a415fa1d605740af8818933f267c447862f10d9267e31d862310dd267631d86411111254e4a988890c8221b24cac36d06a613ec27b81f512dd2646321862f0fce3e543f64987814a31c24c2c88b0c4622224bec33b195125ce1a1896585c20bdc0e54961a05225ca4acc6331075254e31a863b10d5243e28b84988d33096c6b941b386a61a6441f40b383660d4c0598541093102ce05981b307061e0a0d9c1730a7a06ca46ac87d095e21c22d3c36d06a6243a0d9c0b306a621ec6dd849d04b6099c4a989db130a0d2442040b392fa169c4ac898702e614f40b9897d12ca169c4ac8891092621cc4418841051e02cc46a8960816705cc1b684fb110a05dc30e90770366221c1338199016525961b68fc312c9258627a90730a222282448c89112c2220a4acc95313220a4c42084ab0fb1169e4be8173132a16646cf891312a626442d389591336267425586390fc613d43f5499d933621cc27a88850c760f54434499b8946129c3f3499592fa26144c3c4a50946220a4c2c173130a261a4c8c29712a5261e29e8882930b0cd40b983510b4218fc3208629058621cc434888709ea166c2da90731ffe098422e86149303166c2da8e3092ff210c252883c847709d411d4527a136349c293497d8a8232dc24b8cbe81b72064425879910b209e406d497b814a31aa06dc0a501b525e620087b092ef2ca424b8b34916b22d43b7497597e6125c5fc497386a6007c009869d12df15f4246496586a612645948b35092e14c443d4055803e004c02a4963910621ec4b0c4ad0fcd25661a9835120fa123477f495386da36446e3857d09ed244e12b85531b8d1d6e3ad887e912f1f6431a87e88eb721f431a883e85870b0c44288830c6a21023a4c74910d621b431888688e931d24442863d11111d2631b86331105177640b862f10450b2e165862d0c7e222a165c8470c4a210a161c2c3108a18c442142c38c7e18e444442358c7e21aa0b9ccc1059605cc5b1802b0eb630345508a9f19961d241b68351216e303c2a08d5312da13ec83985b51ffd05ce3ad82c3046a05cc66e42358e9225741c1877082e73c24000875b19961d241a885dd02e608d428881bd0a822d3a2eecf09006211d41ac86f90d063934540889717350b0e0188ccb0e920db416184f909f611d41ac86f90d1e1a0c7f28e4d12ba2a0453f851085871d6c6658749176a0b0c0d781bd0bba347c7068c488eb7332c165875b17f63a4c5b1475ba0b62ea4489875a929b118486147178e2e2102498c84907021dea489ccff05962fec34486811cea2ea245ac4ad0f0d224625484ab0fd11f4e251883e8e930b2c5f48ccb039e33047f286890d0239d45cb471787061de234ccdbb0fb11a5e25988428b73004c039902700e10b2e8af81f122be004c03982cb0b71198617681ca8b730e0c83942cb802601dc330915f0596330409185b919a61a641104661802601cc8af8b0b16122e5c2dc866107062282330ccb506da329c0e881a904721f4c3f79157127117760158d1306da1d444488d1e85870d2c0da85dd05861f8a2eec1af03562e6a161c47b058516e66a38c6889df21cc3f184b510e910ce21987f30576204a219c2b505661fba090c36d02411026009807305ea01c2161c47f19e50b060d78890849b073c23a8d52846b2a045da85dd173508ae2c1848684231eb441282c3108905f60d6908c82e305c40be8020830709746ee4121803e072a04dc4c51169018624184851fba10ca02ad0290d39008e11a809b1ffd003e01d803d129a003c2f58137001e018432d80230bd6253401e817b007613bc02a859d152e2a1454781171261015600780610cb613bc27a84eb129a3eac00983710bd6093401e817b0076120c34b86cd00a9018627784f51f5601841c0800f0bd6432c450406189de253400785eb007a05ec01d80610e2204dc38b4061801e1984030411d87364542030c4ef070d008e00785eb129a00f40bd803b09de008c38881370e2e19841c34023801e17ac4a6824d007a05ec01d848309d613bc388813700c22684277803b0702003c865894d007a17ac09b871109d6004c0118371042209340c184f5010604741608b1d02422f0a08ec2311141018632d80558e9224c2011c11d042208ac00785eb129a060c01e817b0076) (q (ReplayFast.packedGroup 6 0x5cc20d82ff0d9512260af81f300aa15e405981730cea122420d86cb8b0e36a43d5467586da007c33a448982e60c2416181f30833254c17dc3850f0d057e0f980550af20c240b9835306a20bec23a815f13be0b0c4a984190b1e27f4444881f130a36241c286cb13e2122444b49f186da007c4f849fd82be277c0b981f30aef18d42bb49f193fe07324efc15f03e601542bc81730836277c11ac9ef046a21a24f7c6430c82220a4efc17303e6057c2bc805508361eac2cd835306a200042f0897c8f571eac437862910d51eae320862f1115057e0f980550af202cc0b987ab083615ec0af8879125616ac3ef862f0fd9261e443862f10d121e62cc805506a60d442eec9130bc1057e3d5857b0af2015420d82fb08ea07cc059817302c2156c58785f90602057a0b0c57b0b320d4c1a885e11c6224ac2dd85dd02c23384159882b0c5e20d234bc69700a91eae02a836b07aa0f3c20f469786d627c217dc1f300aa15e4059817305f60d4c20d83051f9621943208874860b0d4c1a88599060a2194321862f10e627bc43c42fb83e605cc17d88770c7218ec4398865070a1e0217dc0b3069507ce05981f306960c241a9883d0f56261c42282fb0fb236ec74a897f107d0bee184883d130e211405987ab197a00040f980550af20d4c1a8869706020bec2f0815f16211a5e184869703e60c244c388450af2015420d883b13fa204c0b08ce1016615ec2fc85bb104a277c21949fd861202cc0b985871de217e442185b513eb189c423498781661eac65e830902e6137c3f98987108618743198847107627d42bc836d003e27f41748385039a1b2c4ffc32f0a361b024fec1f30af20c2405989df9a461de24c3c309016632f40b985cd03e615e44c381b50fb1261e4c38ce11de205844094987997a277c64d47ab80aa15e418480b302e621043d5884505860c240b988410c6e0f5441d47ab86da0d4c00f8351083620ec315863d108e210c2bd892b1b121eaa0f9c579003e07cc00989870e620c2441e805501660dac65e82fb031a0c0449d884313e316ac2bf8da285f70bfc17d884509be1fca4c3c30903e620f405989f1108a32f426f87f3130e210c49d817513eb12cc3ec493b907a0d4c00f8013031636ec49d498793e207cc02a836b003e004c4c3841f0afe41242d5818a930f05cc18489f1108a02cc65e85cd00aa15e4009801d083220dc6cf83d910261e4c05e898693e307cc02a8579061202cc0b9841b107627c4420862b0c7a211c495884293e30c2441e801f002627c44218dc121a927c618481730c4e211c487893b894a20fa0f9c05501660d4c11580b306d60d4c6be8da280ab15e402a836d061207cc49d884483e70c24059817303e60d2c41e8f970721277e26f81610fe60bec40941f383e605cc2e383090586210c4bdc63306fe20ea0f9c0b306a624940b980b3197a172c2e78d9f12f6007c009818d03e62fd47f78ba08ceb0bec33a405580aa26760b980b31f3125ee67e85cb19f501561b680550af224ee05985fd0cc30c0400f866080ab01542bb47b182e62224314888f06120b0c1b6801f0b151c2e0598353003e004c0c4caf30311162e38581c6891f162c247470b86da007c89e85c103951b2e00c8085010e146c49d457782e62674436830905860f0e1c28788854f0bec4be40558af21ec402a82a707860bec77843c3854e20842bb85ab01660c1443b8013003a15fc42983db0f420f0c49f80a508fa31e22bbc82101660c1443b87eb0913058464d43c38f42004c00e8853127e25ea182c35313bd0a9e0598353124a056c43b8d9f104215dc153886d0796214c1ec87a1047e1b2c38583c309122182153c1730c8622141c1878880ab007c00982a700aa367c0c642a78af202cc1a98305054e277e2be848e860b0db400f86751de10a9e3d888770ffe0c24059817306da007c41082c502c6339467084db060a22140e382a7140e223c31783d510d91ec62bc80b306da007c2fe857b0bee16ec3d5c301039516de1a984868af30c2405981730f5a277c2db87b70af218ec31787b90f761e962bd85b50bed15e62bc87a90b6e1edc3d883d9003a004c1e580b908a2166411785811c6208b412845798f6216dc3db89df06121eb4059801306a2007411b82750f4a1e3405b89f10f7217f42bd82b1076617dc7ce87af0b761eec2bc8dcf0f563bdc36249f1846e16dc3db89df06121eb4059817306a60d442e386230b9e1eec1838cbd1b12172c2bf8c77014a1eba3d2c5b707b21eda2dbc9df06121eb405981730c6a190431487b90f621eec2fe8f9d1a520ac42c285870f4a1ebc3d485b707ae1e324efc3090f5a05cc1b5835306a200744ef89f10f6e1904314863f0f621eec3da859b1a5216d400080fd0bc238c452685870f561ea41598ca893e30c243d689df016605cc1a983510b3211843d886430c5e1ed43dd89ef8002178449549df82e60dac21187b9084a18d41e587b693bb220c443861d1109276e313888293872b0c2f049bd86da0c84870452d89b21fda204c7b90f6e18cc3d84309868e0db400f913f016626f42968309068e10240b9836d13ba1dc44e18e511fea0b6c17089da93bb10241b5801d05de0b7417b810113b7004c00e87870f121dac30e88ef0f1602dc1488de2938310ec6cb43cd8026007405b83cd017d14b61498d91068e) (ReplayFast.packedGroup 6 0x29e02a8105023605840f982b703660c240598173108a204c65e85cb18ee0284053879307a620da15ec99f108e2114310883a82c306cc095811b0b3201540828309016605cc1b6836b003e004c2bd82cb0606108417f83d307820f3471885bb080a3a5420d818b039a0af4182816113210af6423882510261e4c41c82bd01422542202c251108e18ac42043cd8002094439843038596046c2cc835306a21774165841702360f640f981b300aa0414184817318ba25f448642ff859607cc0d9812b0236166402a8105061205cc1b5835306a2108441d881707a609441638797000202842fc42cb823615ec0f981b300aa041418480b306da17f42fb8e3b0b760c0c0f685d483e706cc08d8055020a004c00e81f28257046c6cf811b00aa0414009801d025607ce05f83d3016d04ae18482cb03e6204c422811b00aa0414059817306a60d4415b85cf060e36242bf8837080e04aa165c11b0af60846489898083e7046c02a810501660dac0f983d3084a084402a8105002606cc00e811b03e60f4c05f836b084a208442982c7014e31c463b840310da225c3d841f383e60154082811b056e2672108c21119790ade1b5842307961092108c1730b9632e20f9c055020a06cc009801d016e1e8441080a118b906ce6cf811a82bf057c442864310d9057e31c863b10d1046e1848173023606cc0af84190585057e08d805505fe06cc41882b705960074082836b020205cc0af84051a521f2c0738add1302162c2c381f28367046c16581b3079a1a7c1178587130106ce08d857702e5046e165801d00aa04141b582ff02020c24059817306a6210c0d982c3108a084465e890f0b92172c319875b1076046c3e08331087618542a6848712fd06ce1848843059602cc0b987311302160c41e84b3094a06ca1e6c055020a004c00e848910310b2e00e8055020a0dac17f8101061205cc16585f3079a210c42088470c3a211426f85790b821f0c2ea45c186120f342bc8813108605cc423861d108a17cc02a81050026007420b80bf0e1515e60b983090be60b2c1e6884109be210c423861d108a12242bc44df80aa041400987be879b05cc18485f310f20f3423084df0f861a7a26fc173003a0154082836b05fe040441384890ba90f360b98879061217cc165805505fe20c444182b7000210142c584df03e704141a881f30b0a0f341d9458b80aa04141a9801306a2007433a84170bc2207c05f8851014e2b12202c055020a02cc009801d0bfa19d420b881f017e21440538c7085ff01540828309016605cc009801d0b820b2c2f982ff10f216ec2c5893d017e1a7c428881f1106029c16384050d2e31c217fc173061217042f982cb00aa04140598013003a210c42088470c3a21142dd858b127a204c05f88370e16029c2fe8dc305d624ec41e82ff0fe517ce3d58e728b830c240b9835306a236242e085f312a6210c4ac88448be7015408280b306d6004c00e858b0b0a02fc21085fd05d601dc10745c186a20d4c6c485c100aa04140598013003a225c52686db05ce24f42f982eb017e01dc2ea46db861205cc358c37f0585046e41280e701fe1b6c358811a912f0dac00e8101138203f243cc9850c6a18a44474827820a004c03b82fd12f915e600e8055020a0dac059858b020223ba244c0b30b16015418481730912137c2fe4489845e161c4c0801d020a0dac080836d003e004c2bc88470c4e20ec20b80b909120a2c0828d871c3232a45de8bdc903302fc1d687c28f93166c2da80011c611f0e02a81050026007405f8585061202cc0b985f7079a16d43d589f510751c2e0b980b306120154398870b108e189c41d8417106e029c62e47bf870a01c2398c001166214ec420470b8b6a166c082836b06a60d4400e85e11c62161441b8421014e34a463880fd057a2934412469f82e60d4c1a886410c5218fc34f85850766105c3d588690b3616d40008dc48d3f1c2c05985fd00aa04140098731016617f402a810506d6007434f47b1820a004c398d0130ba91c2e02a810506d610843858c5d020a0dac00e86cb1a5203f452687310f62204405388268f630adc40c47318f7e029c3e1470b86d60414210835306a200742f986970d96166c6948d890bc203f40008add0f92039c41746cb90aa029c411469786a60d4456289c28ceb05cc18488430166162c2bc45f98bc231c22c5c5870b760b9c2fc457992fa137e1b6801f09130bf40e541f390a20414009801d103e02fc05381f2880b214405985fd00aa041400f8013003a17dc6e1858710ea207c05f80a703e60bac0c687fd05ff058c63541f398ee04141b5801d020210120afc10506d6004c00e87ab10d6166c2da89ef000238c42c28587084202fc428881f080604ae0538c7680ab057c0f98309016605cc1a98055090e160c17f405580aa04ac00f8013031a07cc2bc817309120c044be448982be07cc184817305ff0b0c1bf8952854f0d4c788405582e615e40f9805502560a9c3854055816605cc0af857900aa07cc17f8cbd025605e40ba87b10c6a21d426f87fc88370d4c4924251930e190c316886e82bf057c0f9897d02e5057e0af8579025602cc1a9801f00262494398415f90f21a5a095c0550af2057c20d8ef10256094220dc15f03e601542bc8309016605cc1b6801f091218d431482ff05860a9c2c5888e85ff))))) (q (q (q (ReplayFast.packedGroup 6 0x12ac3c284b30cb60a12259c15502e618946e08786895705540f9878b0cbe3a540b987870c4e123e1bf877e89131dbc0aa836d06a6007c2448dbb0cbe259429344898ede068c4de828f02aa0db400f864b12e50c262448309110d1226283850b10f510b6216842f0f7910e613782630a3910b6214842b01a61f72181c4290856034c42d415586060d4c3c480af0a8a150c24c878302aa1dbc25388b508361e02212c4290856034c3be442390a6136442743c382fe0f0a20cc36d192e13da20bc0bf067d102617a8408832b06543d3440986da13ec124440791221f9443d84b510f904ae09588910fc91016217876c83470db40098019003a068c45d852086071e2418180ae879b12a43fe414d903a220c427827b206e053450d43c386a6123a18fc7f305921fba18dc5990b3619aa14ac29511060a5443d84a510e50a5646a84a3095221d2142c4a90f0d08ee1a9855482ab1e2405783030f1202bc2338155052a02bc2a280af0c360d4c6dd87830ef21da414786630ca606dc1e687870f16066414285a30b5e0c6c3b94155815e0dac00f8013003200741d4823b079e19341e28deb088209b40cc8087029e1e2c816877b02aa1db211dc0af0a8a0f341a98dbb036a056c11d87830eea1e1c0bc84a50f0108ee057861b04ea08ec363874d07850a560578545052a0f6c1e681b51af6056c13680e3013e10141e880af0c36007c0098019003a40b43bd831f0f0e09fc50d431f8e961d346c18db3063d1016057861b0f0e0f4c3ba806f0ef10f4e13d8fe71b29034e1a880d307790c6e3b1831a879b0d4c2b285670ade121c43a43c38b461e1a1e0c199010d0ede1938ff68637142c18d40a7814e02bc42240a1815e028444743a1894611ec23f879b109a206c0528c6e868b0db41a982fb0afa05dc27d848686430c843ff852d0ff50c864b884dd09b621da18fc3d1078e1dec3be84011e6a0e843b6809f21b50c4621688628613141444043058a06201a181c467070d0bfe43984ab10e10bee1a9896e825704ac44884b510f506563db84b50f69064e1f48194806700cc0c942df86de3d1a08dc32502350b2e22584048587166c33342bf8402247a0b0c62d02c10af61f38f7e856f00c41ac429185261b9213bc0391ac908fe2bd891c83e70c9484f40af8b8e02ba0d9c377229906562ac90f4832707746964169806e3f620b0c5292265057e0ea81688243074475340ff86a636ea057c15f02e602bc0908749134a03fc1b6801f068e26ec19581ca82bf03fc0b980af02422694192874906d6004c00e9027070623746f183470812108c2dc829105ba02dc0aec101067d04861bf815d02e618c407f80a1015e048419289630691057607f8173014202bc09083250692096c147812b86a6224424e887c8243222c3188886815f0f5407f829302e6028409086e5015d048607f80a106d6004c00e8121046e238443783db079e1e8c20f8855017a02942008c60824303fc14981210142367c41141219bc603fe053817301fe20ec31b871681ff0f54053884302e625ec16140d982760882061c0a5076d02be443863710dd02b60bb834a8143029c0b98603015e269406189dd01b21874421812b02e61874056831f103e007c009801d068e0d2416e82df051e0a443fe87b70fd206143cf80b702ba028462c40ad82e6187440f85af0b260db41b5801f003a20c418b834702420bd43db8101015a1fa41478753039902b60c182bf04ee03fc4058193015a0d2419187cb01cf039c11040ad844e0964148879f01421bac36280ad02be1b3a07fc277057e089c19084a10ea621f414881950f3e028437586c50daa1b3c07f815f818a1f2c21c885e825702bc053817301b21874421836d003e0a1c3a981cd050e0c7c16d834482370db41b5826b063e232206cc0af02e6180c06189dd07862692061c6250c3e2222057c173015e0f54061861f0c4221a2061c8850c5621b2057c0af07b60f541e787a1078a21b46cf885310c2208421580c5014a09e437680d90e3502be08d81730c4202bc1ea8864815f16bc0b986210b2601542b783db07aa0f3c3cb83c51b3e212442b88170712089c23f84770a9608fa053c173066a029c30182bd07aa21e2053c0a702e6254c19a86b0814f029c05790291b42046c3f5887f09562212057c173015e0f540af40af814e223c487887f0b2a367c410822704ea0f3c42980af0b560f141ed854d10c21e8450380c5101a3dec18781971a7502be43b84a70fd5029e0b9863b014e02bc095899f02be44f42a685ab02c102be05380c307aa05cc31d8353133e2014057830f10ae165c0d98d9f0b5636ec40b857f10ce089c13a8849032e0f6c3cb80c51d7d06ce0b9815f02c2267a061c0a702e618ec095899f02be20143e380c302c30584432811b823625820b0c7df121e129c43340c3861e05cc31d83531b3e16ac6dd88170afe219c1138275109216540cb83db0f2e3e6c0618d3c82570f54053411b89e2106a059c27d06a60c4446f81930f0636ec3b740a782e618d40b98953066a0bec16140a381462054050879480ab05cc059830900aa041408d812b036607cc0b082b7057a32f4053888f0b9631dc1e586ca814f046c0b98161014e015408281f3056e06cc184862310420b1c16587a1014231c418382a50f610b2e08d81730256058418483d90579) (q (ReplayFast.packedGroup 6 0x1f743ec87d50fb61e3c21682b301850b2e1138545087208ec165851d058f095c16342cb8476097c163c1b7080d089e0388173058e0e0c11342c782e60b160388383047e034a15ac2310b760a12150c58306a6007c0098487091a17ac27a8ef2850b16642bd8e3084ff0bdc1a340b98866209405c881084f722ec09542118af6191410841bb84f621140dd881284f709ec41082c50ffd09ee166831e84a31e9c3d6821b0f69093e130811a82c70a9c00f801302c508de12b8261069108d60ff80311e05089e244888b080a221a10cc21910de0c443e7421984321f1c21587c4843310bc2188856818f0d4c1a880c6837708dc168831e82c706141a540e78caa02bc192902705ba060c3dc88971066039c8b287cc82ab0dac2c488ca81e33d4439b8b0681cb160c4c040b58cc608ea038c07106fe02d40b9807104320554009801d01e21de43c2877501ca18fc3c383cb0af60f643bd89810ed202f40528aba81e3055411785871302039605a817304321de43c2862d0f1502d607280b500e2055432e82d281cb01c40aa86590f0d031e11785870ac502d603881550c92197411d878280e308643bc801f0026006400e902d00e205542858641095501c6038815501ca10743bd835306a205cc2f285d9016a1dd413a816305661ddc11880f11b12158c3b6878b0b3e16643be80c70f0d058e0aa80710bb217942f6816281cb01c40aa836b0ed610842c280e502e617b42ec80b50eea0b1c0b1c5270a2d02e616287f0816b055403885d90bca17b41a98351045e158c12f824f016a0eb47ea40b586d63e346db40b388562172038c155002602e403980710602086400f8019003a1de4816838709e624b40b187870c36191c2c880b50eea09441138d950b7603c40dd874b06521db43b98d830ef63cd4059877d078e1da205ac0b9070e0554009807100e6058c323878b04321de4180892d0f0e186c279801f003a006481685871f1a02d42ff87690ef616b411a904a84a3007c0098019003a40b43c3878b0eee0a143ba8df91b2908f641a82b5100102d605a83b2846b0c4c3a58765050a18220fdc2351076210c31e884082c70c046d640b982c602e4072c50b0efd034e1658251107502e60b980b902aa0e1c32b87868173058c05c821902aa0db400f85a1047a05cc29389810ce209ec09a813707a6034c072809f0fea20ec43784f3062624a42ff81fb105616b40ad81cd0542128436c88670d9215b425288170786219213dc36d0cc1034e0b1823d02e6149c0aa83d30ee202e409b813501ca058c11e81730a4e08642d08155130219c413d836b09e624a42ff8adf0b5a034c36b8777061a0a82069c27f0ece1d3450d8317106a0c4c30484290856034c41443178dce1d9c186833d05660c5c1428ffc862f208c05a885484f705544c0817304320dac423827b026a03941e987f309e624a42ff8adf104a16b418b82a10dae1d9c7fe842901a6141a1e9c02d15162f6c28e82d583b2024213dc21902aa0d4c1a883010bb61fcc0168a8a847b168410c81550be615544c0863d0c82152a0b1c1550af6058c3c3877f02e60864320877882c702e40b181550b0e1dd20b1c1550bce04dc2bd8787013e05542f185e70c36160c2b282191b2a0f4c13d874d02b61b1c0fd823d02c61fdc162883c82c7058c3b840b982aa004c00e82d50172186c24785650b0a179c2c1857b0b0e3c2c2f187110f1a1ebc3d987b70f52029462e8c6509020f4a247c0b90a4e05541b589810efe1dac3c5848f050a380c57d448f86a60d442ed848f0ac502e63bf817305aa0554009801d0ace19042bb80b9095618bc10c84df0a4e055429689810af21eec42a86cb0ab115e61b6835306a208bc22889810ac638ec19f87ba8aef05cc0aa85850a15159e10c87788ab3100c6304555843220ec0aa85f310d6260431f800110d1152e00088408a5b08640aa89ef0f9217ca26fc5990b3617ca16ac2d509be149e000838689bf007c00e8013003240b426f850b02e605541b5835306a2176c4c08e030f160a1457d450b84321de40aa86430c5e1e143e4878a89bf08643bc81550bce15ec0b986410f0d0b5610c815506d6007c0098019003a137c07282d51dd21de43b5902d0a161dd413a82c70a2e15942c287130ef5145e00f801d00260064816815506d60d4c1a889810ac61e2c7018285195d142e00f801d00260064816815506d60d4c1a8858d0b0e1dec4c0856308061e2c7018285168d141e41c842b108d10b621687ec89bf39743b544db8026007474444b384be09ac1a0448f86d600742dd85d902023972244c4890c561894435448993b621a217cc2f9068d0ece1a8841d076510961a98351080e13bc2ce823b0b06363a202c6250c7a21ba11dc3530346126210cc23b02aa0d4c00f801306a2006400e840502e610942cd85b5064a07cc244902d091e1e1410c863d0ac612ae2bd8786891f05542da859b034e0d4c1a880010a2e158c3c1857b116912260aa842503e608ec0d384890f0a0f5428b89be891305542128325080a16d42cd823b034e0d4c1a885290432158c2c1857b09dd08660aa825704320d0c17b8770884b10140b981550f1612243c2862508491226202848f02e605543138425847e1e1a202c23b02aa197c32d8785096a1e1a142c425080908ee0aa876f091207cc11d878b0f06) (ReplayFast.packedGroup 6 0x8ec037805506a612643068013003a006445d826d077a096c13185a701fe01c41c0836b03f610941a58d7d0ce63cac1ee80e31c561a940ca40ad852a02b420341558a72399a072c0251b5e253a062c0e500de031465e40e581ca05cc0aa8e7911210646009801d031702fc1e880b682ef0db42c2858909ed028e05181e4818b01c41c184d702e605dc06287fb015a22420bbc17309ae0314448834b02ee0f320bfc07106d6107c0c580e682f300943a840c5818a05ce24980e50529056e03780550bd62c7458f851c818b073c03880c507060556037805506da0d4c1a8889109f641cc2c185eb02f205547e181a30a3a192c6c480b9163905560378055087225dc28e8257036d03160e7806f00aa0db4069834b02c603942338673051e06dc0cc869a8167169471840af861220241848305101d029e03780550c16068a050c0a10f4101be0aa80e5016601bc053836d01fe05cc33983cf078a084485e815b015e148c20080c4815f039405780b3110a21dc251887e82b70394057884b109e128c42640c5818a02cc03780a701ca05cc33983cf06d63cac1b680af09ee346c6888e93176503160aa80e5016601bc05381730ce642f407f83cf078a08441a9866f06a216946c483db015e186c10c82270802087c050817f04fa37ac29c8455032221740ad882f0e5e165c06282290da5089e427884d0a0a200a10cc0e501660864442421f816601bc053815501ca05cc33983cf06d63cac0d3836d015e13dc6878bb100563d1210cc87f0a0a2032108c35300de02cc07280a70cde0d4433985a51b1202bc30d886510d220ec43688671262215c415856f09b216542348389045216c415c8f2e82ff0394057806f1082136441e415b86a60d44189830d110e36244174155815e03940aa83d509dd0556059806f014e039418d80af06a619cc33785a50256127424c82630c1638c2095c21f133621ec25887e4815f02cc03780a700e202bc17d810181ca0e0433940af80e20e0c05780b300de029c2338672815f0f541ed80b300de029c2d285b7015e0dac795807106da0d4c0098351003a0e0c49c866f068a26540fb817f1b1202f409b801d002602f4037836b02021b3412840af86a635f4059806f014e119c2a28fce80df01c41c1821103f601bc10c81550166056c05782110cd20c9411382f51d060d0412d8d990255089e1b6835309f635f20aac06f04320f44059815b015e0844334836d06a6007c0098351003a089c2c481551b1202dc26d823d1e96072a11ec36d06a60bbc123875c844f07ec108c3cf00dd056e03780b302b60f3c444415b80e20e0c059888502b602cc44280ff042108661e4806e83cb1ebc051878d014a1ea2073c2f51a4902863ce84d90f3101be038838300de02841928013003200746dc834104b60a3c13d406f86da007c009801d01ce086406f806f227e02fa073c0e702e70e04038415b896a1faa073c9ab0166039c0a6c15b10a61ee4201886c81cf028407381730ca2194c059836b083e05343da81fb08ea0d2c78e900d0a7230120a6c14d0142039c0b9865301660dac20f807106da0074113834b201a0cfc08080fd05ba092407f81e50a45089e05081730ca2194c0fd414d8142039c0b986510ca6186c059836b083e0ac4113815b047a05340fd415b928625e43d7414d854e0d2c0ad814c847b14e42998d1a844f0d4c24c888511120846254887e82e702cc0b980e505221d22073c0a1064a02cc1b68291044e039c0f8821109f5089e038836d051e06d449c81f50681039e05082910166039c108c653121e02bc3f58889095a21fa073c0a105220c94059836d06d613dc27d80e7083e065648c836b06a6004c00e8407093a096c1a0840905ba02fc0ae819481cf19540738346814301c41c080a08317004c00e80bd043238f208dc25d1c8502d62cc836d06d608bc2c08e310b8a0b6c08d8450814302cc1b580a100e20db41c186690b3208441ed85a5016a26542db818b045e0b6c464418b816626542cc836d06d6007c009818b1bd606d4131818d1c620b742e2418b8432007c009818b043e0e844cd887a843f0bfc3f14219802600746fe421180e20e0c108411b8526004c00e90b5017a160408d8340842302cc0508669052602841a082610b4a046a059c0b3018701c41c180c301a607ee1a982951b7613ba069c353045502ce11f821100e202cc0b980e50702034a072c38300e102ce05982b50b32030c1a983510cb2195c2ed826304ae186c1b58013078a08ec0d181b70882087c11382f10fce1fb4216828281670ad42bd80c3125607ec30d86590cae16dc1e783c507b602cc0728847110e20d4159823d1046152410d87ec81cb068c11d828501ca2194251886681cb0dac2208283043210ac07284a310b10a0e1508503105a0a0c22942a18a723472142c59310d220bc439884f0f3a217443d82290b6615d423480c508561d12059c36b088232c465785390165089e434883b04361f7a059c8690166221a0fdc0c30bfa05cc4958461058903961818866818701c41c080c30422089c0b980c30b3601c41c181fb064a0a1407285111c4e13ba142c23104ae269c1a142278186166c323864508721474009801d003222ec16340c38026089c2eb84390596166432d82b5050a031c12b83cf078a0f6c6f590b50542415c17887df0fae))) (q (ReplayFast.packedGroup 6 0xcc4030435b80620eea1a9c719225a29043118a2086a32394473862511d50bfe17f88fb096a12c447e434594561294514418d82a607ac0c643438b0a363a0e4cbcd1b0228ec3148a1e82c344c40e48a5102c218c4519432d85360cb2090c47f0241036e23f80da86530ca44d7434186623e12194c9cd0c46273a190d0a71fc90c7e46d80848243048470340db9c0e1c7406d431b83ae1a8a18bc39b12d108e683b82db0c2a25b20b4c1ab03a208e40b441c7838e082470b8df1149a388a189c39308ea0d6a16bd0e70dc60b5a0e3c4c51be207bc0e341219aae0482188c6911a550c360fc902e850707c47898011050502d66b680b48613046416b421984320b8a182d07722ce0fe42a8848c833b026404b83f881bf459c07f406f81be06740378270816b14f405a430388ce379a063c08d018d0bfe45e88b9095e22fa17dc4d102fa054c069406f80de148a171c02b1eb20d6216dc2671b3236f2169c39b1d890b460828fa0859b0ec479942cb9ffe07d478742a783ea0a9a117c53f045d0b1e33e8e4c858b0f8c85042478992091a15cc4c721250ad626582b4838f005c0e342b583de3fe2159c475056d0a9e29f8f8882df118c0b742a18662456214ed0bf1c2d0a561f4841e851704648734285899a3712141c4cb205e031213dc17d09a2034a13bc25904950946176829c849f054c062424983e2132c6a49146848f0fc407f424189a23fd211ec4cb03de3c3a11dc3ed02f908be2628ed0845313440b142278c46241210fcfc51c05086623a8211899635620e3c209038d07ee6aa80fe83cb1b746c241bf84ee392c145904083770174383417182e60fe2009c01302e106ce0098edc834b004c46c41a3802624520cec0130339067e0098d5a8333004c79040f7802603da0cac0131dd906460098f9082ff004c79c417d802638420bbc0131e3505ce009860682c7004c7c1415b80263d020a6c0131a9d04ae0098d5c8203004c28940ff80260dc2010c013004103f6087822081cf004c88740e389a206ca06dc39b0815034e8b481ca81a300dc3ac40cf83da03e2063c2091a9222ca062c4cb0481030e08480ce817b00a40be40b9823232a205ac33b044502ce012802b17b902be08c8e8a815b04e40a08eb10441029e0168fe4814b04a47ba83ed0147004c04b803901fa35fc0a781bf01a102863118629120d01c6009832b1e36365a037c013033e06940104061802639ac8aa861480ab052c3c8401f912a19ca00ec43d1cd500660e682e3038d004e03883830026159400c84d70b6e007429c8872803b006423c80128033028c0378055003a006432281a280330074009856501461664037836d003213dc59880a71c610066051806f00aa0db44b6864f00310076051859900de01541b6801f1a122ccc28e801d09ed007e00f80a300de01543228353093202bc00e90bd0255007e00e8013014601bc1b6835309ee33f41e78499092e21fc2b8884c803b004c2b280a305f616dc00e80608033028c00e834506da004c2b285b709f62654059806f00aa0f3c2d4841900310076051806f00aa196c05c4019814a02b4127817e8027028c03780550032004c322865b0cae02e4420883d04761f4a009c019014601bc02a807106da0dac00f8013003a02cc06180c50cca19440d183cf078a107c05a80bd014a039c27d841b01420c840c68cfd1a1243c467240c58032211406180a30b3201bc02a836b06a60d441e783d50b4a0f1420f8837107619bc41c8389080236242cb839f19f62cb459588250e1e38c42d8867b014e125424c883e8187028c037805506d60f54331864d107621141e783c5083e20dc283844108023402059c3db0145006600c80a3056a0db400f80b3014601bc02a86450cae08ec19a812b0173028c2bd82b50b3201bc02a85b70bae056c27a80c7017100660388383003208bc05185990b0238c419a806f00aa0d4c1a883d50cde029c6c4806f197e028c1e783d506a61264061849700de32da061c36b083e028c037887f10f6219c426882d0a56100415c8d03132a33d200cc335014601bc02a807106a60d441c18381079e0f6c2d2866f1b1202b4051806f00aa16940388383132a16dc00c812b01460db400f80b3a17a0732056c36d015a13ec0dd85b7064232c2056c0a5003a004c05e836b083e349403840a5803a004c05e836b083e01bc06940a1803202b405980a30a9a16dc0378013003a0f3c1ed80bd01b62e945d38b9f16f602842118497014a206a059c06f00aa0db48a740ad8146166403780550b4a29cc718401981461664037805506a6004c00c801d047622ec24c82630c1602ca051c0c3014601bc02a810100e1028e056806f00aa028c32f8439018a03fc6cc84ee818b01bc02a80a30cbe0db43258521018a21ec05685eb096614742998b32814702b4037805506da058c32984fb09ee028c73c84068147058c1b680ad00de015432984f702e613ec19286550b360dac1a980130032007407f84991176182c136826304b638c40bb841f02fe05340c88c7701c6028a0bfc4091c5605fa0b9c28706da13ec177841882c701bc02a807107060e0433440ad80e20e0c05640d38146053463b40ad815a034c0b184ee81a702b4062806f00aa01c41b583531b7621ec3fc838110ce07ec0698d7d10fe3cac42684dd0802340a056c351015a) (q (ReplayFast.packedGroup 6 0x13ba0bbc46115fe2c0c0548311044104ee09d81428213458402440ef80760d6a024cb8b00922e4a054c4b1143a133c1424049a0b603bc024810916fa00d429c847b04522eac1cd8e070dde1bd42708d350c02358c05482ba82132de40248109006a038c0bb817d171e0f7c1cd8ecf0dde1bd469a86011ac60cb420785cb0ba202a45c2432d82160882084c22900932e345bc8049172213445c7839b1d9e1bbc37a86df1ac6150c2488b96809303bc11d817d00920ddc03c8b910292114c23d84d881df0f0c5ae8b5101de08a45af839b065903be5b080ef02122d7a196cecf0dee0cb439d8b57069606d406e851082130e6c5b084d11d9e1bbc37a86df1ac6150c2488b6281df297452f846108f60d6411d86ef16a634d437d809301de3ecc38a834b092604140848f0d074a2d621afc45d06bd0d6e81284d103d238bc729902306b63ae2296c6470881138e27182f70806456a290c541098a14846de90748a4f25b416d80608a4b07b47df405b86ee0d3c02d86d1097a1b7a28ec55121a50d5e67490af1dc50b961c289ca81bb075406e42d185a21be4015804100a6374c33f81050d0e0d5c70242d18d1e0b441724357839e0d5c12942e580561a3c3418e051f823c7c0e782e504a5145e1af851386de1b7a288c4310a862d8a196c4d108f614e42708b59048239441968b5281df134411d817d02c62d4c1ef8b61012604ec38a80ef02120a6c7288b588a1714e423e8d5f1a82428a229c3df09a2394c70c846301ea04145bc84530441141e0168ed488c71a942314505971e13be8b08cce89bf2e3c0538041035e3b8226ecc5f018632aa188c1af008200ac7d88fc10622335226dc07919760f4462e837b004e245a141c4af0505136606c81ab869606d40d58b86896b0dec06c89f3115a12d445744c3849a0ada25dcb8b20b62e4a258c3ed01fd12b62a084c51aa60c0427b42398a821314256823903ea3e1a257c4c501fe1504208841517e201ac7c3417182e203fa256c96d05b63e120a7c26504c2053c858448b835e05e20dfc48b037d11a60ec89f888c707a40a98e1902fa047c0694439824e40520d5c1ab13050c9e05f8f672081038e2a180e284f71a9413d41859fee26840a98185064d07fe0f4843880db07fc016806c859b3c3c1668a5a88730fd41fb8fff1ef90c9e26581eb1fee26840a98f19064e10e2212c4cb03e2352484142e581ae11a2054c10b015100de01b82e48147047c05142d985b210921d5c463075505b60f5816c89570dbc8a141c78a82071a254c47512d50d561a6835481a314cc06844a582e617da251c533097e07646e442c180560b02250c3f3025506260a9818881e314bc078441b8bd241a2172c1ab08fe12ea12ac8b11cc50616172841b030904a60948282832f065c12a449585aa075464c43ab8756424213dc15303d209ea001c1d500050afe0a982bf03ce422c80f441fa0fe107a21cc4391de5123e65481d119350aee15d8b9c8913132c8a442af9fee268409583271dc906360f58ff713423b9c0c682af064e44ba15dcdd1170509165c782bb1711077e0ef8d6081ef00f44d0818d048a03da028c11900a1121e05e8ca288f3405c07c407b81b201ea15dc1110441078e2a78c74822b04545bc416b82d60aec76140af83c602ba234c1a71eb5114e0498ea088a311ec1a58451123601ac4554451869611ec4c4440787e638e2129c1d703b632c2125c2531de2092c143854d0cd90e560ed88ce86bb1cdc851435b8a9a155c243840684f311d41ad41b3879606ca06ec47d1d5102ae4d083b7205502a61f180931d6237bc20780a90156361413c86d90d420372017c02f209d0d6e4588ee68193130c6ef835d06b603241ca40b181623f92227c1b5132503c625f80f0886314e4218443984b60832219cdd9224102be08c9003015d10c623e8fde885f076c0d58d2e8007428c35c8002885b00c40ed8f6c847f189c4d9823f13c10b9e2c382e687130e244c58a22821f10b40878bc6885b041c603810b17a910ae8b586110b7e03fa212c30d025a07e47b986f0884707bc50941679d9640f40b34215842a36d410b41c9979a072421186410c5e294a211c1c9179a28bc3138a2a85cf16ec17385fa821f32040878c5488430dbc1f583e91ffe13da20ec4cb03d613ea20dc3b70d81101630b861104b215346e3420b841614921ecc3d9080a041c63e430983ae0c22127c1eb049d09ee0bb827a873f18dc1cf43898c720e221a1c59b0685034e1b780d28813442c204441985ee113a15cc48305710eb61d690ba872b165c1ca425184a23962205c267129110268448936880f00ec2f7440587b2043c0838c508807153c2ab85fa87df04340898c5087b32ff45e0810b17a10f4e143818684eb09d42e943d199760f3606c8c20842b08541e686390c7e241a1e6c8e70c6223a21e5c3ef12bd0f1e1708ff6878700ac01a803116a10eee73286210c6627a21d9ce5b11e6446c32089088763367c81489ac8743229c44e863b11310a7e14f88a686a328fc51e8623143d089e47282271205085e1a882170c7e18b44844217920218a448242159206240431a88e4842708544ab89330426251a10ac3a1042e085449343a19242086c4a2439f8c8618ac51a43898c3e18dc51240a1a0da028488e88e686e323043af88be86db399452489ca86d7) (ReplayFast.packedGroup 6 0x10403c81af027502f601380d9017a2e52094c1290e6e35a2036c027029201b47a48b5d05822fca084c545099607bc81840238a8a132c4d08ff703d610741db87270bd6175c72c800f004604220a4c06d17cd04ee13c82e2825311ec868411f873603c208ed05103ee3c5401d8184822f118405240c59dea0312084c9a102a60edc01081a1041903de0ee810d129d03a61f0824281c72e3c5cb828b171102962fa83ac80db01b407185070149038e0138cc881b3009c65f406d80da02965c68027172a2e2c016823481471514027406d86fa01b204cc68f014d01f61748e6d026101a623a806880f706a401486810d6a3d8a034c03d01ee012c0c6405189a215047d681f11f863d4c0344027804e150403e4027804e014465b405b8796354a028c05b004e01f4262848b1715009e03e805b00be01e4013845d011e2fc2013c09900fa016c076805f004e01e403d808f17e20c0c1eb83c900a2027626282391aa613dc256909480a32e345778cc3198a0144655409980fa016c262809c80fb01f465e8cb700b63fbc5c5407d80b6009c82d807d175a01041ab81af05a101f602d8507097501ee02f807a80b7009c03c805b013213142a08fc30146425c22e8bf1011e091c07f80391f76030c65b8b8b00fa326a051c0990a82016c0138cbb17ba41441018221171634ac34986b303e2084412780c508ea326c247815100523a7a04cc05b004e028c04c8e15197a2e2c65c8041087232a4231850b1935028e02d802700f2026405183d119760dec2318c9b171600a40d489f281470364013803900f2029408f807701460fdc5c58cbd195232e42e88463037e326c0d480c1869606d48b189d68133016c5ee407d80fa19f46a6405b804e01e402d9097013213142a0845d070e087c047824701fe00e47dd80c3018201040d78218818315045c380c11719030e7ff9144818301f4874409980b6026406080c322c2121a061c27b004d03065c980271c2a09ec06c8505170e2e242e8853903bd02660608b5480df06bc45c405b804e030c2a0805b040604a4035c4c501fe414401c85411f86459c035914503ee44447c3817101320e9c6df838d1c4a119c8ad82db0ad601bc1ee406b898a03fc82880390a820c146a984f702e202641d38dbf064e01ac181405b8186150402d802b00f2038c0a4808f17e20f5425a8be281c7030c2a084c500f212c407f808f17e20c0c1ea85271aa613dc2718be905fe085c06ec3a900c1030e02d80c3004e4584231848681b310e401340c380b603068b08be481530d34747405b804e016c262854116aa414407f80a90406459c8ad8a4d0b7e0fe42a881f120ce0842054c541098a12c4094407b80f2013a034c5411aa636ac7c3405b804e01e40348b5517262e4402d814901b2118c5c381d508720914228405b971e2e441f08b93203a37445c4807b0a862e3423d853900b61ccc851407b97262e3c5c485d10bfa0d1c5cb844d067614ec80c8a2c80d301e4013823b02922d545c98b9101b211ec23181aa809f1184024c08f070d009e0278c5d00d2009c02480a90a82013c03d8cb68153013c62e80690182017c0278049098a1504054820f197632e47d286851a6e1d840fe852309263adc65b40c1809e3174034804f009213142a08fc301522f7407f8cbb197232dc5748f4f044207fc64d81a903e208446e88ef91952123c0da910c815301a40278049098a12c426d40699716013e0248069009e030c0cc8541098a030402f80a901ba1b7c1ec831481bb1a1437784c31c0901ee03d8e4c818315042628fc301822f0456380bd01fe31b41e59144818701240278069098a058c060811d198503062a0845d0056145c16340a98a821314258830b035e374c0bc83ef18e5013e0278069009202a462f404f80d2013c02480c11da6137a060c4c50962041c18a404f8182013c0348049044202a4662813b198502a60158541098a02a2060c04f00d2010402480c105a6330a060c4c501fe00ac2a08fc30dbe19f43778fc11d9e2bd45f081ff035a327a027c0690056012426285411f8612c486f822101860b6402784dd1989013e2578541098a01e406086df0dde013a061c079011d027645186df039e1bbc1598d5280d32de40248069171a150403e86ef1d9e039c5c74069971a01a4024809d1da62e3a04ec541098a12c408386df22a501a65c6804900d2150426286df0dde3b3c5c74069806a1504262807908c22fc436f80c10dde2d54257804f809e05bc189822e809f131407f83eb0a82185429384ab04d2099c6a98471013a013c0348568809304240248cbc80f701f433e40498092042462e404980920424049807a80fb144c1af407b8092009c03d81090082030c1148cb7197239341bb867f0cfa038c6f28d371982037403e901b1935030e0848bdc80f7042403d8c5c8153414c726407b80f6012408480939fde32da03dc109197601240848bdd0126030c054807a8187009c2a18cb9196e0f84726805b0cf902a665c8cc11f323744654897d068e17f408b8468812701240848461015201ee03d86930d4e01e41e6822101260f9406180e902fa074c654810505361492054c079029e2bac0544109821231940bb8109009200ac142811d199d0a166638adb058d05de0848c65021201240bb8be519aa34cc1108ed30476137a0bbc177023a)))) (q (q (ReplayFast.packedGroup 6 0x6f47f78b3301ce2cc206dd05b01b62bd482d80010ab6098412b83e7076a19fc73a8a7b01ce116c30989130692072453f40db8002156c1308257167e2ce4073845b0c26244c0e28b4281a703f457480311f423b4c78e8f090d1211d434080d31c9a2c4c8898ac681a729948898a6e818f3f240cf40c5818a08cc1188eeb03b9031600080c503ba06240638b4114fa2a7473a867f0d0e029c59940c784c6095c00080c503ba06dc2b08265077a0624130855b0c3208c406380d30a66259c1788ff702ca073c0d78a5d14e6436453d40d384c6095c0db85330002126c0628a39046209842ad861901a6157c2a982f11fee05947ee84a7146d034e4e489c70a06273a063ca9914f206f459e40c588ce09842ad861915f22c2423084670002156c2a9826304c2095c1328af5160a181429a8237145e0cec57291030bee40842e58a5481870f5410b409f82760b02035c0090a0e0f0a028c32f00c100ee004803b099201ac04680ff07ee092401d8051001101ae264800903f2177c27e8051830a41da01dc0090046023418e81c1084900de7c08619006b0cbc0444029998232dc5278cbe8047132c07f80230aa215741fa80350012061404681f90886419400680112232123412881ca804703fc0118029006b002407f808d03e235240e5842501ea01d2014c009011a41442219065024600341fc8085086e002404683870a5204e40048185044200d40148c5d196e32fc5c580ad1e7e3b2201accb9171e327c6688ebb198500a600481850286319c62c8b79096e317a011c0c7001300d41638009098a00a407f83f507ee12c42a08fc3004606840ee82ff0186048411c40298012150410880090a820a0c0048541225211d4011809f0b8e00a201ac009098a1504011809f03f20c347c38d530b8e11d401480090a8207e47c385f11aa6131407f8fc3029a3da4843846b0a4100a60d0812505fd008e01b800900520fec01a802306b500d600484c5048e0fec07f8035049e414402840358012091c262854107f603fc0d7803b0422014401a847520a20f44196403b848e13141fd80ff05620142004c00905b500a6014803786b241640d0402980120b6c1ac842907f6008e101806a8013083c0048dd1060a07c42808533035e00dc2a280230052113a01bc533099600240a682951ba20b1c0f88501068e059c181833b0c0a28bc0e983831aea00a2004c30503e200ec0628545006e00241a381b5035e263c163833b060500de06285450a5203c417f850120a20474110823906b20c0c08583e3073611fc06d80d30c6600da062c0f109960bfc0f8821109f611d42e380c520a2049611083e301a5031626581f109f608442c18009018903c607881a103e2002401d84cb060a000c2808f7502fe106c0a7834702ce04940da81af132e26344c789990ae60b2413a412d937218844db41259d22004403b8415025500260a9800881e3083c0d082d907060c72069c359062e088201dc03b0a02047417f830504723aec140403b83e200240a98029858e074411c400981a604aa003c02908fe06b475e844905c61bdc3778009000e1adc69a816a806b0b4421c82de8007049401a830505fe04b41ac852f028e08e401d80f10352120416383931d4a000a0a3c12d06b24574092412d85fe0c14092812d0472252c25182c6825b0bfc08f8034824b088401a805d07c60c147a68280807714bc01a84bf0472075424084391d360d6201ac1a107b200d4092812d0472135c280803b03d2051a01ac3d9006a3864188403587b200d40ec81cf218d076603b803b047100d616083d9061638841278035204a0c540ec8e8c87b314ac25f830505fe07546e443d1808e0b8a036c5bf00d90d762c284a4862f042c18b42cd9d56146427b42858a82013a0cac47b1ad214e41ae413b83b63b54142407f82760b3403f848503290b3e8538fa0804f009c16743cd804e2ad21e1c027176d0e9e0138b70874b009c5b9438d804e310a1bec027187d0dee0138c2886ef009c557435f804e30621adc027182d0d660138c1086af009c61d4355804e2a8a196c02718290c9e0138ab0862b009c5b54313804e298a188c027185d0c2e0138b68860b009c5b34303804e30b217fc02718410b7e0138c1285b7009c61542d3804e30e2168c027186d0b1e0138c1e8583009c5b642bb804e310214ac027184d0a2e0138b6e850b009c61e4281804e308a13dc027188909e60138c46849f009c5b24245804e30d2121c027186508e60138c1c846b009c618422f804e2dd210fc02714c108660138aa8841f009c55541ff804e2aca0fbc0271549077e0138ab683bb009c55341d382ce27ea0e2c349039103be0f48f7501dd06fe844910b1d0e102203dc07b0d1102de00a800d016d06ae00b8eea82ef180c0bb41a1804e30920c4c08d070d06160468d76817b02f407f4179806a143a0bbc4970a1905c61b784c7099213a4861416f82fe2f820a7cef921da12220a4cdc5052a37147ff841e828f054c0a48189028e0ea40e290ad1cb105262ab84d3210504ee2ae854f0906226a06cc4bf025211ec20083ff06a902f616f844100f30fc4036c5bd01fd009e036802700f21d545c64079804e1a5437f8281171901b60138e970d2a1bfc16080419d9232da013c027172a0364020916119b50106013806d017a32945ca803b01b2) (q (ReplayFast.packedGroup 6 0x3461bc80e8819f150423285e90045033604680cb841237c426880cf1ea902b62a08e1704121aa40f79043003a395c00b8e5e815300ec5c68cc917be00b42998d6f03fa132c4d0814d193a03f41678cb6806314bc01881db1be502662ca819680d315ec2fb406588fa11fc68540579f4239ec73e4033825a18ec31789ea804713fc0e78fe521821a241b786f3056613da00ccb8b0066015c00c8b95060a02345aa8069171e008c2f4802d07060e045368a6b1e1243042108b8680470c1402b808d16aa00b41c1803300462e4400c8b95172e10ac302853514262e2c784806480af008c5c88019172a00cc1828057070e15145cb860508562e3433c849711fd01960f58b86806700645ca8b9301e200cc02bc37f00462e4400c8b9508ce2e5c2158fd6806700645ca8033171e02645aa8b9301e20c141c38b8b171a19e423d8f43092e073c47c8e1b069500ce5c98019172a03c45c68b8b02f2416c5bc81b916a9008e00c8b95060a008c0468b55005a2e2c7f2868d0e7600cc6b38b9280670c140118019172a02345aa809902fe2e3a011cb8b00322e540118b5501322e3c0bf80a91725008e00c8b951c3e056c5c38033202e448c0118b8f16f22e2c08f8b92806700645ca830502b600bc2128b930a5e12fc70f8b8720e22e2a017c1411cda05340e18088804302348074019860a13441048019172238cc0108541033e026c0cc820b003a397c14e801703de395a010c02109a20c1400c8b9102c62e3c0468b55005a015c032868b1ac61a1437d868d0dc21cec1048e33172e29b45358b930b963a8c1b28367081a112c5c6802f1cbe1cd400a800d002e00fc025829b1cae0d8c184860f17123a0415282e901a20882017c4d1060a082400c8b911c662e5c0b18b8f004202345aa802d00ae01943458d631726172c346873b1d460d9c20783930d0a34d45368a6b027205140a080ad04422de40758e0b053638247278dfb206a004479286ba80431344182820900322e447198b9702c62e3c6f88089001a005c09c8141039a395c11081c70536073c5c98021019e2d52010c3e3060a2b545368a6b00ae03ac35686ab0e761b843458ea9061200bc23a8b89057e2e1a00cc3050852006400fc0c902f900661828209011a2d5400c8151002e054c5c3801f0542026c010401f860a02345aa801902a62e1c00b8e5f027205640088151003600b42148a6d14d600cc110814b07ca1c945bc80210196097410484d10a82067c04d836b0a460424526811b1dfa393c8838413082239dc49f801e806700640a98b87060a005c72f815702b200440a8801b011a2d54214820914da29ac0df80cd033e026c15a836b01e6421c5c485e3018e11d42c480331ece2de2066c305011a2d5400c8153170e0544010c42f17250066182808d16aa10a410484d1039a395c0718e5f1f9a033401080191f5e067c25d40198272073414d8305011a2d5401684290442052c1f2872501962de401e8b871716029c3428d3501d637340868b8903de00647568b9307260782071c4d1060a08240e6808101c60aac15183830539038e1828b8d06e600fc2688209039a0a6c0468b55005a038c11d82a5171e2e2408c806505ae1a145cb86fb0a863b5c29140e382fa08841f28a6d14d60c14025804d04e2003400a84d10412073414d8e57011a2d5401685c31cb20ba4068c9ed01c22de2064c2091be2022400b804b1f9a3ebc0a54099971a0dd40348501060a03440438089007e013409c8ddf093e1c040648723172203a404c8b9681a301a428090b301922e4404c8b9700a214c4302844d01a1032624b806917160dd41a7805914d20c14214805708ba3e8478e874711e21a1423b83fd005a1bec06486d0806b184c0a2803481a323dc1bf890480d302645c580a70d16358c346873b005a2e5c29a84e5172603440348b970a020fec5c8842b01c6181421140d1805a2e2c053868d0e762e5c2728b930d16358c28083fb070a01a45c8842b01c6181422681ef141901a61828a6d14d6015c5c68ed301a22de478e8069170d026604c8b930a8a29b45358b8b014e1a24379810911423af45c3409981ce0262078cb8b060a02345aa80a9805a436204ccb9106f212fc02c8b8b013202a2073c30500b2015c01680650d0a1a343a08b8d0a5e117c25f830506ea350c1f1822102ee111202bc10501fa015c08a4049a0b6012422e846701560e9c069ce751cf6029a055c05f011e02ac06d830481573c2482d803101ce125c85b83a706160a2c1178605015607ac0b388fe80933c2482d8031018a012406980e7092e42dc1d3830b0a8a268405581eb045e0edc10680f1062a1a640eb833b13ed03c6784803101a6039c85b830b20b60e9c05582b903d60c4c1168255049e3b4c5c7872b0291039e784905b00be0e9413c8245035e39d476a83d10cfe075c23a868706ae3e84800823d04aa043a069cf0920b615041d38243035e39d476a83d10cfe094c23a868704823e8448880d281b706bc76a824d07a1034e083835e8093017c02440c5818a1174069821f06ee0c9c0d7802b1d263d146a583cd03be19fc00481990d0e0f0c1aa838f02fe07fa069c26304ae00040db855f093a0c640c480d315222a5452e802b1d2606bc02390b715362a74262915b05c6183448984a881a7098c12b81b701a6036c5398b2d164e) (ReplayFast.packedGroup 6 0x1a243408e75199506960de8cca81db03b457e419f8a6614f40cf838108ba119c00f8cde833f05940c4c5330032009c784850701fa33240478c9c82df06bc6b78dff03fa00fc045413b82760d220acc13b0311033e0158167019e032c23f8cf1216e33a2067c34b00df06d403740a9898a1504067915a80b7150408f4027804e2f7c02d8e9317c9016e5ef80070a8213145f18373008e023c0868bd90a46357c2498eb2804f00ac0d24007804e056411081af033e016c5ec847f000e05bc1e880370151001e5ed817f000e2f8202dc19f048e05640b6819f004e2a2c01580c503ea016c0d2cbe7216e2f7a02dc05b02f9067e0138be51d262f7a0acc02707e62f7c01590b702fa2f9a013c027094203f605386890d02067a013c02d004e06840ac81af00c6330c64e80fd059d06860168fc70a0e330c1cd8c5e82b3029c344868101aa05640cfd05b1cea331a0acc03d005a224c23a80a70d121a0473a8af102b10136026810f010d039e07381b682eb0a240ba81b08337066c6f5411181fe04ac28a854682130e0c1c081c881c70424203409f813e0e1a003c111000d01f603e8136812f43b40714091892a024204ac097012906160c2842a82d713ac0b541978c8a1e92052c0a51b69064e0868e4e8323042c821418d811a01ca0abc0cd05ba055a0c4c28f0691038600880e080db04ec20c89190b1d000e0368002812b005404a814a830b01e401a414d886a10ec0c88088824f049c0a641798196151a093c109024e070c044417798063c2467f41038a66040a019c033065105ae236822a815b04ec4914037815a05f2001c037000503260648002806b00d400140f181e2000a0b4c1ab000502b6056800281d703ac0014167a022000a010c021000505960c4800280fb01f40014159831a000a0abceeb000505461058002829f0a84001414b863e000a0a4cf570005032e0658002828f111400141459d02000a0a0ce5f000504fe4768002827b1e44001413b8746000a07cc0f9000504ce88b8002825b37c400141279cda000a06ac0d5000504967008002824707040014121a03e000a08fce1700050476737800282371cd40014115827e000a045c08b0005013602680028097012c001410f8402000a086c2090005042e1028002811302240014085810a000a043c087000504260a08002820f051400140818102000a041c083000502360468002820706bc3818ec881eb172c84c8605111903ce3ab800281df42dc66b40e9800642cc48f849e81cf000c02683c081bf096c462405180060dac0288088819f133406f40cd9cae000a05ec353017a18cc3138641146902f605e862f0c76295a05eca310c4228ca05cc02d17b901fe0f5807f055d02c622c83e70179015602a80028157097479640a580060fcc0a0832b01d226a2051c38906a1019e01280b900cd027e1ea8160813b000c025813d010900a60148cba811f3b640014077872211ec7f8406580ee0194679407788f611f4673402f803206bc001802f00760234035c34b036a013e8b188b8805f000c0468e99000600bc0108132804f10a41fd817f004e00c600183e708b2380c0628031011a039a018c0c502c60f9c22c8e0309aa134c6e28f31009e04bc018801905aa01ac5f28ed5198d01ae00c8163097a3d7a027c3e708b2380c062816309aa134c4a685e10bda064a018c163097a3cec15e8f310b8e32cc5ed8cb1020a00c2024d14b0005009e013822900060124104804f0a82033c39f809b06d60a72027c049014e1a2437980191ad2335200fc01f000501260018be3011a11e2013c00917c2330c283801880130334001c0f300120dec01382ff00920f0c29b847b0006172c2164027804e0c0a024c2ff0012009c181837b009e00e400185cb08f614dc00c8d690dee1cec27381cf00ee049c16a82c6801301ac17f8009078615040138003009e01245f883c907ae0274055827b05760c6c169406b88ba01aa013c467013e009c1be80f300d72fc4024c009011d009e07980a3013e012400c806b0146012404f81af009e0f0c1c683d108c6009a024c543098a3f0c00483c3018a012478488a10469028e04f810906f5027e17f80f50786000c00c8399009e065474982d30d4a08d2035c0490719000e0d0806b013e0b6c001805f009e11841bd802d0a66029405182c7060639c400c409f820e0dea035c1a100d6000c390809e80d7076c001c3c300120dec17f83c3003200241cc8003004e06bc1e8823480070f0c00182db001203ba027c2ff00d6013c1ac8ed3078501ae140800900323a4c1bd404f83420bfc035810b021a0dec02782db0a5e11ec154810508c202c2027c06b021a0dec085810306b20a5429c847b043207dc02f8461009e150c1818395219202c41c98397073a171c2e485cd020a3de439682210982362c0f290b8821b01ac1e1837b00060d6416d810d021e08e40f4823b05f5043e0868169058d043600c9025073208e2085c02d07860dec16a81d5058e409411c406b803201ac140410780120a12081c3e702fa03ca07ad05b05fd03ce140801901e60f0c0de82da808b010c022874281e70b6c004800306f503c67ab82091be2022400b804b1dd6081c152814a81d7395c1758eea81cf039c83140e98206005470040e78a8e056c22e83e7075639040d2894d077214b2071c2770495))) (q (ReplayFast.packedGroup 6 0x186c03c804f06560f140ad80391bda44ec6ce81248067008c03580190c36041c019803900f500ce011806b09a2006407f81af087a00ca011c61b00ea008c0158383023d01d630d8075088e01ac00c861700f501f60a981e7024101e61c1802a80eb186c03a8d970662046c202404f809e02c203ac05100d70e040154061829e00740454051805600640d7853d070627944f186211391013e294839f014500e603080790c2500c6000818d007200ba015c04f0056186c0648019036a06bc1b8861b0192013c08e83d5024500ae0158031039e013c30d80510192028409d815907a501460158031039e186c0738d9f030d00ae01881cf009e031430d806b019200ac028800d02f6021c04281330142048c2cc857d08ba151c03a81110906421c05540518062073c03e802b0c36054c064869d00a101f6015861b0192013c81480a08057186c01581590c3600c40e789ad050e04ea015c61b019200640bd807d0526013c015407d8c3604ea03ac61b1b8e0146050804f800200c40e7861b00d6013c0c68075007605cc006803905f217f428e8069005e37441fc80870c36044410a404f81ee00b40184049835e00d61dd836c8063044c30d8031019200d402484f30185012602880358c36032400c811302b2047413f802a8063000400c81130c3600c40ac8ffb023a186c064802a8063000402480310226186c02880350bfa0c04027818b012a11741d983cf07b602ea027c019007a06040da81af009d014630d808907aa032409140498226186c6cf805100fa0124044c61b0192028203ec61b022601446cf801903de013407c8175035e061445b88c30c5222fa028c2ef068d0126000903a806b022422e8035025d00c6018861b00a2006403e80490c3602840ac802a8093000403e8113013e07b430d8599023a03c40a6813700920ba4098809d022a042c199409d800207b4098809d018a0134138414d8002186c08e807d0226027c0f6833f020a0a946cf830681e30a5c30d811d006201f4089809f03da04dc09981ef0c3603c42a341338266053209bc61b0062014208ec293027500c6000807d0226027c0f6861b08ba00c408e833f02aa227409d8293053d01f60008113013e07b430d82f7060204dc22e811d067e226444e862f0c8222a4452807d032d04de00081730c36044c04f82f70112030c279806906fe0eca061c0c3070d027e00081130c360d1c04f812f1b5a117404480c2813f000430d809f026e00bc02841378002027c30d83470e2204dc028815588ba0e8204fc0010c360d1c04f8711026e012204fc61b068e027c0bc811309e212220a6c2271182086c4744133844e18e430f88ea825f00046d68386825b00045018cae806b0bac2da8034811340e41a080888247048c47588e90c42238a091c123121618ec47b41238c4618bc47a40499152226431188a6806b012401a4117800204140ae40e7852e039a089c11311ae048c463862d0c5e045a091c11311ae186c09d829311a61894313811791a20dfc46641138c3603260288185029a183c1c381a30a3610f4044407d830a05345f8406b819a005c096404982d204b2018c00100f900a60cd8da11e4d000603580490062186c21580490062186c00085470051015612f826b069100a6099805500d60124018861b0032000403f80fd005102c605880a30c7618bc52a409793ca2724317823e80ab01ac04b80c509620154024849e8163028c51786211459025e2378049093101ae00080490062186c2a3845707ce02c483180ff077e0f147bb8f3b02e605ac17c81092276184c1338259081606dc4b540498062186c2688163016a05f41c180c88063006400083fb00d603142308113009202340b38133202e032c07481af069606d48b181230062151c78689c5012e11544d187290e9e36544ea85990b4a0f3c32b8fec8227000400c810f81fa009a035c019000201ac65e809300fd01ae00c8001011a059c0d7806a8173076c0aa40b58046047a02ac26d04de096c133810f00a9008e1b58d9702350006230802300321514000859b0b3209ac12f803b01ee008c2a0834907060ecc5a281bd169d00060bf803b01ee008c2a085290226151400c842b02da041420a80b5005a3e8434686890d861bcc00081b5035e088c19a80331d7a329a000c02302260fa41f5800102e20b2c15740b58046151400c816d020a02d408984150a8205fc21583ed07d20fac0008171007604bc05c8cbf198232ec1658605035e06d44cc82f5006502d601d80f7022e02e46608ca9129e06bc05a416d8032008c2a0803b01ee05b41568cbe82db05dc08983ed07d600ec07b81ad02da00b41908c98835b006401d80f702260fb42fa83ad047a109c0d7847507263b041e8908e82ef008c00c803b01ee151429481d7035e3f94031868d0d86088c19d8cca8227008c000817101fd03be0778cc481ef01fc00c407b835e00ca015c1af06e1008e39f84610056059400c807f004632a401684cb083a08942588c9b08ea088403d80f68057044c00c802d005606bc0bb81ab8676018c6554177803200ac29e8113005a399a089c4610032059403fc02717b900ae230817f0032059406285e919b201fc5fd8c03005639341b98047216e19f460786fb02fa3b5c255407f996a257408981af00c605dc5a28c7f00fe33aa089c113129e) (q (ReplayFast.packedGroup 6 0x334a019c00f19be117c66b402b801e337422f8cd48053003c046844b22421ce46b182c50442049c2338cd880170004007834d08ce334c66f8cdd194e0f841bc8f3d0352002c0af4023801e004c2338cc0802f004c225801108ce11740048001001e334c66c83e117d202bc66e85410169004e00c80110026005c000800f1982334c0ca8cdd00762fa406d8cca802f00040078019002633046698011002e065466e4017801e337c01d8015801e06945f44013800200640088337067200540b2807f005a005c01180131972019c34486811cea32da009c16500fe02cc00380a70d121a04015811901de004c73a8cc8802701fc0538685069a016479b800100fe0684016889308ea001c25e80ff09f213dc2eb80128047004419c83370032005400b816500fe008c05386890d0200a4015c0011cea330a014c00100fe00b44498475018e175c6a9800702fa04640d08013833a000403f80a70d121a0401681af1e123b5473e818901ca327406b816f007e004c8838fbc8047004419c8337003200540b2807f003b00b400dced5196d005e00a816500fe005c0498cbc802f00540b2810e802b000400885450a86005c00a8ccf1972128c66840158022005416a8cbd197e174489081af0e7a1a3c702807f02ce030200bc5430a8a171c00b8001199e32e40948cd0802f005465e8cbf22421ccc37d8040802b0b540ca8afd1602336c0d7801500fe3b4c08c80e5008a015a00ac16722c6040c6634011803232a400a8011007632c40b380f90122431c6594015811a00465ed802d1daa32aa007c001003a186c0078403005600640d7834702e614f46d585fb0af600441c18a27136636ec1a240118002003c30d801d02e63ad46d28019002a009402f85c712fa0cec0038caf025a32b478483e10e3e004464c401580560064046807e802300040828e5d0e2200f4724400f8022079c000800f0022007430d80150b0e005a00ac001002a00ac00e861b001e0044116806900363e7c0a48109003a186c6da81251351006e000800f0022007430d8583002f08b42fb4015801e00cc30d801d00220bcc17b801504563e7c0c3827301150056015801d05c20bdc00880831c59003e008801d078e005400881f5003a186c00d800f0762005c084802a803704ac1b7801103ea00ac1c184f8802f031400e861b0b3636d44d48035075206cc71f4015802207d430d854102fa13146a980c51f8a0f2c2934011802a008c02d80010c36007489c8011003206d40d780170602458c4974017803a008c00d8001002a0044011801d0056186c0c9811f0b760bb41c28069113d0056011810d0022008c00e81b5002e005400dc2f705c2064a00bc0230c3600740808061002e03aa00ac21306020bb40c94011800200ac0468023003a186c082803704fe0bac03c801102fa1314024838b059a00e400d8061002a003404081b501f600a200dc0010046007401b82eb00f200440be80490716131416685f11f8a03142ef8563007213d4082861b2072147c06a84731fc2006c07040398002041401580190136020c82681b5035e02a429e845d0071012603c8023002200dc00e84f50be20bac17e802b011a031400c804b009e06d4024404f800205f4082801d0c36018481c851f03320b0c19f90cf08e5012e0008105011a0054006808101f6105a008c00100f2007401b82eb05fa0414015808d018a008c30d851d006603ac086811f0036005c008834300c202fc08b4037800200ac0468023003a186c01b854100a20d742c3804f032500de000802b011a0314011801d0c3600dc28e803303260a9408f82e70686012a01bc03700450146000801d0c361504252404f854a012e0008105067e433c0754023803206d4011802b070601261c081af0a7a00e604b801c8067000400e861b03c5008e00e861b0b6a0cac89d8e37004500a600082fd060213cc109818b067d008e000802b0b36007430d8db513520984092808d001a00542da913b03e602940da802305fa0c04014851d068602fc19f8383042500a62f884ed03f5008e30d801d1352099c6da81250b3609a41308259002e048200ec61b0046015406f8347003a0a3c0c1823700fa06c2011c02b0032023400e81a700fe00b470286890d02008c0c78cb6804700e40158019011a01fc0168e050d0a1c2434686c300b20314011801d034e001c0318cc515e200cc0148297033603cc664853501ea034410e8cc7027207f40c8813c806700ac00c808d003a001c0194039800200ac00c808d003a069c03f802d00c6330a01ac42b024a00e2011c001004600740d3802b0032023409a8e5d00d600d403f802d035500d6015895512b618dc1c18956804701ac0008023028e00ac30d808d00e2038a011c023003a00ce30d80dc804700ac1c1804e803b006400e8023005606bc019803513ce190431f89cd070a278a01ac02b0c6a18e431d82e513c100ce011802b136a26dc318863313660e144d74029805602f41c28160803b008c0158019003a0e04024401d8c360c9400e83470072050400b8156803b006403581af0c360c8c0118035003a03fc2688038804701ac011829100a1008e0158383000201d40198141002e0334025811b021a13440158023011a03142cc861b0a4605446d0814505320a340148935054a0ba410980b7027d01d6019802300d6) (ReplayFast.packedGroup 5 0x6400080130016000c0b3801b1d26008a001c0130a7206bc00084d7069606d400788b90706274a000c01309ae00040b381b5035e0d2c04680cb01d2119c0b280150cc610fa000c01f0002004c00e8bf3069e14e400180050a8625d45fc9007002212fc1ba81030dfa07f40dd800921ed0016001801f00022fcc0098539069e0074002800712ea2fe48038011097e0dd437e81fd037600266ea8bce800f00140a48002800b007c000801309ae001a001c01f00022fbc00285430005001e5f5834b036a10c2002c01f00022fcc00e801312ea2fe421990068007004c26b80011282007c5f78021003e00045f980130a72011c00e86bf0d7a379437d8e6906ca12f41b0810d1ddd00060008009003e009a000c0130016119c00080171992007400984d7000a02340b380e900060d2c0d781b508f627444ec89c50fc2142406c4005802612fc1a6801d09ae2ffc7d8800d07c20de400283688003119c00984d7000e02340b380cb02ca000401880e902b60d2c0d781b508f610e484b80391e1a12cc0568033075e01b2010c013035e14e4012401f8016004a00ec0130016008400e801e8043023400984d702ce0d2c01e806e803b004c26b800b002e00dc0468167019600f40818034802f011c7d88013805e01fc00e80170042029c34486f3056e11d42a28013039e417a009c017004200742a2819f00250086015802d002e00ec0698f090042023c014402d807614cc01680128077009c017c03b002d002e00580b880030004017403d800201da007c00f00c900e600589b0806f00045fa403580023412019c0c50ac500ae0078cc08053003c68a40258016088a011c00f180500860078cea803f00045fe401b801e2fea00bc017003602340678cbc8037009c5fb40178a0e331a00ac00b036a3982009c00b1ccd004625f8dd6801b1bcc0068c011ad22fca006c6ff0d0239347648e54801700040058019002201fc046803b224607b4010802f003e01cc6e8804d001a08840a5808504ba04e40d88013002a33340a18c62802b000402e83e5002a050c6678c9f0e0a334200acc6518b21c1463340138002017465c8cbd18ba326c65d8cbf07c612fc75881a903aa0de435787d10e190046016801900360064016889308ea002c78480131daa00446644013801e3b5407e8ccb054e3272008c00f005a3f9434486810d1a19dc012800b0562431c0d78ec71cfa14cc0768fc700a60c3c13e8043067a1ba43a780990971002e00780190022004c00b8023001600a400a8cde8053119c009400b8076059c005802b00660004007802921ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23596 : (runProg 6 (evenMask 217) (s23596,get4 s23596 0) p23596).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [58] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h38 h52 h80 h85 h88 h100 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s23596 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4368,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1186 85),Z5479,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2341,(R Z7006 u99 99),Z2341,Z2341⟩,Z3210⟩,⟨⟨Z331,Z4708,Z331,Z331⟩,⟨(R u27 Z1402 27),(R Z6028 u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2560,Z7281,Z2560,Z2560⟩,Z3353⟩,⟨⟨(R Z669 u69 69),(R Z4898 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1546,(R (R Z6339 u16 16) u80 80),Z1546,Z1546⟩,⟨Z2806,(R Z7754 u98 98),Z2806,Z2806⟩,Z3647⟩,⟨⟨Z928,Z5191,Z928,Z928⟩,⟨(R u104 (R u100 Z2055 100) 104),(R (R (R Z6764 u16 16) u68 68) u80 80),(R u104 (R u100 Z2055 100) 104),(R u104 (R u100 Z2055 100) 104)⟩,(R u121 Z2976 121),(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4464,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5735,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2377 u102 102),(R (R (R Z7072 u16 16) u80 80) u98 98),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3267⟩,⟨⟨Z471,(R Z4763 u8 8),Z471,Z471⟩,⟨(R Z1473 u21 21),Z6100,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R Z2646 u99 99),(R (R Z7406 u16 16) u80 80),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3434⟩,⟨⟨Z703,Z5074,Z703,Z703⟩,⟨(R u91 Z1584 91),(R Z6498 u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R Z2853 u103 103),Z3750⟩,⟨⟨(R u91 Z979 91),Z5341,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z2140 u44 44),(R (R Z6842 u68 68) u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3052,Z4116⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1344,Z5850,Z1344,Z1344⟩,⟨(R Z2429 u103 103),(R Z7140 u99 99),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3283⟩,⟨⟨Z511,(R Z4797 u8 8),Z511,Z511⟩,⟨Z1508,Z6192,Z1508,Z1508⟩,⟨(R u37 Z2706 37),(R (R (R Z7452 u16 16) u80 80) u98 98),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3547⟩,⟨⟨Z765,Z5095,Z765,Z765⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6594 u99 99),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u104 Z2888 104),Z3824⟩,⟨⟨(R u85 Z1077 85),Z5388,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 Z2252 108),(R Z6908 u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 Z3144 121),Z4212⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z4644,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u91 Z1383 91),(R Z5958 u68 68),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 (R u104 Z2472 104) 108),(R (R Z7196 u16 16) u80 80),(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,Z3306⟩,⟨⟨(R u108 Z607 108),(R Z4838 u8 8),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1530,(R (R Z6296 u16 16) u80 80),Z1530,Z1530⟩,⟨(R Z2774 u38 38),(R Z7512 u98 98),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3603⟩,⟨⟨Z898,Z5161,Z898,Z898⟩,⟨(R Z1788 u36 36),(R Z6726 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2944 121),Z3879⟩,⟨⟨Z1114,Z5412,Z1114,Z1114⟩,⟨(R u37 Z2278 37),(R (R Z6940 u16 16) u80 80),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3194,Z4289⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4408,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1190 85),Z5488,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2350 u38 38),Z7026,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3234⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z4724,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u91 Z1422 91),(R (R Z6042 u16 16) u80 80),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2589 u116 116),(R (R (R Z7297 u16 16) u80 80) u98 98),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3375⟩,⟨⟨Z677,(R Z4902 u8 8),Z677,Z677⟩,⟨Z1551,(R (R Z6346 u16 16) u80 80),Z1551,Z1551⟩,⟨Z2823,(R Z7766 u98 98),Z2823,Z2823⟩,Z3665⟩,⟨⟨Z932,Z5216,Z932,Z932⟩,⟨(R u57 Z2067 57),(R (R (R Z6782 u16 16) u68 68) u80 80),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2980 121),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4484,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5743,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2382,(R (R Z7079 u16 16) u80 80),Z2382,Z2382⟩,Z3271⟩,⟨⟨Z481,(R Z4767 u8 8),Z481,Z481⟩,⟨Z1483,(R (R Z6111 u16 16) u80 80),Z1483,Z1483⟩,⟨(R u52 Z2652 52),(R (R (R Z7434 u16 16) u80 80) u98 98),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3445⟩,⟨⟨Z715,Z5079,Z715,Z715⟩,⟨(R u91 Z1591 91),(R (R Z6536 u98 98) u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2859,Z3760⟩,⟨⟨(R u24 Z1001 24),Z5352,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2150,(R (R Z6847 u68 68) u98 98),Z2150,Z2150⟩,(R u108 Z3097 108),Z4140⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4596,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1351,Z5854,Z1351,Z1351⟩,⟨(R Z2434 u103 103),Z7171,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3293⟩,⟨⟨(R u27 Z532 27),(R Z4804 u8 8),(R u27 Z532 27),(R u27 Z532 27)⟩,⟨Z1513,(R Z6200 u99 99),Z1513,Z1513⟩,⟨(R u101 Z2734 101),(R (R (R Z7459 u16 16) u80 80) u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3566⟩,⟨⟨(R Z772 u80 80),Z5115,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6664,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u57 Z2917 57),Z3854⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z5399,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 (R u100 Z2260 100) 108),Z6916,(R u108 (R u100 Z2260 100) 108),(R u108 (R u100 Z2260 100) 108)⟩,Z3160,Z4240⟩⟩,⟨⟨⟨Z285,Z4660,Z285,Z285⟩,⟨(R u91 Z1388 91),(R (R (R Z5969 u16 16) u68 68) u80 80),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2490 57),(R (R Z7201 u16 16) u80 80),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3311⟩,⟨⟨Z640,(R Z4857 u8 8),Z640,Z640⟩,⟨Z1534,(R (R (R Z6310 u16 16) u80 80) u98 98),Z1534,Z1534⟩,⟨Z2781,(R Z7536 u99 99),Z2781,Z2781⟩,Z3616⟩,⟨⟨Z906,Z5169,Z906,Z906⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6734 u68 68),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u57 Z2948 57),(R Z3976 u8 8)⟩,⟨⟨(R u85 Z1127 85),Z5416,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z2307 101),(R (R Z6945 u16 16) u80 80),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3198,Z4304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4424,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z1203 24),Z5497,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2359,(R (R Z7038 u16 16) u80 80),Z2359,Z2359⟩,Z3258⟩,⟨⟨Z406,(R Z4752 u8 8),Z406,Z406⟩,⟨(R u91 Z1426 91),(R Z6062 u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z7305 u16 16) u80 80),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3382⟩,⟨⟨Z681,Z4980,Z681,Z681⟩,⟨(R u27 Z1559 27),(R Z6364 u98 98),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2830,(R Z7785 u99 99),Z2830,Z2830⟩,Z3708⟩,⟨⟨Z936,Z5321,Z936,Z936⟩,⟨Z2112,(R (R (R Z6788 u16 16) u68 68) u80 80),Z2112,Z2112⟩,(R u57 (R u27 Z3003 27) 57),Z4072⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4504,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5750,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2401,(R Z7086 u99 99),Z2401,Z2401⟩,Z3275⟩,⟨⟨Z499,(R Z4784 u8 8),Z499,Z499⟩,⟨Z1500,(R Z6134 u99 99),Z1500,Z1500⟩,⟨(R u52 Z2660 52),(R (R Z7441 u16 16) u80 80),(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3456⟩,⟨⟨(R Z719 u80 80),Z5083,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u91 Z1598 91),(R Z6558 u98 98),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2864 52),Z3799⟩,⟨⟨(R (R Z1036 u68 68) u88 88),Z5367,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨Z2162,(R Z6871 u68 68),Z2162,Z2162⟩,(R u57 Z3112 57),Z4164⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4612,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1357,Z5869,Z1357,Z1357⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z7179 u99 99),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3297⟩,⟨⟨(R u91 Z555 91),(R Z4809 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1518,Z6226,Z1518,Z1518⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z7477 u16 16) u80 80),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3575⟩,⟨⟨Z830,Z5132,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6714 u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2933 121),Z3861⟩,⟨⟨(R u24 Z1106 24),Z5403,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u108 (R u100 Z2264 100) 108),(R Z6923 u99 99),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,Z3178,Z4255⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z4676,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u91 Z1393 91),(R Z5986 u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u121 Z2529 121),(R Z7238 u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3315⟩,⟨⟨Z647,(R Z4884 u8 8),Z647,Z647⟩,⟨Z1538,(R (R (R Z6316 u16 16) u80 80) u99 99),Z1538,Z1538⟩,⟨Z2792,Z7564,Z2792,Z2792⟩,Z3633⟩,⟨⟨Z914,Z5175,Z914,Z914⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R Z6745 u68 68),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R u57 Z2952 57),(R Z3992 u8 8)⟩,⟨⟨(R u85 Z1131 85),Z5437,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2316 101),Z6986,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3202,Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4448,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1214 24),Z5582,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2368,Z7050,Z2368,Z2368⟩,Z3263⟩,⟨⟨(R u65 Z441 65),(R Z4757 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1430 91),Z6082,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z7400 u16 16) u80 80),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3415⟩,⟨⟨Z691,Z5066,Z691,Z691⟩,⟨(R u27 Z1570 27),Z6390,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2839,Z7836,Z2839,Z2839⟩,Z3718⟩,⟨⟨(R u91 Z967 91),Z5326,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2134,(R Z6800 u68 68),Z2134,Z2134⟩,(R u121 (R u91 Z3029 91) 121),Z4100⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4524,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1324,Z5843,Z1324,Z1324⟩,⟨Z2415,(R Z7119 u99 99),Z2415,Z2415⟩,Z3279⟩,⟨⟨Z507,(R Z4793 u8 8),Z507,Z507⟩,⟨Z1504,(R (R Z6173 u16 16) u80 80),Z1504,Z1504⟩,⟨(R u52 (R Z2672 u36 36) 52),(R (R (R Z7447 u16 16) u80 80) u98 98),(R u52 (R Z2672 u36 36) 52),(R u52 (R Z2672 u36 36) 52)⟩,Z3496⟩,⟨⟨Z724,Z5089,Z724,Z724⟩,⟨(R u24 Z1617 24),(R Z6578 u99 99),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u52 (R u24 Z2872 24) 52),Z3814⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z5372,(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2197 108),Z6901,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3137 121),Z4184⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4628,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u91 Z1379 91),(R (R Z5894 u16 16) u80 80),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u104 Z2463 104),(R (R Z7188 u16 16) u80 80),(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3302⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4819 u8 8),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1525,(R (R Z6236 u16 16) u80 80),Z1525,Z1525⟩,⟨Z2764,(R (R Z7482 u16 16) u80 80),Z2764,Z2764⟩,Z3593⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5145,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6720 u68 68),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u121 Z2940 121),Z3873⟩,⟨⟨(R u24 Z1110 24),Z5407,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u108 Z2268 108),(R (R Z6932 u16 16) u80 80),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3187,Z4272⟩⟩,⟨⟨⟨Z300,Z4692,Z300,Z300⟩,⟨(R u27 Z1397 27),(R Z6010 u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u52 Z2552 52),(R Z7254 u98 98),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3339⟩,⟨⟨Z660,(R Z4889 u8 8),Z660,Z660⟩,⟨Z1542,(R (R Z6330 u16 16) u80 80),Z1542,Z1542⟩,⟨(R Z2802 u102 102),(R Z7696 u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3641⟩,⟨⟨Z924,Z5183,Z924,Z924⟩,⟨(R u37 Z1972 37),(R (R (R Z6749 u16 16) u68 68) u80 80),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2956 57),(R Z4008 u8 8)⟩,⟨⟨Z1141,Z5462,Z1141,Z1141⟩,⟨Z2325,(R Z6999 u98 98),Z2325,Z2325⟩,Z3206,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4388,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 Z1187 85),Z5481,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2342,(R Z7008 u99 99),Z2342,Z2342⟩,Z3211⟩,⟨⟨Z334,Z4712,Z334,Z334⟩,⟨(R u27 Z1403 27),Z6030,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2574,Z7282,Z2574,Z2574⟩,Z3359⟩,⟨⟨(R Z670 u69 69),(R Z4899 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1547,(R (R Z6340 u16 16) u80 80),Z1547,Z1547⟩,⟨Z2811,(R Z7756 u98 98),Z2811,Z2811⟩,Z3649⟩,⟨⟨Z929,Z5202,Z929,Z929⟩,⟨(R u104 (R u100 Z2056 100) 104),(R (R Z6770 u68 68) u99 99),(R u104 (R u100 Z2056 100) 104),(R u104 (R u100 Z2056 100) 104)⟩,(R u121 Z2977 121),(R Z4032 u8 8)⟩⟩,⟨⟨⟨Z35,Z4468,Z35,Z35⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5736,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2379 u102 102),(R (R (R Z7073 u16 16) u80 80) u99 99),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3268⟩,⟨⟨Z472,(R Z4764 u8 8),Z472,Z472⟩,⟨(R u85 Z1475 85),Z6106,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u52 Z2648 52),(R (R Z7408 u16 16) u80 80),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3439⟩,⟨⟨Z705,Z5075,Z705,Z705⟩,⟨(R u91 Z1585 91),Z6512,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2855 u103 103),Z3754⟩,⟨⟨(R u91 Z980 91),Z5346,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2141 u44 44),(R (R Z6843 u68 68) u98 98),(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R Z3075 u44 44),Z4120⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4544,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1345,Z5851,Z1345,Z1345⟩,⟨(R Z2430 u103 103),(R Z7142 u99 99),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3284⟩,⟨⟨(R u27 Z518 27),(R Z4798 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1510,(R Z6194 u98 98),Z1510,Z1510⟩,⟨(R u37 Z2714 37),(R (R (R Z7455 u16 16) u80 80) u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3550⟩,⟨⟨Z768,Z5100,Z768,Z768⟩,⟨(R Z1654 u88 88),(R Z6598 u99 99),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u104 Z2893 104),Z3833⟩,⟨⟨(R u85 Z1083 85),Z5393,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u108 Z2255 108),Z6911,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u121 Z3150 121),Z4220⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z4648,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u91 Z1384 91),(R Z5960 u68 68),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2473 108),(R (R Z7197 u16 16) u80 80),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3308⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R Z4852 u8 8),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1531,(R (R Z6305 u16 16) u80 80),Z1531,Z1531⟩,⟨(R Z2776 u38 38),(R Z7525 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3604⟩,⟨⟨Z901,Z5162,Z901,Z901⟩,⟨Z1791,(R Z6730 u68 68),Z1791,Z1791⟩,(R u121 Z2945 121),Z3880⟩,⟨⟨Z1115,Z5413,Z1115,Z1115⟩,⟨(R u37 Z2285 37),(R (R Z6941 u16 16) u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3195,Z4292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4412,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1194,Z5492,Z1194,Z1194⟩,⟨(R Z2351 u38 38),Z7030,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3239⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4728,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1423 91),(R (R Z6044 u16 16) u80 80),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R (R Z7298 u16 16) u80 80) u99 99),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3376⟩,⟨⟨Z678,(R Z4903 u8 8),Z678,Z678⟩,⟨Z1552,(R (R Z6348 u16 16) u80 80),Z1552,Z1552⟩,⟨Z2824,(R Z7767 u98 98),Z2824,Z2824⟩,Z3668⟩,⟨⟨Z933,Z5221,Z933,Z933⟩,⟨(R u121 Z2096 121),(R (R (R (R Z6783 u16 16) u68 68) u80 80) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2981 121),(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4488,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5747,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2388,(R (R Z7080 u16 16) u80 80),Z2388,Z2388⟩,Z3272⟩,⟨⟨Z484,(R Z4778 u8 8),Z484,Z484⟩,⟨(R u85 Z1487 85),(R (R Z6112 u16 16) u80 80),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u52 Z2654 52),(R (R (R Z7435 u16 16) u80 80) u99 99),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3446⟩,⟨⟨Z716,Z5080,Z716,Z716⟩,⟨(R u91 Z1592 91),(R Z6545 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2860 52),Z3762⟩,⟨⟨(R u52 (R u24 Z1002 24) 52),Z5359,(R u52 (R u24 Z1002 24) 52),(R u52 (R u24 Z1002 24) 52)⟩,⟨(R u108 Z2155 108),(R (R Z6850 u68 68) u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R Z3100 u116 116),Z4144⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4600,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1354,Z5857,Z1354,Z1354⟩,⟨Z2435,(R (R Z7173 u16 16) u80 80),Z2435,Z2435⟩,Z3294⟩,⟨⟨(R u91 Z544 91),(R Z4805 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1514,Z6210,Z1514,Z1514⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R (R Z7460 u16 16) u80 80) u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3569⟩,⟨⟨(R Z773 u80 80),Z5116,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6702,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u57 Z2929 57),Z3858⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5400,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u108 Z2261 108),(R (R Z6917 u16 16) u80 80),(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3172,Z4244⟩⟩,⟨⟨⟨Z287,Z4664,Z287,Z287⟩,⟨(R u91 Z1389 91),(R (R (R Z5970 u16 16) u68 68) u80 80),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2516 121),(R Z7205 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3312⟩,⟨⟨Z642,(R Z4858 u8 8),Z642,Z642⟩,⟨Z1535,(R (R (R Z6312 u16 16) u80 80) u98 98),Z1535,Z1535⟩,⟨Z2784,(R Z7538 u99 99),Z2784,Z2784⟩,Z3619⟩,⟨⟨Z907,Z5171,Z907,Z907⟩,⟨(R u101 Z1898 101),(R Z6737 u68 68),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2949 57),(R Z3980 u8 8)⟩,⟨⟨(R u85 Z1128 85),Z5417,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z2310 101),(R Z6949 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3199,Z4308⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4428,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1206 24),Z5505,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2362,(R Z7043 u98 98),Z2362,Z2362⟩,Z3259⟩,⟨⟨(R u1 Z411 1),(R Z4753 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1427 91),(R Z6064 u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2594,(R (R Z7306 u16 16) u80 80),Z2594,Z2594⟩,Z3384⟩,⟨⟨Z688,Z5003,Z688,Z688⟩,⟨(R u27 Z1560 27),(R Z6366 u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2834,(R Z7795 u99 99),Z2834,Z2834⟩,Z3710⟩,⟨⟨(R u27 Z941 27),Z5323,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2117,(R (R (R Z6790 u16 16) u68 68) u80 80),Z2117,Z2117⟩,(R u57 (R u27 Z3012 27) 57),Z4080⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4508,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5751,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2406,Z7092,Z2406,Z2406⟩,Z3276⟩,⟨⟨Z501,(R Z4786 u8 8),Z501,Z501⟩,⟨Z1501,Z6146,Z1501,Z1501⟩,⟨(R u52 Z2662 52),(R (R Z7442 u16 16) u80 80),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3489⟩,⟨⟨(R Z720 u80 80),Z5084,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1603,(R Z6562 u98 98),Z1603,Z1603⟩,(R u52 (R u24 Z2866 24) 52),Z3810⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z5369,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R Z2168 u98 98),(R Z6872 u68 68),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u57 Z3118 57),Z4168⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4616,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1358,Z5870,Z1358,Z1358⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z7182,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,Z3299⟩,⟨⟨(R u91 Z557 91),(R Z4810 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1519,Z6228,Z1519,Z1519⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z7478 u16 16) u80 80),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3579⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5139,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6715 u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2934 121),Z3863⟩,⟨⟨(R u24 Z1107 24),Z5404,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u108 Z2265 108),Z6926,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3180,Z4256⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4680,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1394,(R (R Z5990 u68 68) u98 98),Z1394,Z1394⟩,⟨Z2537,(R Z7239 u99 99),Z2537,Z2537⟩,Z3316⟩,⟨⟨Z648,(R Z4886 u8 8),Z648,Z648⟩,⟨Z1539,(R (R Z6325 u16 16) u80 80),Z1539,Z1539⟩,⟨Z2794,Z7565,Z2794,Z2794⟩,Z3635⟩,⟨⟨Z918,Z5177,Z918,Z918⟩,⟨(R u37 Z1969 37),(R Z6746 u68 68),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2953 57),(R Z3996 u8 8)⟩,⟨⟨Z1138,Z5443,Z1138,Z1138⟩,⟨(R u101 Z2317 101),(R (R Z6992 u98 98) u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3203,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4452,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1219 24),Z5587,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2371,(R (R Z7053 u16 16) u80 80),Z2371,Z2371⟩,Z3264⟩,⟨⟨(R u65 Z450 65),(R Z4759 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1447,Z6090,Z1447,Z1447⟩,⟨(R Z2642 u116 116),(R (R (R Z7401 u16 16) u80 80) u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3417⟩,⟨⟨(R Z694 u16 16),Z5067,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1571 27),Z6394,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2841,Z7840,Z2841,Z2841⟩,Z3724⟩,⟨⟨(R u91 Z971 91),Z5334,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2135,(R Z6805 u68 68),Z2135,Z2135⟩,(R u121 (R u91 Z3038 91) 121),Z4104⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1329,Z5847,Z1329,Z1329⟩,⟨Z2418,Z7126,Z2418,Z2418⟩,Z3280⟩,⟨⟨Z508,(R Z4794 u8 8),Z508,Z508⟩,⟨Z1505,(R (R Z6174 u16 16) u80 80),Z1505,Z1505⟩,⟨(R u52 (R Z2673 u36 36) 52),(R (R (R Z7448 u16 16) u80 80) u98 98),(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3527⟩,⟨⟨Z739,Z5090,Z739,Z739⟩,⟨(R u24 Z1621 24),(R Z6580 u99 99),(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R u24 Z2874 24),Z3816⟩,⟨⟨(R u85 Z1070 85),Z5383,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z2203 108),(R (R Z6902 u16 16) u80 80),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3138 121),Z4188⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4632,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u91 Z1380 91),Z5910,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2464,(R (R Z7191 u16 16) u80 80),Z2464,Z2464⟩,Z3303⟩,⟨⟨(R Z589 u44 44),(R Z4823 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1527,Z6249,Z1527,Z1527⟩,⟨Z2766,(R (R Z7486 u16 16) u80 80),Z2766,Z2766⟩,Z3595⟩,⟨⟨Z883,Z5146,Z883,Z883⟩,⟨(R Z1737 u38 38),(R (R Z6721 u68 68) u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2941 121),Z3875⟩,⟨⟨(R u24 Z1111 24),Z5408,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u108 (R u100 Z2269 100) 108),(R (R Z6935 u16 16) u80 80),(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩,Z3188,Z4280⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4696,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1398 27),(R Z6018 u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u52 Z2553 52),(R Z7256 u98 98),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3341⟩,⟨⟨(R Z665 u69 69),(R Z4890 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1543,(R (R Z6332 u16 16) u80 80),Z1543,Z1543⟩,⟨(R Z2803 u102 102),(R (R Z7735 u98 98) u99 99),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3642⟩,⟨⟨Z925,Z5184,Z925,Z925⟩,⟨(R u37 Z1973 37),(R (R Z6754 u68 68) u98 98),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2973 121),(R Z4016 u8 8)⟩,⟨⟨(R Z1147 u88 88),Z5463,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2329,(R Z7000 u98 98),Z2329,Z2329⟩,Z3207,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4396,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u85 Z1188 85),Z5482,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2345,Z7024,Z2345,Z2345⟩,Z3219⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z4716,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u27 Z1404 27),Z6036,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2585,(R (R Z7293 u16 16) u80 80),Z2585,Z2585⟩,Z3372⟩,⟨⟨Z671,(R Z4900 u8 8),Z671,Z671⟩,⟨Z1548,(R (R Z6342 u16 16) u80 80),Z1548,Z1548⟩,⟨Z2813,(R Z7757 u98 98),Z2813,Z2813⟩,Z3661⟩,⟨⟨Z930,Z5214,Z930,Z930⟩,⟨(R u104 Z2057 104),(R Z6778 u68 68),(R u104 Z2057 104),(R u104 Z2057 104)⟩,(R u121 Z2978 121),(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4472,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z5737,Z1254,Z1254⟩,⟨(R Z2380 u102 102),(R (R Z7076 u16 16) u80 80),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3269⟩,⟨⟨Z475,(R Z4765 u8 8),Z475,Z475⟩,⟨(R u85 Z1481 85),(R (R Z6109 u16 16) u80 80),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u52 Z2649 52),(R (R Z7409 u16 16) u80 80),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3441⟩,⟨⟨Z706,Z5076,Z706,Z706⟩,⟨(R u91 Z1586 91),Z6526,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R Z2856 u103 103),Z3756⟩,⟨⟨(R u91 Z982 91),Z5348,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u108 Z2144 108),(R (R Z6845 u68 68) u98 98),(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u108 Z3090 108),Z4124⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4548,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1347,Z5852,Z1347,Z1347⟩,⟨(R Z2432 u103 103),(R Z7144 u99 99),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3291⟩,⟨⟨(R u27 Z522 27),(R Z4801 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1511,(R Z6196 u98 98),Z1511,Z1511⟩,⟨(R u101 Z2729 101),(R (R (R Z7456 u16 16) u80 80) u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3563⟩,⟨⟨Z770,Z5104,Z770,Z770⟩,⟨(R Z1655 u80 80),(R Z6600 u99 99),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u104 Z2899 104),Z3835⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z5397,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u108 (R u100 Z2257 100) 108),Z6912,(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩,Z3155,Z4224⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z4652,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z1385 91),(R Z5962 u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u104 Z2475 104),(R (R Z7199 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3309⟩,⟨⟨Z618,(R Z4855 u8 8),Z618,Z618⟩,⟨Z1532,(R (R Z6306 u16 16) u80 80),Z1532,Z1532⟩,⟨(R Z2777 u38 38),(R Z7528 u98 98),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3613⟩,⟨⟨Z904,Z5165,Z904,Z904⟩,⟨(R u37 Z1880 37),(R Z6731 u68 68),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2946,Z3881⟩,⟨⟨(R Z1120 u21 21),Z5414,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R u37 Z2291 37),(R (R Z6943 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3196,Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4416,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1199 u88 88),Z5493,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2353 u38 38),Z7035,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3245⟩,⟨⟨(R u104 Z383 104),Z4731,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u91 Z1424 91),Z6046,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2591 u98 98) u116 116),(R (R Z7301 u16 16) u80 80),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3378⟩,⟨⟨Z679,Z4910,Z679,Z679⟩,⟨(R u27 Z1554 27),Z6358,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2827,(R Z7768 u98 98),Z2827,Z2827⟩,Z3670⟩,⟨⟨Z934,Z5314,Z934,Z934⟩,⟨(R u121 Z2102 121),(R (R (R (R Z6784 u16 16) u68 68) u80 80) u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z2982 121),Z4052⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5748,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2389,(R (R Z7081 u16 16) u80 80),Z2389,Z2389⟩,Z3273⟩,⟨⟨Z488,(R Z4780 u8 8),Z488,Z488⟩,⟨(R u85 Z1493 85),Z6114,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u52 Z2656 52),(R (R Z7438 u16 16) u80 80),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3447⟩,⟨⟨Z717,Z5081,Z717,Z717⟩,⟨(R u91 Z1596 91),(R Z6546 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2861,Z3763⟩,⟨⟨(R u52 Z1005 52),Z5361,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u108 Z2156 108),(R (R Z6853 u68 68) u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3105,Z4148⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4604,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,Z5863,Z1355,Z1355⟩,⟨Z2438,Z7177,Z2438,Z2438⟩,Z3295⟩,⟨⟨(R u91 Z550 91),(R Z4806 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1515,Z6212,Z1515,Z1515⟩,⟨(R u101 Z2738 101),(R (R Z7474 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3570⟩,⟨⟨(R Z774 u80 80),Z5121,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6704,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2931 121),Z3859⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),Z5401,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z2262 108),Z6921,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3173,Z4248⟩⟩,⟨⟨⟨Z290,Z4668,Z290,Z290⟩,⟨(R u91 Z1390 91),(R (R (R Z5972 u16 16) u68 68) u80 80),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2519 121),(R Z7206 u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3313⟩,⟨⟨Z643,(R Z4869 u8 8),Z643,Z643⟩,⟨Z1536,(R (R (R Z6314 u16 16) u80 80) u99 99),Z1536,Z1536⟩,⟨Z2788,Z7552,Z2788,Z2788⟩,Z3620⟩,⟨⟨Z908,Z5172,Z908,Z908⟩,⟨(R u101 Z1899 101),(R (R Z6738 u68 68) u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2950 57),(R Z3984 u8 8)⟩,⟨⟨(R u85 Z1129 85),Z5431,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z2311 101),Z6953,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3200,Z4312⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4436,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1208 24),Z5507,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2365,(R Z7044 u99 99),Z2365,Z2365⟩,Z3260⟩,⟨⟨(R u65 Z434 65),(R Z4754 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1428 91),(R Z6066 u99 99),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2597 52),(R Z7343 u98 98),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3385⟩,⟨⟨Z689,Z5057,Z689,Z689⟩,⟨(R u27 Z1565 27),Z6378,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2836,(R Z7796 u99 99),Z2836,Z2836⟩,Z3713⟩,⟨⟨(R u27 Z945 27),Z5324,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2122,(R (R (R Z6791 u16 16) u68 68) u80 80),Z2122,Z2122⟩,(R u57 (R u27 Z3014 27) 57),Z4088⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4512,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5752,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2411,Z7093,Z2411,Z2411⟩,Z3277⟩,⟨⟨Z504,(R Z4787 u8 8),Z504,Z504⟩,⟨Z1502,Z6158,Z1502,Z1502⟩,⟨(R u52 Z2665 52),(R (R Z7443 u16 16) u80 80),(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3491⟩,⟨⟨(R Z721 u80 80),Z5085,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1606,(R Z6564 u98 98),Z1606,Z1606⟩,(R u24 Z2868 24),Z3811⟩,⟨⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z5370,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨Z2170,(R Z6882 u68 68),Z2170,Z2170⟩,(R u121 Z3132 121),Z4176⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z4620,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u27 Z1377 27),Z5871,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z7186,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,Z3300⟩,⟨⟨Z560,(R Z4811 u8 8),Z560,Z560⟩,⟨Z1521,(R (R Z6233 u16 16) u80 80),Z1521,Z1521⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7480 u16 16) u80 80),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3589⟩,⟨⟨(R u65 Z866 65),Z5141,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z6716 u16 16) u68 68) u80 80),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u121 Z2938 121),Z3866⟩,⟨⟨(R u24 Z1108 24),Z5405,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u108 (R u100 Z2266 100) 108),Z6930,(R u108 (R u100 Z2266 100) 108),(R u108 (R u100 Z2266 100) 108)⟩,Z3181,Z4264⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z4684,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u27 Z1395 27),(R (R Z5992 u68 68) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2541,Z7242,Z2541,Z2541⟩,Z3322⟩,⟨⟨Z654,(R Z4887 u8 8),Z654,Z654⟩,⟨Z1540,(R (R Z6326 u16 16) u80 80),Z1540,Z1540⟩,⟨Z2797,(R Z7691 u98 98),Z2797,Z2797⟩,Z3637⟩,⟨⟨Z920,Z5180,Z920,Z920⟩,⟨(R u37 Z1970 37),(R Z6747 u68 68),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2954 57),(R Z4000 u8 8)⟩,⟨⟨Z1139,Z5448,Z1139,Z1139⟩,⟨(R u101 Z2320 101),(R Z6995 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3204,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4456,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5599,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨Z2374,(R (R Z7068 u16 16) u80 80),Z2374,Z2374⟩,Z3265⟩,⟨⟨Z455,(R Z4761 u8 8),Z455,Z455⟩,⟨(R Z1469 u21 21),Z6094,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R (R Z7402 u16 16) u80 80) u99 99),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3432⟩,⟨⟨(R Z695 u16 16),Z5070,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u27 Z1572 27),(R Z6494 u98 98),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2847,Z7846,Z2847,Z2847⟩,Z3746⟩,⟨⟨(R u91 Z973 91),Z5336,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2137,(R (R Z6830 u68 68) u99 99),Z2137,Z2137⟩,(R u121 (R u91 Z3040 91) 121),Z4108⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4532,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1330,Z5848,Z1330,Z1330⟩,⟨Z2424,(R (R Z7128 u98 98) u99 99),Z2424,Z2424⟩,Z3281⟩,⟨⟨Z509,(R Z4795 u8 8),Z509,Z509⟩,⟨Z1506,(R (R Z6176 u16 16) u80 80),Z1506,Z1506⟩,⟨Z2700,(R (R (R Z7450 u16 16) u80 80) u98 98),Z2700,Z2700⟩,Z3545⟩,⟨⟨Z761,Z5091,Z761,Z761⟩,⟨(R Z1629 u16 16),(R Z6582 u99 99),(R Z1629 u16 16),(R Z1629 u16 16)⟩,(R u52 (R u24 Z2877 24) 52),Z3817⟩,⟨⟨(R u85 Z1072 85),Z5384,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z2222 u99 99),Z6906,(R Z2222 u99 99),(R Z2222 u99 99)⟩,(R u121 Z3142 121),Z4192⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4636,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1381 91),(R Z5954 u68 68),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R u104 Z2466 104) 108),(R (R (R Z7192 u16 16) u80 80) u98 98),(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,Z3304⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z4825 u8 8),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1528,(R Z6254 u98 98),Z1528,Z1528⟩,⟨Z2768,(R (R Z7487 u16 16) u80 80),Z2768,Z2768⟩,Z3596⟩,⟨⟨Z894,Z5147,Z894,Z894⟩,⟨(R Z1786 u36 36),(R (R Z6722 u68 68) u99 99),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u121 Z2942 121),Z3876⟩,⟨⟨Z1112,Z5409,Z1112,Z1112⟩,⟨(R u108 Z2272 108),(R (R (R Z6936 u16 16) u80 80) u98 98),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3192,Z4284⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4700,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1400 27),(R Z6022 u68 68),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u52 Z2554 52),(R Z7259 u99 99),(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3351⟩,⟨⟨(R Z666 u69 69),(R Z4891 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1544,(R (R Z6337 u16 16) u80 80),Z1544,Z1544⟩,⟨(R Z2804 u102 102),(R (R Z7738 u98 98) u99 99),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3644⟩,⟨⟨Z926,Z5187,Z926,Z926⟩,⟨(R u37 Z1974 37),(R (R Z6755 u68 68) u99 99),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2974 121),(R Z4020 u8 8)⟩,⟨⟨Z1148,Z5474,Z1148,Z1148⟩,⟨Z2330,(R Z7003 u99 99),Z2330,Z2330⟩,Z3208,Z4360⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4404,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1189 85),Z5487,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2348,Z7025,Z2348,Z2348⟩,Z3233⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z4720,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u91 Z1421 91),Z6040,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R Z7296 u16 16) u80 80),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,Z3373⟩,⟨⟨Z676,(R Z4901 u8 8),Z676,Z676⟩,⟨Z1549,(R (R Z6345 u16 16) u80 80),Z1549,Z1549⟩,⟨Z2815,(R Z7758 u98 98),Z2815,Z2815⟩,Z3663⟩,⟨⟨Z931,Z5215,Z931,Z931⟩,⟨(R u104 (R (R Z2061 u102 102) u103 103) 104),(R (R (R Z6779 u16 16) u68 68) u80 80),(R u104 (R (R Z2061 u102 102) u103 103) 104),(R u104 (R (R Z2061 u102 102) u103 103) 104)⟩,(R u121 Z2979 121),(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4480,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5739,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2381 u102 102),(R (R Z7077 u16 16) u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3270⟩,⟨⟨Z478,(R Z4766 u8 8),Z478,Z478⟩,⟨(R u85 Z1482 85),(R (R Z6110 u16 16) u80 80),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u52 Z2651 52),(R (R Z7410 u16 16) u80 80),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3443⟩,⟨⟨Z714,Z5077,Z714,Z714⟩,⟨(R u91 Z1590 91),(R (R Z6534 u98 98) u99 99),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R Z2858 u103 103),Z3758⟩,⟨⟨Z989,Z5350,Z989,Z989⟩,⟨(R u108 Z2147 108),(R (R Z6846 u68 68) u98 98),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u108 Z3094 108),Z4128⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4552,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1350,Z5853,Z1350,Z1350⟩,⟨(R Z2433 u103 103),Z7170,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3292⟩,⟨⟨(R u27 Z531 27),(R Z4802 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1512,(R Z6198 u99 99),Z1512,Z1512⟩,⟨(R u101 Z2732 101),(R (R (R Z7458 u16 16) u80 80) u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3564⟩,⟨⟨(R Z771 u80 80),Z5111,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6656,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R (R Z2907 u88 88) u116 116),Z3841⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z5398,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u108 (R u100 Z2258 100) 108),Z6915,(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,Z3158,Z4228⟩⟩,⟨⟨⟨(R Z272 u38 38),Z4656,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z1387 91),(R Z5964 u68 68),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R u104 Z2478 104) 108),(R (R Z7200 u16 16) u80 80),(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,Z3310⟩,⟨⟨Z621,(R Z4856 u8 8),Z621,Z621⟩,⟨Z1533,(R (R Z6308 u16 16) u80 80),Z1533,Z1533⟩,⟨(R Z2779 u38 38),(R Z7530 u98 98),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3615⟩,⟨⟨Z905,Z5166,Z905,Z905⟩,⟨(R u37 Z1885 37),(R (R (R Z6733 u16 16) u68 68) u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2947 57),Z3882⟩,⟨⟨(R u85 Z1126 85),Z5415,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z2304 101),(R (R Z6944 u16 16) u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3197,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4420,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1202 24),Z5496,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R Z2354 u38 38),Z7036,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3257⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z4732,(R (R (R Z400 u68 68) u80 80) u88 88),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨(R u91 Z1425 91),Z6060,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2592 u98 98),(R (R Z7304 u16 16) u80 80),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3380⟩,⟨⟨Z680,Z4948,Z680,Z680⟩,⟨(R u27 Z1558 27),(R Z6362 u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2829,(R Z7784 u99 99),Z2829,Z2829⟩,Z3707⟩,⟨⟨Z935,Z5316,Z935,Z935⟩,⟨(R u121 Z2106 121),(R (R (R Z6787 u16 16) u68 68) u80 80),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2998,Z4060⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5749,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2392,(R Z7085 u98 98),Z2392,Z2392⟩,Z3274⟩,⟨⟨Z497,(R Z4781 u8 8),Z497,Z497⟩,⟨Z1496,(R Z6130 u98 98),Z1496,Z1496⟩,⟨(R u52 Z2658 52),(R (R Z7439 u16 16) u80 80),(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3449⟩,⟨⟨(R Z718 u80 80),Z5082,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u91 Z1597 91),(R Z6548 u98 98),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u24 Z2863 24),Z3764⟩,⟨⟨(R u52 (R u24 Z1008 24) 52),Z5366,(R u52 (R u24 Z1008 24) 52),(R u52 (R u24 Z1008 24) 52)⟩,⟨(R u108 Z2159 108),(R Z6869 u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z3106 57),Z4156⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4608,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1356,Z5865,Z1356,Z1356⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z7178 u98 98),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,Z3296⟩,⟨⟨(R u91 Z554 91),(R Z4807 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1517,Z6222,Z1517,Z1517⟩,⟨(R u101 Z2740 101),(R (R Z7476 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3572⟩,⟨⟨(R Z775 u80 80),Z5127,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6712,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2932 121),Z3860⟩,⟨⟨Z1095,Z5402,Z1095,Z1095⟩,⟨(R u108 (R u100 Z2263 100) 108),(R Z6922 u98 98),(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩,Z3174,Z4252⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4672,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z1391 91),(R Z5974 u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2525 121),Z7212,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3314⟩,⟨⟨Z644,(R Z4874 u8 8),Z644,Z644⟩,⟨Z1537,(R (R (R Z6315 u16 16) u80 80) u99 99),Z1537,Z1537⟩,⟨Z2790,Z7554,Z2790,Z2790⟩,Z3632⟩,⟨⟨Z909,Z5174,Z909,Z909⟩,⟨(R u101 Z1901 101),(R Z6743 u68 68),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2951 57),(R Z3988 u8 8)⟩,⟨⟨(R u85 Z1130 85),Z5432,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z2313 101),(R Z6982 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3201,Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4444,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1210 24),Z5568,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2367,Z7048,Z2367,Z2367⟩,Z3262⟩,⟨⟨(R u65 Z437 65),(R Z4755 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1429 91),Z6080,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 Z2600 52),Z7347,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3388⟩,⟨⟨Z690,Z5065,Z690,Z690⟩,⟨(R u27 Z1566 27),Z6380,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2837,Z7834,Z2837,Z2837⟩,Z3716⟩,⟨⟨(R u27 Z954 27),Z5325,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2126,(R (R (R Z6792 u16 16) u68 68) u80 80),Z2126,Z2126⟩,(R u57 (R u27 Z3015 27) 57),Z4096⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4520,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,Z5839,Z1307,Z1307⟩,⟨Z2412,(R Z7118 u98 98),Z2412,Z2412⟩,Z3278⟩,⟨⟨Z506,(R Z4788 u8 8),Z506,Z506⟩,⟨Z1503,Z6162,Z1503,Z1503⟩,⟨(R u52 (R Z2670 u36 36) 52),(R (R (R (R Z7444 u16 16) u80 80) u98 98) u99 99),(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3495⟩,⟨⟨(R Z723 u80 80),Z5086,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u24 Z1608 24),(R Z6566 u98 98),(R u24 Z1608 24),(R u24 Z1608 24)⟩,(R u52 Z2870 52),Z3813⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z5371,(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨(R Z2193 u44 44),(R (R Z6886 u16 16) u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3136 121),Z4180⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4624,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u91 Z1378 91),Z5872,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2462 108),Z7187,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3301⟩,⟨⟨Z565,(R Z4812 u8 8),Z565,Z565⟩,⟨Z1524,(R (R Z6234 u16 16) u80 80),Z1524,Z1524⟩,⟨Z2753,(R (R Z7481 u16 16) u80 80),Z2753,Z2753⟩,Z3591⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5144,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6717 u68 68),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u121 Z2939 121),Z3868⟩,⟨⟨(R u24 Z1109 24),Z5406,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u108 (R u100 Z2267 100) 108),Z6931,(R u108 (R u100 Z2267 100) 108),(R u108 (R u100 Z2267 100) 108)⟩,Z3186,Z4268⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4688,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u27 Z1396 27),(R Z6008 u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u52 Z2544 52),(R Z7251 u98 98),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3326⟩,⟨⟨Z656,(R Z4888 u8 8),Z656,Z656⟩,⟨Z1541,(R (R Z6328 u16 16) u80 80),Z1541,Z1541⟩,⟨(R Z2800 u102 102),(R Z7694 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3639⟩,⟨⟨Z922,Z5181,Z922,Z922⟩,⟨(R u37 Z1971 37),(R Z6748 u68 68),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2955 57),(R Z4004 u8 8)⟩,⟨⟨Z1140,Z5459,Z1140,Z1140⟩,⟨(R u101 Z2322 101),(R Z6998 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3205,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4460,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 (R Z1225 u8 8) 24),Z5734,(R u24 (R Z1225 u8 8) 24),(R u24 (R Z1225 u8 8) 24)⟩,⟨(R Z2376 u102 102),(R (R Z7071 u16 16) u80 80),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3266⟩,⟨⟨Z459,(R Z4762 u8 8),Z459,Z459⟩,⟨Z1470,Z6098,Z1470,Z1470⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z7405 u16 16) u80 80),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3433⟩,⟨⟨Z702,Z5072,Z702,Z702⟩,⟨(R u91 Z1580 91),(R Z6496 u98 98),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2850,Z7852,Z2850,Z2850⟩,Z3749⟩,⟨⟨(R u91 Z977 91),Z5340,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2138 u44 44),(R (R (R Z6839 u68 68) u98 98) u99 99),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 (R u91 Z3041 91) 121),Z4112⟩⟩,⟨⟨⟨Z88,Z4536,Z88,Z88⟩,⟨Z1331,Z5849,Z1331,Z1331⟩,⟨Z2427,(R Z7134 u98 98),Z2427,Z2427⟩,Z3282⟩,⟨⟨Z510,(R Z4796 u8 8),Z510,Z510⟩,⟨Z1507,Z6178,Z1507,Z1507⟩,⟨(R u37 Z2703 37),(R (R (R Z7451 u16 16) u80 80) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3546⟩,⟨⟨Z764,Z5093,Z764,Z764⟩,⟨Z1636,(R Z6590 u99 99),Z1636,Z1636⟩,Z2887,Z3823⟩,⟨⟨(R u85 Z1073 85),Z5386,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u108 (R u100 Z2251 100) 108),(R Z6907 u98 98),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,(R u121 Z3143 121),Z4204⟩⟩,⟨⟨⟨Z247,Z4640,Z247,Z247⟩,⟨(R u91 Z1382 91),(R Z5956 u68 68),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u104 Z2469 104),(R (R (R Z7193 u16 16) u80 80) u99 99),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3305⟩,⟨⟨(R u108 Z595 108),(R Z4827 u8 8),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1529,(R (R Z6293 u16 16) u80 80),Z1529,Z1529⟩,⟨Z2771,(R (R Z7488 u16 16) u80 80),Z2771,Z2771⟩,Z3602⟩,⟨⟨Z896,Z5159,Z896,Z896⟩,⟨(R Z1787 u36 36),(R Z6725 u68 68),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u121 Z2943 121),Z3878⟩,⟨⟨Z1113,Z5410,Z1113,Z1113⟩,⟨Z2276,(R (R (R Z6937 u16 16) u80 80) u99 99),Z2276,Z2276⟩,Z3193,Z4288⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4704,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1401 27),(R Z6026 u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u52 Z2557 52),(R Z7264 u99 99),(R u52 Z2557 52),(R u52 Z2557 52)⟩,Z3352⟩,⟨⟨(R Z668 u69 69),(R Z4897 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1545,(R (R Z6338 u16 16) u80 80),Z1545,Z1545⟩,⟨(R Z2805 u102 102),(R (R Z7740 u98 98) u99 99),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3645⟩,⟨⟨Z927,Z5190,Z927,Z927⟩,⟨(R u104 (R u100 Z2054 100) 104),(R Z6758 u68 68),(R u104 (R u100 Z2054 100) 104),(R u104 (R u100 Z2054 100) 104)⟩,(R u121 Z2975 121),(R Z4024 u8 8)⟩,⟨⟨(R u24 Z1158 24),Z5475,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2332,(R Z7004 u99 99),Z2332,Z2332⟩,Z3209,Z4364⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23596 ok23596)
