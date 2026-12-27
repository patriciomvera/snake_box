import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s26736 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131955623551060) (lf 57349) (lf 57349)) (node (lf 20401618984) (lf 999913478498795600) (lf 20401618984) (lf 20401618984)) (node (lf 14967070875) (lf 882786895388819476) (lf 14967070875) (lf 14967070875)) (lf 70926620958785)) (node (node (lf 9740205152083657170948) (lf 1080966176425066536) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1126004373065261234) (lf 90169080578056) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1099008066820014244) (lf 8117504231320823922724) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178801)) (node (node (lf 10404369013426299748362) (lf 7822320306140008218676) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 1646789) (lf 7231817308207136849932) (lf 1646789) (lf 1646789)) (node (lf 132507192107217) (lf 120959433146436) (lf 132507192107217) (lf 132507192107217)) (lf 3457383)) (node (node (lf 8412526037914533249156) (lf 990866690986631176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5839167571) (lf 7231817309306648477710) (lf 5839167571) (lf 5839167571)) (lf 16980599019) (lf 963862688562855976))) (node (node (node (lf 1335429) (lf 1135032459752079460) (lf 1335429) (lf 1335429)) (node (lf 134702591025317) (lf 15973376110) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332690034719) (lf 8707800032884510294036) (lf 53332690034719) (lf 53332690034719)) (lf 3326211)) (node (node (lf 1171471) (lf 837768498280611892) (lf 1171471) (lf 1171471)) (node (lf 1135011022429913260) (lf 8781496930589865377800) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16040943843) (lf 140748495257636) (lf 16040943843) (lf 16040943843)) (lf 3277117)) (node (node (lf 1548429) (lf 1135009369001033786) (lf 1548429) (lf 1548429)) (node (lf 1695949) (lf 9445471633052583362572) (lf 1695949) (lf 1695949)) (node (lf 2007251) (lf 122059750096976) (lf 2007251) (lf 2007251)) (lf 3424627)) (node (node (lf 1384489) (lf 882782497342382092) (lf 1384489) (lf 1384489)) (node (lf 64327672045589) (lf 882783596853936142) (lf 64327672045589) (lf 64327672045589)) (lf 114852675792889672658419804) (lf 16107536451))) (node (node (node (lf 2483200005) (lf 16106651672) (lf 2483200005) (lf 2483200005)) (node (lf 1564851) (lf 6051171642093026263048) (lf 1564851) (lf 1564851)) (node (lf 53332690051153) (lf 1153006175592464410) (lf 53332690051153) (lf 53332690051153)) (lf 3244303)) (node (node (lf 82814444134824463330082835) (lf 16107536448) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 565315) (lf 9445723832432693313544) (lf 565315) (lf 565315)) (node (lf 132507057627309) (lf 1153035862406725674) (lf 132507057627309) (lf 132507057627309)) (lf 3539273)) (node (node (lf 2885984291) (lf 9371900862525073948744) (lf 2885984291) (lf 2885984291)) (node (lf 15906480325) (lf 8191237151226128269324) (lf 15906480325) (lf 15906480325)) (node (lf 7852433461) (lf 130856782774366) (lf 7852433461) (lf 7852433461)) (lf 3441023)) (node (node (lf 10994520702000933650442) (lf 1071955127135223822) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 12618104422856248672278) (lf 8707745986390446866446) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513900345131228) (lf 954862086377865268))) (node (node (node (lf 2617368583) (lf 6442975262) (lf 2617368583) (lf 2617368583)) (node (lf 3825541145) (lf 8707529810309797806088) (lf 3825541145) (lf 3825541145)) (node (lf 1876069) (lf 129752707727386) (lf 1876069) (lf 1876069)) (lf 3277083)) (node (node (lf 14295408787) (lf 131956697563236) (lf 14295408787) (lf 14295408787)) (node (lf 14430052487) (lf 8117206980551277395980) (lf 14430052487) (lf 14430052487)) (node (lf 110621361574202983892762670) (lf 107764756545596) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3490135)) (node (node (lf 125905424130211) (lf 1135043461646352504) (lf 125905424130211) (lf 125905424130211)) (node (lf 1827023) (lf 122055186694156) (lf 1827023) (lf 1827023)) (lf 2040055) (lf 139647305891864)) (node (node (lf 7449468971) (lf 114361222430762) (lf 7449468971) (lf 7449468971)) (node (lf 16644751560) (lf 9445732842930482954254) (lf 16644751560) (lf 16644751560)) (lf 140203773386943) (lf 117657073008704)))) (node (node (node (node (lf 548869) (lf 1026938372113596502) (lf 548869) (lf 548869)) (node (lf 417811) (lf 16577593424) (lf 417811) (lf 417811)) (node (lf 1810525) (lf 1062930883167993876) (lf 1810525) (lf 1810525)) (lf 1157564759124410608)) (node (node (lf 122891) (lf 131952670408744) (lf 122891) (lf 122891)) (node (lf 1548349) (lf 846751500763217928) (lf 1548349) (lf 1548349)) (node (lf 16040911015) (lf 9445669804630327558180) (lf 16040911015) (lf 16040911015)) (lf 3375413)) (node (node (lf 14698373275) (lf 1080980470881746996) (lf 14698373275) (lf 14698373275)) (node (lf 1646729) (lf 84671790792716) (lf 1646729) (lf 1646729)) (node (lf 132507124990160) (lf 122058944790596) (lf 132507124990160) (lf 132507124990160)) (lf 3195245)) (node (node (lf 3154452519) (lf 999873892053663752) (lf 3154452519) (lf 3154452519)) (node (lf 14698586323) (lf 8707556835206096961550) (lf 14698586323) (lf 14698586323)) (lf 17114816731) (lf 131952670171176))) (node (node (node (lf 1204363) (lf 1135043454868357240) (lf 1204363) (lf 1204363)) (node (lf 9002857885867424759972) (lf 5682227753418909384712) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701855) (lf 122055723565076) (lf 69825498701855) (lf 69825498701855)) (lf 3178761)) (node (node (lf 81605370723245044522893318) (lf 131953476337716) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4228341791) (lf 107761266884616) (lf 4228341791) (lf 4228341791)) (node (lf 1639378441399517284) (lf 936856480001851434) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3408193)) (node (node (lf 14832279693) (lf 954873077803057216) (lf 14832279693) (lf 14832279693)) (node (lf 1794255) (lf 990868890009813004) (lf 1794255) (lf 1794255)) (node (lf 2023603) (lf 129756331606096) (lf 2023603) (lf 2023603)) (lf 3252619)) (node (node (lf 3825541157) (lf 999876091076919308) (lf 3825541157) (lf 3825541157)) (node (lf 14295916741) (lf 9529802766) (lf 14295916741) (lf 14295916741)) (lf 141304224768221) (lf 837765197531136046))) (node (node (node (lf 10000343173) (lf 138554572242968) (lf 10000343173) (lf 10000343173)) (node (lf 1564823) (lf 8117206978352254140424) (lf 1564823) (lf 1564823)) (node (lf 1585337444088922204) (lf 107762474844186) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3391763)) (node (node (lf 10403111059) (lf 954873083708735560) (lf 10403111059) (lf 10403111059)) (node (lf 11953868501719538221060) (lf 9445732839631948070920) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 139104127393965) (lf 1071977664975962154) (lf 139104127393965) (lf 139104127393965)) (lf 3293515)) (node (node (lf 11208532131) (lf 9372081006510169096264) (lf 11208532131) (lf 11208532131)) (node (lf 15906480269) (lf 9445615748240659480588) (lf 15906480269) (lf 15906480269)) (node (lf 16712114357) (lf 140753327095916) (lf 16712114357) (lf 16712114357)) (lf 11543863320)) (node (node (lf 90068884532267569981440010) (lf 9933086740) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761491) (lf 8191291195521168441358) (lf 1761491) (lf 1761491)) (lf 9335178535360133824700) (lf 131953476067380))) (node (node (node (lf 1122439) (lf 783720904437121064) (lf 1122439) (lf 1122439)) (node (lf 16711622825) (lf 6936669400828223897608) (lf 16711622825) (lf 16711622825)) (node (lf 13134604257418382426148) (lf 936838887815594020) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3522847)) (node (node (lf 1677910023) (lf 1135043457082949752) (lf 1677910023) (lf 1677910023)) (node (lf 126458200178888) (lf 8781289767206029213708) (lf 126458200178888) (lf 126458200178888)) (node (lf 132507192058031) (lf 122058407919676) (lf 132507192058031) (lf 132507192058031)) (lf 3342685)) (node (node (lf 99517413531813) (lf 806222407751811080) (lf 99517413531813) (lf 99517413531813)) (node (lf 14966972559) (lf 129751768203276) (lf 14966972559) (lf 14966972559)) (lf 13872528070710259515448) (lf 109960491499550)) (node (node (lf 61026049810447) (lf 417834) (lf 61026049810447) (lf 61026049810447)) (node (lf 6241869907) (lf 9445795893325266255886) (lf 6241869907) (lf 6241869907)) (lf 9445881518900173848766) (lf 136348770959424)))) (node (node (node (node (lf 548871) (lf 1135024763170685014) (lf 548871) (lf 548871)) (node (lf 1466515) (lf 14764925020) (lf 1466515) (lf 1466515)) (node (lf 1567320846489067610) (lf 7674728321559367811092) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 141304291852528)) (node (node (lf 1171595) (lf 1135039058768003112) (lf 1171595) (lf 1171595)) (node (lf 68723839311925) (lf 999873890375516168) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315742763) (lf 8781641061171104284708) (lf 7315742763) (lf 7315742763)) (lf 3359031)) (node (node (lf 1269901) (lf 1080989266974900276) (lf 1269901) (lf 1269901)) (node (lf 14027399305) (lf 6936714439023520940044) (lf 14027399305) (lf 14027399305)) (node (lf 958515) (lf 129755526299716) (lf 958515) (lf 958515)) (lf 3342701)) (node (node (lf 11342766243) (lf 16577003528) (lf 11342766243) (lf 11342766243)) (node (lf 14698569875) (lf 6936714440123032567822) (lf 14698569875) (lf 14698569875)) (lf 9372081034554964132026) (lf 95669055479854))) (node (node (node (lf 1089541) (lf 11543248920) (lf 1089541) (lf 1089541)) (node (lf 516147) (lf 8117197971152999383048) (lf 516147) (lf 516147)) (node (lf 105785658228184424664186958) (lf 130851816718356) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3178765)) (node (node (lf 1712271) (lf 102266124894266) (lf 1712271) (lf 1712271)) (node (lf 12819325103) (lf 8191291192222633558024) (lf 12819325103) (lf 12819325103)) (node (lf 200119438647396) (lf 1062957271447273514) (lf 200119438647396) (lf 200119438647396)) (lf 3178821)) (node (node (lf 17044242358287) (lf 131955623100480) (lf 17044242358287) (lf 17044242358287)) (node (lf 1794187) (lf 1071933684510441484) (lf 1794187) (lf 1794187)) (node (lf 1859763) (lf 122060555403356) (lf 1859763) (lf 1859763)) (lf 3506553)) (node (node (lf 10920724715757726105608) (lf 16577036300) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16443482325) (lf 8117414147233648443406) (lf 16443482325) (lf 16443482325)) (lf 141304224719085) (lf 95666840535086))) (node (node (node (lf 13221601413) (lf 117659287601182) (lf 13221601413) (lf 13221601413)) (node (lf 9076653869361316282518) (lf 5682263782215928414216) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 7181475939) (lf 8191291202118238208026) (lf 7181475939) (lf 7181475939)) (lf 3375385)) (node (node (lf 1220629) (lf 116559776055380) (lf 1220629) (lf 1220629)) (node (lf 117111747289221) (lf 8781713103371979554824) (lf 117111747289221) (lf 117111747289221)) (node (lf 9298240007368015970476) (lf 1071978764487606314) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3244369)) (node (node (lf 55528088969251) (lf 131955757416534) (lf 55528088969251) (lf 55528088969251)) (node (lf 7449747535) (lf 8707800028486463782924) (lf 7449747535) (lf 7449747535)) (lf 16443547861) (lf 9328656408)) (node (node (lf 130304812884109) (lf 10335182874) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967038163) (lf 9445669792535699652622) (lf 14967038163) (lf 14967038163)) (lf 115457138711704186634616894) (lf 900822189384204346))) (node (node (node (lf 1237127) (lf 94569275064360) (lf 1237127) (lf 1237127)) (node (lf 33539064422427) (lf 8191047997842755108872) (lf 33539064422427) (lf 33539064422427)) (node (lf 134706081079493) (lf 8117414159328276348964) (lf 134706081079493) (lf 134706081079493)) (lf 3309861)) (node (node (lf 14429642887) (lf 131953072799790) (lf 14429642887) (lf 14429642887)) (node (lf 126458200178822) (lf 666609713483513868) (lf 126458200178822) (lf 126458200178822)) (node (lf 140203773452495) (lf 140750105870396) (lf 140203773452495) (lf 140203773452495)) (lf 3318163)) (node (node (lf 125906229469349) (lf 98415417835528) (lf 125906229469349) (lf 125906229469349)) (node (lf 1513262256791076936) (lf 5682263785514463297550) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 17249018041) (lf 138547794247710)) (node (node (lf 130854635823270) (lf 12617932860) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376087579) (lf 7231862348601457147924) (lf 6376087579) (lf 6376087579)) (lf 70927023841377) (lf 109960491696200)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16106913859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93091568025198314593337364) (lf 15838576691) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16980353237) (lf 9445615752638705991700) (lf 16980353237) (lf 16980353237)) (lf 3227907)) (node (node (lf 147335430619140) (lf 954858790057574446) (lf 147335430619140) (lf 147335430619140)) (node (lf 139100906021037) (lf 1152996279987814408) (lf 139100906021037) (lf 139100906021037)) (node (lf 8255266859) (lf 8781650068370359042084) (lf 8255266859) (lf 8255266859)) (lf 3506487)) (node (node (lf 14832607387) (lf 102261024358458) (lf 14832607387) (lf 14832607387)) (node (lf 745539) (lf 8191093036038052151308) (lf 745539) (lf 745539)) (node (lf 679987) (lf 120960238452816) (lf 679987) (lf 679987)) (lf 3342703)) (node (node (lf 15503515811) (lf 1071955126732570632) (lf 15503515811) (lf 15503515811)) (node (lf 51132995624981) (lf 8191093037137563779086) (lf 51132995624981) (lf 51132995624981)) (lf 70926889492541) (lf 116559776407636))) (node (node (node (lf 4630585349) (lf 138550008840216) (lf 4630585349) (lf 4630585349)) (node (lf 1564857) (lf 8781280757807751200776) (lf 1564857) (lf 1564857)) (node (lf 122610177982670) (lf 936833390257455130) (lf 122610177982670) (lf 122610177982670)) (lf 3293453)) (node (node (lf 114358739894408) (lf 109962706092096) (lf 114358739894408) (lf 114358739894408)) (node (lf 8657575999) (lf 8191345235418162102280) (lf 8657575999) (lf 8657575999)) (node (lf 132507057823949) (lf 999913472794427434) (lf 132507057823949) (lf 132507057823949)) (lf 3293509)) (node (node (lf 52228882882575) (lf 139646433230912) (lf 52228882882575) (lf 52228882882575)) (node (lf 14832771277) (lf 103363488743436) (lf 14832771277) (lf 14832771277)) (node (lf 8121131061) (lf 129757136912476) (lf 8121131061) (lf 8121131061)) (lf 3416479)) (node (node (lf 101166412513444) (lf 990890333842407438) (lf 101166412513444) (lf 101166412513444)) (node (lf 121510330671253) (lf 7674728318260832927758) (lf 121510330671253) (lf 121510330671253)) (lf 141304224653501) (lf 1135002772938129454))) (node (node (node (lf 1105927) (lf 139649520484382) (lf 1105927) (lf 1105927)) (node (lf 3825639449) (lf 7674512142180183867400) (lf 3825639449) (lf 3825639449)) (node (lf 15772475619) (lf 120956614574106) (lf 15772475619) (lf 15772475619)) (lf 3490073)) (node (node (lf 10182836929063844724740) (lf 16107536480) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1026937276696404100) (lf 639588115719241740) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13503584176538450182222) (lf 17180917802) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3162451)) (node (node (lf 10773348921001831055364) (lf 1135043453861691488) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7449731087) (lf 120955675049996) (lf 7449731087) (lf 7449731087)) (lf 991351) (lf 125353654517784)) (node (node (lf 1062952877763625100) (lf 12013830180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16711852233) (lf 9445723835731228196878) (lf 16711852233) (lf 16711852233)) (lf 141304358887615) (lf 1135009370007896122))) (node (node (node (lf 9740061028098481635332) (lf 6862972514117985091624) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 94905178124558541550665770) (lf 7231862342004387381256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1099008066820260036) (lf 8191237164420267802660) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3195179)) (node (node (lf 50031738740763) (lf 837768493180338228) (lf 50031738740763) (lf 50031738740763)) (node (lf 180324806459400) (lf 8191020978444014092300) (lf 180324806459400) (lf 180324806459400)) (node (lf 8855513644349823500462) (lf 8707800059272789360708) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490145)) (node (node (lf 125906229436549) (lf 882780301741817864) (lf 125906229436549) (lf 125906229436549)) (node (lf 184724396580936) (lf 8707529813608332689422) (lf 184724396580936) (lf 184724396580936)) (lf 8389615675) (lf 810740301231980584)) (node (node (lf 4362461225) (lf 999906877402497092) (lf 4362461225) (lf 4362461225)) (node (lf 16846135515) (lf 90169885884436) (lf 16846135515) (lf 16846135515)) (lf 70927023611969) (lf 1144024265844047944))))) (node (node (node (node (node (lf 90117) (lf 1135023663659057236) (lf 90117) (lf 90117)) (node (lf 434227) (lf 13959299123) (lf 434227) (lf 434227)) (node (lf 14698569883) (lf 936830091722571796) (lf 14698569883) (lf 14698569883)) (lf 14167680482238421270592)) (node (node (lf 13490266249) (lf 92365419708456) (lf 13490266249) (lf 13490266249)) (node (lf 9224227824150620029082) (lf 8707601867903835865096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892455) (lf 8191291207615796346916) (lf 1892455) (lf 1892455)) (lf 3211569)) (node (node (lf 85232590957989897410068490) (lf 900818887963639860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13490495625) (lf 7674539165976971395084) (lf 13490495625) (lf 13490495625)) (node (lf 141303419363537) (lf 8707854102468317904964) (lf 141303419363537) (lf 141303419363537)) (lf 3506535)) (node (node (lf 8412526040113556504708) (lf 990890333439754248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6107603027) (lf 7674539167076483022862) (lf 6107603027) (lf 6107603027)) (lf 16980599003) (lf 92368305651752))) (node (node (node (lf 1138823) (lf 1135033559263707238) (lf 1138823) (lf 1138823)) (node (lf 134702859460773) (lf 17181335680) (lf 134702859460773) (lf 134702859460773)) (node (lf 69825498701911) (lf 8781587009179482718228) (lf 69825498701911) (lf 69825498701911)) (lf 3514795)) (node (node (lf 9961593097067773902854) (lf 98967589748788) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 4362592315) (lf 7674728314962298044424) (lf 4362592315) (lf 4362592315)) (node (lf 16846282987) (lf 882808885621522474) (lf 16846282987) (lf 16846282987)) (lf 3309885)) (node (node (lf 1810573) (lf 1080989267377553466) (lf 1810573) (lf 1810573)) (node (lf 1794253) (lf 846753699786473484) (lf 1794253) (lf 1794253)) (node (lf 2007219) (lf 8707863116264642429008) (lf 2007219) (lf 2007219)) (lf 3473779)) (node (node (lf 2751782949) (lf 882782500765073420) (lf 2751782949) (lf 2751782949)) (node (lf 64327135043605) (lf 936826793187688462) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792889672658419772) (lf 136350985707640))) (node (node (node (lf 4630683653) (lf 1144024264971190296) (lf 4630683653) (lf 4630683653)) (node (lf 1466535) (lf 639585916695986184) (lf 1466535) (lf 1466535)) (node (lf 70925010329693) (lf 103364428267546) (lf 70925010329693) (lf 70925010329693)) (lf 3293455)) (node (node (lf 10134659219) (lf 136350985551936) (lf 10134659219) (lf 10134659219)) (node (lf 680003) (lf 122054918258696) (lf 680003) (lf 680003)) (node (lf 139104127590605) (lf 999920069864292394) (lf 139104127590605) (lf 139104127590605)) (lf 3162443)) (node (node (lf 2886000675) (lf 131954817892424) (lf 2886000675) (lf 2886000675)) (node (lf 13758931085) (lf 107761535320076) (lf 13758931085) (lf 13758931085)) (node (lf 16980582645) (lf 140752387571806) (lf 16980582645) (lf 16980582645)) (lf 3211649)) (node (node (lf 10994736874783047434250) (lf 81367283351572) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1540295949585891350) (lf 8781532962685419290638) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 9445872513900345131196) (lf 963869285632622644))) (node (node (node (lf 9597689991) (lf 16106651678) (lf 9597689991) (lf 9597689991)) (node (lf 8120639513) (lf 8781316786604770230280) (lf 8120639513) (lf 8120639513)) (node (lf 59930162520133) (lf 130852219371546) (lf 59930162520133) (lf 59930162520133)) (lf 3293467)) (node (node (lf 14295670933) (lf 136355549380728) (lf 14295670933) (lf 14295670933)) (node (lf 15503794311) (lf 8190993956846249820172) (lf 15503794311) (lf 15503794311)) (node (lf 132507192090855) (lf 8781532987974186729532) (lf 132507192090855) (lf 132507192090855)) (lf 3195229)) (node (node (lf 99517413499043) (lf 1144050660901109880) (lf 99517413499043) (lf 99517413499043)) (node (lf 1958095) (lf 8707863078881247084556) (lf 1958095) (lf 1958095)) (lf 2089207) (lf 92368305192990)) (node (node (lf 3154436111) (lf 120952453488682) (lf 3154436111) (lf 3154436111)) (node (lf 16644735176) (lf 129751902421006) (lf 16644735176) (lf 16644735176)) (lf 9445881521099734106334) (lf 9328918592)))) (node (node (node (node (lf 90119) (lf 1035945571368353878) (lf 90119) (lf 90119)) (node (lf 1482931) (lf 1062963873282097232) (lf 1482931) (lf 1482931)) (node (lf 68725987057749) (lf 1071938082556952596) (lf 68725987057749) (lf 68725987057749)) (lf 1157564759124410608)) (node (node (lf 221195) (lf 1134999473396383784) (lf 221195) (lf 221195)) (node (lf 35738222026805) (lf 882780298319052808) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108016365720846502) (lf 8191345250811324891172) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391797)) (node (node (lf 120409073868947) (lf 1080981570393391156) (lf 120409073868947) (lf 120409073868947)) (node (lf 14027399365) (lf 8707556834106585333772) (lf 14027399365) (lf 14027399365)) (node (lf 1153054011731837136) (lf 8707863109667572662340) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3244397)) (node (node (lf 6912548903) (lf 9127223304) (lf 6912548903) (lf 6912548903)) (node (lf 14295916691) (lf 8781343811501069385742) (lf 14295916691) (lf 14295916691)) (lf 17114816699) (lf 1116985075893731368))) (node (node (node (lf 1335435) (lf 1144050654123114616) (lf 1335435) (lf 1335435)) (node (lf 9002857885867424759956) (lf 630578717441228808) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 69825364451359) (lf 8781650059574266019860) (lf 69825364451359) (lf 69825364451359)) (lf 3211529)) (node (node (lf 927837190347636870) (lf 1135006073687605300) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8523341883) (lf 8707745983091911983112) (lf 8523341883) (lf 8523341883)) (node (lf 200118431989860) (lf 990899676335603754) (lf 200118431989860) (lf 200118431989860)) (lf 3440961)) (node (node (lf 14832607381) (lf 131954817695808) (lf 14832607381) (lf 14832607381)) (node (lf 1925327) (lf 999876089398771724) (lf 1925327) (lf 1925327)) (node (lf 2056419) (lf 130855843250256) (lf 2056419) (lf 2056419)) (lf 3408249)) (node (node (lf 2751766537) (lf 9395658764) (lf 2751766537) (lf 2751766537)) (node (lf 14295916693) (lf 1062927584633110542) (lf 14295916693) (lf 14295916693)) (lf 141304224768189) (lf 95666840272942))) (node (node (node (lf 11074084997) (lf 131952669949982) (lf 11074084997) (lf 11074084997)) (node (lf 2023615) (lf 8190993954647226564616) (lf 2023615) (lf 2023615)) (node (lf 1585337444088922192) (lf 8781532969282489057306) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3195157)) (node (node (lf 14161207443) (lf 109962706288712) (lf 14161207443) (lf 14161207443)) (node (lf 11953940559313576148996) (lf 129751499767816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298240007368016167116) (lf 1153042459476590634) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342667)) (node (node (lf 15235063971) (lf 131955623198804) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898083468) (lf 8117504218126684389388) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549861) (lf 140753461313646) (lf 16980549861) (lf 16980549861)) (lf 95666840125464)) (node (node (lf 103915460010125) (lf 1071938082557026324) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827031) (lf 114358739402766) (lf 1827031) (lf 1827031)) (lf 9445872510601273245884) (lf 1135006071473012788))) (node (node (node (lf 10134610055) (lf 810742502201393192) (lf 10134610055) (lf 10134610055)) (node (lf 136351858458792) (lf 7231817306008113594376) (lf 136351858458792) (lf 136351858458792)) (node (lf 130307497681093) (lf 990882084149346340) (lf 130307497681093) (lf 130307497681093)) (lf 3359011)) (node (node (lf 5838675991) (lf 1144050656337707128) (lf 5838675991) (lf 5838675991)) (node (lf 117661570236550) (lf 9445372553860781031436) (lf 117661570236550) (lf 117661570236550)) (node (lf 140203907735759) (lf 8781650081564498575420) (lf 140203907735759) (lf 140203907735759)) (lf 3162463)) (node (node (lf 95119098552453) (lf 1112467182413004808) (lf 95119098552453) (lf 95119098552453)) (node (lf 16040714383) (lf 130851279847436) (lf 16040714383) (lf 16040714383)) (lf 1693419988264583224) (lf 116557561364510)) (node (node (lf 131403384938639) (lf 1466410) (lf 131403384938639) (lf 131403384938639)) (node (lf 8255152219) (lf 7674539170375017906196) (lf 8255152219) (lf 8255152219)) (lf 9408965512754617893054) (lf 138547794247744)))) (node (node (node (node (lf 286739) (lf 1144031962425442390) (lf 286739) (lf 286739)) (node (lf 1482805) (lf 1071977664975962163) (lf 1482805) (lf 1482805)) (node (lf 1567320846287716436) (lf 107762072190996) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 141304157634800)) (node (node (lf 1269899) (lf 1144046258022760488) (lf 1269899) (lf 1269899)) (node (lf 1423172670715281460) (lf 9127149576) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 7449960547) (lf 9445723847825856102436) (lf 7449960547) (lf 7449960547)) (lf 3408183)) (node (node (lf 1548443) (lf 1117024661063794740) (lf 1548443) (lf 1548443)) (node (lf 745551) (lf 7231862344203410636812) (lf 745551) (lf 745551)) (node (lf 974947) (lf 130855037943876) (lf 974947) (lf 974947)) (lf 3211631)) (node (node (lf 11745435815) (lf 1062924286098300936) (lf 11745435815) (lf 11745435815)) (node (lf 981902380739747986) (lf 7231862345302922264590) (lf 981902380739747986) (lf 981902380739747986)) (lf 2072701) (lf 98967590363188))) (node (node (node (lf 872488965) (lf 109962706092056) (lf 872488965) (lf 872488965)) (node (lf 417815) (lf 8190984947447971807240) (lf 417815) (lf 417815)) (node (lf 105784551419033653416149022) (lf 140747421515796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195149)) (node (node (lf 1155209) (lf 131953878990906) (lf 1155209) (lf 1155209)) (node (lf 17114325179) (lf 114358336749576) (lf 17114325179) (lf 17114325179)) (node (lf 132507057873069) (lf 1071964470836232234) (lf 132507057873069) (lf 132507057873069)) (lf 3195205)) (node (node (lf 52228882915351) (lf 16106913856) (lf 52228882915351) (lf 52228882915351)) (node (lf 1925259) (lf 1152998479011069964) (lf 1925259) (lf 1925259)) (node (lf 9224480056518695862450) (lf 8707863122861712195676) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 3187075)) (node (node (lf 92919941079177) (lf 1071955127001006092) (lf 92919941079177) (lf 92919941079177)) (node (lf 16443416773) (lf 8191201123528620867598) (lf 16443416773) (lf 16443416773)) (lf 141304224719069) (lf 131953073414190))) (node (node (node (lf 11074183301) (lf 11543511070) (lf 11074183301) (lf 11074183301)) (node (lf 1515577) (lf 6051198663690790535176) (lf 1515577) (lf 1515577)) (node (lf 7181492323) (lf 114359544709146) (lf 7181492323) (lf 7181492323)) (lf 3408153)) (node (node (lf 29138736029715) (lf 1135023665873649748) (lf 29138736029715) (lf 29138736029715)) (node (lf 1026937276964864197) (lf 9445795890026731372552) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 9298226494919463764140) (lf 1153043558988234794) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260753)) (node (node (lf 55528894275619) (lf 136355548954720) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436465167) (lf 8781587004781436207116) (lf 5436465167) (lf 5436465167)) (lf 16443547829) (lf 116557561364504)) (node (node (lf 103365704188044) (lf 12013748250) (lf 103365704188044) (lf 103365704188044)) (node (lf 14430150857) (lf 8191345238716696985614) (lf 14430150857) (lf 14430150857)) (lf 141304358985967) (lf 963872584167505978))) (node (node (node (lf 1368199) (lf 131952939434024) (lf 1368199) (lf 1368199)) (node (lf 67624059232283) (lf 84671522357256) (lf 67624059232283) (lf 67624059232283)) (node (lf 134706081079461) (lf 103365099356196) (lf 134706081079461) (lf 134706081079461)) (lf 3326245)) (node (node (lf 117657878806662) (lf 900815589428756526) (lf 117657878806662) (lf 117657878806662)) (node (lf 1646665) (lf 6936642381429482881036) (lf 1646665) (lf 1646665)) (node (lf 140203773452463) (lf 8117504248913009967172) (lf 140203773452463) (lf 140203773452463)) (lf 3375457)) (node (node (lf 99517413499013) (lf 846775145363636232) (lf 99517413499013) (lf 99517413499013)) (node (lf 1513262256791076936) (lf 6051198666989325418510) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1153058410315284664) (lf 94569275416616)) (node (node (lf 130853629116558) (lf 1071960073394044988) (lf 130853629116558) (lf 130853629116558)) (node (lf 8255135771) (lf 7674584206371291693076) (lf 8255135771) (lf 8255135771)) (lf 70927023841345) (lf 1026930675532202056)))) (node (node (node (node (lf 1106053) (lf 136348770959456) (lf 1106053) (lf 1106053)) (node (lf 93091568007182266614972436) (lf 15839158380) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1135028616763703500) (lf 8117504222524730900500) (lf 1135028616763703500) (lf 1135028616763703500)) (lf 3252619)) (node (node (lf 17985282058) (lf 95669055127598) (lf 17985282058) (lf 17985282058)) (node (lf 16980091067) (lf 7231970428395444469768) (lf 16980091067) (lf 16980091067)) (node (lf 16040960235) (lf 9445732855025110859812) (lf 16040960235) (lf 16040960235)) (lf 3522871)) (node (node (lf 1220749) (lf 131953878106170) (lf 1220749) (lf 1220749)) (node (lf 876611) (lf 90169349013516) (lf 876611) (lf 876611)) (node (lf 111830139851395718072385586) (lf 8707854109065387671632) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 3482023)) (node (node (lf 15503581351) (lf 1153019920025387016) (lf 15503581351) (lf 15503581351)) (node (lf 46734814781461) (lf 90169483231246) (lf 46734814781461) (lf 46734814781461)) (lf 70926889361469) (lf 11543863392))) (node (node (node (lf 1409392645) (lf 139649520484376) (lf 1409392645) (lf 1409392645)) (node (lf 1515687) (lf 9445363544462503018504) (lf 1515687) (lf 1515687)) (node (lf 139652943790294) (lf 990876586591207450) (lf 139652943790294) (lf 139652943790294)) (lf 3326221)) (node (node (lf 1812111379) (lf 116559775957056) (lf 1812111379) (lf 1812111379)) (node (lf 8657575997) (lf 120955406614536) (lf 8657575997) (lf 8657575997)) (node (lf 132507057823917) (lf 13959299114) (lf 132507057823917) (lf 132507057823917)) (lf 3342661)) (node (node (lf 52231030431759) (lf 136355548954688) (lf 52231030431759) (lf 52231030431759)) (node (lf 15906513101) (lf 8781496932788888633356) (lf 15906513101) (lf 15906513101)) (node (lf 8389566549) (lf 130856648556636) (lf 8389566549) (lf 8389566549)) (lf 3539325)) (node (node (lf 92919873962120) (lf 9529876494) (lf 92919873962120) (lf 92919873962120)) (node (lf 134704470204565) (lf 8117450176030667472910) (lf 134704470204565) (lf 134704470204565)) (lf 139104664527069) (lf 837768496066019380))) (node (node (node (lf 1006706695) (lf 900818886352863262) (lf 1006706695) (lf 1006706695)) (node (lf 8120639541) (lf 8117233999950018412552) (lf 8120639541) (lf 8120639541)) (node (lf 15504007331) (lf 122056126218266) (lf 15504007331) (lf 15504007331)) (lf 3522841)) (node (node (lf 10182981044251920580612) (lf 136350985551968) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1026937276964839556) (lf 6936615359831718608908) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13503516619794991923246) (lf 1071986461069115434) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3342675)) (node (node (lf 10773348927599102173188) (lf 1144050653250650208) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1712335) (lf 8707854071681992327180) (lf 1712335) (lf 1712335)) (lf 1040503) (lf 126453166161944)) (node (node (lf 1062952877763625100) (lf 11006828580) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 136353804878024) (lf 122055320911886) (lf 136353804878024) (lf 136353804878024)) (lf 141304358756543) (lf 1144016569262653498))) (node (node (node (lf 9740205143286557491204) (lf 1080959579355201576) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 138001528627387) (lf 7674584199774221926408) (lf 138001528627387) (lf 138001528627387)) (node (lf 1099008066820260004) (lf 107763145932836) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3244331)) (node (node (lf 10404224882845061103626) (lf 1080966177230372916) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 180325276262408) (lf 81373255860236) (lf 180325276262408) (lf 180325276262408)) (node (lf 9372026984762365821102) (lf 8781587035567761784900) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 936823494652878856) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027448521) (lf 8781316789903305113614) (lf 14027448521) (lf 14027448521)) (lf 8523833435) (lf 837761898996252712)) (node (node (lf 167130062766120) (lf 13154803780) (lf 167130062766120) (lf 167130062766120)) (node (lf 14832853147) (lf 8781388850795878055956) (lf 14832853147) (lf 14832853147)) (lf 70926889590881) (lf 963886877818667092))))) (node (node (node (node (node (lf 155653) (lf 1144030862913814612) (lf 155653) (lf 155653)) (node (lf 483379) (lf 13960110160) (lf 483379) (lf 483379)) (node (lf 16846119067) (lf 999880487445282836) (lf 16846119067) (lf 16846119067)) (lf 141304359002361)) (node (node (lf 900812293645844612) (lf 131952670146600) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1126003273486450842) (lf 8781388844198808289288) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1612353544697692198) (lf 114360215797796) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3244337)) (node (node (lf 12550627475) (lf 9298059832039456702516) (lf 12550627475) (lf 12550627475)) (node (lf 1712329) (lf 8117261023746805940236) (lf 1712329) (lf 1712329)) (node (lf 141303419347153) (lf 8781641078763290329156) (lf 141303419347153) (lf 141303419347153)) (lf 3539303)) (node (node (lf 8412526040113757855876) (lf 990866692798906376) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 102157552558725185994768402) (lf 8117261024846317568014) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980598971) (lf 1035920282600914984))) (node (node (node (lf 1204359) (lf 136355549110392) (lf 1204359) (lf 1204359)) (node (lf 134702322458773) (lf 5239505895649074839560) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332690001951) (lf 9445669795834234535956) (lf 53332690001951) (lf 53332690001951)) (lf 3547567)) (node (node (lf 9961593105863866925062) (lf 954862088592457780) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 4362592287) (lf 8117450172732132589576) (lf 4362592287) (lf 4362592287)) (node (lf 1941613) (lf 990895278289027114) (lf 1941613) (lf 1941613)) (lf 3350935)) (node (node (lf 1810621) (lf 1117024661466447930) (lf 1810621) (lf 1810621)) (node (lf 1925325) (lf 882782497342308364) (lf 1925325) (lf 1925325)) (node (lf 2056439) (lf 8781650092559614853200) (lf 2056439) (lf 2056439)) (lf 3506547)) (node (node (lf 22542605918217) (lf 936847138179645452) (lf 22542605918217) (lf 22542605918217)) (node (lf 12544308438262509879316) (lf 990869989521440782) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 114852675792889672658288700) (lf 138550008963196))) (node (node (node (lf 4630814725) (lf 16106913816) (lf 4630814725) (lf 4630814725)) (node (lf 1466519) (lf 6936615357632695353352) (lf 1466519) (lf 1466519)) (node (lf 70925010329681) (lf 8117450182627737239578) (lf 70925010329681) (lf 70925010329681)) (lf 3326223)) (node (node (lf 10403094675) (lf 138550008840256) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 8707863076682223829000) (lf 1613893) (lf 1613893)) (node (lf 139104127590573) (lf 14764703786) (lf 139104127590573) (lf 139104127590573)) (lf 3195211)) (node (node (lf 6644129827) (lf 1144024264971386952) (lf 6644129827) (lf 6644129827)) (node (lf 15906611405) (lf 8707745985290935238668) (lf 15906611405) (lf 15906611405)) (node (lf 16712114405) (lf 8781713150650979549278) (lf 16712114405) (lf 16712114405)) (lf 3309953)) (node (node (lf 10994736881380318601226) (lf 936847138716516372) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 1540295950055694358) (lf 9445615749340171108366) (lf 1540295950055694358) (lf 1540295950055694358)) (lf 9445872513900345000124) (lf 98965375418420))) (node (node (node (lf 10134560903) (lf 16106913822) (lf 10134560903) (lf 10134560903)) (node (lf 12416622761) (lf 9445399573259522048008) (lf 12416622761) (lf 12416622761)) (node (lf 64328745918533) (lf 140747824168986) (lf 64328745918533) (lf 64328745918533)) (lf 3326235)) (node (node (lf 954862087049461892) (lf 138554572636284) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 15503909071) (lf 78074720927756) (lf 15503909071) (lf 15503909071)) (node (lf 140203907735787) (lf 114361826410556) (lf 140203907735787) (lf 140203907735787)) (lf 3277149)) (node (node (lf 125905692565667) (lf 1144052859924365436) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695887) (lf 8781650055176219508748) (lf 1695887) (lf 1695887)) (lf 2023655) (lf 95666840125470)) (node (node (lf 4228243471) (lf 120958292295722) (lf 4228243471) (lf 4228243471)) (node (lf 1794139) (lf 130851414065166) (lf 1794139) (lf 1794139)) (lf 9445881521099734106302) (lf 125353654517824)))) (node (node (node (node (lf 155655) (lf 131955757768790) (lf 155655) (lf 155655)) (node (lf 1532083) (lf 1071971072536854608) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 1153002877057581076) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304291885304)) (node (node (lf 352267) (lf 1144006672785342504) (lf 352267) (lf 352267)) (node (lf 68723839311931) (lf 936823494652805128) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925227) (lf 120957285662756) (lf 1925227) (lf 1925227)) (lf 3506485)) (node (node (lf 981886983751221386) (lf 131953475715124) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 114912455598217) (lf 9445426597056309575692) (lf 114912455598217) (lf 114912455598217)) (node (lf 140753663541456) (lf 8781650085962545086532) (lf 140753663541456) (lf 140753663541456)) (lf 3260781)) (node (node (lf 3154436131) (lf 12013600776) (lf 3154436131) (lf 3154436131)) (node (lf 14698602707) (lf 9445426598155821203470) (lf 14698602707) (lf 14698602707)) (lf 16846250171) (lf 1134999474403246120))) (node (node (node (lf 1335443) (lf 1144052853146370172) (lf 1335443) (lf 1335443)) (node (lf 9002839869819446395028) (lf 7231754255613330292744) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52232641437727) (lf 9445732846229017837588) (lf 52232641437727) (lf 52232641437727)) (lf 3227913)) (node (node (lf 1171597) (lf 1144013272942362676) (lf 1171597) (lf 1171597)) (node (lf 4228243487) (lf 8781532959386884407304) (lf 4228243487) (lf 4228243487)) (node (lf 200119438647402) (lf 999906875724562474) (lf 200119438647402) (lf 200119438647402)) (lf 3522881)) (node (node (lf 14832607373) (lf 1144024264971190336) (lf 14832607373) (lf 14832607373)) (node (lf 1695883) (lf 9395585036) (lf 1695883) (lf 1695883)) (node (lf 2056403) (lf 140751448047696) (lf 2056403) (lf 2056403)) (lf 3424633)) (node (node (lf 31338833158153) (lf 12013633548) (lf 31338833158153) (lf 31338833158153)) (node (lf 117112149942421) (lf 1152999578522697742) (lf 117112149942421) (lf 117112149942421)) (lf 139105067180253) (lf 954858787842981934))) (node (node (node (lf 13221568645) (lf 98967589650462) (lf 13221568645) (lf 13221568645)) (node (lf 1368215) (lf 78074452492296) (lf 1368215) (lf 1368215)) (node (lf 1859683) (lf 9445615755937240875034) (lf 1859683) (lf 1859683)) (lf 3227925)) (node (node (lf 14161240211) (lf 131954818515016) (lf 14161240211) (lf 14161240211)) (node (lf 11953940565910645915652) (lf 130851011411976) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007368016167084) (lf 14898937898) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178833)) (node (node (lf 1017911383462019235) (lf 1135039061720793172) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695823) (lf 8191291194421656813580) (lf 1695823) (lf 1695823)) (lf 16980549845) (lf 98965375057944)) (node (node (lf 130304812884133) (lf 84665818234906) (lf 130304812884133) (lf 130304812884133)) (node (lf 14967038103) (lf 8707800029585975410702) (lf 14967038103) (lf 14967038103)) (lf 2089087) (lf 1144013270727770164))) (node (node (node (lf 11208351879) (lf 900814494748966952) (lf 11208351879) (lf 11208351879)) (node (lf 1531963) (lf 7674539163777948139528) (lf 1531963) (lf 1531963)) (node (lf 130307497681061) (lf 999889283538305060) (lf 130307497681061) (lf 130307497681061)) (lf 3195173)) (node (node (lf 5838725143) (lf 1144052855360962684) (lf 5838725143) (lf 5838725143)) (node (lf 126457663258758) (lf 5682263784414951669772) (lf 126457663258758) (lf 126457663258758)) (node (lf 140203907735727) (lf 129754989428796) (lf 140203907735727) (lf 140203907735727)) (lf 3211615)) (node (node (lf 125905692598437) (lf 806225706286743560) (lf 125905692598437) (lf 125905692598437)) (node (lf 1712209) (lf 140746884644876) (lf 1712209) (lf 1712209)) (lf 17249018101) (lf 9328918558)) (node (node (lf 131404458745999) (lf 2023466) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241869851) (lf 84672327663636) (lf 6241869851) (lf 6241869851)) (lf 2105473) (lf 139647305891904)))) (node (node (node (node (lf 548883) (lf 125353654517856) (lf 548883) (lf 548883)) (node (lf 33538661720085) (lf 14899634270) (lf 33538661720085) (lf 33538661720085)) (node (lf 1567320846489067604) (lf 8707745989688981749780) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 3162371)) (node (node (lf 1155085) (lf 810743601981456430) (lf 1155085) (lf 1155085)) (node (lf 1423205656265465914) (lf 1062924286098227208) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 8255299691) (lf 122056797306916) (lf 8255299691) (lf 8255299691)) (lf 3424567)) (node (node (lf 1810587) (lf 1135039059573309492) (lf 1810587) (lf 1810587)) (node (lf 876623) (lf 7674584201973245181964) (lf 876623) (lf 876623)) (node (lf 1007699) (lf 140750642741316) (lf 1007699) (lf 1007699)) (lf 3285391)) (node (node (lf 11342766215) (lf 1062947927477813256) (lf 11342766215) (lf 11342766215)) (node (lf 1744981) (lf 7674584203072756809742) (lf 1744981) (lf 1744981)) (lf 68727732019293) (lf 102266125246522))) (node (node (node (lf 1409359877) (lf 11543511064) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123072213014) (lf 76974940848136) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202699612375) (lf 90170288537626) (lf 140202699612375) (lf 140202699612375)) (lf 3244301)) (node (node (lf 1712269) (lf 1116994973712973882) (lf 1712269) (lf 1712269)) (node (lf 17114325167) (lf 8707800026287440527368) (lf 17114325167) (lf 17114325167)) (node (lf 139104127639781) (lf 1153029265336860714) (lf 139104127639781) (lf 139104127639781)) (lf 3227973)) (node (node (lf 34636696870927) (lf 136347495694400) (lf 34636696870927) (lf 34636696870927)) (node (lf 1053962173398220938) (lf 7231970430594467725324) (lf 1053962173398220938) (lf 1053962173398220938)) (node (lf 2007157) (lf 8781650099156684619868) (lf 2007157) (lf 2007157)) (lf 3219847)) (node (node (lf 101716168319113) (lf 806225706689396750) (lf 101716168319113) (lf 101716168319113)) (node (lf 14295802005) (lf 103363622961166) (lf 14295802005) (lf 14295802005)) (lf 141304224719037) (lf 131953072824366))) (node (node (node (lf 13221666949) (lf 16107536414) (lf 13221666949) (lf 13221666949)) (node (lf 4362543157) (lf 666607514460258312) (lf 4362543157) (lf 4362543157)) (node (lf 15504023779) (lf 8781587012478017601562) (lf 15504023779) (lf 15504023779)) (lf 3424537)) (node (node (lf 46730922074131) (lf 117659287683158) (lf 46730922074131) (lf 46730922074131)) (node (lf 954875284611965060) (lf 5460875833932270125068) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 9298240007367613317292) (lf 15838576682) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3293521)) (node (node (lf 55528894308389) (lf 138554572243040) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449862223) (lf 9445669791436188024844) (lf 7449862223) (lf 7449862223)) (lf 16443416757) (lf 117657073008664)) (node (node (lf 129753983254668) (lf 1071941381091909658) (lf 129753983254668) (lf 129753983254668)) (node (lf 16711868629) (lf 120955809267726) (lf 16711868629) (lf 16711868629)) (lf 141304358985951) (lf 102263910301754))) (node (node (node (lf 1122313) (lf 1135001675372658728) (lf 1122313) (lf 1122313)) (node (lf 34638576050203) (lf 8707556831907562078216) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307497435301) (lf 8781496945983028166692) (lf 130307497435301) (lf 130307497435301)) (lf 3375401)) (node (node (lf 1261038683667218452) (lf 131953073061934) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 44535120437257) (lf 7231790286609372577804) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773255855) (lf 8191291225207982391364) (lf 140203773255855) (lf 140203773255855)) (lf 3408225)) (node (node (lf 125906229502117) (lf 882780298319126536) (lf 125906229502117) (lf 125906229502117)) (node (lf 184723389923400) (lf 7231790287708884205582) (lf 184723389923400) (lf 184723389923400)) (lf 2056315) (lf 94569274826792)) (node (node (lf 130854635823246) (lf 936856486645727300) (lf 130854635823246) (lf 130854635823246)) (node (lf 14967087323) (lf 8117306064141126238228) (lf 14967087323) (lf 14967087323)) (lf 70927023808609) (lf 1035937874786959432)))) (node (node (node (node (lf 1138821) (lf 138547794247776) (lf 1138821) (lf 1138821)) (node (lf 103916265447589) (lf 15838666860) (lf 103916265447589) (lf 103916265447589)) (node (lf 1826911) (lf 8191291198819703324692) (lf 1826911) (lf 1826911)) (lf 3260675)) (node (node (lf 147335430619140) (lf 1026916384095633454) (lf 147335430619140) (lf 147335430619140)) (node (lf 16980091061) (lf 8117414143935113560072) (lf 16980091061) (lf 16980091061)) (node (lf 15906726115) (lf 129753378816036) (lf 15906726115) (lf 15906726115)) (lf 3440955)) (node (node (lf 1548437) (lf 1080973874214535226) (lf 1548437) (lf 1548437)) (node (lf 876635) (lf 8707601870102859120652) (lf 876635) (lf 876635)) (node (lf 2056437) (lf 8781641085360360095824) (lf 2056437) (lf 2056437)) (lf 3359091)) (node (node (lf 15503515783) (lf 806222408020246540) (lf 15503515783) (lf 15503515783)) (node (lf 64327672045637) (lf 8781388847497343172622) (lf 64327672045637) (lf 64327672045637)) (lf 68727329235005) (lf 11543511107))) (node (node (node (lf 2483134469) (lf 109955995140120) (lf 2483134469) (lf 2483134469)) (node (lf 1515671) (lf 5460875831733246869512) (lf 1515671) (lf 1515671)) (node (lf 139652943790286) (lf 10335109146) (lf 139652943790286) (lf 139652943790286)) (lf 3162383)) (node (node (lf 1812127763) (lf 11543511104) (lf 1812127763) (lf 1812127763)) (node (lf 8657575993) (lf 8707854069482969071624) (lf 8657575993) (lf 8657575993)) (node (lf 139104396091597) (lf 1062963868517138474) (lf 139104396091597) (lf 139104396091597)) (lf 3375433)) (node (node (lf 10551960982613777367054) (lf 138554572243008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 14027432077) (lf 7674728317161321299980) (lf 14027432077) (lf 14027432077)) (node (lf 8389566517) (lf 140752253354076) (lf 8389566517) (lf 8389566517)) (lf 3359103)) (node (node (lf 101166412513416) (lf 12013649934) (lf 101166412513416) (lf 101166412513416)) (node (lf 9003002017000365523092) (lf 8191237152325639897102) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664527037) (lf 98965375156276))) (node (node (node (lf 1543577607) (lf 131953475354654) (lf 1543577607) (lf 1543577607)) (node (lf 4362543145) (lf 8191020976244990836744) (lf 4362543145) (lf 4362543145)) (node (lf 15772442787) (lf 8781650062872800903194) (lf 15772442787) (lf 15772442787)) (lf 3162395)) (node (node (lf 10182981059645083369476) (lf 138550008840288) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 14430101705) (lf 7231763265011608305676) (lf 14430101705) (lf 14430101705)) (node (lf 13503584176538449985582) (lf 1153051255569743914) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3490133)) (node (node (lf 95119098552483) (lf 1144052852273938528) (lf 95119098552483) (lf 95119098552483)) (node (lf 14966989007) (lf 8781641047976964751372) (lf 14966989007) (lf 14966989007)) (lf 974951) (lf 16107266072)) (node (node (lf 1433647) (lf 16577232932) (lf 1433647) (lf 1433647)) (node (lf 14363033800) (lf 8707863079980758712334) (lf 14363033800) (lf 14363033800)) (lf 140204578824415) (lf 109960491499584))) (node (node (node (lf 9740205152082650513412) (lf 1080962877890134056) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 138001528610971) (lf 8117306057544056471560) (lf 138001528610971) (lf 138001528610971)) (node (lf 1062975421309026468) (lf 8707745998485074772004) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3309867)) (node (node (lf 10404368998033136959498) (lf 98962489475124) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1477224663142137864) (lf 8707529812508821061644) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9372022478413690945710) (lf 9445669822222513602628) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539297)) (node (node (lf 8412526040113757855906) (lf 936847137911209992) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16174948553) (lf 9445399576558056931342) (lf 16174948553) (lf 16174948553)) (lf 8523833403) (lf 92368305389608)) (node (node (lf 20401471528) (lf 16577495108) (lf 20401471528) (lf 20401471528)) (node (lf 14967070931) (lf 9445471637450629873684) (lf 14967070931) (lf 14967070931)) (lf 70926889590849) (lf 116557561462868))))) (node (node (node (node (node (lf 286725) (lf 117657073090646) (lf 286725) (lf 286725)) (node (lf 417827) (lf 13959618640) (lf 417827) (lf 417827)) (node (lf 9224371956933029675162) (lf 9932455956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224751857)) (node (node (lf 106507) (lf 900812290893873192) (lf 106507) (lf 106507)) (node (lf 1126004372998078618) (lf 9445471630853560107016) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16040911075) (lf 8781587017975575740452) (lf 16040911075) (lf 16040911075)) (lf 3309873)) (node (node (lf 14698111123) (lf 9371846808334429126708) (lf 14698111123) (lf 14698111123)) (node (lf 14027399305) (lf 8191048000041778364428) (lf 14027399305) (lf 14027399305)) (node (lf 140753663541484) (lf 9445723865418042146884) (lf 140753663541484) (lf 140753663541484)) (lf 3178861)) (node (node (lf 2751782947) (lf 999873890375589896) (lf 2751782947) (lf 2751782947)) (node (lf 14430150867) (lf 84671925010446) (lf 14430150867) (lf 14430150867)) (lf 17114816747) (lf 131952670761000))) (node (node (node (lf 1335431) (lf 138554572365948) (lf 1335431) (lf 1335431)) (node (lf 6936804533563976614036) (lf 5460866824533992112136) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332689936415) (lf 120956211920916) (lf 53332689936415) (lf 53332689936415)) (lf 3383707)) (node (node (lf 9961593105864873598986) (lf 98967590010932) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8523358271) (lf 8191237149027105013768) (lf 8523358271) (lf 8523358271)) (node (lf 68726792478821) (lf 12616957994) (lf 68726792478821) (lf 68726792478821)) (lf 3375425)) (node (node (lf 12684796045) (lf 1135039059975962682) (lf 12684796045) (lf 12684796045)) (node (lf 1679499) (lf 936825693676060684) (lf 1679499) (lf 1679499)) (node (lf 2023651) (lf 9445732879214366670928) (lf 2023651) (lf 2023651)) (lf 3539315)) (node (node (lf 2751782921) (lf 990890333708189708) (lf 2751782921) (lf 2751782921)) (node (lf 14832804051) (lf 999877188910399502) (lf 14832804051) (lf 14832804051)) (lf 141304224768237) (lf 810743599766863918))) (node (node (node (lf 9463472261) (lf 138546787385368) (lf 9463472261) (lf 9463472261)) (node (lf 1564839) (lf 7231763262812585050120) (lf 1564839) (lf 1564839)) (node (lf 70925010313297) (lf 8191237158922709663770) (lf 70925010313297) (lf 70925010313297)) (lf 3358995)) (node (node (lf 14161191059) (lf 139649520484416) (lf 14161191059) (lf 14161191059)) (node (lf 55531042054213) (lf 8781650052977196253192) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497500845) (lf 1062970465587003434) (lf 130307497500845) (lf 130307497500845)) (lf 3260747)) (node (node (lf 87650737709102135901454371) (lf 1135039060915486792) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14832738445) (lf 8781532961585907662860) (lf 14832738445) (lf 14832738445)) (node (lf 16712114389) (lf 130857722298476) (lf 16712114389) (lf 16712114389)) (lf 92368305192984)) (node (node (lf 10994736881380117200906) (lf 12013699092) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14967038163) (lf 8117504219226196017166) (lf 14967038163) (lf 14967038163)) (lf 9445872513899808129212) (lf 1035926879670681652))) (node (node (node (lf 11208302727) (lf 138546787385374) (lf 11208302727) (lf 11208302727)) (node (lf 16711622837) (lf 693629112224530440) (lf 16711622837) (lf 16711622837)) (node (lf 59930162274341) (lf 882795691481841700) (lf 59930162274341) (lf 59930162274341)) (lf 3359007)) (node (node (lf 2080579607) (lf 139654084264062) (lf 2080579607) (lf 2080579607)) (node (lf 15503908999) (lf 8707502790911056789516) (lf 15503908999) (lf 15503908999)) (node (lf 140203907735783) (lf 8781641074365243818044) (lf 140203907735783) (lf 140203907735783)) (lf 3293533)) (node (node (lf 125906229436579) (lf 806221308240166920) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040845519) (lf 9445732841830971326476) (lf 16040845519) (lf 16040845519)) (lf 2023639) (lf 98965375057950)) (node (node (lf 7449468943) (lf 122053777408042) (lf 7449468943) (lf 7449468943)) (node (lf 6376104027) (lf 140747018862606) (lf 6376104027) (lf 6376104027)) (lf 9445881521099733975230) (lf 16107266112)))) (node (node (node (node (lf 286727) (lf 1117010364661170262) (lf 286727) (lf 286727)) (node (lf 1466531) (lf 14765416540) (lf 1466531) (lf 1466531)) (node (lf 1567305453124927572) (lf 103364025614356) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 141304291885296)) (node (node (lf 1155211) (lf 1117024660258488360) (lf 1155211) (lf 1155211)) (node (lf 68723570860085) (lf 990866690986557448) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449976939) (lf 8707854084876131860516) (lf 7449976939) (lf 7449976939)) (lf 3522869)) (node (node (lf 1269909) (lf 1135006070466150452) (lf 1269909) (lf 1269909)) (node (lf 13490495625) (lf 738667307521572876) (lf 13490495625) (lf 13490495625)) (node (lf 140753663525072) (lf 9445732872617296904260) (lf 140753663525072) (lf 140753663525072)) (lf 3309933)) (node (node (lf 6912598055) (lf 9127780360) (lf 6912598055) (lf 6912598055)) (node (lf 14430134419) (lf 738668407033200654) (lf 14430134419) (lf 14430134419)) (lf 16846119099) (lf 1144006673658003496))) (node (node (node (lf 729663413244969092) (lf 94569274605592) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 9002857884217955877012) (lf 7674476113383164837896) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364418591) (lf 129752305074196) (lf 69825364418591) (lf 69825364418591)) (lf 3326217)) (node (node (lf 1171593) (lf 102266124632122) (lf 1171593) (lf 1171593)) (node (lf 8523341855) (lf 8117504215927661133832) (lf 8523341855) (lf 8523341855)) (node (lf 1639378441399517284) (lf 13153894442) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3547567)) (node (node (lf 990895282450497676) (lf 116554675683392) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1925339) (lf 1062926485121482764) (lf 1925339) (lf 1925339)) (node (lf 1859795) (lf 9445804936808404729936) (lf 1859795) (lf 1859795)) (lf 3449251)) (node (node (lf 3825541129) (lf 9396215820) (lf 3825541129) (lf 3825541129)) (node (lf 14832804037) (lf 7231970431693979353102) (lf 14832804037) (lf 14832804037)) (lf 139105067180221) (lf 963865987097739310))) (node (node (node (lf 11074117765) (lf 11543248926) (lf 11074117765) (lf 11074117765)) (node (lf 2023591) (lf 8781289765007005958152) (lf 2023591) (lf 2023591)) (node (lf 6913040483) (lf 8117504225823265783834) (lf 6913040483) (lf 6913040483)) (lf 3277077)) (node (node (lf 7748434236364146507923) (lf 1135017068803883080) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125908377247941) (lf 140746616209416) (lf 125908377247941) (lf 125908377247941)) (node (lf 8855504637150434525356) (lf 1062971565098647594) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211601)) (node (node (lf 1351717) (lf 1144046260975550548) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 114358605185036) (lf 6376005711) (lf 6376005711)) (lf 16980549813) (lf 102263909990424)) (node (node (lf 130303739076749) (lf 936847139119169562) (lf 130303739076749) (lf 130303739076749)) (node (lf 1761431) (lf 8781587005880947834894) (lf 1761431) (lf 1761431)) (lf 70927023726687) (lf 102263910039610))) (node (node (node (lf 1171591) (lf 954857690277511208) (lf 1171591) (lf 1171591)) (node (lf 34638710399003) (lf 8117261021547782684680) (lf 34638710399003) (lf 34638710399003)) (node (lf 125909316706469) (lf 11006197796) (lf 125909316706469) (lf 125909316706469)) (lf 3227941)) (node (node (lf 14429642899) (lf 1080966176827719726) (lf 14429642899) (lf 14429642899)) (node (lf 126458200129670) (lf 6051198665889813790732) (lf 126458200129670) (lf 126458200129670)) (node (lf 140203773485231) (lf 130854501072956) (lf 140203773485231) (lf 140203773485231)) (lf 3277151)) (node (node (lf 99517145063557) (lf 806229004821676040) (lf 99517145063557) (lf 99517145063557)) (node (lf 53331750412361) (lf 8781713105571002810380) (lf 53331750412361) (lf 53331750412361)) (lf 16712114361) (lf 126453166161950)) (node (node (lf 104465350049934) (lf 130853897093162) (lf 104465350049934) (lf 104465350049934)) (node (lf 8255168603) (lf 6936714443421567451156) (lf 8255168603) (lf 8255168603)) (lf 70927023841401) (lf 954873081494143048)))) (node (node (node (node (lf 548899) (lf 16107266144) (lf 548899) (lf 548899)) (node (lf 93091568025198314593337380) (lf 14899142750) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 139103053766869) (lf 8781532965983954173972) (lf 139103053766869) (lf 139103053766869)) (lf 3195139)) (node (node (lf 147335430619140) (lf 837765199745728558) (lf 147335430619140) (lf 147335430619140)) (node (lf 1423205656064114740) (lf 1071931485487185928) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 7449960491) (lf 8707863092075386617892) (lf 7449960491) (lf 7449960491)) (lf 3473719)) (node (node (lf 14832328853) (lf 1144046258828066868) (lf 14832328853) (lf 14832328853)) (node (lf 647179) (lf 8117306059743079727116) (lf 647179) (lf 647179)) (node (lf 1007667) (lf 8191345275000580702288) (lf 1007667) (lf 1007667)) (lf 3309935)) (node (node (lf 15503532199) (lf 1062924286836965384) (lf 15503532199) (lf 15503532199)) (node (lf 51132995625029) (lf 8117306060842591354894) (lf 51132995625029) (lf 51132995625029)) (lf 70926889492573) (lf 11543863360))) (node (node (node (lf 2483101701) (lf 16107536408) (lf 2483101701) (lf 2483101701)) (node (lf 1515699) (lf 8707493781512778776584) (lf 1515699) (lf 1515699)) (node (lf 1144036915530088654) (lf 882790193923702810) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3260685)) (node (node (lf 1712265) (lf 1135009372222488634) (lf 1712265) (lf 1712265)) (node (lf 139650796044462) (lf 8781587002582412951560) (lf 139650796044462) (lf 139650796044462)) (node (lf 139104396091621) (lf 990906273405468714) (lf 139104396091621) (lf 139104396091621)) (lf 3260741)) (node (node (lf 52228882915343) (lf 138546787385408) (lf 52228882915343) (lf 52228882915343)) (node (lf 14027432133) (lf 8117414146134136815628) (lf 14027432133) (lf 14027432133)) (node (lf 8121131109) (lf 9445732885811436437596) (lf 8121131109) (lf 8121131109)) (lf 3375485)) (node (node (lf 828755251310133384) (lf 936847138313863182) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16443416725) (lf 8781496933888400261134) (lf 16443416725) (lf 16443416725)) (lf 141304224653533) (lf 1116988374428614702))) (node (node (node (lf 13221798021) (lf 138550008840222) (lf 13221798021) (lf 13221798021)) (node (lf 3825639465) (lf 7231790284410349322248) (lf 3825639465) (lf 3825639465)) (node (lf 15772459235) (lf 9445669799132769419290) (lf 15772459235) (lf 15772459235)) (lf 3473689)) (node (node (lf 46732801155093) (lf 1144031964640034902) (lf 46732801155093) (lf 46732801155093)) (node (lf 1026932878649892996) (lf 6051171644292049518604) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1957999) (lf 15972810794) (lf 1957999) (lf 1957999)) (lf 3342673)) (node (node (lf 10773132748219717271556) (lf 139654083887200) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 6375989263) (lf 8191345237617185357836) (lf 6375989263) (lf 6375989263)) (lf 9298276040562678857908) (lf 9328918552)) (node (node (lf 129754989961356) (lf 11006271524) (lf 129754989961356) (lf 129754989961356)) (node (lf 16711868617) (lf 8707854072781503954958) (lf 16711868617) (lf 16711868617)) (lf 141304358887647) (lf 131953878720570))) (node (node (node (lf 40134926082057) (lf 6641611585233067819048) (lf 40134926082057) (lf 40134926082057)) (node (lf 67623924883483) (lf 738665108498317320) (lf 67623924883483) (lf 67623924883483)) (node (lf 134705543946405) (lf 7674728330355460833316) (lf 134705543946405) (lf 134705543946405)) (lf 3162411)) (node (node (lf 1261038683667218440) (lf 1135039059170656302) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1477224663142137864) (lf 7674512144379207122956) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 9372026984762366017742) (lf 114362363281476) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3440993)) (node (node (lf 125905692565637) (lf 882803942382665736) (lf 125905692565637) (lf 125905692565637)) (node (lf 184724396580942) (lf 81373390077966) (lf 184724396580942) (lf 184724396580942)) (lf 8523849851) (lf 783718703467708456)) (node (node (lf 1071961176664227982) (lf 999906875724562483) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853203) (lf 8191093040436098662420) (lf 14832853203) (lf 14832853203)) (lf 70927023808577) (lf 1135017066589290568)))) (node (node (node (node (lf 1204357) (lf 139647305891936) (lf 1204357) (lf 1204357)) (node (lf 101716973625493) (lf 15972810803) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825498701915) (lf 114359142055956) (lf 69825498701915) (lf 69825498701915)) (lf 3318163)) (node (node (lf 1417357) (lf 1144009974407479342) (lf 1417357) (lf 1417357)) (node (lf 16980091053) (lf 103363220307976) (lf 16980091053) (lf 16980091053)) (node (lf 16846266603) (lf 130852890460196) (lf 16846266603) (lf 16846266603)) (lf 3178813)) (node (node (lf 1810581) (lf 131953878368314) (lf 1810581) (lf 1810581)) (node (lf 12175328519692063621130) (lf 8781388846397831544844) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2007267) (lf 9445723872015111913552) (lf 2007267) (lf 2007267)) (lf 3391859)) (node (node (lf 8486285992611741450374) (lf 98415686270988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995510293) (lf 846754799298101262) (lf 51132995510293) (lf 51132995510293)) (lf 68726792364093) (lf 16107536523))) (node (node (node (lf 4630618117) (lf 6442975256) (lf 4630618117) (lf 4630618117)) (node (lf 2023609) (lf 5682236760618164142088) (lf 2023609) (lf 2023609)) (node (lf 139652943757518) (lf 1062934181702877210) (lf 139652943757518) (lf 139652943757518)) (lf 3211535)) (node (node (lf 5570256915) (lf 125355869110336) (lf 5570256915) (lf 5570256915)) (node (lf 11806492703664705601592) (lf 8781641045777941495816) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 139104396091565) (lf 1071971067906097194) (lf 139104396091565) (lf 139104396091565)) (lf 3490121)) (node (node (lf 1335331) (lf 139654083887168) (lf 1335331) (lf 1335331)) (node (lf 14832738501) (lf 8117450174931155845132) (lf 14832738501) (lf 14832738501)) (node (lf 7852564565) (lf 129757271130206) (lf 7852564565) (lf 7852564565)) (lf 3383707)) (node (node (lf 101166412497032) (lf 16577052686) (lf 101166412497032) (lf 101166412497032)) (node (lf 1761367) (lf 107761669537806) (lf 1761367) (lf 1761367)) (lf 139104127525053) (lf 900818890849321012))) (node (node (node (lf 1543626759) (lf 109955995140126) (lf 1543626759) (lf 1543626759)) (node (lf 4362543129) (lf 81372987424776) (lf 4362543129) (lf 4362543129)) (node (lf 1053968771944571042) (lf 9445732849527552720922) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 3195163)) (node (node (lf 12147925139) (lf 139649520484448) (lf 12147925139) (lf 12147925139)) (node (lf 15503909065) (lf 7674485122781442850828) (lf 15503909065) (lf 15503909065)) (node (lf 13503584176538181550126) (lf 8117450201319434911804) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3359063)) (node (node (lf 99517145063587) (lf 1135039062794535012) (lf 99517145063587) (lf 99517145063587)) (node (lf 16040730831) (lf 9445723834631716569100) (lf 16040730831) (lf 16040730831)) (lf 974935) (lf 138547794247704)) (node (node (lf 3154468879) (lf 103358119960618) (lf 3154468879) (lf 3154468879)) (node (lf 16644751572) (lf 8781650056275731136526) (lf 16644751572) (lf 16644751572)) (lf 140204578824383) (lf 116557561364544))) (node (node (node (lf 9740205152083657170950) (lf 837761896110571560) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 855787295844221082) (lf 8191093033839028895752) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1099004218327990436) (lf 8781532974780047196196) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3326251)) (node (node (lf 10404369013426501148682) (lf 131953475452980) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 14027399365) (lf 9445399575458545303564) (lf 14027399365) (lf 14027399365)) (node (lf 141303419363565) (lf 8191345268403510935620) (lf 141303419363565) (lf 141303419363565)) (lf 3457381)) (node (node (lf 8412490009117514285188) (lf 936823497270362120) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1080978823360118984) (lf 6936669404126758780942) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114833147) (lf 954855489308098600)) (node (node (lf 20401618990) (lf 990906279244038224) (lf 20401618990) (lf 20401618990)) (node (lf 16846151899) (lf 846758097832984596) (lf 16846151899) (lf 16846151899)) (lf 70926889394241) (lf 1026937272601968724))))))
set_option maxRecDepth 524288 in
private def p26736 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa8e2fc802906620e4c12b874b0a561a442a080d7054636943b746918e9215fc40242a38bfe095c101854101ae03d431186510afe189c41187d90d22062c151474b865a17e4198825701260a1c21c85e70e951d3e014833107260ccc0158da30eae1d3c2fc875d0ec215fc299845f096e1d4e2e081250b850a8e15182348e9b1964329474b900a150406b86228d5308ec11c85e50a56122a34cc1f5077e0cb401182ea8d171aa432cc7390d1512062c585e683ef189c348823483eb15840fa85730472063c0fb83d7090107de2b081f50ae607dc11c818f0046007404286590ac215cc1338029003a03943a587c50ffa1d5c34c87f08e9715842b982670ea61d2c3a680e70ecd1d2e00e80290ac215cc13380e50e961f7c3a887dd0d33035c34c474b803a00a42b0857304ce03943a580e70eaa1daa3a5c5f9047215843ae87610afe179427681f90e951d5607380d70d321da23a9c029003a039419883271b46106c07387470e92035c3b885ff08161d543ee4749900617fc3ef47478f9617fc3de41f5831e0cc41938023003a150c2a3854903ea1f043e187cb07ae02143df87c508361d3403b840b157507d60158549003a15140c085470a86063c19883270052008c3a483d7010a106c07281f50e8e1d4c3ff87ef02aa01dc54047478e8e05543ac88210fe6035c205875580ee296a3a3c7550e8e1d7a3aac0d717ea294c20580770fed1d260158549003a15140c085470a86063c19883270ff620244088155100e106c3a3c40b191907de2b0818f047207dc32cc3d509031f8440385ff0bf2203440888130afe179427681f90f5d07de0c78481047215840fb87df0ffa17fc2fc8801100620142bf85e509da07e43d6448184ce094c11c82370ac2024c3a687bd0f860f5c3df87c500ee17fc2fc87c90f961f3407b857f0ca20a1c2f286270f7613b42738691040a0a8c3d387c70312157411a41f78052007413380e503ee15743ad80d7139107de11d8239031e02443aa86590fc21ddc24081890f5e07dc274880c8cb3063c3a4875b01ae00a400e826701ca008c1eb80850e8e007401183d7010a063c3aa87490eb6035c2a0802904ce0394129823b0ac20cb432c852b0916362c3b185ff0ede15fc27388268ec71fc43b1876c8edf17fc2fc86230b0a20b23aac7490052007413380e50eaa1dba32cc239046e024c143818f0e921d6c06b854104a608ec04887790c461f54240881703121ec427481f68c47080c2fc87db01ea0a2c32c82190c461a323bcc239046e024c1438561031e179427384f30fae1ecc0c484808eb708e42b087510eb61d3e3ab8da30bf21d743b0857f09ce17923a4c029003a099c0728239046e024c0c5874909021d3c3bbc239046e024c3e982870b16161440985f310211dbe011801d0eb6202c3b780d707ae02143fa876380ee29423aac029003a099c07280230eaa1d6c40580d707ae021434c87f48eab00a400e826701ca08e411b809303161d2424087630e9f1d543a78da30b0a0a1a3aac0d70ea91d8e11c823706620cb404987d3050e162c21b4755847208dc0498023003a0f5c04286990fe21f442fc82870b161fe23a4c023003a1f843a883d701ae02143a3c7dd0d3301dc52f44818a82080c2b78253064e0074151828b046a1a4431386890432085c06b814f02aa1d543a4875907ae0b546d184c50901063e049878b0ac21e1c3c1877d0f1a17e42a1878f0ae615fc11b823904a6099c2f385e5050e1d1c3bc841d09da139c3bd82030eee1e14151855d031e1a643c083d50efe1d8c06b80e71b5f03d46b3c2351ace194234cc55d01d60f1611a86990c461b841e246ab8caa1cbc3554dad8a8615ca6d5c57f0a6529460498091147a297409b8a5083eb0c9c00e82d70eae1ff440a87c50fe20b1c0aa81f49b53188c32c4da790360cc419687e9037e17fc2b18da69aab08346aa4da7905215fc21c85e29b4b08342b1858b0a6508a61058228845b082c116478d8f1a1df42ff87829b471d5c3af85ff0ea120ae414882b0be61fa213cc579040a09e26aac58b1aa936862ff88289b3f12442564d9d8e7e1b7a6cdc57f0bc907d603b8a7883e707cc12381f4833f05240cf464f8e2a193a113c20b044d172e2e5851d0b8d366610685850509365e295847a84ff083413f4d958a9a17226c9c5650332116c245447d88fa147c2404d91927625842f989629b1f154423c4d8d869a0d541a88bc91b170f2c175470b8e161ad639486b49a9f01446a741bf9056206c2fc87e8837706ec11d81be9b13066c22a848a9b0f00f404c8d8583fa18cc39a8682838702340e14d838e6619da30dc0990c6a186c35a82ca9b0310446bfc6371afb1c54372467d8582119c02282ca8c3f187c33e4d7b89360cd2338c6f10ce135e61fe85329aef140424d84ce8cf31cd433c4d7583ce02926b9c0a51ab7356c33c4d7188020cd26abc03d1aae026604380989adf125c0f081c2814b02240524d6d8e721c7a6b5c491095535a611a86891acf1cfc3484d658cee1ccc3184d63811a029418a81c29ac318c431ec7330c79357e399865c9abb197c6adc7350c7d356638786f10c71355e0ac86350cdf1ca433746f98df61be21e0c3810781065e2b2819704a1355615982869aa70acc2c582829aa30dac0554d4f86860b5a6a6c197091505ae0ae816b005d) (q (ReplayFast.packedGroup 6 0x1b3a040c7350c9501fe040800100fd1fb61d7841a8fd70374326c7290c99197632e87330d610a0610682808fd30cd4250c4a3094214ca3f3c3d50c191f96026830f05ad1f8e2f0843c8fc3161414047db8886104218bc317062a1f6a3efcd830e0d1da618b83130ed11a8638a86a08c771a9431d47dd8d0607fa33bc6770e661a02371c7350dc51f6e13881c48fab0fd421e47d387ea1e2a3e8c0330f8d1f3601980988f970de410087c98d0e1b523e3c31506dd1f1619183210ace158c21b47c3848614c424547bd8ac615c43544097812e18c431987330e6a197431580fd001a01f2168c78705a11e3619087c285a31e3419f82d1069e34c23c6c34f0f190b46168834f088e1ef23e1c3011b151ef63c38d428f6f00cc03e478586460c843c546618e2a1982168c2d107961e1416845b5809a02122d5c5ab0b6a14ca3d8c06906060bb23d6c1ef09f91e3e0cd81f086df1ef404c42d18f1e0d3c1b7835106a60c5c18a831306da1eb4168806f17b51ebe2cf84ad1ab2026a168c33f06860c8418082eb05da159c1e487af072a0b441ea83b507661ec424387c10a66174c3db860c8dcf1c3c37347c1864e1efe108820f005d1ede2c987b68f7b356425647b79a6234fc256870d0f671c5437284128f632d9469a8c2b0076025c31d86a50dd2104c2c985090c251ebe6a0832106020bac1e783c90ace0bb419f8343090e122450a87b107c615c42b687af04a214cc5e987b30c1e16ac0eb88cc8f672f7419283230c0e164413d8bb303ae167c46747b18ba614cc2b683e28f5f0c9c2b8825103da35423d6c34f1a111e3e1a783410f1b1e1c684478b8bae10f23c3c323064215ca343c6f10d0d1e16191832108711d7e01f875e8773015419f83b905a91e0e01d809d1ab212aa387c6f10e1d13ae02b82d8887710fc194843a89cb13ac27283348903158c15984808bcf158c2f34781809a0c3c16c476d84d206f2313c627105519563b686551b42206a365c6cb063d1dfe35986ce8efb00fc3bdc09906e61de631d86a50dad18b6394862c8eef07bc0cd84f68ee318fc3b7c7350e1111362f6844c8d171a2c10c46a78d4e1cf639f873c8edb19543f4476b87e204dc07e4769817603f23b3c75d01311ace39a86b28ec703f43b0cd5f0c611d7e04b82c90ebb18ec35286ba8eb71bac39986cc8eb30db405c46ad8d5a1abc39d475783be336237ac69104311aae2b08dac8cb3196437a4699840614e434c4573879610e2226c44d0d5615ca3aac3a70a651136075874f089a15ca3a9c54b096e170234cc55904b61a623a8c52d0b8915ce07585730e9f15841348dac8e970ad427c4747902e209430087e68ae703ac2b986250e8e1d26123823903791d1e0df857f0ac6179c2b9872d87960f7a312c08307c506fe31281be8ae7153420c85c50b9614942bf85730c4a1cb22b9c57301d51cb641284bf0f451c062b0857384d215ca347c5610ae51896380872c8b8f18943474219840608620ecc5630afe178a075c0eb03b21d1c32a879b0e9215fc40b84bf0d56171a3a4c701103d1d1e07586010bea076432a87970fce1fb425f857f053e171a396c7ed0c02207a36fc72f0e59189e313881f0bde2072313c5fb0bea20b22e1c54b0b89076607586df064e0cc420d86ab011e0764313879a83b3023c015801d0c02170c3cb854f0a9616ec0c081d88d570a7c355472b81ee1c766d48730845f082c11746df81d60ec409286de8e0317d42fb87e28dbf023c2e1879b0caa189e36f88168b87170c31346df897e075a2e1c5f50c021fb43cb87e70afe12fc2e146ab8f2e18043cd46998ad6085c348c6590e551956313881d0bfa1f8a313c5fb0c021faa226c29f0f450f062a785c48703189435642a388aa11e20fac6ab01ed063e397865481d703ac0c7881b104a0e0440787e9037e17fc414857f05460ad40fa42a38ace0a8c2f2438181d62094075818f077e1fa40df8da7054713b40fac1f90f6d03ae196802303ea0efc07583d905d503ae10980eb03ea1f1415185450f7a1d1c2fc87c90f9a12dc2bf87528547084c3e283bf00520cc41c98561066600ac1518573046e08e43de87470bf21f243e6857f0a661794273845e8547150c3a342578e361c02109c5610a92099c2b940eb8056084c00e8561054615cc2a281810a8e150c29a818f03ea0074109802901d61ff440a815501ca368c06b8bf881d70e0412b85ff0e9220840aa8da3040603ac06b821b0e9a03d21c0c3270662106c00e821300521f7c3f187e50fd6055420580e51b46035c5fa42a3831e095c10981f50abe1584014801d047215bc34c83d901ca0a8c3ef87e30ea2035c07583810fda11342bf85e7083a0f0436f86270ca203d2226c7df0fc60cc4193841b0fd6102c6134381877e0cc419685cd084610dc61442a3877e00a41988393003a084c0728239046e157c3a780eb05461ff41c0854101ae113429586910faa16146d2881d0be6207a348c54104ae080c2af809301220a2c10c8b7717da1a2431386df078204dc3b6444d84ae080c04982870a661f54226828b0432301c5f6868904ee188e313871d0a350a8e0758239046e095c2af83bf012617e41518691050e188c400880509ce1aa2311c0eb0abe150406b80f50c4619442f38627083a1b7c1e0469181d6157c348838101ae03d41e18d9d0ca1) (ReplayFast.packedGroup 6 0x1be61e5848b05e11b1e37c86c69bdb010c6f64e5d80e6122c1744e5b880a100c72cc46b08e214ca72bc4db1cab1c5c3214e53875e116e18082d48333066422d814c9ca3123c2554e4f86aa19aa726c1eb03da0942725c1f910e139261fa841a9c8f059c0174e45892e070a036c06b00da0942721c341076a0b52720c027030138fe24881c71aca026a71ecd5b014d38ee02480849c7301cc12847698ed2028a71bc0bb01b538d61e383929c4b38940514d718936024c6b84e3380b601ea6b1c443081918660ef81411ac5061613a82770309034e0a0815701a61862718c49b105538be3ae8bee9c5b079c714415382a60372715c137013938a61ab8137014d389e3ae82ca9c4b372c31f4e23893e388624e85329c3f134419a859307ca104a70ec553045d386e05d86fa9c3305ec0bf84730455366e24b81411b35385e04384970f9a18ec3654e15902214cc24f83349c270d0419a4e1187920e4a707c3570f05382e1a08e0a9bff0d5c6ff4e0d805a05fa705c47510091ede0d587cd10121eda704c4030a65381e1a284cb1c0b16ec40883348e4f0e7c3934e038c7e380631987cc9bff04dc051482780ae11d44134dfd85ae0b5419a846b08e20e241ff85329bf709a40dc4df9873e036a6fbc5b10a6537d62db84ca831b18e4318861f0c7a06326f9c341060611d44e44df1807a050404c8def9aca15a26f6c39f059137ae31f8de98c66026a6f3c6310131379602b847505b5378e30986110bd715fc2f5458b8566162c2f54de188aa122a361c4690dd61b0a6efc6050b89377612b82349bb70ed416d4d9d86b236726ecc3690879375e24f849d1bab0ea41d985329ba70fb40804dd18c7602626e7c3cf01e5373602683b500cd372e31980989b9315342e24dc785e60bb26dacdb51b8137161808d4e9b8718f40514dc1817603f26dfc0d700f136f60d081fc9b7715441de4db98b2e12c26dbc4a7082536d632e8bee9b6705040e14d7186ce35c26d8c55108f536b6034802e9b53165c2564da787960ba26d1c1df1ae618fc0524d738cf2022424881df0d2a005c0e1473f83be35cc39f4da1838619fc3654d9d80b635d26cdc1e903853636318809a9b170f9c3654d89829200ba6b7c3ed01fd35b61d685329aa7165c2094d51807602626a6c05505b530ae23784770a652fbe1cf82cc9767151452dc45508f50e061c0851a94a3357c1f68101002a19aa3fcc3ed0fc702ec08047e187e202723e9c05b01451e2e1b182ea82a7054c30a478380b602923b5c3650ebf01bc055474581320004052473f89221ce60ef81c48e6b162c15982808e6704dc37d800d01451cbe24781e709b902a600780a88e53016c318863d01490636052800f0385061e0c6818703f91c9e043875e8e4b021c3c1472386b2363230dc03f0c35027601d809c8e430dac3fc471f86ce1e2a38dc36b0f151bfe1b387e28df7022c3b546a98ac61aa2378c3611b1510fe1ae843e838302340e041c7811a071a242c55d09090b2616082c8839302340e441c5811a07122b4c08d1add0b3616082cc85970b0416545598ab215a22b5c5590ad50f0e2af83c28ba3156c2e841038116040a07dc08b01f50406045810081ff022c07f40fd811603f2053c089014d085e10182168437080c10d40a9811202a2051c0890145026e043809a8d8b08343f046af86ce1f4a334c6af0cd1196e357865a8d4b1cbc36246498e5e1922310c6a50c4119fe352867e8ce71a9433946658d4a1992322c6a50c891a5639a86948c2f1cd430b466d8e6a19b2370c6fb0dc11b7637d86dc8d7f1bec35f46eb8e361bfa36dc7390e3d187639c861c828f1cfc0a340c18e7e0302333c73f0ccd1b6637887448d471bc435146198e52186234bc7330d2d19ae399866a8c2b1ccc30a46c98e661baa28dc7270a351b1e392851a8d8b1c8428d46c38e46146a1c2c6db07091a5e36c8384863f1b1c18f46958d8a0c7a349c6c9063d19ae361831e846b1a5c11a46498d2a08d2323c6930469051e33581468183191c060461d8c92030200cc61d0031185e30b80188c43188400c46198c32006230ac6150031272602682d6919f158c6cd47c38aca3622086c09302191d8e0488d508157024405545e38ac6178a143c20d050d0a1610682848bd7158c2f545e58ac617922f4c5630bd1033e10880ce8457082c11547158aca3532245c56509150536107814c8a5314a43e140eb8bda03aa377c7150ddd027604380bb0ec60272416c47705b520ae1b1833490230fe4408482986c215ca38bc6f10e2d209e19f83af05b520962e784dc903b0da440e4823809a0cfc1d78067861e0b52032c06500ce0942410c48f09b9207e23084b0903b0fd421c470b8e1612aa317c6a50c5d206e01d803d17dd205e674844519c9205619f83af00ae0b52409c3130b3e10420c2c2350a3635b4349417d830a00840be481187ee14ca407c61f0cc51a6e11a86af0d35197e39a865e901b00b4072480b866e0b52404c62b0c671cd4319480782da06ea402c05705ad200e1068d528dcb1b9438a86b6900316242f3431783ba333418b8c5a8fff167c25640978066025a3fecc2f073e34423fdc5cb03ae23923fcc5d903da13ea141c20d05051fde1c385328feb045462a471f8e3e146a3f9ca6d04e22a323f8c02702fd1fbe20787098dc61b3a325c7090e6a))) (q (q (ReplayFast.packedGroup 6 0x1dfc1ba478580860b222acc5390ab11c7e2e3873a8e3731245df8b431a1238ac60946fb96122b9416f8b608d4b00fc3b382c88cb30cbc19486538aca158c27b461b806e165602d807c895f274c4de8a15084e271a253c2c10c35109e05d82de867b257c491828f12210b7e7148d5d0df509ce16f83e2817f0d7c281837e812f025c63d833f191a0cdc64282730882325405f8b9b00de1e3205fc09718f60cfc6468343163602fc5fc8d51066e321413982d1067a327c2208c950c721c5c1a08c9d06460c8421e85cd0e5d0cf604b8c7b067e323419b8c8504e6110464a84470f0a3282139c09718f60cfc6468343163602fc5fc8d510c661b3c31b8d7d0682327419b8c85064609cc208859719423b8c1bb4273812e31ec1a18b1b017e2fe46a886330d9e0cdc642831306ed02fe05f8dc081ff123c1a8866a817f025c63d833f191a043c61a83ed06862c6c0438341193a0cdc64283230b3e026c31b8d7d0822111c2208ca1192a1c7c64f848f0f5d025e76586371afa18d435a86311abe129c642833d163600fc19d8c9d067232344ed89d70e360c4c76e8c35084e03f405f8097059a103c209846308ca165c2ca86a50dee321422583570dd9025e76e8c35094e321419c8c8d067a2c6c38d83131d9618c46af842701fa02fc05e800d01fe0cec64e86350c9a1ad431b8d7d0cb20c5431686390e1e00fc4ed89d7073a204c2058eed18e609cc2578463058e1b6c32980971de302dc5404097810e01ec04b826101e93bb62538c850672323419e8b1b0676327476586311abe18d432686b50c6e35f438d8edd186a196408e8bf89027129c6428339191a0cf458d833b193a3b2c3188d5f0c6a193435a86371afa1c6c76e8c350cb2204c5fc4427894e321419e8b1b0672323419d8c9d1d9618c46af86350c9a1ad431b8d7d0e363b7461a865917f2109c409c8131b830474639442786460c84213857319291966189803f073e2fbc05d8dc11dbe104c23280dd01b6109c2cb859f04b2085c32c844a9dbb1c6c1898ecb0c6e35f42538c850676327419c8c8d021e2fe41cf84130b3e044c6394ecb894e321419e8eec8e37129c642833d163600fc6f384a7190a0ce4646833d1636021c3c38c9507ce0b04335833b1d951bb60588b9a894f3b7438d8c8d0dda325477584a68ddb1bb45fc871b191a0e7c76e83e708823b7c58d83770d9e1acc6f682f51ddf02cc5404edf9aa235fc207471b9dba0b041a28347022a327458d8c35010e3b0c3188edf192a0fc438d4edf868e2c6c76e8ec99d8618cc3678ec89dbb1bb45fc82c106420c541a98b9b00de02bc0558a81015a077417a8b1b0e4e323476f834519393b2677583748e373b2433546ed9de23bbc38d82f51502397c64a844107ce0bcc034832105d60efc1a786ed086602bc0878b9b026e30d238dcedd1dde1b3c778832306f20d4464f834f192a0d4c5cd84470e363282779c59f07da104276ecedd1de3047c6464edd9dba1b3c777c63302363bb67618b1a9dd70bd47744ec787ce0d3c34a4e67811a399a253cec7094d3ba672f8a809dcf1114772ce8106ed3b8e1a78351192a1c7c64f4ee187aa0baa76fc03f013218e431a86330e1e1a1c35a86cf095a07fc164837506f2102c2ff834f06a232346508c950d5e327a76ecec706e53b6e0ef8c6e9db31fe406e828f08253b5e2cf84129dab0fb46e04ed38dca104a768c77906ed3ace33c81c08efb12440e344a7864a0c8c1938321094e32347598339068e31ec642877d16353b3e01f8e80894f129c63d83370686321458d83731d9b37a436744a78582129c61a810f17f21c9c6f68b1b0d6a0cf436883731909129e160808b07da3b343678373190a0cf419d8b1b193a00fc76186310c6a18dc33586b51afa0b2c25384109d9b0fb404582c10c661a547618b1b06923b2e64e8ec9892231ba763c2c1064611042238c9519420dd436786cd0c661acc6f68bf9021e1c7c61a8c9f01160fb4761866b1636123c1a48c9c9d8b1dfc1644ec3807e02626dbc2c1007e0e7c04c86310c6a18dc33586b51afa36dc1664ec18612021226ac21302f51336266832509a93afe2748ebd8336122a75dc0e701ed160e2c0858306693ae623f847b1c8701541808e429d6f006c01381829d6b07840e24eb3867e0cd2758c5f3057f0a9c15f4eaf854a0afa756c0d701e93aae18a86d106e93aa61a983751d1e0292753c49b09a13a962bf85e69d470cec1bf47db87ce1f6a73bc089026e0fc473b80a29d430fd474fc36706693a7640885ad08353a6e01e80989d3311041b84e978cd61c1c2564e95865e133a6b6c3a70762388a1ddc3bb1ad9370e6e186289d2735f42064e2189aa133c2c08e209d23370c3664e8f8c8a1b5a339c6730e2118be31786d68c3b185c30e86469d1b175c21d4e8b8b6e106a744c6c5021905660a081589d0f0da421c4e85806612ac741cd5901313a063bc80989cff0fb434a4e7d83fa029c73dc63d0d0139e60078e609cef19143654e698aa639a235dc2cb0d721aec338862f02b2003c03e4e7588c2164c26942838b0a0a0a739c4611a9d39c61ff83fd1cb139be0228467059939b6248866a9cd70f3c1754e6982ea08a2733c4910d29116e1da845a8fd30d8c3f44e6583ce029a731c1df1cc312440e14e5f80d20c243784d7586b235d22acc25b0ab1) (ReplayFast.packedGroup 6 0x38262028e089f9327343b089e28ecf1d9c1664fc5824a3f127e3c2c90eff1dfc1bc4fc5823a272c4f187eb1385272e1048205040e00fc16080870132359431c8631092e187c30a89cb038201647e1c1dd0ec535961028207007e359404c4fc186463efe19784d29f7b0bcc3784fbb8d9e3d227dccd7d0fb51b5e33f86d69f6f0f242994fb5843a05f22a9c3210656134a114c55304513ece28e852b08fd272e50987eb13953ec62dc8ea4904b0d544124f5785963d563bf8e98937727a44dd46ad8be61ab273bc3571ced36d60218db48033021c00c474586a61d1271ec1e91c7938ae0348ec097df0fc471546f986c21be23d7c0870f5d1c9e1f68f568633005c18c45378a6e15aa34bc2c10e4d030610480c0828f081c0a342c385861a5a1c2c2c307091eee0218bee8afb012c7aa42a7854e1eea155c2ab0af938d61fe8e3488b7015422d470b8e160b2a7d7c369056a02aa794c0511e510b6e1a182da9f5b15143804f9f865613424f4cf9f13d13ea67d483749f4f125c7d34fab87f620aa6b2cd65038d3ea63bf82ca9eb318e424b8f589f4f081410381c69f3f00fc7cf8d650131374e1f384328ec33b0c3b08209040a374a3a5c74b09ed00661048207040600ec00c80dc9f4b115438a4fa38412080c01d80dc9c770c2471d47eb807e08241018d51073e1faa717c03f1c5e35427d0c44706ed3e7e102820703be07023f5c7eb0c6918861a982c101120824103805b05ea00e41ba86210dad3e7628284d08033193c00c4f9b87f239627ccc3e71dbd1ba6374863b1aa13e5e0f38d869f2b01a404242df83ce0b7a7c9c36106693e46366863d0d9e19e40ef8f8f9cf23d4a33dc66f0cf52026404807e9d330d3c74c4f8d879620727c5c1cf09a53e2618983729f0f07840ac81fd0cde1a12790c06f1e5d3abe23082d29bb701546ed4e5387ce104a6f2c40f069e35f47904dbf86823792033c04d00cd362619f8e528fb306ac02d80370c3201f207acded01e918ae02883af1e5118a61e583dc8c3318a431e862b0cf218623bbc3e71c9d056e6df815a89eb01cc6c442cf859e11e41a283bc89df13bc27a83348d5b15dc3568eb084bf0ccc19680910eee07ca0fac0e704be07d475746ad8d5a168a3e7c2b50bd11eee2f987b98aee17423d5c2b109f50a6604982991b311e9e14480930f7609fc15887ab0f4e0a443dc47bb8f761f3a3b2c1370ec91eee3dd82910fb13e166c18d5f038a070418e8013020138f61ac8e3d1b353d961ac8f649cdf3a3c714475d807e02643ae8e6e9f070ad47524f8183420bcc042457d8afa17427bfc05f00c219226b3cd6701ed3df6133822a81d303a47be46a18d4218da7bec0e7017a0c4c05146758e7a19d27bdc01101493de62ed843c9eef0fb41388f57101e3ad2301c2bb0b36180a7bac04b043a06d40bd425d83fa09740ff4f73828215a27b8c3f506ba10f27b7c1ab040103f62238f4e817b02f407380fc9edb01bc0174f6b879e12241284ef99ea618f477c4f0b86ae3c2a7b4ce7b03f93d9e0ef81fc852b0aec14a4eb5892e3ad22d4c5a90a65034e04680d29e9b01bc36a8f4d0e2e0c7426c4da786c2369a7b2cf6501493c961e58f2494a3022c138849714a11c2638484108fe3006c3f84f658c861c5c26e4f63804e364c1764f618bf213727afc4db1ebb19fc38c430786b60c1c7adc06905d936161a9805b06ea18bc03e466383ce0c6e6c2809a852b166c14a43198632005418d8f5704e2198c7acc61f038d3d5e1388100844f09941134f55836605240bd4f5383be02927a8c47308da14ca7a7ced11aa13d361b286d50d9a1c5c3648431077e02ac17881dd0906137a7a5c3cb01560bc421d81dd0906173426f4f4988820d3c1bb42d186ea0b441bc4f4786a20d3c6864e9586463a527a2c04d05b13d0e0c5844f09093d061b5806f090e0bb2402c35106ed1df619b88048e83123c24a86c28cc31d042e8431f81161244138831f0d26198430f810100261df279fc0470686019a79ec49106ee192c2554f3b80720bd41644f3986720dfa79bc2c90dca103279ac51f07793cce3e182d285ff0cdc17f82d49e6310446e8cdd10dd13cbe18086f09e5b01bc3784f2b8b721332745c3451d153ab612c8eac9c7301c471c4f2986860b52126c24d03793c9e3998630915f09c44574f2587ea0d8421b4eff85ea016c1a986310c6a18f431680a5014601f477f80e7055a06241308dae85b7014416d4021805a0084072480d80a620340c14f2385e6129a790c6d306e53c7e037836505d53c7617a8aca9e370c041694f1985ea0dca720c01b1c813c5e1a883748d231a4410d4f15867e0b6a789c05301ca3c4601681809e1f013416d4f0d86a60dca785c1370fa53c2619f82d29e0f16ec2d98d489e0b30ac02b82da9b87016c6e1807c9e07021c1a9866b092230f46668e2b180d3b2e05d803b1d960402780cf0111a614f44524f018a8214ec45548a391462314455828b116d228e78088af051e228a780c28d0522228277fc2f5007201ea77ec35301493bee4c682f513f53be636683749def1b341bb47339abe18f41ab87329deb18cc776c6cf06e93b8e27f8ea69b9738a416f863f000a372a76ec0ef005d3b2e3308637013137062b2856309f9248e58d846716d11bee58486fb01762bea488c73d0de5204e1a980a68f1b)) (q (ReplayFast.packedGroup 6 0xd6c7fe418984e2071a051c26100b61e0c05181891b5d272e4e58ab9088a2b020e3c313062a04060808013038d403601f8dd1201508c6223859b0461402e2cd87daa0130d445ef4e45892e3912803c7cd007e3bfa802c35b0ae536be07382ad1b5d400e2cd84148eff1dfc16550018b7e0d142694e3b80d238ea722c03f1c893ffe105820f02f53ce61ad83051e713ff6182837e9ff7101c19a4ff9860a0bb27fbc34f13750dc622283709d073a0c2584fb99f7218da7fac3570cd53f9e03482ee932326444c682509fb30f9c2064f8f863a10327c2c5610ac618427b5c35301e53a0e01f8e829daf0d8c309860f0ae2176471c82eb1ed60bb2762c3d90c2539161ac8de783d206360c6809898bb38240864a03813218e4318861f0c7a3e3a40ecec506e9202636287350c1d1d561388f851bcd10b61d88754870b156c2ae84d88703298c1cf8abe86e70d4407942978356202474d420584e23e120e2c1930ed904ce62e8381007e026410280af02662acc31c861f0ce201bc0488c1f0ed6077465d84911c8a07140e18c85027e014c01780c518a609c408e8ce482670e0401f8c5d013218e409982050e2e123c38784ad0b261dac0ee84d70a120a5c6908355104a137469685cd0c1d0a5e1e58297103a1a5c68c4133840a34ac62e8381040a0d943b581dd197639b40994185873e0f9c76b41339a4200fc04c86390c3e12440e281c3028a050c0098a03140e0344343870f0c7618c416084ab095a07fc12e8465051a33940898c530fc20dcc1f8842d026606141cd83849f1b165c1b740d587e23b2a03dc0d500f51f8660f8d210fc2314a78ece831ca13c1e31c871718a112560a5802e87df12541f7866a98bb08146944317891e021c04c86390c6218cc38b80ff0d9e3172102c381040a0bd4179803f010e0b1416080af00de0d9417686f109063c1c04c86390c6218cc38b86cf062e3c722e8c5d11222112278ecacd15860d4424780ff18bb3174402431786ca0bcc03782eb0de20bb44ef8ac31df60d3c1bb8445159e1dac27984e9062e1842783c0af1e3933ae1a88ff098bb107c26c431787920f3c1b2806f07ae15c42b682ed094212243908250840b0e04783803f013218cc36783790d4a0dd43e3840b069e0d341898f170c72187c343831700de3e3469a8125023e04540558ceb040a31740ee8ecb1fab0a340ff4f8d9f1a34ea18bc34f069a01bc7368d31024a045405583171fb13c1e1c08fd5007e3c1a7eac36500de26ec1a78fe71a7d3c1e04c86330d9e3f522d4cf070b5135161a78d44870302b41c04db587da36d27f9c2711d690e061c08b4e9fe3123c26d4fef8dce12c2372cded0dca3fba288c08b092214427f7c3ed1fdb0e7c2074381815a0e027f5c5670ac610ea7f4c59f09613f860f08497028236821c0c38105ea3f827f2c6950e2539b60378fe693530234736438180de3f945b4838106a22dac1a789a90d9e0de45ac844716c23f8c5b649a9862a1dbc3598b591bda1ffc57d811d16710e067f08fe516d20e041ba86cf05822d641f38e6716590e0601c83750d9e1acc16584631e7614fc36a87170d0e19e43b786cd05823fa45b58f4b13520e027a5c3651e953fa65b0836b1fcf0f2c21d82f109e602aa7f2cb691fce0d3c7f24fe79fca0dd436682c1165a12441b9811516110e061c08b2a9fcb3e345b0474189261d027f1c5d7079610ea7f0c0af14691bf62b083e08cd319a437e4e158b3e38527eec3ab1fb916362c682849fbf122417843819f4e0e027eec0c71c693f6e0a5845e9fb30d3c6744293811a0a4a7ebcc5109060bb27eacf171a8d3f260458fc89fa701bc1e582f09fa3167c7e7c48f09593f362ee85909f9707840ff4579805a060a06ac0d50c290e06247808d03c23ad433584ad03fe097426e8579051a0e0c1c08eb09f930fb407f4fc58e0e001c7e1cd831cc13eae064802e9f3f082c10781809eb31f240fe4eab8416083c291853108f2060274bc1b503660942385c4911b6519f633e804508ce1ad4755870a9d030fb418f4c51892e3142727c02d02f507b60f6876a93bf0d944ef4e478e1e35aa722c0390356119c0ac4e15891e3a5a3b1c1ed0ec51f7e24887de9c1b032408647df9aca1f7c6d9437381160dca6b2c467095531460f084da868f0d1c7d540638122018c02587be959305e47234a13803e38324f4c20b041e060a4f1c323065e13424efc5650ace01bc17849d5807e09c47ac809893a30fb41f38a70939b0d441a78d34939711042238ac8938732341cf8bf8937700fc079ce8106e901ae03583cd018603ca3f5c56505e11d860a08e448e6f0d1470a46a38de22b0a2d0c34509960cbc20d451786423e7a288c34f06e70fc4335429785e63cb2149c3e7092e393a119c3ed07ce3142118c411082a0c4c1638372840b0d4461840fb93763f1401f80990c62357c3b08209040a03ec6b2831d022a04044e840fb807e026410486311abe18e43518761081227a41198517046214441028203094a277c14b82930576168439b8667022a273408080fb07e204f23b0c03f0582021c1038209013218c430a80590c72187c10289e30ec21fac7e4856903823f0c4ea47eb8fd6270c08789ca9387043c4e149e3807e0b04043820704120264318861500b218e430f820513c615a40e08fc314251a8604c86a10525) (ReplayFast.packedGroup 6 0x18f436786b300f631ec17a80390592296c20489c30dda3254056810f17363c2c61a407b80f6296e0918c8c80f7276436786e30dda32541f3844114b60c047944035806a01ea52dc395081d27663768c950fa2276465089ef888a0dda4eece591a9d276663982f518f6025c22d8bf905e61bb464a8a5b1636276464e89dd193e0d8c4f782f518f6025c17983af1b120b4c00d82eb05da115423d856d04e527763768c95012e123c7a48c8d075e0b4c230872493b331cc17a8c7b05e6025c4ee89d91db632341d785b708363e6c1694edb8dda3d2464a4a5b98e60bd463d82f30dda325431589ef9e92323222bc04d13920b542a8845708f51bb64f78b1b0dda32743e880b5015a32145cd8ee3016a321437682f31dd631ec7948d4f0766296c6d34c6f88aa37524f7c9ef150231bc764c0af173531be04d86ed193a3bec6428ec918f627bc54080971db640d417989c908c218e43878d6b18dd3b263e88ec89df727bc7784a0383be280a4f7c6ed012a01d477d8c7b13de3bfe09980b89df727bc03a80951e4202e24f7c7cd0c6218f43e880b11736016c77d46ed93de1bb481f89ef93de3ba6197882893df27bc63d830106c2025c4ee89d91e5e37f600d80231bf931ce3e8837493df321477480d1012e0d844f783350122023c5cd8b1b007e31cc4eb89db1cbe3bfc54049ef858227bc61a808b18e618cc36786350d6a18ec3e889d713b60f941fa86cb191a397c54080391e323cec17a8447073a0e5c1658ca10e823f8c64f4ee9990a31cc31a86b5012e0d84821833507ea270c79d8ee8a087023c0488e5f017127be4f78b9b18de043c5fc87d1012e044458d803b03be06342468eb2a07f31bc63986310c7a1f4405b9031150127be0588c8513de045464649ef98e618cc367809713de35c464f4eb38802024c7c94c7398e6026c58d4c7398e602cc08d8a81006a2fe2639cc73191a02640918b1a98e731cc04c8b1a98e704840888c3501662a040568b9b00b61f446398c6f03be3d4c138903f0c7e004c759503f9ea635743935037816a2c6a7fbc68703fd3eae318863d1b393bee7a98c6e9df311841ca809705e60b1c1698c7a9dc70dd47c88c6e9b6716e477147d19df62c6c04b8db317360d4c6428359193e3be405f8ca1069a0dfc05b8501150232743e885970b3232340928c729df736cc5cd8353016a321277ccdb317360d4c1828c849dc302c46424db3816232141a6834f06a232547368c9e93df3c5c7a482f31e5a325210dc25901ae086a22fc49d08bd19fe1ec8ee080cb012c0bf82651d2e01947d54665868a16dc77140ef871e03bc06741018cca19fc08049d3807a3daa4e0c39509d521de037836505d907ee1218237037a21da0f8c1fb03e227ea4dacf170d9e03cc33c89b3800e15a24cec20d04220432257c243046e06f443b89ac83e312bc0fd85310a4607c44ce847f0486090411b824500a63bec4c88f6d1fed26761218237133a083e0de820e933b2764022811b1df626b40798f6b01320c5431c861f133a07743b589bc933b36cc4e98970841f083c1058053030121de107820b009e073c0bd41f1895e07ec43b81f1015a3bec4ce896d13323c5c36786b31bda048c4c1499d933a270477c89ee933b3c5c36786cd0d6618f46ce89b51bda048c4dc41f183e240dc4d98967133a40f617a8f171d1e367281bd03705ea3fda81bc99912e239144b441f1848609040f8876a90ef12bc43b902505ea26b40568ff793d626f477cc3531d43016c77c4877807e409417a8ff71ed626f41b1887693a706ac6c348779cda2852257c4af009202bc4de8877138e397c7508a15073e2fbc4e94ea1942a2fbc7cc89d393a60454507487989360d147504877816626b2257c4af015e26f2257c0b3095e043c08e89ad007e27ac4f889d303be1d52257c0a113d636b40ef8e5f012612ba0fdca1b206e40fc82180a106da02e44f58243014208dc81e814f036e09040f7902500b60d4c106820b03be06ac7a9886910f221dc32181d10d0e27c414581faa07b27641218237037a40f2821d0372086276470580832079410e1218237029e06e4820c0690b6b0c0c2da503f937a40dc7b6c20f042202447b6503d841e082c23a8180a05f090c11b820f205d40e60ef89eaa06f40dc0269024a06f40dc02a89c6a06f286c81b9038a0770854435503980a226b233bc67703f940de18080570062026431c8671068240dc16989d908c206ac0ac89eaa06f006c1ca83af206e3e6450750378de228527ccc4411f3140d675480011ed540ce0d581589cf739ec0fd503180b63d4a3efc1df0fbd19f617a867ca05f082c0de817a91f70a4414688faa05b0c742094047811e011a3dfc08f00a21efa023c0471b5940ae02682d4a05301446c45027868a38c2812c243048208dc1228990a04700ec3bd4dad841e08446d649d5807e02644ea86310026357c39350219ab2394207fc00b002203fa80fc0571b11116622c848aa03b3f243664ddb88ea0d046ed4d6d9c021b3a2d0c5b7068a16846b684ca9f370fdc7cd4f5f809a1efa3b0c4971ebe1d825f8c03d00762fc280dc64b1ca140662e68436a02f125c596501595f60e7c5ac501386a20d3c5b247518a421d42808c56707bd403e08681130501271671789c49ffb0fd44144daf87da104a560c0690612021438083e284c3)))) (q (q (q (ReplayFast.packedGroup 6 0x1c361f38db90b2e110c749870c8dbb079c6de468d88c23c722e3c9b3013116962d785328aef02247fa420384060a946b485148a77102c2f885768a2b14f414882168437086c3a68eac886f0ffc21b43a5853a0f0214dc5491ef903c60788edc85070a6c141438b8716038408280ce843314ec10c868d0b8e1b7439d83a50a2a16924c8c58703b213424c6c3511f411f561ca89d88eb70d4c1a88ae88e53123c1ac86ca8a0f07a401e818c808f011c4d244af872a1e021bec3e708823cc2188c243046e06f4755430786d21f52122c7290f99072e7df80b1060e3efc5118243048208dc122902106fa141451089bd1322286c0f383591b3a016c188863f0c863d34319876f0d0e07fc3e689ad0eb6013c23089eb1ffe12c439f81cb051a27c21becfbf06fa26f4810898d2042016c5118a210a0e406c7a689eb1c1612bc72289faa04302dc7df43079f7e288c12182370a520c1c0de501b83ce0d641884ffb85ea36127cfc04b1f3d3f8e15d81fe9f7f288c50281f1094a1422511cfbf14363f8c5118243046e06f47fd898d140a02b44de805b06a6406c7a690390621406e3ad89eb08c21dc66b587711ea53fee05a8a229fc702cc5114f9b894a3e72511cf9b137a288c4d689eb140a077c0f883530922280c003800103863f7e6ad8efc944702dc28185011446286a7b4c1df12e1288e81289ad0f9a18e43878f69095a288c6d48599141e04944f84f9b9f363efe25285011f3b07c45024f9b943602c40578237048606f4099820d041626344d689eb13f600cc248836f0b263db402b80551e9a075403d89c710d6085415089f09ed312444f54f4d9b4240923adc04f1f3d10ce1a7844506ee1d6c2194f1986a6280a77dc9b703be2782325c64b06ed0ab615680e703ed227617a889c9dc717bc4ab4c358b1235e24ddc04b137522761a98c34913322741638898937706cc77147b9881634f22a9c5531dde3efc21e45d185ea26ea0c8c327032115de2bb8429055e174239ec429055e1ee235fceef101d0aae39e82aa85f31afc17c4ef98692132a778c00f193d3bbe19083230879205e40b8cf09dd701cc1b18fde9dc705240bf4de786b2123c6f34609946a0bd45a741958ac2158c3044191832a0642770c3e70882275a251c4a306693b6e2cb87da9c4f00e471387cc9d930d4c7c883768323064401745878b0e178a751c50504c137f61b08f2f060237f403984591b4d3a461da83e29cf70b041494e6d88863b7a732c5011d4538ce19d8f9c9af702441b58d7a9c07408404d4dd1806e01e26e1c07b1b6f06ac55d4d97995e09c462449378a3a365a487c90f051624da22ec52f0a56101a0a6c14d0a5e14ac22e8ffa9b230d6c19a4d8f99e231941388cd882ab055403d41b7848e08e40db46f5826e077c37a4d6f826e370a339c1590ce635aa6aec49b06ce384a46bc34100cd235670d8d5d1e152166200882890a3406c402480f86ba0dfa3e8c08707ce0d5c6db46f59ade203c0e0468b8aa20ef42978d8e8bd7082c1328250856b0ad42f54279855209e215fc2550d160afa217c5390dea1562211c42311aa214c21788de88471f44428842310b11f46212842911ad1e0e3e88d910f0624fa6d0c1ab00f53606233807a8fa317343e847678bee1d9a650c3611cd90d1e04983468e5f0d64397414b88da052a10dc54104352fc601f8bf0941707c450541538082054a64fc08d1b4132761aa8f4c992b0c2c40a4c8d91ea1f3c4ab4c7b86a6016c7488f1898e7123c1aa84da88bf00dc0d5807c8297052c243845e8c3706ac30d4c3586ea18bc7194bf98602382a3a5c74b03dd2e6e27b874b10012c6e19584ca814701540514a8185e61a5a52dc3591cc9276e27487c2929f253449885f3129d275e1cf8ede938736046a847d19b221f443c1c5f70f051f462f7893c8f0717f44b247678bde17d449b4731918223942f988e68d7f1afc39846ed807e1d9a188cf690149025e0ef8e7b1ea501ee03d8c85012e40da051c30b1ba1025e58d8c7b007e026403d8c8506b601ec6428ef10c62028c31e86390e1e0c4458d8c7b007e270c6468a5b173601ec64286ed192a1f4404b878306fe079c64f8c350a0202fc64e8ca1088612c477c8c72814701ec64289d71386323458d8c7b0c6a1f4431889db007e1a5c316863d14b62e6c05b80a286232c6c63d803f1386323452d8b9b00f632143e889d713b60bcc34b8bf90c6218d431e862d0622028e540805b00fa028c7194bf996363b0c63d4b1b80f632141858b1b17f201ec64280551ba30ed44054c738dda32544e18c8d07ce30d46e8840c9637296c5cd8b1b1502270c646807b190a1bb464a80971aa218c431b863d1afa367464f80bf186a1f6c6504c3580f6321404b835f017e0dfc65085010b2e32724e1ca5b17361bb464a8b1b1502270c58d8e0315012c6e03d80b71909270e78589c294b73b8403dc07b14b6270e08a8c3480f7296c61a810f00f62a044e180b31635270e5fc86ed192a323422087d1012e3e64811839513860bcc8158c7a94b701ec54086ed192a025c52d8b1b1d923234639804d061e373416a8bf9072a3e62639c6ed192a296c58d807b150231cc63d4ec980f62a044118c7b14b62c6c3768c9518e73b0c31887331d91296e03d8eee93b3118416d407b93b21b3c319807b0f9a2c6a03dc9d90d9a) (ReplayFast.packedGroup 6 0x10042d381fb00a6013c00e8475096a130c2c98461135a2d644d88afb16863d441cf896d07ce2d846b48604880325bc17981fb00a6013c01884750b2610044d68b5913622bec5a18b6d073e260c4578b60880325bc1798475009e014c0fd8a27138e007425a84c30b2611842538d0113fa304c68a8d51080218dc1b28d7d066a160c3ed8f5107fa3422513c96f05e607ec029804b0062007423a84b50986131425b859308c22aec5548a5f159e0b2c1cf86b7130635f45618e1f06ba1812200c47513f600c42c98bbf013218dc7d58d7d1a261f6c2008d0893370bcc2538d0093070f9c2218f3692ef007425a84c312ed0dc61a78370919f30942218c1c8c0b118423a804f009625bc179860500360d841e588cf05e125de6b4835d0b063d424b7c1fb00a6013c23a84c3096e11844b7897692fb0e7c1f3896c92ef25dc4be8b4e92ef25dc4bec35b06fd25de68c8c1f1c5e33da4b7c1fb00a6012c0278031003611d423086f10b2625bc4b98d0116b20bd4253497392e62bec5a18b61073e1eec17a84411d2525ce4b9837d1a1125ce17a8e2f05963d54614496f957628d45548e2f14bd100620084b5096e233c1b384f68dd31ba4209496d9da61eea1c9c01b003e0f241c9832905d5233e2b288af803a12d42618361066a160c2a5c3fd1ea114a61ff8f5087b710b471a41fb915e07ec2d6846d096a130c2a584b7094a233c2b2896d05ca0d8c29483da92db007419a837f1f3a20421edc42d07b5233e0fd85ad0036129417682ef06b6159c1e48f9d1ea122be0fd85ad0b6e11b42b086ab046e3d4421683c907b91bce2b083da8c0b12940f8897c89e335b478b420d91c6239c2fa88d883f7130c25a801d009e012c0fd83fb066a0d941bd80b883f7007c23084c508ea012c0fd84f10b7e366410644f18b5a11b42a5856107b23d4440884ef87ae0e4a106c5bf098a12dc2db820d19e210d647188c10c022362106c20d1b1e22ca106c2bb118107ee17985b70b7e083408a81fb12e6266c4b8896f057622ba200c01d08ea12d4261846108020bcc21a824109e213bc2db83fb1056233a277c04b09dd13c6029804f09e20904179857f009600742f388cf10f213be27781fb12ed13be029804b009e07ec4b3896d1c5e260a21ac4010afe158c029804f003a006c23684b50986152c7a8843509de20ac194840309e22004408876300a60bcc02584750c0a289c5238a57154e29ac3798a8a944f2efc6848c1311aa3122302c0530096013c018801d096a130c26284b708c2129c30282cb0d621adc31e8d7d1c3e0e7c5138ad515f23c2c5764605809e2d62278c5b90b6e04ba277c56300a6013c00f8d92886b158c61a8f928803158c029804f003e11b42a584b7080213bc2dc85b70c0a10d46f1858b048213c221ac4ef0986129405f8f9d098610042bf856308da12d42a584b7086913be200857f0ac611b425a84c30a9612dc2f38241086b13bc7a84401803a006c25a84c308020d9c19a843505d5100625a84c3003a15fc2b1804b009e006c20088cf04823ebc7a88d6901713a7e30286ab0472233a200c5db0b6e16e42bf8053009e007c0978401201d13be2b18053009e007c2778d9383b2162c2dc85b709e3317409744ef80a6012c027801d1cca364c2dc85b709de13c47f7833489df3a7c2778fef880604ba74fc4f906d602e26c9c57f0036364c3b180b89ccb0d7c7324d939d4a00742b185e5186a3a7a0fdc07503f626b471389fa92fb25f44d28e2713e9271e50789c7135a1a5c4fd4d5d9aba0d0416b49499b2637840c0494586ae0f9c6d149419e52353c1ca84611fde104a496c76f0dc6111c2cb8f8f1b51106620c8dc8908716142e445498802376210cc92d0a92241c42182590a8e250406b854312920a444a2840b0bfe086277acef50135157e71c82f0878b157c1e2406d80da02aa07bc25901ed1c7638e8eba8e5701d40dd456b8e5615aa815c565033609427dfc4f7033613ea495c34108ea133a48ec92b128e0a3448e42d586820b5272bc597088e3efa6adcd9d03ce0d6472b4a038a0211ea0e1c1df1406001e24880070002070c6ad8f528de7077c21342ab85561bca812c04d101523ae19c841a857f035c15f45ef8bde23aa37ec5670df9192e223864b1b7139be7378f48a04318e474d4fff839a13327fac3531dc93efe3e38ee49f1312441b74f7d92a625542fe89329e9b0c242438f5a9da33b4474d4f3189ce1832773c34f1dcd3c7638988249ce318f4247866b002235d26b0c1df1b0d25762b3856505d1256e04c8d611ae924e64ad895d0bfa24e2474c26907c1231625a84c3066917be47488c50bde230a474c5f70be623a2475c8ed118e17f44754d5d9ce23572217c25b085d358e1f385971ac53c1e1a98f9106e91aee17a80390d753b762a7822a9db302ec1f6839f1bda1ac435b8d5f0c9e35f476c4eaf8b9e209426f831d090610c41df8fe69d570cdc1694e938d6e1ad46be86d11f121032728c3e70aed379622083e71bc91c461ca8eae8c77394438387110c7a18ec6ba8001013136f62208f4e8daf1b5c78b478d86a60bd43c6465d8ff219743dd4d778a66033462e4d6986ba0ff419a4a238616382a510c6e30fb527c61ab81e70b9e137a4ecc33b1aed26ce039848905d91d8628084fa8e9b07843b0473b9e0e026233bc6771ee5)) (q (ReplayFast.packedGroup 6 0x2ebc5c08a51174135a61b385831ab518be31783789ab70d9c3298d79066930d633b8cc4982b19e47b98b2880fb123403e4c11811639fa57ccf6103fd2bb63668f488d27077c0814661a03a3c5a0e0c4451fc61f241bb410384e20fc409b8e290c7e197c33c81c102050fce24b81e701123fcc30f8d830cf2190c34986810e26296c6ba8e2907e607fc12e84dd026a3dfc15d866095ab0fc43f145698d9e1b3433c863d0ad2003c6ba4a818e661b3218cc59b088e1c247864013892e07847bb83ed0632004c64f41c180260702513c58f050927f618c8e8080fb164c77c4035806e1b3c36686d10d6618b416582c900fa054401a49fb8882408a4fac2bb0401271e1a78d6e936707a47ef8d9a9337148420349838b4e37da33bc1e1035619da15ac4f30569082624b81e11fca2092103c20704121852116c55504ca08b24bbc82317791fde09b83571c491fa604984050fd115462a887f692e70e547a2496f891e356a114c26502e208a2457c54507663d1244ec3951d551eb619b830b017d1d8679886128e7b0c1478f44018522100238fc0b516851bce2b386f28b4700e444e453d832613e2200c53d08021c7c2d146fb83ce39ba35cc56120211a462bf85431bbd14e629c86908d6b079c0f08ba2849b08f4126469184b61a442ac46b186923e2a344c30f1d2119be2f8873c8ccf0d8c7a6465d86b63fe2186c30d2049193e1b189b280cb082c03246099f0a3b5a302c06f1e95034e33780d28bab02347f0456580763e321f7c35507dd0b3e2a882ce8a6f30546008c111d922dd228ac0e7043512d62a683bc8947098c29b445783e227d2200c2550a290fee6898caf03d22efa1edc2370a461a3a19fc5650496093c2b187ac8657077c66042cd9f560262159c0431db109d61b4809102e70ffc251416382c605cc01742179d922ca20fbc32508ad050e19f83af1e3502f604983fb204d00a605e8b6108ea2d0c160846108022bec0a18b590f761ac40148b2d05262dac1cf86b71afa085c35a86d107ce07340fb833b169e1104207421787ce164c2dc840d08862db20fbcea70a023d245a74143824a00a205ec41d00520a2423a8b4308022bec02182c1135e26ac0a78461165a02341598b09017604945ac839f0f7619746da83ed0d621adc13a896d1abe193c06d80dd017a096429e82170d12199c0fb813d00c2050c30a42b3822600a62008afb136211d45a189ad08e6118459c802916b21eec35883db1612024c159852d093e10141958735165a12d45b08e7b059a2dac26387e8896b3bbc759432b88c211d45a1840115f62ce40148b5907b62c241598405093e024c3dd86b71afa0e7c25a8b610c0a16442ea8b6d06562d3c19d835d066918162c988c50b4e10541ae8b6d088e2d3a25acb2d08c211d45a1840115f62ce40148b5907b62c241598405093e1eec35b8d7d0d6239ec80582cd16d62db426285d30b210ace23084751686100457d8b3900522d641ed8b09136226b47a884031362118423a8b4308022bec59c802916b20f6c5848211135a11b42398c5d167200a45ac84751686100457d839f08c21eec35b8d7d08e611b435c861f07b62c244d8821105662d3c1958b6d165a09b41408735056212d45b5849b09fe0d8c27d44b588c2100457d8475168600a45ac87bb0d72187c75a42b3965a26c44d6900f18ba0ac4159826d096a3ad45b544b589360d7c3b043db8c121972195c44720050b363dd86b71afa0e7c1f3900b081e25b45b684410b2638cc5a74029822a00a42d68b39161218242008afb136211b423989ad10220d1423a8b4308c20b343588d5f0fc60fc47fe8b60859b010c1668395083500a659c8b090c1210044d8846d08e626b4408834508ea11847a88b2d050a00a430283db0656126c25a8b6b0162106c0f0838708721bea302c9b108da11cc4d68811068a13141d3841a87b71e546c84029935a26c457d88110c0a1ac46af87e307e22d841a2842d07b60f1c7248029087621e474f83de8c1309c459646059686010c16682cb072a0bcc3048e8b07262b02200c4751686100451a803908c218144578b6d0a0a13fc5a7860916d60d447d448af880228d4029811f0c0a047423a8b43007211842f688af072a25cc4b782ca92e712ec23a8b4305e6182428083e306b63d8c26acfad09a925be08f8b590802181451a811d021e2c241f68b390b361ac435b863d1afa1044223896f169d22be51a8039059a1adc6be88ae92df02c42808ae50eff36745b5460588ea2d0c08f8b5908021dfc30248af96b22ce42cd810f1b5e2c223bfc6d30c11181623a8b430c0a2db42008a35007211843698b4f088e1dfa369c33b04c118163028b61080228d408f8b5908ea2d0c23086d3169e1bbe19d8ea28da700e417a8f568c0b26c44d68fdd1ea2169c2ea860e8803397c05780b715ca2d84200811f16b110065a78e3b00d20c2408781b3161204dc20082ef05d60d8c6f0440188820d5c1df8dd30dde1b4c1bb437b9cf62cb2108c211019a3d420fdc96f03f611d423088af133622bc4b7805308ea11841bd8f2318250dee457896f00a6012c027803108ea164c230860512ee2a04554897319ee0dec4fd801d096a130c19a84010b4e16e40fd8053009e3fbc7a849779e4627f2302c8af12de0bcc0fd8053009e11d42308605138e38bc4fe8976915f) (ReplayFast.packedGroup 6 0x1b3c220834f006e36840dd845f00fe003c005801100ba3b1c1648b430602221a164c9af13561acc33682c905960e741cb8451165a12640ab851b0cb63ab238dc1a519422d8230ec3bf0861165679783010036008c6ae41ad81b228d20d2c0d90171054609b844118f500d617a82c1006e016c04484411d3231ec36786d1006a04e409d86b30c5a3cec1658595072e06b40d281510c39036605780d88c830c243c5455186123d6a219c7c91e91036605980d8881b0d4c5b9414d829a101c1c68eea81b3036472f840d017a047c10a8b4e881b01a4184878b0792199c72f80d9081a10cc50280e9023a2d3c68c8d2d1a42307c1f3844313ad10ce06c855119ed103603483090f160f2433380d90aa2339467b8a0501d22d3c72f826f9a3234b48068d2084630e7c4b642159796348462981370fc1036606c8215094a07c403485511cbe0c24333811f0f160f240748ae517e22f9c7738bda81b308540928215017a154403a86411cbe047c1188bf104de03ec03d8ec30c7218c431a86330d0e18f46af864d0d9e260c2068ce9142e316c06c8c28881b0d4c4f7426f989235bc1f8871a84632c245b68d5716c1085625281f100d2154410a823104de397c18486670f160f24074840d023a2f545ed8ee116ed10365dd8b93177a2f1474d834f0ef23e82137c215094a07c4034826f1cbe0c24333878b077e0f24074840d138631646988d3d026e0fc421949c39cbe01ec4e18e9a8d433c9c761440d894a07c4184866700d21e2c1e480e91cbe00fc08786a100f610341cf8f9912e6350a1beceeb04a109be10a84a503e201a42a8826e846308542a8823106fa359c5ea84a503e201a472f83090cce1e2c1e480e9176a2f6c8068be69acf154410a8231177e0df625281f100d20df472f83090cce1e2c1e480e91ace3b0c3188c590e6634c26b3ce5f00f63b0c4e1c63112e6260e63287331a850df625281f100d209be18486670f160f240748d0100f625cc68a4231842a12940f8806904de08c472f83090cce1e2c1e480e917aa00fc5da8bdb17ce166c1be4231807e12940f880691cbe0c24333810f0f160f2407482310d4334f47408d30846300fc03d80990c6e18cc6be86cf081a38bc1cf8f9919d208c46a1440d92e630ca137c215094a07c403485511cbe0c24333810f0f160f24074826f17762ebc5de8b75178a11041f3859b138509be5f88d01013218cc3678ff51e92111c6874215894a07c403485511cbe0c24333878b077e0f24074821515ca2d645848b6d16c20fb409b8432842b397c0878b4315ca0d4c5ac8b6d16c22bec22383e7073e3e8436786d50d9a1b8c34386c9165a103421881df0be607fa074c36312ba13fc4c1860881b30aec10a80bb04021a8406c81a9034609bc0748d669aaf0d4c22287331ded1546411830300d21bc46ab834100ce0c0c034878b0fca11ac238836312ba193c3d8804d093641046fd81b9047a08dc72d85511d7204bc2d78f930ec219545aa8c2517a2349c5f78c569aaf0d043f2846b08e2019c1ca83630606257432780690f161ec4026849b094a07c472d85511cbe3ae433f83cf0b6a068409785af0ec23e4c32a8d3d0ec211847d98d5719363e645fe4d579d36355c318800f028218f46208bad1bfe334a7c9c36309363e4a7d9c76106c6126c3f78b670caa3e4e7aa882a8fdf11041f387ef1e913e3e026830f07520b52787c1df052b09c414a469f8d9e1b8c7864295852a081434f4555868208bc2aa84711e1d3e2e01188789eff07347da4f6189920f062c183c09d13133474a8e889a9b0e1c1de4bf3807a00ec5f943bb87e20eea332c08f017119060e98664877709c476543a39a9a160c1dd407983563d4c30c80790c810e6e1cd83a30db5356e0b98d5a80f3034c03c4e3588862d52417ce351ea5201e0578bca8e9717fc209447f81ae20ba226cfb308990536203814d072200ba226c45d080e148423f40eb889a03ac4038ea6818b031c062840689f31d2c27c499b8b06266c2e24e5b8126396c19a4f55829a00bc7a6c391019d3d2e6d08ab28a97368451a42759af609d42a54ea396a23a8c5aa4f3783862a3a6bfcd7f0f5d3cc613d8590895f026c31b8d7d0c721c3c25787ae8b8f18cc33c85c69e5716fc7ff4f23839a400278dc1cd1d4510de6ea85dd086d3c46048887916c136461a284ff1b21104608e84110b3633b2786c4411fb112be2578fe89ddb007c7884daf893e36ba24cc3eb09310b4e72c82d29da71b3c33c8ed29daf3dcc5954ed39ee62b6275ac3410fc93ace570882315b93a8e27f8f2a9d3f02ec06e4e93834227d2748c36d1af13a2e7638fba95db021c3bb8aec98cf18cc33c85c718cd1ebe2cf902d0f5d3a062228ff49cff17fc1004973807a111c7fa492d807a3fd2325c44706ee1b3c325892d08c225ca739c0a1017139263b78d9e8f0b32d43c28a989c6b190c0ef8ff68f0b1e343c24d039a062f5a719c0cd02191c261f384410e123d22712c59f07ce25025cfcf73173d387e0578b869beb399c7764a8195023a626efccaf00f61f645df4db59cce32ba3ffc59f1f1e1ffa0b9c36702e536be1ff83349b273c1c6624d038266340a6c8c49b1be935e60998be28b430bcc73941958b6e06542d04d6f9586208c684462f8c5e117a6b6ca4d10462efa257c461095d126624c869494a3))) (q (q (ReplayFast.packedGroup 6 0x52c11b84f31fa63a943e487cb84de33923e4c66d0f6e3df422282948f6f319466c8acf1a2a2db401c8754841f090c10747798cda3392137cb4f04de33da38dc8fb122a0a2c493466d8cda33a211bc6130ba637da107c237041d1aee3b68e410cfd0a566748c5b1a8634c414a8ccc875b0eb471d469f8d3e1a946848de51a011a7e5b08de516b10eb60af8169005e0c9c267425f83da02e2095c3630936194c0a583411b7e04ac26583ad0bee097c27d453d849a06f40cb853c8cdb184c67884451ef917de2a68daa8bc333cc67a859b088623722a3cb551a3e30947178cfc8a37346471788ce89f32d2c71a8b4c8757031c1d580e4894f0eac7a84451898607ec2e18583005605ea035c06b153d0e8e4ab89530bee24ca1a3c347094e343c6838c19069e27ea1a3cb6716922d7c51d80391ead03a607484450882341c2538b5e81d303a45ab84a719fd0b2645388dd052222f2074c447185a2d9c7178d0e80d70bd4670405d80ba048c03540d998a609c45d18c0311aa32e2035c05d024201aa03fc07f187101ae02e806b140a0b243368ce501b203a468c8bcb1976314c7878d2c81b319b4164806b19ca34845e58cbb0d26314a035c07b00ba01ac096805d011e126c035834701b2114405688790745114602e806b025a114222fc3d305e1114624d836300ba12940f8806b0592023c1a48e31068e0cfc1fb83f909f20bcc17a845108be146c4ee8ce10d2632ba27cc05d011e0d24718849b00d60d1c06c84a503e20b245138363067e00dc0dd83f707f221e42f081ab09f2377c72c8d910a8d178602e806b006e0b240d580d90376126c1a3808f069238c443c8a270d7611846c884f90a8f151c5d48c3d138e33322a3c1ab0fb22f6c5c38be7088a09c443f44f9976a1f64653444d8b7a134a140c58f050101ae03d805d024201aa18cc39f180d0b8e34f8e98806b054401a40e989fe0b8a035c44d07960364074806b00ba0d2454f808f1c620ff40b983e506c612940f8849b067e2aec746831905e6369c31483e1090e151c2994319949a0c64567406b889a3c8406c80e9089a2a7c55d84a503e2017404783491c620ff40b989df01b20d8c7e984870a6612240f68d711e5a0f2c179806b155229cc1598a5e80d70edc03582510ade0f7a226c0d901d219b416483a3953e055e5268ac314e61a4c549414d8e6a1eac14040e9859203a41b184a503e2126c19f85950cda0b2438d814d09fe368401b83a305ea36145da8b77170e3b645ea414d893601741a4808f1c620b240748173094a07c41718363067e0ff41e58da11dd6053427c8461090e3be42998dc902ad0dc62f0843a85c70d8c24d8653011e0d2471883fd02e6175c27b84870a6616c430585451df1055e2a183de829b1aec1d140e981b201741b880e909fe05341a4866d0592023c1b18e311336117424d833f144e06ec25281f106023ca46a783b31baa12ec11785891b420b8c0ab8445114633a20abc15711050b8e4518cf0829b390c1b840e980ba0d2433682c906e20144721849b094a07c40478e3108ba0d8c6e28471029a01cc27c82e31e520e24203858909f607740f782390b0603a4347878303332f9c6198d43084e31920a6c363029a162418084f71f7e1e2c0cc80f11ea90dc616480d9089a13fc1b8444d8cda017404783491c62113404f8e948e37046c02e414d86c60532336c11100b90dc61d182f5006e0dc417a8037035636145f38bb5088e0aec3e543a3977e34546708caf06a6016c1cec2bb105d0dc66db8d8517a90b26056805d80ba01ea14bce091c6106965e587331a4101fe5d187331971017602e807f169d055e44585f3111901fe06c807f017104ae1a083a3099501fe02e806f01b23d2c1b180ab03ba361a02ec07b01b201fc51a805d017a01fc06c81a5025600f40ab412b80ba0494048836302560bcc4ae805d094a07c41a2849b1e82381443b81d3093213420d2c0d90256017403f82f315863e2c351412b81b204ac05c4157813218c4526873314e504ae02e80d900fe024443c82c9158501fe1b1829700ba12940f8807f05e60bd44ae8b43028636241d7847108d600741c9873680ff036405c805d052e01fc4ef83451af60fe41fb84a503e20e745a1407f834a0a5c02e8da1069e00dc35d84611b222db42228371103a18bc36786d50da2003c33686870c5a055c100807f01ae0aec57d812b167106960d282971e22017214bc0d9052e02e228dc3f707f20e74624445f87ee0fe41ce8bbe88a30d8c1a2849b066a21e41fc83f708a10a5e1b1809100ba12940f883450936277c14b845f05e63d0443b82f51af60fdc1fc80370f9a18e433884991c0e118472c9033195d1266274876a88bf0d3c01b80f2852f01744ef809110f20d146bd83f907ee368414b84a503e21146684839d9cb2050a14bc09110f20bd401b8e9b052e1edc31c8e270d4a003c343867108c2055c6c880d71a8630a40958201057633a202ec07b01b239cc02e42c9869e00f4079405d81b201741648bd50ed607746db8d868593069402e839d0592036401e8441069e12940f88e9b0c661dec36782f31f423d0478f81ad159d0e7606c82c919422b0a164c05d0ed607746d08d86835b0f24074405d96b203640d281ad0e36110402e82f310ee1dac6d081bb09d2222202ec71b035a036474c86d10c5a) (ReplayFast.packedGroup 6 0x13da0f5c91f12660a2c486410d86c6126c32980c9004a04bc032805d01721d7c03781ed03d61b14086824d0bd6041c744801f0af1041e049849b0992041c0b5410d80ba3e6c1b1849b0ca6024c0a5810d0a9e3d845098c5c821b01747cd83630936194c0a5817d1dda132462e810d1ae215342a18b9b04e60f7a064c025025e024c032805d029613fc7c285b10b4e0b2402580690982020c6d680c88983052c1b1849b1f3e3824299814d1c650b2627f8f85025e01740a580b903da20247cd8d76819b3d64066406b80d633920b1c69f19c903361bc8ce4819306b43c540c3871a0e241ef4065804a0d8c02e814f018601d46f98069067a033427f812f015e05740418f5b0f1613a427380c90aa601940b183d504c50a4647e8861125e145441f426384b6071440b8835114e214c28a88d0838b0b240e2884f117614ec463425b915620e4469851510ad071614888ad109a14ec45240658126012c0af8065005e041415b4163852a205c1f183950bde058c0e282911062230c42788bf0946098c38e41c590ae23b42148d4282c722543ec826e820f041c415410b81de00ba064c09303960d8c034833d098205ac718810b01920adc74b415d80d201740258ec0819b030c034805d009637cc012849b0996133419383230f82058c057812f09ee071409780cd019204141b18069067a01d40a78eed01063a5c7ad878b0dfe05741ea856b04b6205a2b5c94b121a219428a884484b71c6c49888631082145447f415d84e60ef429a815d1efa166c40b871b12790576678871b02ba218c42088ff04b6039c2b544f786c613d40868735029a13ec13e81ee82c70174061804b00d2126c26587c106460d8c19e8025025e184c307829b0bb21cd42e9900f1c1a058a112c7350f5609fa0e2c1691d81058e74b8eec818701745fc80b9018613fc0e5805d13be01bc012814b06c6071414d812f015613a4276887705e20bcc1e78e4d044238240b18d7a838b02e406184ff039601744ef806f004a052c1b1812f015613a4276887705e204ac17983d70792155c29987e902c713042f787ca8187017405c89df00de0244012814b06c6126c26584cd06460d04061820b0536058c0e2812f0156032408280cd1c9a088429985910d7613cc43b82f30f961f247be41c58536184a061c4cd0936132c1a080b900de0244012805d06c6030c09780ab044a05ac0e2810509ee1e0c2798fd30b36217410787b704dd166e7be88170bf6057227bc12f19e213dc27985490bf913de43b82f30f9508961b1806f01561d8c24d84cb06460094097899d068201740a784a51dda043480787350a5a147427b8549077a08943478253107a253c3f585410b36211c4b285f91279211e423851510cd217640b89548b37216c2cd829112661edc68c485b902e24cc3568956907b33c42fec5fd0f951fae48a885d1212245c29d890c8f9730cc68a8b6d0d2e34f23b3c83d10be1454494438b871624122fec26f075b345417a8ace8717241c42d89030a762402112c26b1b9e40aa061c49b09960c8c02e80b900de00941b18721025e02ac3098809038a3bb40864025804a13fc061805d043e089402980df01c62b040a4433f91ba236c2fe88bc8293072c1b180b900de277c0a4432b86c6139c2a840c38f96030c124805d00a60eb408780af00d2009427f836301063d6c27484e7056e09b45138d99050a10f428e870115820e541c5832b030604fc3b34295867e0a523b3c5ef0ecd1f866938c5717a2330437a8d1e865705ac0df8cf10f4e1f641958bd08fb31d5c5f087ef17b11f2e71d83ac818701741d6849b041a00940e58e3b1d2e030c0348dce8d770ffc7e643ad8f9601740128363017201bc05584e9075a0d8c05c806f0156071427684e903ba13fc087805d097e1aec6df8fd308be1f2419f47cb80ba009472086bb1e251f263e587b7888a111c698476797ce31946c78cd91a7a1bd46a146bb86c602e405584e902550eb6095880c867f24e43b389590be624d219ec5670fd50a561648cf0841b0d8c4ef833e804b0174012849b00d2014c1d6802500d21aec041878b067a0e1c02e83d501c2126c1b187b70ec6043c32982410296397c0d683b70a66177c27d81dd052a1f243a3816b04191f266328be71b962db219ec02500d21aec04187b70ec6043c12080690f1601746f9814b06c6126c72f81ad07c61c043a7851d029a1f243ec820f04de0cf43f082c7121224c4148894c8fc334242228d148fb333946748cf1176a355c62147c9923a33946748cf1088a250a1d6c0df07591ede02e83630936194c0128069094a1aec0d981b501061e2c1e78f9d04a11aee71d80248a73228429c88b4841f083c4878920841f083c148828f1231083e47c828d11f905764898961051e2492012c25f00ba083c1b1849b0ca6009410f80df1c720d8c24d8653017205263db80aa804b017410783630936014c0a480250eda1aec789402580ba014c107810f04fe0094070815c829308ec0a4853d030108de0388dce82bb01741b1849b0ca602e4048806f015600bc09584f30f92057411b47c980de09ac3dbcdcf1c99117e3db8cf0846f184411b88a911660a2c4604237841a33c2095c06f08be21da012c05d00a6043c107812b01ca0094063849b06c602e405583df046e09cc27b423783ba0d8c24d865300ba)) (q (ReplayFast.packedGroup 6 0x1d2412681bd032e064c27e40c9804201740e6805309fe12e40be80c91d6e00941a48363017202ac274887702560bcc1a4834100ba07341508481022609b425285ef021a032c7518c57184a035469340cb93960534367863301961f3401c8b48829b0b441ba834f185a34dc34b8b66821b01740e6825305421204144814f094a03c2065c6330cbe02645af8b0d0ff22bfa029c05d00420734266805302f2059c10e820b08c20d8c24d8653004a0d041a48327021a05342e985d91ea238e401780cb071e0df20a6c49b004201740e6834906820094266846100a608740b38179021a082c0a5821302260d8c329825f064e38e42f3802f0a5a03bc16783de821b183c109806480a7017401081cd099a11841b1849b004a0d041a48f9b00a61d2429e82a104d20194309848080cb182c0a6405380ba00840e6801f099a11cc191814b0542014c0328ec50c1e184c2778da480cb0d04029802100ba00941a481cd0542120417984cd08c21cc40864053804201740e681130542014c6aa860e80a7008402e81cd02260a841a48025099a0d8c24d8341090213ec158806500a505363c1810880cb36ec296828680a707341508481099a11840a7805300c904164ab89550be624ca029c73100a503c6780825b11be1ab445e4065871604343b389430bfe251a023ce391cd60942012c11d0043008405980210692023c718805d093612940328f9d041a011c1fe8024808f019407884b709fe017424d8021039e0d240478e310222289c239811b041a12947ce8105008e0a6c34783d7114608e467488010845011e02e8e31144e11d40618dbb1ea20f7c2c482e1079e011c0a6410580ca03c425b84ff00ba00840e78349011e38c40888a27023611d4082829b114601ac40b88ca820b193c03280f1096e13fc02e849b0042073c1a4808f1c620444513811b015a11cc1b18157045608f411c804703de200408284fc82af228c6788817067d03c602e849b0042073c1a4808f1c6204440568363094a046c03284751f3a11cc10684d10b063d441c4838d0b26052c6ad846107ca0f7c34880f102ae05762118c1d1a2e08c467a41578846055c6148d311a122f6c3c687ba81e3108c67440e589da1daa032c0210692023c718805d039e0d8c24d86b1099e160c27f80651b920324088872d1335031e034830907c61e2c1c38dba808f2b247a68e30804b05cc7a84021818e0084034805d00960094239847508c2052c184878b079236ec02381ad1581011e25281f1008e115c4e289fe819b0d8c034833d009602143c5816101e23a5a063c0c70042017401281711c75031e010805d00960094239814b029e126c252815d018e13fc25c84b7019a058c07288a30e6a289c142882b0aea06fc3c981658f2e10043d241639f5a38ea072c32b052a397c40b40c782ba034402e802506c6053c08780c701ca130c22885c31f5a16142c187471b1e14e2072c36300420174025802508e6126c11288a300d2397c560867f0ef1031e01080af00ba05742be836300d20cf40258025094a031c2d380e51ea209040f88dad1df607bc3c840e580960eaa063c02102ba0d8c034833d00ba012c0128ea70c1e184c3e085d31ea2031c33f80e482bb008402e815d004903361b18069067a024c6d680cc82bb05b471d402180ba0094239814b093600840e584b902ba0834066812e82bb009401084b7097212ec27f81cb00ba0d8c05c810f00de277c0558d7b04ea289c27484ed10ee0bc41eb83cf1c9a087c0a6c8a3102e0a52086c3470a8d04262a383ad068d041617383e080a70eb42a34021821a0d8c24d865300ba0094239847508c2052c05c809100de02ac0108f9b025e3824462805305362b24309810504221aec2c884f310ee0bcc3bc81090a8e3df42f0851b09f104260748f7d068d014e01280b901220d8c02e814b0936194c0108f9b08e604bc70488c5019a07b4086814f00a6228c39a814d10123bbc29682cf04c5014e01280b901220d8c02e814b0936194c0108f9b08e604bc70488c5019a07b403780ab021a11d42528ce500d6014c39a814d10123bbc296810902c60b3c34787eb10ba094c2a0885a80a711cc704849b18ba3834108801f1c9a1aec134866c804302e40378091004a017401080df1591008624d836300ba02e40878225021a014c8178091004a03144518020818b017402983630936194c239814b098623146b48583018a129c072402199ca126c1b1805d0172043c112810d00a640bc0f68653004a057401080e502f6031c29e82691ea21aec336415d80ba009423a806b09360d8c0878225021a014c8178653072a129c35d8162821b01740a5802508e60d8c24d8653094a11d47ce84c7019a089409784c502ee05d40b2814f0172024403780ab1af609d401781dd018a03842c4860f021a083c22f82bb129e24fc431853b1279043640b856a803f007c727410999e2205c42e8ee312a50336049829681931db477583d70c9d019625f84bd078205f2016c91b11fe0a3c49e4025804a0d8c02e849b00ca04bc04980c9005a12fc25e8d711056160c08483a5083217140be8dbf0a860684312836301721d7c0ee84e910ee0bcc066810704de1edc3e541079162229c14588bc819b205c066402d804a04bc049806500ba126c086804b00d202bc0ae8107036a3a5476e8183005a) (ReplayFast.packedGroup 6 0x11cc01087830ef2014c451822b047e388c1e483df072a0174459842304e2317a02ecc0d19821e145d64021804233c440b805c8107057405c817701d206cc0b1801d009637cc03480831eb61c5422c852f0a3e132c193816b158203841de417782ba05c60b380b882df0a0413f8093066905a60b3816301d21c04184851f0e2a3d6a0b3c04b02da38aa0b2c5e90bc608e428e868e804b0094705416386422c6a0aec01d0a2e133423680b901d21c542a84157978a343c6838a81189901960908125039a13342368517003a0194123848b02ae15443a44065839a1334239846d08ea118428b801d0bd2055c38a8701023a1544032415781d202e20a6c3c71d0d052e1948b9a82933684566413f8ac617da086c30f115d04261aa8eae81e30d3c18b40eb811239c206fc5951bf9034e02080d281ab095410140c781121ca205ec42d07c5018e06f812e80bb237c45e85f311b900b615d802c804b0f646df40218426228a00ec0211cbe0072010c05d003a012c01080bd094a0094120824303e2018c6d68a01139e26dc77d81ef0ec900961b1801d00d20cf401080250b7601740a585ad0b6e012c2168ac0804b007401284ff00570c2430440258056009402e801d004202f41a2849b018e134c265833100d2012c1b183091c56047c7ad864f0f16106c0da816909ce13a406683d50c4e0adc678826d0f4e03ac06a809a81d7023c0488b3303be2baa06ac0910c62357c3ab8be1171a2b545be40c780ba11cc015801d0042052c1b184a500d20cf4025814f1c562b0433f865502e205b421687930aea0592015c05d003a0d8c034833d00420d1424d814b1c0a20ac1fc83f71ea2134c05e80e902d6020c3c5811f01dd0076010834500ba007406382390482092406a81cf017a126c01585210b76132c08f80cf0291031e2528f9d0042007402e80d5017a126c0e780c7068a0d8c01585bb0762132c08f80eb1c7202e4055814909d203bc2af40eb8ade08842ab402b80ba031c1a2814b0055035602e80210936031c1a2814b06c6133c26981cb1c0a024433240c78496035200ec05d08e600841a2814b0936129400e81cf1f3a0834015c8111af602e200ec025018e0084125805d029611cc1208811204e00ac00e8239023e1d2470c40c7818e03561b1849b049e277c0f78dc0818f00842528f9d00ba11cc1a2814b102235ec09180b8804b0494010c0251cbe01740a58021004a0d8c03480c7022603ac08e804b015e07344f48f1b1be60c241f18f5b0f160e541c380d5077a139c11185bd03060a8409f826d0bde1f843ec819881d7009402e80eb036a012c1b18069015e00840e680c713d226ec78d8df300ea0a240a784a504261aac065867f03060a8418480cd0a6a04fc089826d09020ac4078810904b604343f0814d071622e410c8833057e23220a6c8990f721f62086ccb51a0e313468786f51789042612d85ff0be2231a078c29101e220d40fa885281e30a4415e80f081d7017401280e9809638aa066c069067a0c2402340c780ba00840e680cd1b66009423980e90d1e37cc08e80c681d3012c0da8e2a819b01740128021019a012c03487c109860c8c1b1833d09360c2432780470f160f247a885df1e610336012805d0472012c03487c1064e0c2406640d58936194c26685bd0b490096012805d004207340a5849b01aa03a426784d3039616f42d780eb041a14ca075c36307a20ff421c40e9804a126c7cd820d00ba03a4072c3fd0a5103561a480250646035407280b881d30d8c2b940e581ca376206ac05d004203a47cd80250f8a0c8c0e6814b06c613342de85af01aa14ca074c05d1f3600943e2832306c63bbc2ee8f5101ab0f4421c40c986c6193c062c95d008d030e55387cd1681009601280c900ba00840e68db30936031426985bd0b5e032c06180d4818b017401081cd004a36cc06480c508c211d4090811d0211035624d882b1af61992064c05d004207340a5849b012638c41068403080a3e6c7048f510899031602e8021039a00946d9849b018a134c2de85af0196032471880c38186101a064c01d005606fc0bf87491d49031602e8021039a00946d983630936118423a814d01aa164c2d781fb096e40bc32980eb1ea238c41c8838d07120f94086806f03da2b247d880c5039a053c09080c901d2057206ac02500ba00840e68db31d4e03547188473021a03942f782130d1e0a8411c858f050d053602e8021039a00941b182f312ba05342d781fb096e40bc7a880eb1c620e341c482f307b90536012805d0042073475382f301da043609080b881db0d8c037887709d202aa06ac01d0056135432a40c992a2252c4868865108a03b410d4025804200942dc83490192097c75240cb84261c040be40c9804200941b1849b00ba3e6c26181cd0192032c14e817c81930094261805d004207341b1849b097a3dfc2dc874f0b7a194c2d7814b06923e6c2998341094a0f2447483df05e60e5421a869f1d461a9467e4053875a34b2012c0530192008402e821d044612e40e58025039a052c1b180d50ac613b4273810d02de1d240de855f032204ae08980ee821b158c1b187f1033e0bc41e783c904a2177c29940d580ba00840e680530192126c1b181cb043a032c25c8a1306920522064c49b06c6014c0e5805d097200840e6817d09fe0a8424080c90197))))) (q (q (q (ReplayFast.packedGroup 6 0x2ab2010c021006a17b4500801f190600746928045169a02cc5588677197101160108035003a34945e48cf51c8a32e201ac021006a01142e786b50bda00740908ce50576017647887cf127d011601a80210bda00745068cfb003e321c00e8bcf06ae011467282bb01662adc65f805b0356025a022c045003a2f3c1ab82c1024e02cc6118ab700b601e465f4035804200d42e7835500ba019403e80d881c30e6c06e40d98d6a014c5d1407d804200d402e806506aa173c0f3807d164e014e24b80531ee5032e1f385d5174501f60f383550b9e03ec74d8f970c7218c40d481a30d0e1c5c31e81ff13e2137452d82b90aba114c24281391bb901962f68065136e007c5ca406580ca2c547228c6880cb007c4d28e4513c1017601a83550b9e00842f684a508ae2ee400f805d18ed00d601085ed003a283467d8bcf16a6007c01f8c871d3618c431e803500ca339465f81df0eaa1fd2032c01d197e077c714811918a900d600e8cfb1d3618c431e8d1d00ca0f9c4eb8c23197e077c714810f18a900860108123006a00842f684a503e2007c00e807d01962f4c5cc83511f421b3c33c8168819700742f684a503e2007c010803500fa032c059835101b23e8478b82f51571036636786cd0cf218f46ce8a7f1ee62a42065c35119fe31e47d086cf0cf23dcc656407d9a1a326469a8bdf088e0d4c1bb86d1016618b456382f50c3500d60108123006a173c22280210bda12940f8801f003a059c03e85cf069e11141bb86cf0daa19e434386d901960aec3018fcb1749032e5cf8b9080fb0d240e8899112ad00d60108123004217b425281f1003e00745f28445143e0d3c06580e106ee1b54343807d006a0aec0e081df040206ac0598a96806b339c4f9803501662a8203ec34f088a0ddc36786b30dc60b040448127016603645318abf07021eec7458f0d08c201f2070c34f1a0a3d24366863d01662ab402d8f531965032e0448c7f19220b047a48e8b0d9e123437186b30196402c63a40cb8692074409384cf17f611843dd402181962d842f684a503e2007c01080cb003a35040708b991d3618e430f81699ee62e9a070c3510bda00740f380e11d363b4431c86871fc607fc40b85ff0b7e07cc47b40e182d231e2065c0210bda12940f8801f003a11141a780cb01c205c47688ed306ed05c6222834f1da2079c0e08157824a2ce2070c01d0bda12940f8801f01960d3c222815715ae02e40f383770daa1b3438b86c901c1055e1a7844506ee1b3c2e38b8f069e11141bb86cd0c7a1b3c31981e70e89032e1a784450196055c222892d16d5032e58f8c7f173a00fc7fa40218bda12940f8801f003a0084065816306a205c40bb8ae302f32f4c2238ed082ef05dc5ab898d0d9e19e476b41779c8a25cc661417196322e640b4ce4518d9058e64c8b651a6a25cc5ef40cb888a0d3c2f684a503e2007c01080cb02c605a476882c115c20f9c2ea8ad882d300842f684a503e2007c06581678b9e0d3c22281e706ee1b5436686870e2e18f436489f1104a296c6ba855d08a60c7409d813900c210c424287030e0a1b841e1851904ba1a6a0b1c5ed094a07c400f802101960b040b18ad7172e2bb424b8b8e82c717b425281f1003e0084065834f088a079c1bb86d50d9a1c5c31e88251aea125c0008e81161d0386184810881970d3c222801d019603840abced115d1038600e8b6b008a3a0206cc44505ea016c31740cb869e111458f8093807e3b92010c5ed094a07c400f801d00423d1c1bb86cf0c66024c5a08e9b18f1024e010801d0bda12940f8801f01263d1c1bb86cf0c661b5438b80cb003a0fec41284971d362c92065cc671625024e5a38bc31a0a25cc63f4083803a34aa02ecca9092e07a46cd80539eba1372027c4471dc9007e00f805d024604840e7804f1b7e24ac2c08dc8809f0174090809319e2007c08883491b3200740ec81f3056e048c3a8811b039e02cc027808f096a014c35c808307be0f8c07782dd046e13d42c18251074a09ac0d080cb1a3e33f462b82b31849032e0ab81eb139600e46c280bd97c211045ec408380a6164c14d874f01061144230834d017a347c67e8d2712fa309205ec15711b23ea401c89ca81270174090801f02223664091811b039e02cc459809319ca03643f940938f6e236202ec01f00ba16ec2df85ad068a032c05c804b061238ac56086fd0e9e105c1d385331ea2388471183e11fb60b9419a80930532363c3eb405d819602e400f80e1023a02f400e81f31bb60174087830907c636641ca87d91b1e23ba070c01f017203843a880bd1be612d418483e281c3007c05c80bd0b7a37cc18480e08197032c00e801f02bb0764074c3a301d218042fc896281d30e8c49f85f5127503861f18d4d07c1032e00f80b9017b012c3a78e2a8107150c06540659a3a110c6924021888e111467f401f8042048c00f80e100ca33c40108345017201a4041816702c6132c19e849f093a0c2405e4083868a13344f184d108da11cc24f808281c3008400f8345003a1e0c4c8858702e2132a00fc01d0042007c0b480b8803f0d1428b84cd13c6134423684730666127c00f4083823e045420d858d085a228c11f822a803f158410987010e6e007c2168e1080bb34bc5e88cc116aa391467e402180ca007404183490166073c4c884d10222046c266858d08ea) (q (ReplayFast.packedGroup 6 0x8464dc81c313c906460e186631991011e18786fd00d2199c3c580c90792176410881d7040500de0c1817b008e086410f8a3b164206ac01b819116be050c23086731665064651d8b2103563d2436a8687032207f210fc219008e060c0bd834f043e2a1c74d8ed10c72272c387814308c235ac54c421f869e00cc77284410376368469e8873024a076a10cc04716da060c023817b00ae0d3c6c482191396087676683768433015c6c4834f00663b942208d3c83f72f640e18cca819f075c46c404782f6060c02380ce83373a6c6a88bf4819f0c0406783af028602e443b80f197660f8a067c301019e01541da83e305b22ecc43b80b8819f066c0dd80cf1b8621cc07881da833706ec2a5888908822d62078c1bb019e370c3c480b9141e21dc241819b157600cc0788d3a83373e140fd40cf869e11047a78ed11112368452940478172015c18089df06ca01bc7b68877019e011c1da84eb0f8602aa067c8771e3e033c1e78f6d06ca277c3af819b043215c43b6829b1c9a252210cc613056a1842067cf1f079e0f2410c8113019d086678f83c910ee3db403789df012213d424a82110915083e0ef8cbc83d715c427d83c9027e0f8a0c1c1831a51011e1b1830108b60ed4327832507c61c842b88046837f3d9c65e419f837e2aca0c1c1830246067a0e0c3e7092225140088576833f060c0cf817a837f34645e581c11975067e0908ce50602389468c4183969e083c0cf8183024a05ec0f5811f037d07ae1d787cd0c721c3c02b8f1508c207aa0dfca5919ca04540df8a6c842316ac30441b386ae06ca0c1c17b041e067c6968d1915662d3c3e686371afa18c431e86390e2e1c3c5048a0506020664672818303ba383c5e58877090631cc69581fb8c123c7c7a083c90b55067e107817b0602067c3158d4f1e5236c422a887715662f2c02d8d19015a07ea0cfc20f1e9606ec0cf420f82f602cc5a780af041b2f2c1ab820b838632ea0dec1bd169508260ea879e8407215421488e683530c3c0d48688837b06f456f41b383662d2a0fdcbcb128a32ea0f5cd6b1975070602d8944837f0fc43f98eca836706cc5e341bd928a2c9a0d9c1c3196d06b61ab81c28353013403382d906422ecc3d841a3845a02120cbc1d5119905f61d0862282f734fc0cb817d02f634820cbc1971a7d067e0ea8872832f05f46908197158602b45ed835300b6333478385a10ee106667f487af08c227020cbc1971a4205f46a18b6115861f3431c870f02ee0c040378365199a35ac6cf84610b2613ac33f8612832f05f45b08ac300f636846c3819183ba060e3b580b882fb02cc690817d1a7d05fe6b08cce82fb2d84057817682f73424561813305ea2f6c7838ccc82ef2f6c1a981c3199905c60d08e2a82d32d040998ae282cf079c67540c7891e079c1ac863b0cc635d43978a5b04ba136c0c58f4300be0abc6ee408383e623d2032c61f0d0e124402281df1faa1ce202eca5b0c8a031a029c5c91b2a20b2022c4911b3e077c7e2836e806b007c01085ed003a011404185cf006a0764413882303763d2c4494035803a17b40328021068200d42f185890fd9011600e801f0106173c1aa8065088617b400e8021068201142f6801d00a6339415d805d196d014e0e680528107007c041403592ca17fc49f401f803a17b422284a503e201942e78035003a02b4059801f037605a2084c74f0b6900d600e844500ca173c2f6803503b20084084882302e1042600e8021088a00d42f681d900ca173c25281f102e202bc00f8593069e059c08441718bda03a4012874f02d305244444035888a007401a40658bda019201ac5ed0069059e1bb86cf0c6602646a8803d1c862fea01ac035020904263848b5c818707842e387dc812f00e417a8fa881271b5436687170d92042203cc119012501964ab81d9006b05947be402d97ca1ccc6314021805a348401a8115006a00b4010801d012e01e406180af19d201940568b07165628cc7f982f50dad030e0568b4080f302b48098b4116ca01e4595803905ea19dc7d48b1908c23caa04bc02d004200740618ce90576025c76186390d0e07fc08cc1dd0ed5030e0928034812f3d1c6868cad136a171c037836505e61c4c7eb4035805a00d46904079815e28ca032c0ad16c900d60168021015a2d8401080ad005a007401a803f00ca01e41a88ee5088e330a03cc01d19a1019601f80990c7218cc34387170d9e35041a8849703c22be440240359a1a33fc4c686cf0c6602bc061402d805a045403c402d812e0b0401a8065004200b40568b03164e022c1f88118805b025c1608079006a01941aa85cf0bda007401f816719ca0aec02e801d0bda0d1467280450576021c61c83f1013218c4335848d127e17a42c581d9047200b473484ca80bb078402e4167824a01e2029ccb719020784029407980f2019401a8021015a2d2c59e83e705822c9c09cc08d023101e601a80650042173c2f6801d00de0d9405581dd0f9e01e465b844312ad01e624b807882330d5410440d98b8e1c4a04bccf700cb00842f6801d00ca1f3c3b5409386ca01bc22283550b9e1b543668c9d0e2e1b24241882505e20c7430e407d892e078403cc5c71e39019601a84450b9e255a022c99111cd00d60418021003a0d3c2228035088a0d3c04980ad16d500d60568b4706ee1b3c31987cd015e) (ReplayFast.packedGroup 6 0x740578b6b16c22d6457284410105080e5b58b6116b22b9437d8b0881f7002406784a503e2007403a80fb0812047c0ca8115015e118410183950dda026c31c86310c661a1c31e86cf0416201411a897713f227dc623844903ce35d452d81310dee07fc12e8061054a192211ac09b0c62357c6098d6d1c363122105cbc31a1a305c5f78c4a840716dc1a283090dfa106c1f1832906620fdc2b68f5b08aa1cda07dc009019e02bc00480fb1a1206a468040fb861201a400e803f0406082c1a880fb1d862f6c6988c290c6218d40f386631c5e0e7c31e864d014a0684006808501ba012c0aa40fb81f600fc1a880991dca18e431884410d0e1c5c31e8a1117aa35d452d81e700c2017c09d842904ba137c26e823508a6095c242420b9a8234ec7708c30840738ec08781a1005b00b4101866317b5080e01f835101323b9431884410c7a31647168bd4805b00fc04c8631005a3502067c0cf169d07d605d82de819f33dc0678125022a3394057803f013218e430f8631003a07d403f8e451fe62e0a0facbcf18aa1ccc69240cf834a044c057803f019d069667281a5015e00746958d1901f601d401f80990c6e35f4318863d0582021c6908a07183e2f2c1f783e70eee1a5c7f6839f1aea296c24982fb0826003421286bd0b3a0b0c31141a5807e02bc08780cf813218c40d28c52806f01a4320402b9d321b3c3b782e3072a207c16d40038922000c04c4009806e00ac68880090246033a0bdc2f3090621da067c009024a00dc0158b43041600dc01581f502f60d3c0eb80cf0f42026c318820310aa22cc21089a91b2e328a101c1d70e6a080c06740c78d0e1c5c31e80c6846f3b24592422f82e207f2116ce971f2901761f8813700b907d601b802b19ed05463998d8c805707d46bc815103ea00ac0bd834f1596335417a8ea0845700e47fd402b83ea35e400481f51416352401580b316d2351c7228cd480570c2437e80690cce1e2c1e485a9005508860998a4c83eb00240918009024a07d40a8817b02660884572834f0ba22932110c1f502a200240bd8133058204541a78e1f176a0fc418f8ba883eb3bfc0fa815102f6082c02582211c56068411281fd03be2cb2112c6810e662c22110c03f1e32026431887331879082e08a800883eb05ec0048eff022a04940ed81f510aa04dc63241f590aa20dc46c80750852047c4738803116623040fa828d0516082a0cfc19f00f5082e47288a90b6608ba0cfc467033d05466948151001205ec105813317960d5c5a7812d04423392111c7710e0e003c7e14221956632ec02d821fa0621cfc417863f051a3922105c0951dfd067e23e81db11c105460998bcb02f60d5c059820b169d002601b800902a234420c2cd9d1d1e2012041c1e70105054600481511a71060e0008d7482a305ec0c18133001206145f18acb05ea05443c68c611bda067a0c2c0b302f6060c099800917c611041f38b69030a275c0cfc10f185d06165b486a118c1060e6948009806e00246808183001205ec01b8f490d9e0f9c2208819069e36d2004c1850266060c00480b315762f5417a8d92830b060c004817b02420b047a483e7069e1b3c73386e30882329c0cf8185180d067e779810f1879060e01b8cf702f6060c099819e830702cc004c21f16b2087c0048133030605ec22081fa843f00240c1817b069e00fc772844102662f5410cc1c3198900260c1817b006e002459f8f490d9a086456e81c11649086659f8f490d9e0d3c592867907ce399c00b81191cc10026004818302f60d3c01b81a9015e2eec104c1c31955002677f818302f600dc0048b3f1e921b3c1f38441069e0824592400982f6060c01b8d01069e11041f38f491dca1b3c00480331cce2a2a108c3630c9e1e2c17681b904d209ca023c04701d5060e01b817b19ee04cc1068b4e827f2cf41ab81c3195100de09f80511b1204fc01b818302f60c0479483950fde34e209fc13f104600dc5b48037027e2b2c0198cd5013218e43388d890286015c230821102b201ea0d4c4410351085e02d86310c7a3d4c66a413f806e060c09f817b069e0ddc367863301362da20f5c11d03d508466d08aca83d72cbc7a78c08827f060c01b817b088234e2001c00300123a2a023c72f0856296a01bc03700a2362401b8047030604fc0bd41919fd21f543ff413f82420d3c1808d4f08c204fc1bb8f3d0d9e1dbc6628fe9194d04fe1808d4f08c20d3c2208cc51ad61c1c6c18bd50ee2077c73c4047815a00de0bd8183006e07ac02381d511b1011e0268e2b10460c0c0c8834f0882269c5af8047047223a42b883c907c6184c3088de30cce04fa0f5c19103d507ee5728ec9165907ae0f58823015e0b140fd82171d6507ee026834f06ee1b543438e2b034207f4057830307ce07ec36782099032399a0fdcb33133e2b640f38b310e1207de2c9860883d7013471581b510460d3c2208b5f008f02bc1628eb30112208c4d3804d1c5606840238b5d091e406c0f3801103fa39f434184210d2906a61a7821c83230d3c10e834f0882084422080af10460d3c0cd819103f5066e1da81a883230c3c0fb804d041236b42208e2b034202bc411834f033618e434381fd03ba07ac0c8882317a907ae034830f06c6199c3c5804703d61822108c823015e07ec41180af0422013471581b50342011c69d866317a9))) (q (q (ReplayFast.packedGroup 6 0x75c00f8509018e01a41b180490396043c71583090cce00dc0da8f5b0792032427484e7039604fc1f186070ada11e4406806302be00bc3cc879b08161e9209fc363067a0edc33f85330ec2161415b410983ae007c28480c7069601a41b185ed009203447158309006e193c7ad821107aa06e42718761047209940b78d950b061e8c3c987970f2a0a2c21740cb807e3a0c3e382c71de900f6059803c818f143c00e850c817b18e40638630807b00f405e80af167a007411a40bd815e2d3c01e801d1cbe0694065804b1c56068476180fd0c622f3c5e380bd179103f676186390d0e07f47b386b5197d032e72f830900d2007416080fd179e2f1c5e48b950e46032a07ec01d1cbe3b0c31c86871a56079c0fe81a1022638ec10a403d803e142401e813319ed00f672f803d19f22ee409f8cf4807b00f40258e2b034203f45a740838b561d842b680830a6503f676186390d0e03f40df8bcc81fb0834690403d803e199c034836306120bb475f84e70a1e072c0668b4f007a33da066c06906121e2c2b3864f07920d8c17686670b561d842b685710a660334041c27b056d00f66728ec30c721c3c68c8d29006b36047f4401f8212208c01a8109007a0d043f2846b08e200740418df3015e02cc0268e5f1c563ae400f80fb02c606845b080fd03ce05e45cc40fd9b0e2fdc07e8c8a806b00f40418e5f0069042601e80831cbe0082049cbf3013100d601a8d20810b274c1798084808b02ec0c7403d808a208c0418109008a00f40598303015e397c095816b16b62b9c0cf8b6306ee1b3c36686e30d92024c0598e5f16c602bc573830300d21e2c1df8dd3026e2c2c805811319d905ae72f812b015e05ac5eb8bdd069e3d241f38f4f0d9e2de4371841082d7013471581a11cbe04ac1a983770daa1a1c7b3816b13ea33b20b5c0b303d5024e0498b6e8257111c2228d32821b0c4c18e818c821334a401ec0b3008a208c0228197007a013404185ed021205d408e812b021a1c04715412b8256238c2fd88d8825701347158069061e05b44e4832707c204ac0b541758b32165c0578177166e0d4c0e18ca48213011401e80830bda07e40ba8109061e08020bac0af0bda07bc187894710920a24162807512c206f44af88e5029e05d434c891483f3020c2f687fa837b0be425141b3837a00441264197836607e404185ed008a0c3c01e8197040204263558109004e0a7c7ba42018bda0f8c1d985c10afe03a20d9c0af0106165c5e38e5f036507e64aa8045015e020c2f681fb03df24f408687010d1e224411d823903f207bc47b41fb92c2180449e4197810617b467285990576092201ec0b3007a0114411830f015e065c0418e5f033e192c5ac419f86a60d3c571403d808a208c18780af032e020c01e8e5f0336067c6458bf500763b9a0cfc19f081a192a01ec823015e00f472b8ee72082397c0d08bd31ac2330a0cfc24b1aa20e5431c8f450e1e11846dc4197808a0c3c0cb80451046346402282c500ea0bf4360865b010617b402288230b2e067c03a8247053e20dc42a88c1057a3aea0cfc1db04010116059804482ef165c2cc8bb0808b05dc022808303f6012c0cf8e5f1c56342c05781a1069e11145e083770daa1a1c7b38cb083f705dc0228083033e2d1463e8e5f03f6342a0cfc17716d201140bb80831af2397c01f8ff5088a34fa0bbc19f02ee2d0a049c1e70125067e02281770106067c72f80af177a0d3c222821c83f700f4773419f82ee067c022808301420d4c0e18e5f023a32b42228ee7007614da0bbc177026601140418e5f16c211140fd4177808a04cc041803f1dce397c0bb42018b9623920cfc19f1686067c1128201015e2eba112c045010617b41a982011cbe205c10e420181060aec112804b1c5606841008de90d05089604182bb03b623020cfc24f0266067c025825315ca38ac0d080831cbe2ce45b082bb0402045411242538106067c02581331d8618e43438253176a3a4c7154253808a3b0c31c8687007e020c0cf804b1fea111472f8e2b1d2633a2127c0830bda172c0998045049e2d645ea803f1fea397c3db424f888e165c4aa424b8b2e35442b28637063a1eca022c0b3100e34a472f8083008a092c092824e8497397c65d81ad1a4106ce0d98d16808b2d3c0418ce50b320aec1258e5f0bda092408a8044849f2cf45a68b4b05820f9c1ab8597164e09364d487071b3d092e08e808319ca166408f808319ca0aec2f682498b9624f203fc12519c9011612480a11aa2011403f86308493307457b815117d5091e0ea88e484832e2c5bd82b3176d02160f38e9b1b0e18c40d0863d010a01646ba418f87da1fe41cf841301ba0a3c0c7423f9d9e3c5a0c7c3ed01763b543fc841301b6037413c82590d3a063c75d423d86a6070a085c2eb1ec6042a11acbb919f6033c65440839cbe02cc041418381763dda07dc3532011033e0f38359092e171c0c6863f030502f673d8ba2810700240418823009a0d0418780af1be6373416a8395019e2db400e8d2d208206846a580bd19362ff47cc8c92819f007418786fd009a0b5475a847108d63e3c82080691f4a0bbc7ad83d5065a3d7c29985a70c2502f61a88ed11f2e02f2041c08316da0024057801d1a2a352c5f38e4519b1020e00480fb0106047c08a80af003a2dac5b08ae5161207d457d4083819e) (ReplayFast.packedGroup 6 0x13400f80c7016638ac72f81a1006a00bc00e8df31d6a390c16a855508c212ec25b8fa5072a3f9c1ea8037007a2cec5888af300823e1c5914037807a33a401b8f99181d00de6388ce7010a2ec2017c035005a397c059801f018e208c2848037033e012c0178b3715b633a46768f491f222c8a025c3630f620c3c3278e5f009a38ac05988230336076c11381b90ae20f8c3b083b310862ce408380cb16b100de41180b31cbe01840178ce919da00dc0eb804b194a08f45d8404b869e0f9c2208f491e9e1e7436689a917fd00de72f8ce910460ed43c08461013618e4319870f0d9e35ac7a48ca4805f013471581cb006e0f3c187807f06c61ec427484e70dfa0f2405980691046012c0eb80830f02019c1f1822902c230ac1938607005e228c13e80ee81070ecc1ea876110860ada030c3630f620c3c3278823009a38ac0d08e5f033606e42b883e30ec20e542c98061103633a4676836f069e1244772844119490186411809b0c721c3c0308d391b3e3312030c4af0fde325c0bf8bdc806b00b40268e5f1c560c3c00f80c719ca00d400e8df31d6a390c16a8555097612dc7d28fe707aa00f6306858b114500d6672802d1cbe02cc411803516962d345a8859f16960f9c56f835703662c9a01ac02d061e013471581a1104600d404d86390c6e1c3c3438d7d03fa346467281990079012e0a783b50d121e04303822902da071412d4035805a208c00f850906c61ec4273830f018e193c0268e5f1c56066c0dc80930ae218dc30683e31a3235f42c983951ca63482016c0af005a02cc01a801f018e04ec0258add00c22d1c28481e7068a04940f98b25166a0454580810304e22d041fa83611ef209fc44b87a909660cd2030c035005a02cc034801f018e018400e8d11164a3c1c179878b0796020c5a08115166a1a4c580404b827600b401a80610096021c09283fb022a04045d08baf170208146c6410180d2397c08f815f0415021e09d802d003e031c01a8061003a34440438e5f0106045409f8ba1177a2ebc5c08491069e0fc413881010d96005c71f413f847a32b40a88c36827733dc01ac0af005a0494016803501662b940598e5f022a01965968b3916c21a4c5844035815e00d40328061009600fc04c86390d0e38ac0d080fd03f903ee1a780fa81fb2ea40f08be4806b0194030804b005a045401f80990c7218c43438d5f1cbe047c71586dd00690196032803f005a007404c863101fa397c08a8d7905822ea45ed85111c3d03f60168061007e026431c86870096397c71581a1022a3d9c61e8151199901fe0348363067a012c1164065807e00b403280fd17462f3c35a811517061d5403f40fd80ca0184025817101f901965e5801d003e031c03080830096339476186390d0e019401e822e80cb3b0c31c806519750186030813b01662d0a09dc0af00c204ec09f815717422e4c6f88bc282af018409d813f195e033c689413f803a3444657823d177d04ee67b8061805a02cc0578061169e04ec08a875b165a2b941608b6b135e26ac58483f302ad04ee00e807b165a2b943ef8b6880c301840168115027601ec01f80990c6218f431c861f1ee6318c5f281df1c52397c6a0413b80f63a6c318863d1752335c61e81e71c523ff46664061827600b4059801f003a0754063813f00f600fc04c86310c7a0d8c00e80611af2397c184892d03be34fc7ad881309ce13a4214889e827f01ec01f80990c721c3c31882c119aa2ea46b2831d022a047c3578f02827702bc09d8cbb1a5639145e5413b803a32ec6428d2900c3119c7239020807b083c5e640359862318c70d8d40805b02cc057802d006a2cfc5dd803d1a0a033c655403d807a00b401a8bbb06a62cfc00e82091a2100d601e802d006a2b7409f8b4703ce02244d089a31cbe2d047a483e71cde1b543668b010d0e18f40878d7514b62bd4008806100be04ec2bb83ef09261fbc1d083990db60974323415586a63d241f380eb0d9904fe01e802d006a2b7400e8b451cbe2d042208236806b00f4016813f006a00b401e815506a6397c68980cf180236f46564155806a00b40aa415f86a6198c7c08ef482ab38ec0d086631a2500d601e802d006a04fe72f81a9177900d6016801d007a34441a981c31cbe026c31986cf1e9232b2016c02d16b200b401a8bd51a7639146624035805a00f400e8bd5007e34e478c8cc4805b00d4016803d15f60e7c72f87ef16c1032e2208b6080c702f404c4035807a00b401a8063003a04fc0258e5f1c56068401f8ec31fea18e422086871ece3332031c035003e031c01e850902aa018c041c06906c60cf402581cb0612199c01b80831c55018e72f8063069e33a40658bdc82ab007c2848035018e00f402581cb02aa01a41b183090cce00dc715833d01073d6c75f83c9079e3a5c273808282ab0d4c72f8063807e3b942208ce9019634fa01ac03d005a00d400e8063027f2f945bb8e5f06a23d3c066c44117b5018e72f803f00f63a6c49686310c6a110431e864d1a8230a46ba8f971c5e0e7c006815501b900d600f8509018e00d4024c1cb06c60c247ad84e709d2033201acec31cbe18e4319870f0d9e3d2467480351a7d00b608e8063003a012401e810f1c56397c0d0802d040504260ef81e71661032e2cf809b019635fa031c063021e397c5ac8c5917aa054469840638212)) (q (ReplayFast.packedGroup 6 0xb041cf839701ea194415681470c2e030478589e681f3168c1a982f506ea1b3431e87d301ce016c77e86211e7600e4165853f06da03e407a80fe81f3194432b82ad0dd6144c23440979ffa025a066ce0116d1025e20e808b0f1a3cec1ca82f500b60d4c021800f012e19f47838ea90c4208ac2d1837503c607940d786cd0c7a1f4c073821b078a0db41e583df19ae3a3406382131215025e3c68f3b058a025c69c811b0ff9025e3c68f3b1a72286450e8b69073e401a045c08b02460bd401c804306da04cc0458ffd012e0d3c5ed409781e62b92045c04306da04cc5ea804305ea00e407c836d0266022c5bb839f019a3f1a045c11b00860bd404580f9012e0db409982c5058205a40cf83e71bea2b6207cc04306da04cc07c8bd5001e010c1b6813302160bd442c83cb170e046c5bb86e5088e3a345f3410b86da04cc5f240f98116010c1b6813317aa2b9404bc03905ea1f3407986330f8e1a94367840b06f1022e0218e90801f057c08a815f0216003c04b808b008a0b0407c812d14d2017467440f98216079c007804306da022c1a884d705820a2409f80f900fd057e02281110216003c04b808b0582057c55c805d14dd057e0858089001e025c045804506a20b040aa89d11c2a0484674400f808a048c02281110216025c007815785e6049e3788da700b2120c6ba8e5502cd042e021836d0266022c52640f989ae0db42f684450b9e142c646400f812e022c07c8a6f001e2a3a07cc0971e2e1b3404582c11f9229ca04bc0431596022e022804305ea00e41a8881d1e2e1b3c1b68133207a022c091811105ea00e41a8881d207a025c5ea82c10cc20e7c5b8409785ea3c5c36786790ede40f41608097170a049c5d88ff31749025e3308fd1024e2dfa045c133058a022c0918d0281170b041cf8b79021e2e24608849717550116021836d1dfd010e021836d003a042a021c0f90246025c55d80f90116010c022836d024e07441a48097003a0b040f9815707ce3d2436786cd0dc61acc73d8a4314aa15dc1cf87bb091a39d4786415783a2025c54881e10166226a045c045008603e404b811b02220d44160808b02be079c09f8e8b1cde125c533413f930e33a44c48a7107e62a42022c0ad01f1010e021812101f1010e07c8097015a21640ab82f31b4e1bc4241805902360d44160813f06a2057c6ba863f0c861b8c040865f0e2e314452a8a67008601120afca45147a28fc0c18a4282af03e40568351012e0dd40ab815f149215a4547415f86a20dd436786b3012e37b451e856914a9055e08d80f8827f26044c28a49153a29bc1f98a8e8217025c56640f986da007404b80f91599041e7228a9281f3025c51a836d017200fc1a88097047e0bcc43b84830e762a4a04bc097024603e204bc107021603e40918351012e0bd478b86d50e2e1b3c01c881d020e1294160813f165903e607c815f020e048408540f981f2057c0ab836d003a05841a98be482c3058401c82f506da00741ba881d0d9a0e7c31e811b02c640c4605416396f609041cf88591bca2f7a0b0c1070215057e17a803906a2207416084a5012e3c5c36786d50e2e04fc81e80f91751055e1b6801d1a7503e607c8107015a042e1b6810a81f300e417a84a505820d4478b8097103a1b3c36a8717027e33141a882f51e2e1b3c36a82c1094a025c01c881d0e2e04fc07c8157024e00e41a882f5063220720abc107165904fe33c8f7302ad03e607c82f51e2e1b5438b86cd020e04fc67480ad166e39ec59141578a7e023424b815707061a520abc679011a07847d3816081f3055c17a83510072207408380ad01f2043c80a40f985ea3c5c367867902be0bd407c8f1682bf2c147f98b2882af0bd478b86d50e2e04fe1a8860480db064c0364107820e0bd401c8f6b02ae058a083c157027e041c2e8834f02bd04fe04a836d027e02e20b1c36d003a2f920b0c1610e821a5426e84db0af6113c36141618ab6157426f413f80720bd41b6801d027e055c0af834f0ef6110469d415f86da00746a0415785ea13c209fc06f06ca0db400e876b079610ec1788faf0f1d022e045808d14cd04ee1a9834f1495042e00e8b6a81ff331c00e8cc881f31b341bd8b60814f01a4085400f83d2123c1a98f171d521b3c366800f0cf218f407f81c901f2029a083c34506ca02441fa8ee90669040e1a88d4482030ebc6c4830102860e4c2358471075e0d043798e9d1cb103be02b8f0518560f4c16b40df8682127c6eb82d281970c0416b407f8a120022001cf490d9e18cc001406180c201fa059c4411585024e24b8506810f18f40f48f7b052501a64ae8068810b0d047994069868211c4034403d860200f4797408383d22cb203fc3011e5e369c00d80731bc21e1c16b406786820c0403340699c46396a033c36112ba037a030c36700920c044ae404d88822064745404b96ee043c5c3404986020d8c1e58da7090e10dc314404186023cbc6a7803d9b4e01cc6f0402f86023ca46a78343011e369c0b98c6e802b0fb40448351092e00bc31f865f0d2a005439340379f7a3422017c05b03d23bf2016c9fd195d007e72f802d060601a401b802f003e031c0268e2b008200742dc8df311ae3ad40d184bb1f4a00f41504041803e031c01780490a1100f62c587e71fcd00de08e802f815e00ba01ac0bd1aa100be0168823061e) (ReplayFast.packedGroup 6 0xac01680379b4201ec08c8d86805b0bcc1dc800b0026129457d8143102a049470e81bb1b4201ec59c81db207500ae009802d0f9a18e4387803300560bcc43b836500de00dc790803d198a34c46cf8d6b1dce164c2308d3d09d619fc3b0403d9e42004c0198877094a0db472b80f8806f004c0168033094a0db42848f210012395c7738d30805b0bcc43b84830016004c252836d16b23c845b08f490d9e1b543b787170ed607746758b6b09d22cb400484911b5100ae179800b002612941b6887701821264284400b80560d4c02d802d0016003c009812d195e087c670402d80560d4c005800f002634040908ce10b3e1c246848859005a3122015c0ad0016003c5df400b80a23624056803700260484005803d008627b44f58cc50b3e00ac0248ccc808702b40058037024200f40098f07137e26f45ea859f005601245ed400b815a004c02180590016004402d87bf17aa2ea403084911d162f6a021c0ad05e6353c2308079024201a44f58cc517520d4c03080430882333203cc0131ad61c3c36a8067137a01845ea8f4917b5019e033801280d3004c5da8ca700cf0d4c3b8403d80262ed47838ca6806f048c00780ad006e01a4680800f00262efc02d81e702aa3aa40ab8d08806f02b41b68013094a1424028834306020b5c01e800901f6048401b80671a622f54222818480cf111c033804319d100de69d8447008633ba00ac06f001e004c252836d1f7a00dc00a800880d3003c6894045808a226a033cd4f08c2004c22088508087004c1bb86cf0dc61dbc0c8401586a201e44f74013810a00540098043205201a2021c0430eb1004e1b6801d008600540f8808d010e046c088801317f2003c5238aad154e295c0fa8a6a80270db40888121003a019c0078a47155a2a9454d8a6b15160d4c0094087811a010c00a81f1014e021c55d836d003a02ac5278149158e2a5c2198f6681570c047948395149a02ac2b48f49158502ae3f78a90810f010c1b6801d03e2005405380fb001e291c5568aa5154e3d2436680871515029e033836106da00740078a47155a29e454583530e9a26cc2b4848300b2371c78b408d808600540468bf9001e0db400e8a47145a025e5568091819e2a2a046c1f1002a010c04b836d003a0244059836d003a02345278a39125a2a12046c36d003a022c36786790119025e0338068811b02342b48f73148102465248a3114fa370c7cb8abe811b290c515892d14ed022e1bb880506a6293a021c043010b00545654043808607c41b6801d012e0054034c00f1551010e00a81f11596010c034836d003a022a034c0430202010c1b6801d00de0d944ef809100d23c8418088771e3e0f2406f81131c26117475e80aa80d30db400e804306820d944ef809103a63c841808e4310ee3c7c1e480df1c260f94097875f00d2077404284d3072a164c0468a310fde28ca046c09b063618dc3d98dc2808b392c45e404386da00740078a2d155a2a2c06c808c802b005405380511b12005405380cd008a07c41808be306a6010c1b1895d005e3354818863d0d9a34e47a48d3e8087005402280cd014e2f8c1808d4f06da07cc284803d0012010c0ef8d391a7e351c3da83e70271010e66d8cc70086333a066c01517f201141b68015014e00740f98da103760c046a7806b10f612ec43440a7808a1d62035c0fd03ce013e0ef8cd6808b02b400a8045203e0332022c0150602029c43b804500d60db402780f989320022027cb691a7e34e4019834f009d033600a80a700d6030418080ec814f01ac022801506da1424053901f018307546d081bb10e5029e1b685090012040c0958377019a1b3a035c01503e20db400e806b012f014404b406b802a0db400e81f100d6022e02b809680d701141b6801d002a07c40458301012e21dc01884830202273469d8c3500d5022e022801506da00740378365014e0c0443b808b072a0db400e87ef1a81029e022801506da007403783650602390c43b808b072a01ec33b8ccd180e3e64596409786023c7c1e48e43068201bc1b28091014e0b5a045c085015501ae58b873b18d501167908015801e011404580971a22023c007836d003a0d2408d81cf02420fec091811100d63d1c06080151786305c62584271a19005600a86cd0c7a367452840c1977632ac67f8cdf0d26311200acf49195a2ef46748015188d01ae007836d003a0fec0f983611b5e0a1407c806b1966338c0608c4a80d7003c03586cd0c7a36745d08b75175e060c5c0406b86da003c78b806b177e32bc00a8c4881f332ac66f8c45018309c444b4097815a022e1b680b9001e022c688408d86a226d40bd8c508117003c1b6801d1a26003c046809706a20bcc43b808b1685025e0078351136a2d0a046c00f195d0136046804c8117120c019873a808b003c688800f06da007403d8d130cee32ba021c4410309003e0228123001e2aec021808b001e030404b80f59d922a4a060c0c105e61074021808b06a6003c42c86a314e601641f68da315250306021808b1e0e003c5494097801e02ca021c043001e2b2a045c043001e0db4110400f801e048c022400f8116025c007835305ea0dd4366863d00b63d4c11581af034e06ac01c878d059603e42318cc50b460d4c17a83750d9a18f43e980e700b63d4c77e86cf045606bc0d381ab0c421e3479d80890072)))) (q (q (q (ReplayFast.packedGroup 6 0xf2c42c837101aa37b435b8d7d073e03341f684130b2e3a3404340d590b20f2c20482f312ba1bc40b680cd1c720fb41ee83e111d21a2c2b88267010e39042cb8d81046100b60e7812a80330064614801901aa069c613805b128a301a00cc0e101aa0b040d3805b005a04c4698839f1aa238bc34b80190c6e119423182f31afa285c50a824b1a86140c0fb8415082605241f583e90d8d04c601680e1016a2d82016c0d506ae00b43e88218805b038405a81a701aa2d6402d802c81c3022c06a81a700b606f206ac1a70072069406a80990c6218f408a81a881ab069c0d280390582016c04480990c7218c431a86710c7a357c103862d03c6285c0ad8115029e316c05d87690c2a333404c86390d0e061c0988135017618d432686311abe187c0ef81c3038e3e240a2825d03fe09dc06a80e10c8d078e1ab88d50386045461e415b807236046d0807b02b61bb20e8c0b515f506960e780b5022a2d840d28b2c839f048c00a41c9816e007a0e2c57107c505660ac8af0834f07140df81c915522b2c18281a70046068455d8a5f073e092c5674023860a1bc401183391e723c941fa84e4839302dc0df41c5837e02dc05a8a3480830d5c02041a583be124416081a5161106fe00f808c82832a5c0a08e62813f167c138809f116d06f6095894500cd06e624881df034906d631c81b38c3e1c3c54c8d6b03be1c2c230877d150d06be00f8102835b32bc0d68d0883572a9c0d68a8a835330a47858bec834f2a4c0d68ac282b305040ac867b1cc5068e02d81a2834b0d5c1f88ef11ced068e0d586191ba1068628185d70d7d014e2c18052833f382c69c400786b207a40038de6812701ec0498a928337007c080417f82fe00ec52b419983ce123c39784ad04ba07fc75886a7054d03be2b380ee808f0d64023405380ae014a049c3590125063e296818e82970cbc0a5414d87fa05320cbc9d9003905e60bc8d7a8327399400e41918a0200720c7c5250fd103ae1ac80ea831b160c2e04185957a26144c08062830702dc55c41718f9a35445294049809205c4031814282ff25d44bc8063155500d604c86390c621c5c1ac872f008e17347b8803482f739140424179867600720bbcc150c7d000e0018f4a82eb000c1194171800625ea0b7c0031a5505b60018a0482d7000c672416980062d4a0b3c00316a1058e0018a0c82c3000c517415f80062c9a0abc00316a905560018c1e8293000c2254147800634a20a1c003156904fe0018d228277000c610413980060bda097c003169504b60018d1a8257000c68c41278006347a08cc0031a2d042e0018b4c8207000c558410180062a8a07fc00319f103f60018cf281f7000c67e40f9800633da07ac003183903ce0018c1a81e3000c52c40ed8006309206fc0031a4903660018ab6819f000c68e40cd8006314a065c003187103060018c548167000c62740ab8006315a053c00314d902360018ab28117000c6904087800634b2042c003151901e60018cb680d3000c65c4067800632ea028c003198101360018aae8093000c4bf40438006320a01ec003191100be0018a7a8057000c59e401580062d3a009c0031795003e2c987608007000c1b6801e8017173c03f40038006003c0058aa880070c04001834f0016004c09d806f0d45004e7908042800700ac00984a506020d8c0018d89075e050c40a801b01e20bb2001c0150026002c01e802f0086000c52481c30099000e01e802f00860054001804c8087005400580611e5e25a47b480591bd63bf2017c02b0602004c00584a506da3c8443b89cb0bda03e2001c00b0026070c0018a4a8057012400a8013008600ac0178d89028600c4346402f805e002c00984a506da272c2f6807e806b26245258987006a2972015c3010016004c0158060808700bc0058013094a0db44cc806100850126028835100910146180887709063c840098049091e00bc00a800b094a0db404d8e030c7211843878717028612b426c89cb0b261734284860e8093002c0178013094a0db47908043958e111403f402f801600bc01e8351069e3c84563403d843a0052017c01500163b3404540158016004c00a802f0276010c512803d1462050c2308041808228aa01ec02f001600540218a33144a004c220803c808701446c48042808f18f40234043801604ec009804300920c046a78461008201360058a9108822a3a024c013001603d4021c00b149901060ef82231ad500f67648a2a805f002c00a802f12ce0182017c02f00160c0437880611a9e01644b8846100cd00be020800b12d225ac01740378602369c0308d4f090e148c23d402b824e25a200ac00b015a28d2005c36d001602e400a8013001e00f4019802b094a0db401b8d09069e3b9c079800905e603b201bc01506ca01bc009800f007a00cc015876b1fa600dc7de84e909e634040798e570f8e34542c9860e802b003c009802b094a0db42848d13007a00cc015801506e500f6015800b001e2d0a01bc3650ed63f4c2798f248057002c1b6802b017100b64a28b2c805700b4015800b002612941808125102a076c0dd8da110d900b6015800f002600b401987cd01e618e431983150e1e1b3c25582d108c200dc02b80ca805b00ac005801316b23c841808b6110ee3a6424186d50e2e1dac0ee8ceb16d613a45968491009900ae179802b102a) (ReplayFast.packedGroup 6 0x1c5c0c280471fa2066202fc0531c8a079c0e4835900be05ec377830515323b0c31c86310e2e18f405280590cba1bc424189f11521017e0298e4503922a52029c053058a006405b816e80a70b1400c8acc8093007c06c400d801a017c06d80f701b9011600f804901b100de0ff82a7104100160f08f77000a1d5200bc03306aa0f9c70b8099002e37ba018c019006e0d7c19b830b0f5a0dfc0c98031008a014c0e58061014602dc05a808f15961f3431c868703aa06ec6d088711ece333c2218cdc811f07540dd8afd0a9628dc58e8b2f0eea016c7b381a301a61a12029c019006e0c2c02b880b07521df42378477066e0d7c1bf81cb00a61bf429983ff0bba10f2029c019006e028c3d6830b03260d7c018804500ae202c1ca8053016e0cdc1bf808f07521df4237847703961f34318863d12ba14cc0c7809f03be383c69f409f9812333c46a8c3e811f29845698a951aa200ec0ef86390c6e04343438d7d1dbe1d2c0ff4053803200dc1858031016a064c5b44045811e0114018803700320c2c0c980b700a6323c6e18d61198d014e185819300a5023e01b80190616011401880b503262d6c029c3af00c90116018803700320c2c64a819e8083072c0304031806e0064185835f066e0dfc0e5806100a6010401b80190616064c05b87ad014600c40328395011e18e431b80450d0e35f4019809f1b423d9c66c409f8b2e092c6b18f891809023e74d8170808b18e431b81b31afa092c6b18a5c806300dc00c835f016a0c2c029819303aa02dc0dd8041066e0dfc0e587ad014600c43e686390c621a1c0228dc310e21dd43b986fd00ca0ea41d984a1031a0cd443a83e5011e12446358ccb0bfe3dba047c5771a610196185880b1d560f8c00d8bb30cb901163e686390d0e1c3c0ea8115075e3c24230893700ca12c40ee8593024a387414280451146368473f8cf0806302dc1858131075e3c2440584610062026431c870f036612c425585990922049454440659d0a0c541224053803200dc18580a30f5a02dc020805300ca1df423087cd1d0a18e431884910e1e18f425885970b3e334c67881131e163102032c05710160e543be846100ca354412581b480cb019452e4053803200dc185877d08c2325402080b702623a142488cc4808300dc00c835f016a0c2c0c980b70f5a014c02081bb0a960cdc185837f03aa2d643b98871011e0ecc5b68597031a21d2047ceab10de24dc205875310e9010600c80370f5a02dc18580b500a6015c405877d08c201041ca8b59011e2cac3868b32811f016c4a28b60808301045194053806e006418580b5016e028c1d78c951e12202c0dd854b08c200c4029815915dd014e0c983af1e1204940ed8e1d10de11fc4354037803a051c00c803702da018201bc037015203340a8808a806f02e400a80530032007401b40538172005400c81230256023c1a1817306ce02a400e812102d6014c14280cd013e019a05cc01502360064091801f015204840b580b90b3e05d41808940817302cc079811911aa0132054c0a10152025400f80b88153044400a40658e1a299200cc01906c601947ee83cb017e0322032c1351a1202a403281450066016c09a87f71891051606483050326019405b813503562aaa09ac01906c605147ee83cb026a02fe182900512ba18a46d383e106460ffc1db8487017e0f6c299414580ca006409a830503260514087815300b600fc63087f71a7d054e0328ec30c62357c31c861f02a60064087815b18b6047467480711999056e032814502a60064087805b007e1fdc4a28c3c82a70064032811f028a043c76186310c7a34c41ab8f0b038630ea0a2c019026a0c140c980b700ca043c0a28ac50d4229d20a2c01900ca04d40a280b71585051608780b7023e051476186310e6607045334145816e0b04537818303722a3a09ac01d00ca025400f8efe82632ae41ab8f3681c3025473940d585560522032c01901920d7c0328fdd060a25743148da7090e0edc802832307fe203c0e5853280cb006406480b5023a043c03240c98032046c04340278206029c1ab8137004d02a60878018810f007c7394071831227f2016c2c11b15009e24881df1ae6327c31f80a88033006400e80238676064413040198032344400c8c13004e00b400c80f900460c140d08d011a2a092c1ca8628805b00640d68027804e006438f402781f2006600c8c2f005a009c00c81a700e2021c34b80231a71021e05a8b6880e30b0402d808905e602d450d83cb004621643788b6906e234e463080c9073e354471780bb11d20f84318863508c2099c3268e4102a601ea016c019185e009c00c81a7016a2da469f8357042e3542013c147003300b400c8027034e00e40e8830500462164613809917da18dc1f68d7d0c5206841ca8d53186500b60aa8027805a00640d3836700ea021c717869708c2360417983cb0de2193c4ae83710036009c038831104a223a41f082670301021e0168019010e069c1b3803900b60c141e580230de225741b88a0f1c720264474862907c218e431a868b04ce19c43168e4102b5021e016801906ce021c34b83cb06e20352043cffd025500b6016801906ce021c18283cb0de221644ae80b506e2102458489ad07da38e447483dd07c21a2c2b8826716da39042cb89230461021e01180b516b100b600c8367005a)) (q (ReplayFast.packedGroup 6 0x2f92018c001149900be0008bbe805b00045f44029800226f2009c0010025009e3738d9e803700045f3401980022b92008c00117c500360008bda80172f54000c01900523ff40918053003602d40058031001a000408f80ce80030004008848f006e173c20e802e8003002c0068001004e028c016812f10460582016c3b50146003479f81290099009e005801100620004013802d0052045c05b8a2d147228a4160805c805b009c00081c902c1009e00580b5021e009a005c01b016a0044252841d006200e4016800b0069009e0e4841d0022029c0cd83f10582009c042403580221cbc38c8645006900b60188039005a012446a80c0807310740088031094a00e40e4850b001204540088031001a033c026848f00c100e620e85ed002200be01884a500fd006e0008015006200045b580110392000400d848312de28d200dc1e70022123c01884a500520d5c04480a10cba006c02c8d891eca35d431f8125005e0b0434a841f03ae07cc44d402d82aa02d40008afa8023004400cc0b5003100a6006800116b100460148125003202dc0188011001a00045ae8a3102ee3672014c011029e028400c80b7006200042a581bb021207cc0e988688023004400cc08702460034095401180f602d4035800d00022d6405b8001146a00040188b6b000200a401689ad1362004400c81cd1e463f0424e849f085a23aa016c5b70b7e00661ac805b00022cb45b6839d1671003600c80b50019006600680b70002022402f804f0032016c0318359091e00e45a18b61005a191404180a480bf017c027c04f00d700045b4405f800200c45b58039000228d4029805b001a0c2c1ad83e7091e0d6419b800112de00dc6d180eb090617342e7870705d2197400d82ff05ae0f5423084a90b261834599404f80620004027803916c1013e02f81c900d6013c000849716da28d4030c5cf006d017e377800c80a700045b0404f80022cb2006c00d010d00d60f38d9d1c52007c053400d823600d40f3801f009e016c078800d035e109c039404f806a04840b58d750c7e19e40278111006a007c02980a68073003402f8086801b017c018816f001a017c030400d80ee367432187170c7e1acc0f38359001a00e442c83cb06c2017c1608089073e37b41798da70906023c34a84970cbe0204371812102d6104c0658e9f051e1f8a047c31d07ca4064270407780be06fa039c111014d018608d815480bf02d4018806100be18fc031800106b2003416088591612405c608406b80022daa031c00100622daa030c0b70033000451a400d801a010400c405f80021dfa00cc00d037e00c420e8019010e014e090816b1b3a18fc33c8111019a013e7f98066806f016c0f38f64801b0034017c0011685003605a80f8800f0c146d34001806e07240068a5f00020724003804f005e135c18283cb0dde369c31483b707c21a3c3de843e809f0724070403f813635647e74001800200de01982cd005d00060e4800d14be06fc01781c9000e1074051804f000200fc6ba897912ea2aac31f8643017a1dbc3438717006d013e01781c900a500be018804f006a00340178d12809f003461881c9000e00d41828da7079618a41f083b7009e1bbc34786a90875013e0e48007006a0c1437880731b4e0f2c1f08de10c520e543b680471a8e1d7403d40478c521bc40718e40806f079c1ac86631d363f3c7f8818b04ba06c433a8036805f028c6184007800e00cc02d895b008d001e0278085001a013c0788103008e001c09b810f014d001e0038143001a03c471e802f1bb63914080404f809e041c023404f809e011c051809080a72b2c4c5898f00c5013e0068a5e808f00c4023804f0062043c631404f80be00c4019805b0fee3502023c00d1861011672e82ea807700ec6fc40118a0a0652006c00d00b600ec4ad8011006b00c40b7401981be058c0304011801a00c400c80111aa218c431e80351c1e350201ac0110062013a00cc019006a010618283370082203a00cc011058a00c4050806b006a0064018800d007634ec6a8839f0d2e18d432688590636318c03b8e36806b00c40088d1280333ff400c80310022350200cc1150022003446a803118c500460068fab1aa100360df80b7008e003400c8096801b00340df80311446024c566400d801a00ec0188044801b00440188047001a02dc556830b0076026431c861f00a6023c40a803480a702dc04f403582822a12008c00d016e014a006c03506b20034023803b016e265455583370616004404781e71aa218e431886370e2e18f46be8d7514b6016403082610cba2b1424183e709be10a4479840f13b6227201ac04701a202dc0bf830b017d003605b82f3008e00ec006801100a600c455683af1d56118404c86391c8e2a5a008c03b01a2028401a8047155620545418df115290036179804700760344044808f017205fc05f8993132e265404c86310c6a18f43268d750272004403086bd0d822b1432d8e5107de003424980a8817f0344023817f091e0d6401d80990e4a18e431a84610e2e19347558385072a3e8c05e40b98076023c04f805281530e640be409f807602643188031013e2b1c0e08a96813f00c40238aad13320182047c18500622afa02fc0311599014e0188ad0808f072402982c5003200ec06880a100be129404c80450c7218c401a870f0d0e) (ReplayFast.packedGroup 5 0x4609d80ed01ea3b6c079400d9efa07ec2ff85fb1275002e0588007802601b40068011000e00d40c886d30025001e009800b09ae001a006c013016e003408e80050f9a18e430f86311abe002c035800c8017002c08f800d8002016c00c8013060a00b401b8023005200bc0068049073e0f9c76f84430dd2006c2c985030c11001e05b80068047008c006402d8062002a011c031001600dc01183e700260c2c3d68395066e00e405b8193000a017c0168e6d009d00de0098031016e00da011c013005200c41868023006f001c0054023802600dc01185270a5e004c19b852b1e0a11ac03240238026008c01bc30b1d55008e009835f058a0c2c405802300ae280c2a283e2806300e40008049001a04540268037077600c201cc05b003100c6092803880570c0424481c50189008e025837e800f001401a805b0032018c000800c800b00c4046400380e2194c0a584871f6e1cf2000c003008200bc003802b0046000c01a803b00060004024800300b600640298037000a00fa01dc0530006001c02d801901a20104015835d08121a5c17981930796011402c83dc800f216400380030099001e0308003008200bc01d803d00ea001a01fc11d0071001e001802b016a006402083cb000e0c1431486f107c20e541db819d0eda1d74151804700f500ee001801100a60fb40208003083a018403b80bb00a200643e68ecb013a18d4154864d005e0e7c4eb803b049600fc334814880ef000c02440618056000c030405f8f9a18e431b804900361c3c6be85650b2e017a020c041005501b605a801880a73ff4001800a80a302d4015403f81ce014a01ec003002100ae009800381623284001807f00de3ebc2f283ff1051000e03f80c7194205bc057802b000600f2015c0ad060e37641ff843b029a3bbc03b80ef065e15247f5807f0056039426584cf053e05ac2e280f90a8603a409380ab02ae2754028402b826603f401580fb01fe165c01f403d860e10ec1e68dd907fe15247f580af00ee01fc1b4841d010206dc0368269015a03a40ab803d1be20142040c84b1112224c0428891074a21f4040814901aa1bdc44086df0506156411c86ab111d02162f8866f12220522041c889112602062fc888480db01b4128407f8796328421d85db0ed601bc1b4878f05e101de03785310486328437c407389223e32018c0b1006101c6058802880bf0c7402f406b821e00e40268071006d018e00b803680c302dc018405f88261c44258405d815a016e05a801280b314bc79a404b866e00ba000c0010095014e000813c809f00045bc404d80022e1a024c00116ed00e60008bb4806f00045d440358002))) (q (q (ReplayFast.packedGroup 4 0xa4002800100ba00740ea800d0bda0a7400880c711b1004600a805d03aa006400685930bda004c3e686390c6e1c3c3438d7d002200ac456883b01ae1ba40968d9f00f100ae2fc8f6f109e10a40214029800a002c01580290bda031c6d08082805700342f6800103b100a639580048027005402e800b0002042c221812e801b002c2f680c7001a002c2f680290002004c00e816480270054005812b0002017400580130056009a009c001000a002c0198013027e01cc0344013801600143e686371afa004a01fc01500ba046403c812f00fa033a01ec10b00d2030c06f40298052002c2f680c6806f042c2e78168804f059c085815f004e1f6a015c015025e165c0b34029805204142ff85f912c900a6082893f0be224f200fc037003d0056005812502d60454000805d002a033401d808b0776019a002c1c90009000e0148002803f00a40154011803e0042011c0230cfd00ee00f8154807304ec00fc039000e00bc1da805506020b64230801f000a1f3431c81471c8e019a01cc05d002a047c00e8017803e0014000812b02de022c00b8066805f00bc07c400780ba0052001c003000d00de0f68006806b05e4003403190ee001a017c133000d00b63b5800680530dac003402386ca001a00dc06f000d00660ba811907e202ca009cedb028d) (ReplayFast.packedGroup 3 0xc0b58095001a17b42e5801d000200143e686371afa004c805803c8027005400685ed0006172c00e803e8023002c00a800d0bda000c2e58593003a05ac02e812f0002004c08580370c0628843a14003802a00342c980030002002c02e8011004e04ba008c015000a002c0068593006600447c480790002002c008800d0b2600140198f8900d23ee43e64011802a002c0018001001a164c0968039027e3ee46a84003801a17b4001800b018e0044000815c802317b40638011004a000401040038022073400685bd0b5e17b400e8191006a126c0cb80710cb2039400140118016044c000800d0bda00447c1802c8023)) (q (ReplayFast.packedGroup 1 0xc000801d0012031c00681cb07ce006c1808031003e0e54011800f0dd1003600e802e800b005400b40038006001400582bb02d5001600580150022) (ReplayFast.packedGroup 0 0x2c00380150256001401d80010116))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26736 : (runProg 6 (evenMask 217) (s26736,get4 s26736 0) p26736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6433 := (m.poolC false [20, 51] [24] 0 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h22 h24 h38 h52 h56 h72 h78 h80 h85 h99 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s26736 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4606 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z6610,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2317 101),(R Z7217 u85 85),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3283⟩,⟨⟨(R Z167 u8 8),(R Z5359 u56 56),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1495 u85 85),(R (R Z6802 u52 52) u116 116),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2593 u116 116),Z7540,(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3545⟩,⟨⟨(R Z643 u14 14),Z5608,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z6922,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,⟨Z2888,(R (R Z7755 u52 52) u116 116),Z2888,Z2888⟩,Z3789⟩,⟨⟨Z933,Z6005,Z933,Z933⟩,⟨(R u57 Z2067 57),Z7058,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3136 121),Z4282⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4686,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1348,(R (R Z6694 u52 52) u116 116),Z1348,Z1348⟩,⟨Z2386,Z7269,Z2386,Z2386⟩,Z3327⟩,⟨⟨Z300,(R Z5431 u22 22),Z300,Z300⟩,⟨(R Z1548 u96 96),Z6837,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u101 Z2738 101),(R (R Z7563 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3602⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5691 u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u101 Z1889 101),Z6958,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u121 Z2933 121),(R (R Z7808 u52 52) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩,Z3837⟩,⟨⟨Z989,Z6061,Z989,Z989⟩,⟨Z2136,(R Z7097 u85 85),Z2136,Z2136⟩,Z3179,(R (R Z4355 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5008 u56 56) u76 76) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1383 91),Z6734,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2437,(R Z7331 u85 85),Z2437,Z2437⟩,Z3385⟩,⟨⟨Z429,(R (R (R Z5460 u22 22) u56 56) u96 96),Z429,Z429⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6873,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2795,(R Z7611 u85 85),Z2795,Z2795⟩,Z3660⟩,⟨⟨(R u1 Z836 1),Z5760,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 Z1937 101),Z6996,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2956 57),(R (R Z7844 u52 52) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩,Z3883⟩,⟨⟨(R Z1063 u22 22),Z6162,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R Z2193 u44 44),Z7134,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3205,Z4434⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5261 u79 79) u96 96) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1402 27),Z6761,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2541,(R (R Z7392 u52 52) u116 116),Z2541,Z2541⟩,Z3446⟩,⟨⟨(R u78 Z492 78),(R (R Z5495 u22 22) u56 56),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u99 Z1800 99),Z6895,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2832,(R (R Z7693 u52 52) u116 116),Z2832,Z2832⟩,Z3722⟩,⟨⟨Z913,(R Z5869 u56 56),Z913,Z913⟩,⟨(R u101 (R u99 Z1995 99) 101),(R (R Z7027 u52 52) u116 116),(R u101 (R u99 Z1995 99) 101),(R u101 (R u99 Z1995 99) 101)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4118 u76 76)⟩,⟨⟨(R u24 Z1152 24),(R Z6418 u85 85),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R u108 (R Z2274 u76 76) 108) u112 112),Z7166,(R (R u108 (R Z2274 u76 76) 108) u112 112),(R (R u108 (R Z2274 u76 76) 108) u112 112)⟩,Z3257,(R Z4522 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4626,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6616 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2329,(R Z7224 u85 85),Z2329,Z2329⟩,(R Z3311 u112 112)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z5399 u56 56) u112 112),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1500,(R Z6807 u85 85),Z1500,Z1500⟩,⟨(R u99 Z2639 99),Z7545,(R u99 Z2639 99),(R u99 Z2639 99)⟩,Z3563⟩,⟨⟨(R u78 Z654 78),(R Z5621 u56 56),(R u78 Z654 78),(R u78 Z654 78)⟩,⟨(R u108 (R u99 Z1853 99) 108),(R (R Z6928 u52 52) u116 116),(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,⟨(R (R Z2908 u88 88) u116 116),(R (R Z7759 u52 52) u116 116),(R (R Z2908 u88 88) u116 116),(R (R Z2908 u88 88) u116 116)⟩,Z3811⟩,⟨⟨(R u27 Z941 27),Z6011,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2096 121),Z7065,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3143 121),(R Z4299 u56 56)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4722,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1355,Z6715,Z1355,Z1355⟩,⟨Z2392,(R (R Z7283 u52 52) u116 116),Z2392,Z2392⟩,Z3351⟩,⟨⟨Z326,(R (R Z5439 u22 22) u56 56),Z326,Z326⟩,⟨(R u27 Z1565 27),(R (R Z6844 u52 52) u116 116),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z7589 u85 85),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3615⟩,⟨⟨(R u78 Z715 78),(R Z5708 u96 96),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u101 Z1895 101),(R Z6965 u85 85),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2938 121),(R (R Z7812 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩,Z3854⟩,⟨⟨(R u24 Z1000 24),Z6083,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u108 Z2145 108),(R (R (R Z7103 u52 52) u85 85) u116 116),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3187,Z4374⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5052 u56 56) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z1388 91),Z6742,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z7358 u52 52) u116 116),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,Z3403⟩,⟨⟨(R u65 Z443 65),(R Z5464 u22 22),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1734 u38 38),Z6877,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2799,(R Z7621 u85 85),Z2799,Z2799⟩,Z3668⟩,⟨⟨(R u65 Z859 65),Z5788,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 Z1941 101),Z7000,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2976 121),(R (R Z7850 u52 52) u116 116),(R u121 Z2976 121),(R u121 Z2976 121)⟩,(R (R Z4062 u22 22) u76 76)⟩,⟨⟨Z1068,(R (R Z6219 u52 52) u116 116),Z1068,Z1068⟩,⟨(R u108 (R u99 Z2198 99) 108),Z7147,(R u108 (R u99 Z2198 99) 108),(R u108 (R u99 Z2198 99) 108)⟩,Z3209,(R Z4454 u56 56)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R Z5313 u22 22),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u91 Z1429 91),Z6768,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2563 u52 52),(R Z7493 u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3467⟩,⟨⟨(R u27 Z520 27),(R Z5506 u22 22),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6899,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨Z2839,(R (R Z7723 u52 52) u116 116),Z2839,Z2839⟩,Z3749⟩,⟨⟨Z920,Z5958,Z920,Z920⟩,⟨(R u101 Z1999 101),(R (R Z7031 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R Z3074 u52 52),(R Z4214 u79 79)⟩,⟨⟨Z1164,(R (R (R Z6433 u52 52) u85 85) u116 116),Z1164,Z1164⟩,⟨(R u37 Z2281 37),Z7171,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3262,(R Z4542 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4642,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6659 u52 52) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2353 u14 14) u38 38),Z7249,(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R Z5413 u56 56),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1513,(R Z6813 u85 85),Z1513,Z1513⟩,⟨(R u37 Z2710 37),Z7555,(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3572⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z5639 u56 56),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u108 Z1862 108),Z6948,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2918 57),(R (R Z7763 u52 52) u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩,Z3817⟩,⟨⟨(R u91 Z964 91),(R (R Z6016 u52 52) u116 116),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u121 Z2109 121),Z7084,(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3155,(R Z4314 u22 22)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4955 u22 22) u76 76) u96 96),Z35,Z35⟩,⟨(R u27 Z1367 27),Z6725,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2403,(R (R Z7288 u52 52) u116 116),Z2403,Z2403⟩,Z3372⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R (R Z5447 u22 22) u112 112),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u91 Z1590 91),Z6858,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z7594 u85 85),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,Z3632⟩,⟨⟨Z735,(R (R Z5721 u56 56) u96 96),Z735,Z735⟩,⟨(R u101 Z1902 101),(R Z6969 u85 85),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2943 121),(R (R Z7833 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z3863⟩,⟨⟨(R Z1013 u52 52),(R (R Z6088 u52 52) u116 116),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u108 Z2155 108),Z7122,(R u108 Z2155 108),(R u108 Z2155 108)⟩,Z3195,(R Z4394 u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5214 u22 22) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u91 Z1393 91),Z6748,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u57 Z2493 57),Z7372,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3432⟩,⟨⟨Z459,(R (R Z5474 u22 22) u112 112),Z459,Z459⟩,⟨Z1756,Z6881,Z1756,Z1756⟩,⟨Z2803,(R Z7625 u85 85),Z2803,Z2803⟩,Z3691⟩,⟨⟨Z887,(R (R Z5819 u56 56) u112 112),Z887,Z887⟩,⟨(R u37 Z1961 37),Z7013,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2980 121),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨Z1141,(R (R Z6277 u52 52) u116 116),Z1141,Z1141⟩,⟨(R u99 Z2207 99),Z7151,(R u99 Z2207 99),(R u99 Z2207 99)⟩,Z3234,Z4474⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z5320 u22 22) u112 112),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1455,Z6774,Z1455,Z1455⟩,⟨Z2584,Z7516,Z2584,Z2584⟩,Z3495⟩,⟨⟨(R u91 Z558 91),(R (R Z5538 u56 56) u96 96),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6904 u85 85),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨Z2849,(R (R Z7729 u52 52) u116 116),Z2849,Z2849⟩,Z3756⟩,⟨⟨Z924,(R Z5978 u85 85),Z924,Z924⟩,⟨(R (R Z2032 u38 38) u56 56),Z7037,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u108 Z3097 108),(R Z4246 u79 79)⟩,⟨⟨(R (R Z1196 u85 85) u88 88),(R (R Z6518 u52 52) u116 116),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),Z7205,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267,(R Z4562 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4659 u56 56) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1330,(R (R Z6689 u52 52) u116 116),Z1330,Z1330⟩,⟨(R u78 Z2374 78),Z7256,(R u78 Z2374 78),(R u78 Z2374 78)⟩,Z3321⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R Z5422 u22 22),(R (R (R Z270 u8 8) u22 22) u38 38),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨Z1535,(R Z6817 u85 85),Z1535,Z1535⟩,⟨(R u37 Z2720 37),Z7559,(R u37 Z2720 37),(R u37 Z2720 37)⟩,Z3578⟩,⟨⟨(R u78 Z707 78),(R (R Z5656 u96 96) u112 112),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u37 Z1882 37),Z6954,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2928 57),(R (R Z7804 u52 52) u116 116),(R u57 Z2928 57),(R u57 Z2928 57)⟩,Z3825⟩,⟨⟨(R u91 Z977 91),Z6022,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2124,Z7090,Z2124,Z2124⟩,Z3173,(R Z4334 u22 22)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4964 u22 22) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1379 91),Z6729,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2430 u79 79) u112 112),(R Z7324 u85 85),(R (R Z2430 u79 79) u112 112),(R (R Z2430 u79 79) u112 112)⟩,Z3378⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5454 u22 22) u96 96),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u24 Z1615 24),Z6869,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨Z2791,(R Z7607 u85 85),Z2791,Z2791⟩,Z3639⟩,⟨⟨Z742,(R (R Z5737 u96 96) u112 112),Z742,Z742⟩,⟨(R u101 Z1933 101),(R (R Z6988 u52 52) u116 116),(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R u57 Z2950 57),(R (R Z7837 u52 52) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z3875⟩,⟨⟨(R (R Z1037 u88 88) u116 116),Z6146,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z2161,Z7129,Z2161,Z2161⟩,Z3199,Z4414⟩⟩,⟨⟨⟨Z88,(R (R Z5221 u22 22) u79 79),Z88,Z88⟩,⟨(R u27 Z1397 27),Z6756,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u121 Z2525 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3437⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5490 u22 22) u56 56) u112 112),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1762 u97 97),(R Z6888 u85 85),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2827 u56 56),(R (R (R Z7629 u52 52) u85 85) u116 116),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3697⟩,⟨⟨(R Z906 u22 22),(R Z5850 u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1974 37),(R (R Z7023 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4098 u76 76)⟩,⟨⟨(R Z1146 u85 85),(R (R Z6386 u52 52) u116 116),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u108 Z2263 108),Z7162,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3246,Z4506⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5328,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1469,Z6796,Z1469,Z1469⟩,⟨(R Z2588 u116 116),Z7526,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3519⟩,⟨⟨Z634,(R Z5591 u112 112),Z634,Z634⟩,⟨(R (R (R Z1842 u35 35) u44 44) u52 52),Z6912,(R (R (R Z1842 u35 35) u44 44) u52 52),(R (R (R Z1842 u35 35) u44 44) u52 52)⟩,⟨Z2855,Z7745,Z2855,Z2855⟩,Z3762⟩,⟨⟨Z929,Z5991,Z929,Z929⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z7050,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u57 Z3112 57),Z4262⟩,⟨⟨(R u24 Z1206 24),Z6551,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2310 101),(R (R Z7211 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3274,Z4586⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4614,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6613 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2320 101),(R Z7219 u85 85),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3288 u56 56)⟩,⟨⟨(R u72 Z186 72),(R (R Z5366 u96 96) u112 112),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1496,Z6803,Z1496,Z1496⟩,⟨Z2594,Z7541,Z2594,Z2594⟩,Z3546⟩,⟨⟨Z644,(R Z5610 u112 112),Z644,Z644⟩,⟨(R u99 Z1848 99),Z6924,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2893,Z7756,Z2893,Z2893⟩,Z3791⟩,⟨⟨Z934,Z6006,Z934,Z934⟩,⟨(R u57 Z2070 57),Z7060,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3137 121),(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4702,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1351,(R (R Z6698 u52 52) u116 116),Z1351,Z1351⟩,⟨Z2388,Z7270,Z2388,Z2388⟩,Z3337⟩,⟨⟨(R Z322 u8 8),(R (R Z5432 u22 22) u96 96),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u27 Z1554 27),Z6840,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2740 101),(R Z7578 u85 85),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3603⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5694 u56 56),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u101 Z1891 101),(R Z6960 u85 85),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2934 121),Z7809,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z3839⟩,⟨⟨(R u24 Z990 24),Z6063,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z2137,(R Z7099 u85 85),Z2137,Z2137⟩,Z3180,(R Z4358 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5020 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1384 91),(R Z6735 u85 85),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2438,(R (R Z7349 u52 52) u116 116),Z2438,Z2438⟩,Z3388⟩,⟨⟨(R u65 Z434 65),(R (R Z5461 u22 22) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6874 u52 52) u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2796,(R Z7618 u85 85),Z2796,Z2796⟩,Z3661⟩,⟨⟨(R u1 Z842 1),(R (R Z5770 u56 56) u112 112),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u101 Z1938 101),(R (R Z6997 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z2973 121),(R (R Z7845 u52 52) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩,Z3888⟩,⟨⟨(R Z1065 u22 22),(R Z6181 u85 85),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R (R Z2194 u35 35) u44 44),Z7135,(R (R Z2194 u35 35) u44 44),(R (R Z2194 u35 35) u44 44)⟩,Z3206,Z4438⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5264 u56 56) u79 79) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z1404 27),Z6762,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2547,(R (R Z7393 u52 52) u116 116),Z2547,Z2547⟩,Z3447⟩,⟨⟨(R u78 Z504 78),(R (R Z5503 u22 22) u56 56),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u99 Z1801 99),Z6896,(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2833,Z7695,Z2833,Z2833⟩,Z3743⟩,⟨⟨Z914,(R Z5870 u56 56),Z914,Z914⟩,⟨(R u101 (R u99 Z1996 99) 101),Z7028,(R u101 (R u99 Z1996 99) 101),(R u101 (R u99 Z1996 99) 101)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4190 u79 79)⟩,⟨⟨(R u24 Z1154 24),(R Z6425 u85 85),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u108 (R Z2275 u76 76) 108) u112 112),(R (R Z7167 u52 52) u116 116),(R (R u108 (R Z2275 u76 76) 108) u112 112),(R (R u108 (R Z2275 u76 76) 108) u112 112)⟩,Z3258,(R (R Z4526 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4630,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6618,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2341,(R Z7225 u85 85),Z2341,Z2341⟩,(R Z3312 u96 96)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z5401 u112 112),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1501,(R Z6808 u85 85),Z1501,Z1501⟩,⟨(R Z2642 u116 116),Z7552,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3564⟩,⟨⟨Z663,(R Z5628 u56 56),Z663,Z663⟩,⟨(R u108 Z1855 108),Z6929,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2909 u88 88),Z7760,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3813⟩,⟨⟨(R u27 Z945 27),(R (R Z6013 u52 52) u116 116),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2100 121),Z7066,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 Z3144 121),Z4302⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4726,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1356,(R Z6718 u85 85),Z1356,Z1356⟩,⟨Z2398,Z7285,Z2398,Z2398⟩,Z3352⟩,⟨⟨(R Z352 u79 79),(R Z5441 u22 22),(R Z352 u79 79),(R Z352 u79 79)⟩,⟨(R u27 Z1566 27),Z6845,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R Z7591 u85 85),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,Z3616⟩,⟨⟨(R u78 Z716 78),(R (R Z5713 u56 56) u96 96),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u101 Z1896 101),(R Z6966 u85 85),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u121 Z2939 121),(R (R Z7813 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩,Z3859⟩,⟨⟨(R u24 Z1001 24),(R (R Z6085 u52 52) u116 116),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u108 Z2147 108),(R Z7104 u85 85),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3188,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5204 u56 56) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u91 Z1389 91),Z6743,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2460 u16 16) u44 44),Z7360,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3413⟩,⟨⟨(R u65 Z447 65),(R (R Z5466 u22 22) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1735 u38 38),(R (R Z6878 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2800,(R Z7622 u85 85),Z2800,Z2800⟩,Z3670⟩,⟨⟨(R u65 Z866 65),(R (R Z5798 u56 56) u112 112),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1957,Z7010,Z1957,Z1957⟩,⟨(R u121 Z2977 121),(R (R Z7851 u52 52) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4066 u76 76)⟩,⟨⟨Z1138,Z6225,Z1138,Z1138⟩,⟨(R u108 (R u99 Z2201 99) 108),(R (R Z7148 u52 52) u116 116),(R u108 (R u99 Z2201 99) 108),(R u108 (R u99 Z2201 99) 108)⟩,Z3210,Z4462⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5314 u22 22),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1446 u76 76) u96 96),Z6769,(R (R Z1446 u76 76) u96 96),(R (R Z1446 u76 76) u96 96)⟩,⟨Z2573,(R Z7495 u85 85),Z2573,Z2573⟩,Z3477⟩,⟨⟨(R u27 Z522 27),(R Z5507 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6900,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨Z2840,Z7725,Z2840,Z2840⟩,Z3750⟩,⟨⟨Z921,Z5960,Z921,Z921⟩,⟨(R u101 Z2000 101),(R (R Z7032 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R (R Z3076 u44 44) u52 52),(R Z4218 u79 79)⟩,⟨⟨Z1193,(R (R (R Z6434 u52 52) u85 85) u116 116),Z1193,Z1193⟩,⟨(R u37 Z2284 37),Z7180,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3263,(R Z4546 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4646,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1307,Z6665,Z1307,Z1307⟩,⟨(R (R Z2354 u14 14) u38 38),(R (R Z7253 u52 52) u116 116),(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z5414 u56 56),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1521 u14 14) u22 22),(R (R (R Z6814 u52 52) u85 85) u116 116),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨(R u37 Z2712 37),Z7556,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3574⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z5647 u56 56),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨(R u37 Z1879 37),Z6949,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2920 57),(R (R Z7764 u52 52) u116 116),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3820⟩,⟨⟨(R u91 Z967 91),Z6017,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z2112 u97 97),Z7085,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3158,(R Z4318 u22 22)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4956 u22 22) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z1369 27),Z6726,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2404,(R (R Z7289 u52 52) u116 116),Z2404,Z2404⟩,Z3373⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5450 u22 22) u56 56),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1592 91),(R (R Z6859 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2783,(R Z7595 u85 85),Z2783,Z2783⟩,Z3633⟩,⟨⟨Z737,(R (R (R Z5734 u56 56) u96 96) u112 112),Z737,Z737⟩,⟨(R u101 Z1903 101),(R Z6970 u85 85),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z2945 121),Z7834,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z3866⟩,⟨⟨Z1018,Z6094,Z1018,Z1018⟩,⟨(R u108 Z2157 108),Z7123,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3196,(R Z4406 u56 56)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5215 u22 22) u79 79) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1394,Z6750,Z1394,Z1394⟩,⟨(R u57 Z2499 57),(R (R Z7373 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3433⟩,⟨⟨Z462,(R Z5479 u22 22),Z462,Z462⟩,⟨(R Z1759 u97 97),Z6882,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2804,(R Z7626 u85 85),Z2804,Z2804⟩,Z3692⟩,⟨⟨Z892,(R (R Z5847 u56 56) u112 112),Z892,Z892⟩,⟨(R u37 Z1962 37),Z7014,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2981 121),(R Z4086 u76 76)⟩,⟨⟨(R (R Z1142 u85 85) u88 88),(R (R Z6278 u52 52) u116 116),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u108 Z2251 108),Z7158,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3239,Z4482⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z5323 u22 22) u56 56),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1457,(R (R Z6775 u52 52) u116 116),Z1457,Z1457⟩,⟨Z2585,(R (R Z7518 u52 52) u116 116),Z2585,Z2585⟩,Z3496⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z5544 u112 112),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1818,Z6906,Z1818,Z1818⟩,⟨Z2850,Z7742,Z2850,Z2850⟩,Z3758⟩,⟨⟨Z926,Z5986,Z926,Z926⟩,⟨(R (R Z2033 u8 8) u38 38),Z7039,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R Z3100 u116 116),(R Z4254 u22 22)⟩,⟨⟨(R (R Z1197 u85 85) u88 88),Z6527,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u37 Z2296 37),Z7207,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3268,Z4566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4662 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1331,(R (R Z6690 u52 52) u116 116),Z1331,Z1331⟩,⟨(R Z2376 u112 112),Z7266,(R Z2376 u112 112),(R Z2376 u112 112)⟩,Z3322⟩,⟨⟨(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R Z5424 u22 22) u112 112),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38),(R (R (R (R Z271 u8 8) u14 14) u22 22) u38 38)⟩,⟨(R u78 Z1536 78),Z6829,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u101 Z2729 101),Z7560,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3579⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5659 u56 56) u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u37 Z1883 37),(R (R Z6955 u52 52) u116 116),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2929 57),Z7805,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z3830⟩,⟨⟨(R u91 Z980 91),Z6026,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2126,(R (R Z7091 u52 52) u116 116),Z2126,Z2126⟩,Z3174,(R (R Z4342 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4965 u22 22) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1380 91),Z6730,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2431 u79 79) u112 112),(R Z7326 u85 85),(R (R Z2431 u79 79) u112 112),(R (R Z2431 u79 79) u112 112)⟩,Z3380⟩,⟨⟨(R u1 Z411 1),(R (R Z5455 u22 22) u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u24 Z1621 24),(R (R Z6870 u52 52) u116 116),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2792,(R (R (R Z7608 u52 52) u85 85) u116 116),Z2792,Z2792⟩,Z3641⟩,⟨⟨Z744,(R (R Z5747 u56 56) u96 96),Z744,Z744⟩,⟨(R u101 Z1934 101),Z6990,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u57 Z2952 57),(R (R Z7838 u52 52) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩,Z3879⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R (R Z6153 u52 52) u116 116),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z2163,Z7131,Z2163,Z2163⟩,Z3201,Z4422⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5237 u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u27 Z1398 27),Z6758,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u121 Z2529 121),(R (R Z7388 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3439⟩,⟨⟨(R Z481 u14 14),(R (R Z5491 u22 22) u112 112),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1763 u97 97),Z6890,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R Z2829 u56 56),(R Z7630 u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3706⟩,⟨⟨(R Z909 u22 22),(R Z5851 u112 112),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u101 (R u99 Z1985 99) 101),Z7024,(R u101 (R u99 Z1985 99) 101),(R u101 (R u99 Z1985 99) 101)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4102 u76 76)⟩,⟨⟨(R Z1147 u88 88),(R (R Z6387 u52 52) u116 116),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z7163 u52 52) u116 116),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3247,Z4510⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5336 u56 56),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1477,Z6798,Z1477,Z1477⟩,⟨(R Z2589 u116 116),(R (R Z7527 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3521⟩,⟨⟨(R Z639 u14 14),(R Z5594 u56 56),(R Z639 u14 14),(R Z639 u14 14)⟩,⟨(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R Z6913 u52 52) u116 116),(R (R (R Z1843 u35 35) u44 44) u52 52),(R (R (R Z1843 u35 35) u44 44) u52 52)⟩,⟨Z2856,Z7746,Z2856,Z2856⟩,Z3763⟩,⟨⟨Z930,Z5997,Z930,Z930⟩,⟨(R u72 Z2044 72),Z7051,(R u72 Z2044 72),(R u72 Z2044 72)⟩,(R u57 Z3117 57),Z4266⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R (R Z6554 u52 52) u116 116),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R u101 Z2311 101),Z7213,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3276,Z4590⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4618,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6614 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2322 101),(R Z7222 u85 85),(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3291⟩,⟨⟨(R Z191 u76 76),(R (R Z5369 u56 56) u96 96),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1498 u85 85),Z6804,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z7542 u52 52) u116 116),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3547⟩,⟨⟨(R u78 Z650 78),Z5615,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨(R u108 (R u99 Z1849 99) 108),Z6926,(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,⟨Z2899,Z7757,Z2899,Z2899⟩,Z3792⟩,⟨⟨Z935,Z6007,Z935,Z935⟩,⟨Z2086,Z7062,Z2086,Z2086⟩,(R u121 Z3138 121),Z4294⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4710 u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1353,Z6713,Z1353,Z1353⟩,⟨Z2389,Z7271,Z2389,Z2389⟩,Z3339⟩,⟨⟨(R Z323 u8 8),(R Z5434 u22 22),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u27 Z1559 27),Z6842,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2753,(R Z7582 u85 85),Z2753,Z2753⟩,Z3613⟩,⟨⟨(R u80 (R u78 Z713 78) 80),(R Z5702 u56 56),(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u101 Z1892 101),(R Z6961 u85 85),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2935 121),Z7810,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z3840⟩,⟨⟨Z992,Z6070,Z992,Z992⟩,⟨(R Z2140 u44 44),(R Z7101 u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,Z3181,(R Z4362 u22 22)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5038 u56 56) u76 76) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1385 91),Z6737,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2443,Z7356,Z2443,Z2443⟩,Z3390⟩,⟨⟨(R u65 Z437 65),(R (R Z5462 u22 22) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1712,Z6875,Z1712,Z1712⟩,⟨Z2797,(R (R (R Z7619 u52 52) u85 85) u116 116),Z2797,Z2797⟩,Z3663⟩,⟨⟨(R u1 Z849 1),(R Z5773 u112 112),(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u101 Z1939 101),Z6998,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2974 121),Z7846,(R u121 Z2974 121),(R u121 Z2974 121)⟩,Z3891⟩,⟨⟨(R Z1066 u22 22),Z6202,(R Z1066 u22 22),(R Z1066 u22 22)⟩,⟨(R (R Z2195 u35 35) u44 44),Z7136,(R (R Z2195 u35 35) u44 44),(R (R Z2195 u35 35) u44 44)⟩,Z3207,(R Z4442 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5294 u56 56) u79 79) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1422 91),Z6763,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2558,(R (R Z7394 u52 52) u116 116),Z2558,Z2558⟩,Z3449⟩,⟨⟨(R Z509 u76 76),(R (R Z5504 u22 22) u56 56),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u99 Z1808 99),(R (R Z6897 u52 52) u116 116),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨Z2834,(R (R Z7708 u52 52) u116 116),Z2834,Z2834⟩,Z3746⟩,⟨⟨Z916,(R Z5871 u56 56),Z916,Z916⟩,⟨(R u101 (R u99 Z1997 99) 101),Z7029,(R u101 (R u99 Z1997 99) 101),(R u101 (R u99 Z1997 99) 101)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4198 u79 79)⟩,⟨⟨(R u24 Z1156 24),(R Z6426 u85 85),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2276,(R (R Z7168 u52 52) u116 116),Z2276,Z2276⟩,Z3259,(R Z4530 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4634 u56 56),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6622,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),(R Z7226 u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u37 (R u1 Z213 1) 37),(R Z5402 u112 112),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1504,(R Z6810 u85 85),Z1504,Z1504⟩,⟨Z2700,(R (R Z7553 u52 52) u116 116),Z2700,Z2700⟩,Z3569⟩,⟨⟨(R Z670 u79 79),(R (R Z5634 u56 56) u112 112),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1857,Z6931,Z1857,Z1857⟩,⟨(R (R Z2910 u88 88) u116 116),Z7761,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3814⟩,⟨⟨(R u27 Z947 27),(R (R Z6014 u52 52) u116 116),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u121 Z2102 121),Z7067,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u121 Z3149 121),Z4306⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4730,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1357,Z6721,Z1357,Z1357⟩,⟨Z2400,Z7286,Z2400,Z2400⟩,Z3353⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5442 u22 22),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u27 Z1570 27),Z6846,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R Z7592 u85 85),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,Z3619⟩,⟨⟨(R u78 Z717 78),(R Z5716 u96 96),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u101 Z1897 101),(R (R (R Z6967 u52 52) u85 85) u116 116),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u121 Z2940 121),(R (R Z7814 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z3860⟩,⟨⟨Z1003,(R (R Z6086 u52 52) u116 116),Z1003,Z1003⟩,⟨Z2152,(R Z7106 u85 85),Z2152,Z2152⟩,Z3192,Z4386⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5209 u22 22) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z1390 91),(R (R Z6744 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2488,Z7361,Z2488,Z2488⟩,Z3415⟩,⟨⟨(R u65 Z450 65),(R (R Z5469 u22 22) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1737 u38 38),(R (R Z6879 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2801,(R (R (R Z7623 u52 52) u85 85) u116 116),Z2801,Z2801⟩,Z3689⟩,⟨⟨(R Z878 u85 85),(R Z5812 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1958,Z7011,Z1958,Z1958⟩,(R u121 Z2978 121),(R Z4070 u76 76)⟩,⟨⟨Z1139,(R Z6241 u85 85),Z1139,Z1139⟩,⟨(R u108 Z2203 108),Z7149,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3211,Z4466⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5317 u22 22),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1447,Z6771,Z1447,Z1447⟩,⟨Z2574,(R Z7496 u85 85),Z2574,Z2574⟩,Z3489⟩,⟨⟨(R u27 Z531 27),(R Z5508 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6901,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨Z2841,(R (R Z7727 u52 52) u116 116),Z2841,Z2841⟩,Z3752⟩,⟨⟨Z922,Z5962,Z922,Z922⟩,⟨Z2011,(R (R Z7033 u52 52) u116 116),Z2011,Z2011⟩,(R u108 Z3090 108),(R (R Z4226 u79 79) u112 112)⟩,⟨⟨Z1194,(R (R (R Z6436 u52 52) u85 85) u116 116),Z1194,Z1194⟩,⟨(R u37 Z2285 37),(R (R Z7184 u52 52) u116 116),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3264,(R Z4550 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4650 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1324,(R (R Z6674 u52 52) u116 116),Z1324,Z1324⟩,⟨(R (R Z2355 u14 14) u38 38),Z7254,(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,Z3317⟩,⟨⟨Z247,(R Z5418 u22 22),Z247,Z247⟩,⟨(R (R Z1524 u14 14) u22 22),(R Z6815 u85 85),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨(R u37 Z2714 37),(R (R Z7557 u52 52) u116 116),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3575⟩,⟨⟨(R u80 (R u78 Z701 78) 80),(R Z5648 u56 56),(R u80 (R u78 Z701 78) 80),(R u80 (R u78 Z701 78) 80)⟩,⟨(R u37 Z1880 37),Z6951,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2924 57),(R (R Z7765 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3823⟩,⟨⟨(R u91 Z970 91),Z6018,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z2117,Z7087,Z2117,Z2117⟩,Z3166,(R Z4322 u22 22)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4959 u22 22) u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z1377 27),(R (R Z6727 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2420,(R (R Z7316 u52 52) u116 116),Z2420,Z2420⟩,Z3375⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5451 u22 22),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1597 91),Z6860,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2784,(R Z7596 u85 85),Z2784,Z2784⟩,Z3635⟩,⟨⟨Z738,(R (R Z5735 u96 96) u112 112),Z738,Z738⟩,⟨(R u101 (R Z1904 u97 97) 101),Z6982,(R u101 (R Z1904 u97 97) 101),(R u101 (R Z1904 u97 97) 101)⟩,⟨Z2946,Z7835,Z2946,Z2946⟩,Z3868⟩,⟨⟨Z1029,Z6102,Z1029,Z1029⟩,⟨(R u108 Z2158 108),(R (R Z7124 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3197,(R Z4407 u56 56)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5218 u22 22) u56 56) u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u27 Z1395 27),(R Z6751 u85 85),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u121 Z2516 121),Z7375,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3434⟩,⟨⟨Z463,(R (R Z5481 u22 22) u112 112),Z463,Z463⟩,⟨(R Z1760 u97 97),Z6884,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2805,(R (R (R Z7627 u52 52) u85 85) u116 116),Z2805,Z2805⟩,Z3694⟩,⟨⟨Z898,(R (R Z5848 u56 56) u112 112),Z898,Z898⟩,⟨(R u37 Z1972 37),Z7015,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2982 121),(R Z4090 u76 76)⟩,⟨⟨(R (R Z1144 u85 85) u88 88),Z6285,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u108 Z2252 108),(R (R Z7159 u52 52) u116 116),(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3240,(R Z4486 u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5325 u22 22),Z141,Z141⟩,⟨Z1461,Z6776,Z1461,Z1461⟩,⟨Z2586,Z7520,Z2586,Z2586⟩,Z3508⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5568 u56 56) u112 112),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1831,Z6907,Z1831,Z1831⟩,⟨Z2852,Z7743,Z2852,Z2852⟩,Z3759⟩,⟨⟨Z927,Z5989,Z927,Z927⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z7043,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,Z3105,(R Z4255 u22 22)⟩,⟨⟨(R (R Z1198 u85 85) u88 88),Z6538,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),Z7209,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3270,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4666 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1344,(R (R Z6691 u52 52) u116 116),Z1344,Z1344⟩,⟨Z2382,Z7267,Z2382,Z2382⟩,Z3323⟩,⟨⟨(R (R (R Z272 u14 14) u22 22) u38 38),(R Z5425 u22 22),(R (R (R Z272 u14 14) u22 22) u38 38),(R (R (R Z272 u14 14) u22 22) u38 38)⟩,⟨(R u78 Z1545 78),Z6833,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u101 Z2732 101),(R (R Z7561 u52 52) u116 116),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3593⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R Z5668 u56 56),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u37 Z1885 37),Z6956,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2931 121),Z7806,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3833⟩,⟨⟨(R u91 Z982 91),Z6030,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2134,Z7093,Z2134,Z2134⟩,Z3177,(R (R Z4343 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5002 u76 76) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1381 91),Z6731,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2432 u79 79) u112 112),(R (R (R Z7328 u52 52) u85 85) u116 116),(R (R Z2432 u79 79) u112 112),(R (R Z2432 u79 79) u112 112)⟩,Z3382⟩,⟨⟨(R u1 Z417 1),(R (R (R Z5457 u22 22) u96 96) u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u24 Z1624 24),Z6871,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2793,(R Z7609 u85 85),Z2793,Z2793⟩,Z3652⟩,⟨⟨(R Z749 u16 16),(R (R Z5748 u56 56) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u101 Z1935 101),Z6993,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u57 Z2953 57),(R (R Z7839 u52 52) u116 116),(R u57 Z2953 57),(R u57 Z2953 57)⟩,Z3880⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R (R Z6154 u52 52) u116 116),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z2168,Z7132,Z2168,Z2168⟩,Z3202,(R Z4426 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5243 u56 56) u79 79),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u27 Z1399 27),Z6759,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u121 Z2532 121),Z7390,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3441⟩,⟨⟨(R Z484 u14 14),(R (R Z5492 u22 22) u112 112),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u99 Z1796 99),Z6891,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2830 u56 56),(R Z7631 u85 85),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3713⟩,⟨⟨Z910,(R Z5852 u112 112),Z910,Z910⟩,⟨(R u101 Z1986 101),Z7025,(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4106 u56 56) u76 76)⟩,⟨⟨Z1148,(R (R Z6388 u52 52) u116 116),Z1148,Z1148⟩,⟨(R (R u108 (R Z2271 u76 76) 108) u112 112),Z7164,(R (R u108 (R Z2271 u76 76) 108) u112 112),(R (R u108 (R Z2271 u76 76) 108) u112 112)⟩,Z3251,(R Z4514 u96 96)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5348 u56 56),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1489,Z6800,Z1489,Z1489⟩,⟨(R Z2590 u116 116),Z7528,(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3524⟩,⟨⟨(R Z640 u14 14),(R (R Z5601 u96 96) u112 112),(R Z640 u14 14),(R Z640 u14 14)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6914,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2858,Z7747,Z2858,Z2858⟩,Z3764⟩,⟨⟨Z931,Z5998,Z931,Z931⟩,⟨(R u72 Z2056 72),Z7052,(R u72 Z2056 72),(R u72 Z2056 72)⟩,(R u57 Z3118 57),(R Z4270 u96 96)⟩,⟨⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R Z6556 u52 52) u116 116),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2313 101),Z7214,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3277,(R Z4594 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4622 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6615 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2325,(R (R (R Z7223 u52 52) u85 85) u116 116),Z2325,Z2325⟩,Z3301⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5375 u112 112),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1499 u85 85),Z6805,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u99 Z2632 99),Z7544,(R u99 Z2632 99),(R u99 Z2632 99)⟩,Z3550⟩,⟨⟨(R u78 Z651 78),Z5616,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨(R u99 Z1851 99),Z6927,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7758,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3810⟩,⟨⟨(R u27 Z938 27),Z6009,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u121 Z2093 121),(R (R Z7064 u52 52) u116 116),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3142 121),(R Z4298 u56 56)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4714 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1354,Z6714,Z1354,Z1354⟩,⟨Z2391,(R (R Z7279 u52 52) u116 116),Z2391,Z2391⟩,Z3341⟩,⟨⟨(R Z324 u8 8),(R (R Z5436 u22 22) u112 112),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u27 Z1560 27),Z6843,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2758,(R (R (R Z7584 u52 52) u85 85) u116 116),Z2758,Z2758⟩,Z3614⟩,⟨⟨(R u78 Z714 78),(R Z5703 u56 56),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u101 Z1893 101),(R Z6963 u85 85),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2936 121),Z7811,(R u121 Z2936 121),(R u121 Z2936 121)⟩,Z3841⟩,⟨⟨(R u24 Z995 24),Z6078,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u108 Z2144 108),(R Z7102 u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3186,Z4370⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5040 u76 76) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u91 Z1387 91),Z6738,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2449,Z7357,Z2449,Z2449⟩,Z3401⟩,⟨⟨(R u65 Z441 65),(R (R Z5463 u22 22) u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1726,Z6876,Z1726,Z1726⟩,⟨Z2798,(R Z7620 u85 85),Z2798,Z2798⟩,Z3666⟩,⟨⟨Z852,(R Z5784 u56 56),Z852,Z852⟩,⟨(R u101 Z1940 101),Z6999,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2975 121),(R (R Z7849 u52 52) u116 116),(R u121 Z2975 121),(R u121 Z2975 121)⟩,(R Z4058 u76 76)⟩,⟨⟨(R Z1067 u22 22),(R (R Z6218 u52 52) u116 116),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u108 Z2197 108),Z7146,(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3208,Z4450⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5296 u79 79) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1424 91),(R Z6766 u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2560,(R Z7491 u85 85),Z2560,Z2560⟩,Z3460⟩,⟨⟨(R u27 Z518 27),(R (R Z5505 u22 22) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u99 Z1811 99),Z6898,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨Z2837,Z7721,Z2837,Z2837⟩,Z3747⟩,⟨⟨Z918,Z5954,Z918,Z918⟩,⟨(R u101 Z1998 101),Z7030,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4202 u79 79)⟩,⟨⟨(R u24 Z1158 24),(R Z6431 u85 85),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u37 Z2278 37),(R (R Z7169 u52 52) u116 116),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3260,(R (R Z4538 u56 56) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4638,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6658 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2351 u14 14) u38 38),(R (R Z7244 u52 52) u116 116),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z5412 u56 56),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1507,(R Z6812 u85 85),Z1507,Z1507⟩,⟨(R u37 Z2703 37),Z7554,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3570⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(R Z5636 u112 112),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R u108 Z1859 108),(R Z6946 u85 85),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2911 u88 88) u116 116),Z7762,(R (R Z2911 u88 88) u116 116),(R (R Z2911 u88 88) u116 116)⟩,Z3816⟩,⟨⟨(R u27 Z954 27),(R (R Z6015 u52 52) u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u121 Z2106 121),(R Z7082 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 Z3150 121),Z4310⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R (R Z4937 u22 22) u76 76),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z1358,Z6723,Z1358,Z1358⟩,⟨Z2401,(R (R Z7287 u52 52) u116 116),Z2401,Z2401⟩,Z3359⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5443 u22 22) u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u27 Z1572 27),Z6857,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7593 u52 52) u85 85) u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3620⟩,⟨⟨(R u78 Z722 78),(R (R Z5718 u96 96) u112 112),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u101 Z1901 101),(R Z6968 u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2942 121),Z7817,(R u121 Z2942 121),(R u121 Z2942 121)⟩,Z3861⟩,⟨⟨(R u24 Z1006 24),(R (R Z6087 u52 52) u116 116),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u108 Z2154 108),Z7118,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3193,Z4390⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5211 u22 22) u79 79) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1391 91),Z6746,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u57 Z2490 57),Z7371,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3417⟩,⟨⟨Z455,(R Z5471 u22 22),Z455,Z455⟩,⟨Z1755,(R (R Z6880 u52 52) u116 116),Z1755,Z1755⟩,⟨Z2802,(R Z7624 u85 85),Z2802,Z2802⟩,Z3690⟩,⟨⟨Z883,(R Z5813 u56 56),Z883,Z883⟩,⟨(R u37 Z1960 37),(R (R Z7012 u52 52) u116 116),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u121 Z2979 121),(R Z4074 u76 76)⟩,⟨⟨Z1140,Z6262,Z1140,Z1140⟩,⟨(R u108 (R u99 Z2205 99) 108),Z7150,(R u108 (R u99 Z2205 99) 108),(R u108 (R u99 Z2205 99) 108)⟩,Z3219,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R Z5318 u22 22),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1450,Z6773,Z1450,Z1450⟩,⟨Z2577,(R (R (R Z7497 u52 52) u85 85) u116 116),Z2577,Z2577⟩,Z3491⟩,⟨⟨(R u91 Z554 91),(R Z5528 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6903,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2847,(R (R Z7728 u52 52) u116 116),Z2847,Z2847⟩,Z3754⟩,⟨⟨Z923,Z5966,Z923,Z923⟩,⟨Z2016,Z7034,Z2016,Z2016⟩,(R u108 Z3094 108),(R Z4234 u79 79)⟩,⟨⟨(R (R Z1195 u85 85) u88 88),(R Z6442 u85 85),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z2290 37),Z7204,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3265,Z4554⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4658 u56 56) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1329,(R (R Z6675 u52 52) u116 116),Z1329,Z1329⟩,⟨Z2361,Z7255,Z2361,Z2361⟩,Z3319⟩,⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),(R Z5419 u22 22),(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨(R (R Z1525 u14 14) u22 22),(R Z6816 u85 85),(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨(R u37 Z2716 37),Z7558,(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3577⟩,⟨⟨(R u78 Z704 78),(R Z5649 u56 56),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u37 Z1881 37),Z6953,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2925 57),Z7803,(R u57 Z2925 57),(R u57 Z2925 57)⟩,Z3824⟩,⟨⟨(R u91 Z971 91),Z6019,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2122,Z7089,Z2122,Z2122⟩,Z3172,(R (R Z4326 u22 22) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4962 u22 22) u56 56) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z1378 91),Z6728,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2429 u112 112),(R Z7322 u85 85),(R Z2429 u112 112),(R Z2429 u112 112)⟩,Z3376⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R Z5452 u22 22),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6861,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2790,(R Z7606 u85 85),Z2790,Z2790⟩,Z3637⟩,⟨⟨Z739,(R (R Z5736 u96 96) u112 112),Z739,Z739⟩,⟨(R u101 Z1932 101),Z6986,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u57 Z2948 57),Z7836,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z3873⟩,⟨⟨(R Z1036 u88 88),Z6138,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u108 Z2159 108),Z7126,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3198,Z4410⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5220 u22 22) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u27 Z1396 27),Z6754,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u121 Z2519 121),Z7376,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3436⟩,⟨⟨Z475,(R Z5487 u22 22),Z475,Z475⟩,⟨(R Z1761 u97 97),Z6887,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨Z2806,(R (R (R Z7628 u52 52) u85 85) u116 116),Z2806,Z2806⟩,Z3696⟩,⟨⟨(R Z904 u22 22),(R (R Z5849 u56 56) u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 Z1973 37),Z7022,(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2998,(R (R Z4094 u76 76) u112 112)⟩,⟨⟨(R (R Z1145 u85 85) u88 88),(R (R Z6385 u52 52) u116 116),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u108 Z2257 108),Z7160,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3245,(R Z4498 u56 56)⟩⟩,⟨⟨⟨Z161,Z5327,Z161,Z161⟩,⟨Z1467,(R Z6793 u85 85),Z1467,Z1467⟩,⟨Z2587,Z7523,Z2587,Z2587⟩,Z3517⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R Z5582 u56 56),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1840 u35 35) u44 44),Z6909,(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,⟨Z2853,(R (R Z7744 u52 52) u116 116),Z2853,Z2853⟩,Z3760⟩,⟨⟨Z928,Z5990,Z928,Z928⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z7049 u52 52) u116 116),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u57 Z3106 57),Z4258⟩,⟨⟨(R Z1200 u85 85),Z6549,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2307 101),Z7210,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3271,Z4582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4670 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1347,(R (R Z6693 u52 52) u116 116),Z1347,Z1347⟩,⟨Z2385,(R (R Z7268 u52 52) u116 116),Z2385,Z2385⟩,Z3326⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z5430 u22 22),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u78 Z1546 78),(R (R Z6835 u52 52) u116 116),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u101 Z2734 101),(R (R Z7562 u52 52) u116 116),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3598⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R (R Z5689 u56 56) u112 112),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6957,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2932 121),Z7807,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3835⟩,⟨⟨Z985,(R Z6050 u85 85),Z985,Z985⟩,⟨Z2135,(R Z7096 u85 85),Z2135,Z2135⟩,Z3178,(R (R Z4354 u22 22) u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5005 u76 76) u96 96) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1382 91),Z6732,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2433 u79 79) u112 112),(R Z7329 u85 85),(R (R Z2433 u79 79) u112 112),(R (R Z2433 u79 79) u112 112)⟩,Z3384⟩,⟨⟨(R u1 Z424 1),(R (R Z5458 u22 22) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1629 u16 16),Z6872,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2794,(R Z7610 u85 85),Z2794,Z2794⟩,Z3658⟩,⟨⟨Z830,(R (R Z5749 u56 56) u96 96),Z830,Z830⟩,⟨(R u101 Z1936 101),Z6995,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2954 57),(R (R Z7843 u52 52) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩,Z3881⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R (R Z6156 u52 52) u116 116),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z2170,(R (R Z7133 u52 52) u116 116),Z2170,Z2170⟩,Z3204,Z4430⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5258 u79 79) u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1400 27),(R (R Z6760 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2537 u97 97),Z7391,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3443⟩,⟨⟨(R u78 Z491 78),(R (R Z5493 u22 22) u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u99 Z1799 99),Z6893,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2831 u56 56),Z7691,(R Z2831 u56 56),(R Z2831 u56 56)⟩,Z3716⟩,⟨⟨Z911,(R Z5858 u56 56),Z911,Z911⟩,⟨(R u101 Z1987 101),Z7026,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4114 u76 76)⟩,⟨⟨(R u24 Z1151 24),(R Z6405 u85 85),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R u108 (R Z2272 u76 76) 108) u112 112),Z7165,(R (R u108 (R Z2272 u76 76) 108) u112 112),(R (R u108 (R Z2272 u76 76) 108) u112 112)⟩,Z3252,(R Z4518 u96 96)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5356 u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1494 u85 85),Z6801,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2591 u116 116),Z7529,(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3525⟩,⟨⟨(R Z642 u14 14),(R (R Z5604 u56 56) u96 96),(R Z642 u14 14),(R Z642 u14 14)⟩,⟨(R u99 Z1845 99),Z6916,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2887,Z7754,Z2887,Z2887⟩,Z3780⟩,⟨⟨Z932,Z5999,Z932,Z932⟩,⟨(R Z2058 u112 112),Z7057,(R Z2058 u112 112),(R Z2058 u112 112)⟩,(R u121 Z3132 121),Z4278⟩,⟨⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z6606,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R u101 Z2316 101),(R Z7216 u85 85),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3280,Z4598⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26736 ok26736)
