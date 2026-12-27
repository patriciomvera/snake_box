import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s33942 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195229) (lf 57349) (lf 57349)) (node (lf 106113677910169) (lf 131951059927136) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695649) (lf 11006828580) (lf 141300197695649) (lf 141300197695649)) (node (lf 111830139851395718072385586) (lf 122055723565076) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9961448981879698046982) (lf 116561319952468) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101166412513444) (lf 9298185919634883772444) (lf 101166412513444) (lf 101166412513444)) (node (lf 1761493) (lf 76970377445384) (lf 1761493) (lf 1761493)) (node (lf 17114816699) (lf 1062937480237989920) (lf 17114816699) (lf 17114816699))) (node (node (lf 14429708439) (lf 954870334929666092) (lf 14429708439) (lf 14429708439)) (node (lf 9002839869819446395028) (lf 864785692898099244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 70925010329693) (lf 5903624713299868942348) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889590881) (lf 999920069864292422) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 121506572230805) (lf 136352529055840) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977629) (lf 135799081369608) (lf 35738221977629) (lf 35738221977629)) (node (lf 16846282987) (lf 84671925010446) (lf 16846282987) (lf 16846282987)) (lf 3277083))) (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (node (lf 1368227) (lf 1080947480969609240) (lf 1368227) (lf 1368227)) (node (lf 12027736546106338197510) (lf 1466438) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007157) (lf 87971265249306) (lf 2007157) (lf 2007157))) (node (node (lf 10805715085) (lf 963877532842246168) (lf 10805715085) (lf 10805715085)) (node (lf 59927477723173) (lf 8412490003615593103390) (lf 59927477723173) (lf 59927477723173)) (node (lf 14967087323) (lf 1071934784021839880) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768221) (lf 999889283538518052) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10805780629) (lf 1144021519413788718) (lf 10805780629) (lf 10805780629)) (node (lf 2023591) (lf 7896161328929044070458) (lf 2023591) (lf 2023591)) (node (lf 8634112179769926238370) (lf 9445426597056309575692) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304358969537)) (node (node (lf 8117414157133615939732) (lf 1144050657881211000) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103916399599773) (lf 16577036300) (lf 103916399599773) (lf 103916399599773)) (node (lf 13429788193594314358828) (lf 8781388847497343172622) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3539315) (lf 11074117765) (lf 11074117765)) (node (lf 99517413531813) (lf 756690505747988508) (lf 99517413531813) (lf 99517413531813)) (node (lf 6375989263) (lf 16577839214) (lf 6375989263) (lf 6375989263)) (node (lf 16980549813) (lf 8117414153830718210074) (lf 16980549813) (lf 16980549813))) (node (node (lf 46732801187861) (lf 107212853477404) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745419407) (lf 9150395800859894513704) (lf 11745419407) (lf 11745419407)) (node (lf 53332555767837) (lf 10737680392) (lf 53332555767837) (lf 53332555767837)) (node (lf 9445872513900345131196) (lf 15972810820) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 981871590655615122) (lf 1026927929907249210) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12416622745) (lf 1135012667535917120) (lf 12416622745) (lf 12416622745)) (node (lf 1892455) (lf 9395814412) (lf 1892455) (lf 1892455)) (lf 3318163)) (node (node (lf 86441664369572614550798358) (lf 1116979578671136798) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298010295745849426076) (lf 1112519959374577678) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 62129856929839) (lf 999877188910628878) (lf 62129856929839) (lf 62129856929839)) (lf 3350935))) (node (node (node (lf 122891) (lf 3383707) (lf 122891) (lf 122891)) (node (lf 2751782947) (lf 864776896805077020) (lf 2751782947) (lf 2751782947)) (node (lf 12544308434414017740820) (lf 135804584968260) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16712114361) (lf 103364830920736) (lf 16712114361) (lf 16712114361))) (node (node (lf 6641530511650192507012) (lf 1116999920575774750) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466515) (lf 9371900844932887904296) (lf 1466515) (lf 1466515)) (node (lf 138553297895580) (lf 1071960072789655560) (lf 138553297895580) (lf 138553297895580)) (node (lf 9445881521099734106302) (lf 140753461313646) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 33537319477269) (lf 1026937276360065108) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107355) (lf 1144040757645852768) (lf 12685107355) (lf 12685107355)) (node (lf 7584129065) (lf 8781641047976964751372) (lf 7584129065) (lf 7584129065)) (lf 3162383)) (node (node (lf 1318945) (lf 1135006071808557108) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 12013748250) (lf 12819325103) (lf 12819325103)) (node (lf 1144046262788374758) (lf 6051252713483388846100) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3342663)))) (node (node (node (node (lf 548871) (lf 3162463) (lf 548871) (lf 548871)) (node (lf 106113677861009) (lf 1135032460087623780) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231119008) (lf 135800692441124) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2007251) (lf 846758098370002964) (lf 2007251) (lf 2007251))) (node (node (lf 81605370723245044522893318) (lf 126456924602470) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12349415588) (lf 9372026939125384740892) (lf 12349415588) (lf 12349415588)) (node (lf 1761433) (lf 1062926485121237000) (lf 1761433) (lf 1761433)) (node (lf 2072701) (lf 8781650066171335786528) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 1035935128222482476) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515699) (lf 8486529189186280128556) (lf 1515699) (lf 1515699)) (node (lf 1585337444088922204) (lf 666609715362562060) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889394241) (lf 1071978764487606342) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 88521223348365) (lf 1080989267981631588) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570810925) (lf 1466376) (lf 68723570810925) (lf 68723570810925)) (node (lf 1941613) (lf 6936696425724523053070) (lf 1941613) (lf 1941613)) (lf 3440927))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 6641539521041959993372) (lf 29139809902627) (lf 29139809902627)) (node (lf 647179) (lf 14765416540) (lf 647179) (lf 647179)) (node (lf 8121131061) (lf 90170288537626) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812127763) (lf 1080971123154092056) (lf 1812127763) (lf 1812127763)) (node (lf 11611185293) (lf 9150539910550412492830) (lf 11611185293) (lf 11611185293)) (node (lf 14967070931) (lf 990873288056143880) (lf 14967070931) (lf 14967070931)) (node (lf 139105067049149) (lf 8707863092075386617892) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269787) (lf 963877534721294388) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 9150539925943575281722) (lf 4362543157) (lf 4362543157)) (node (lf 7315693637) (lf 720652910891106316) (lf 7315693637) (lf 7315693637)) (lf 141304224686273)) (node (node (lf 1302559) (lf 774704907478728732) (lf 1302559) (lf 1302559)) (node (lf 106115557138589) (lf 1112510063635562508) (lf 106115557138589) (lf 106115557138589)) (node (lf 139104396091621) (lf 120955809267726) (lf 139104396091621) (lf 139104396091621)) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3424633) (lf 1006706695) (lf 1006706695)) (node (lf 125905424130181) (lf 9150341751067296202780) (lf 125905424130181) (lf 125905424130181)) (node (lf 5839167571) (lf 17181892736) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040562678857908) (lf 999883785980395546) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 83418980840616371454885892) (lf 1116999920441557020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040452239) (lf 8412553059507934543912) (lf 16040452239) (lf 16040452239)) (node (lf 12839366271999406669852) (lf 999887084514967560) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9445872510601273245884) (lf 15838576710) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1286173) (lf 1135014320964337722) (lf 1286173) (lf 1286173)) (node (lf 16711688377) (lf 9372026958916594040896) (lf 16711688377) (lf 16711688377)) (node (lf 135255904018658) (lf 130851279847436) (lf 135255904018658) (lf 135255904018658)) (lf 3383707)) (node (node (lf 88521357582479) (lf 864783497096069160) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 16577101844) (lf 4362592287) (lf 4362592287)) (node (lf 69826438324327) (lf 8781641049076476379150) (lf 69826438324327) (lf 69826438324327)) (lf 3547567))) (node (node (node (lf 1206988890263601156) (lf 3178881) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6912598055) (lf 9298113862040845713436) (lf 6912598055) (lf 6912598055)) (node (lf 16443482325) (lf 122057803939910) (lf 16443482325) (lf 16443482325)) (node (lf 8523849851) (lf 122056528871456) (lf 8523849851) (lf 8523849851))) (node (node (lf 7822230220957683957892) (lf 878300894658461736) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93091568025198314593337364) (lf 1116985074618466344) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 69825498701855) (lf 130849266237448) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 8707854098070271393852) (lf 2105473) (lf 2105473))) (node (node (lf 51131384602653) (lf 1135023667417153620) (lf 51131384602653) (lf 51131384602653)) (node (lf 16845856923) (lf 1144052852273938528) (lf 16845856923) (lf 16845856923)) (node (lf 1621361844068057128) (lf 9445732841830971326476) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3326223)) (node (node (lf 53328528793625) (lf 1116994971833925690) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325167) (lf 98416626024474) (lf 17114325167) (lf 17114325167)) (node (lf 1974385) (lf 720657308937617428) (lf 1974385) (lf 1974385)) (lf 3260747)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342687) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 864779649745649808) (lf 1144050654458658936) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1728707) (lf 12617932860) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 990873288056537108) (lf 2023635) (lf 2023635))) (node (node (lf 783713206245908614) (lf 139651064135806) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15772115119) (lf 7084306415907579953182) (lf 15772115119) (lf 15772115119)) (node (lf 2039961) (lf 720654007852449800) (lf 2039961) (lf 2039961)) (node (lf 70926889492541) (lf 120957285662756) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 31338296188937) (lf 1144021519279570988) (lf 31338296188937) (lf 31338296188937)) (node (lf 2023609) (lf 7896071253637961613364) (lf 2023609) (lf 2023609)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683)) (node (lf 70926084087873) (lf 8781713150650979549278) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 121506840682637) (lf 1080990367493259366) (lf 121506840682637) (lf 121506840682637)) (node (lf 95509714816837451367415836) (lf 135802302988296) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68727060930661) (lf 8191075022739054264334) (lf 68727060930661) (lf 68727060930661)) (lf 3326241))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 711654509474201628) (lf 55528894308389) (lf 55528894308389)) (node (lf 1794243) (lf 16577708126) (lf 1794243) (lf 1794243)) (node (lf 7852564565) (lf 10335322138) (lf 7852564565) (lf 7852564565))) (node (node (lf 14161191059) (lf 878288799225069596) (lf 14161191059) (lf 14161191059)) (node (lf 15906218125) (lf 8855473070163815612446) (lf 15906218125) (lf 15906218125)) (node (lf 16846119067) (lf 10334978056) (lf 16846119067) (lf 16846119067)) (node (lf 141304224653533) (lf 122058407919676) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85232590957989897477251082) (lf 1080971125033140276) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543145) (lf 9150620990736868098106) (lf 4362543145) (lf 4362543145)) (node (lf 130307497681061) (lf 8781370831999322030092) (lf 130307497681061) (lf 130307497681061)) (lf 1157564759124410560)) (node (node (lf 52229017165847) (lf 85771571429404) (lf 52229017165847) (lf 52229017165847)) (node (lf 139101174472861) (lf 806225706689396750) (lf 139101174472861) (lf 139101174472861)) (node (lf 1135039063399416036) (lf 140747018862606) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 125906229436549) (lf 774704904257503260) (lf 125906229436549) (lf 125906229436549)) (node (lf 14430134419) (lf 1112510066856788028) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 9445723842328297963546) (lf 974935) (lf 974935))) (node (node (lf 99516339626131) (lf 878297595452440606) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 9371783751342576058408) (lf 1466419) (lf 1466419)) (node (lf 139103053766869) (lf 557064) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138711704186634747966) (lf 129757136912476) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 51129505521691) (lf 107215269396544) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 9298185950421209350228) (lf 1531963) (lf 1531963)) (node (lf 1108016365720846502) (lf 990868890010025996) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3293449)) (node (node (lf 122606218043535) (lf 1116985076229275688) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 98416223371284) (lf 8523341883) (lf 8523341883)) (node (lf 110621361578709332567834702) (lf 5903651739295679725588) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3260741))) (node (node (node (lf 95118293082253) (lf 107212853870620) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503515811) (lf 9371909845535072895004) (lf 15503515811) (lf 15503515811)) (node (lf 1098999269653364884) (lf 1112518865231642718) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8523833403) (lf 846764695439769632) (lf 8523833403) (lf 8523833403))) (node (node (lf 5838675991) (lf 1035935127954047016) (lf 5838675991) (lf 5838675991)) (node (lf 134702591025301) (lf 8855464068462118993960) (lf 134702591025301) (lf 134702591025301)) (node (lf 140202699612375) (lf 129749620408328) (lf 140202699612375) (lf 140202699612375)) (node (lf 70927023841345) (lf 140746078863428) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 51131384569869) (lf 1035945575126450262) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026797) (lf 9298276031209849946212) (lf 35738222026797) (lf 35738222026797)) (node (lf 8255283307) (lf 81373390077966) (lf 8255283307) (lf 8255283307)) (lf 3375385)) (node (node (lf 53330676293661) (lf 1135012668878323776) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862567457) (lf 10738393120) (lf 70922862567457) (lf 70922862567457)) (node (lf 8657969261) (lf 738671707312914452) (lf 8657969261) (lf 8657969261)) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (node (lf 10699552943005363372067) (lf 9150341748868272947224) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1459221259480481796) (lf 1466436) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2056371) (lf 999880487445512212) (lf 2056371) (lf 2056371))) (node (node (lf 95668115988614) (lf 878300893584719896) (lf 95668115988614) (lf 95668115988614)) (node (lf 128655344107682) (lf 8855193846986918133790) (lf 128655344107682) (lf 128655344107682)) (node (lf 8255152219) (lf 78070023307272) (lf 8255152219) (lf 8255152219)) (node (lf 114852675792889672658419772) (lf 140748495257636) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88520954929301) (lf 107214061436974) (lf 88520954929301) (lf 88520954929301)) (node (lf 1564839) (lf 9150620987438333214772) (lf 1564839) (lf 1564839)) (node (lf 6913024035) (lf 6936669403027247153164) (lf 6913024035) (lf 6913024035)) (lf 141304359002361)) (node (node (lf 121508719730837) (lf 1117024662070427760) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 129754385448968) (lf 106115557187741) (lf 106115557187741)) (node (lf 13429788193594314408036) (lf 6936714440123032567822) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3359091) (lf 2483200005) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 9371657643955939688476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6375989319) (lf 16577822828) (lf 6375989319) (lf 6375989319)) (node (lf 16712114389) (lf 129752707727386) (lf 16712114389) (lf 16712114389))) (node (node (lf 15944596496403) (lf 878304192388087836) (lf 15944596496403) (lf 15944596496403)) (node (lf 130304812884109) (lf 810740298346299432) (lf 130304812884109) (lf 130304812884109)) (node (lf 68725718605909) (lf 990876586591076360) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527037) (lf 573508) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 120409073885339) (lf 878307492936286266) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639529) (lf 1026926274868412480) (lf 8120639529) (lf 8120639529)) (node (lf 129757741858980) (lf 8117306059743079727116) (lf 129757741858980) (lf 129757741858980)) (lf 3162371)) (node (node (lf 34636696870927) (lf 756691608480841758) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905906333) (lf 98415820701710) (lf 139100905906333) (lf 139100905906333)) (node (lf 1135039063399366828) (lf 8781496933888400261134) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3522875))) (node (node (node (lf 1188963496369373188) (lf 3416479) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8412526037914533249156) (lf 7084360458003596869660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 64327672045637) (lf 120952453627955) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023639) (lf 738678304382681120) (lf 2023639) (lf 2023639))) (node (node (lf 117108525703317) (lf 963877533244899358) (lf 117108525703317) (lf 117108525703317)) (node (lf 417811) (lf 8412580081105698816040) (lf 417811) (lf 417811)) (node (lf 138553297944788) (lf 15838576648) (lf 138553297944788) (lf 138553297944788)) (node (lf 141304358985951) (lf 130856782774366) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 33537051025421) (lf 1116999922857476160) (lf 33537051025421) (lf 33537051025421)) (node (lf 11585104750433446281242) (lf 9150621006130030886998) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 8121098343) (lf 1152998479011282956) (lf 8121098343) (lf 8121098343)) (lf 3244301)) (node (node (lf 8191210140627843104918) (lf 1035922481959714860) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 1062947928283119636) (lf 12953575611) (lf 12953575611)) (node (lf 140203907735783) (lf 693635711173345300) (lf 140203907735783) (lf 140203907735783)) (lf 3211591))) (node (node (node (lf 94568470151309) (lf 107214061830190) (lf 94568470151309) (lf 94568470151309)) (node (lf 8486285992611741450374) (lf 1134992876326617116) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12618104422856248672278) (lf 720652908340805640) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 990879885126303776) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893319) (lf 1144021519011135528) (lf 10268893319) (lf 10268893319)) (node (lf 134702322458773) (lf 9150620980841263448104) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610177982622) (lf 1071978764487606280) (lf 122610177982622) (lf 122610177982622)) (node (lf 70927023743073) (lf 1153042459476590660) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 103914654638235) (lf 1144031966183538774) (lf 103914654638235) (lf 103914654638235)) (node (lf 33539064504349) (lf 9298276032309361573990) (lf 33539064504349) (lf 33539064504349)) (node (lf 15906726115) (lf 8117234003248553295886) (lf 15906726115) (lf 15906726115)) (lf 3522841)) (node (node (lf 10625756967207516209176) (lf 1117010364996714582) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 106115691421857) (lf 990890335050367008) (lf 106115691421857) (lf 106115691421857)) (node (lf 17248952557) (lf 103364025614356) (lf 17248952557) (lf 17248952557)) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 155653) (lf 155653)) (node (lf 106113677910161) (lf 136349106503776) (lf 106113677910161) (lf 106113677910161)) (node (lf 869299194305118368) (lf 16577232932) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2023669) (lf 129752305074196) (lf 2023669) (lf 2023669))) (node (node (lf 9961593097067773902854) (lf 117660831580246) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 101166412513444) (lf 8855473069064303984668) (lf 101166412513444) (lf 101166412513444)) (node (lf 16711868629) (lf 76970511663112) (lf 16711868629) (lf 16711868629)) (node (lf 16846250171) (lf 1071944679626948640) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 963877534184423468) (lf 14429642887) (lf 14429642887)) (node (lf 9002857884217955877012) (lf 963864884700430380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332690051105) (lf 81373255860236) (lf 53332690051105) (lf 53332690051105)) (node (lf 70926889590849) (lf 1062970465587003462) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 103914386186381) (lf 138551552344160) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311925) (lf 135799618306056) (lf 68723839311925) (lf 68723839311925)) (node (lf 1958123) (lf 6936669404126758780942) (lf 1958123) (lf 1958123)) (lf 3326235))) (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (node (lf 1859747) (lf 1143997876692320280) (lf 1859747) (lf 1859747)) (node (lf 12027736550504384708614) (lf 974918) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8389599349) (lf 6936696432321592819738) (lf 8389599349) (lf 8389599349))) (node (node (lf 87970662170764) (lf 107212585041944) (lf 87970662170764) (lf 87970662170764)) (node (lf 59926403915789) (lf 9371720695450234617886) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832853203) (lf 9932275720) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768189) (lf 1062939679261229092) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 12416393365) (lf 878304193998700596) (lf 12416393365) (lf 12416393365)) (node (lf 2023575) (lf 8412670162993851039802) (lf 2023575) (lf 2023575)) (node (lf 1876069) (lf 87970325725196) (lf 1876069) (lf 1876069)) (lf 141304358904001)) (node (node (lf 8117414157133615939724) (lf 1144052856904466556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021037) (lf 1112492471449255948) (lf 139100906021037) (lf 139100906021037)) (node (lf 139104396091627) (lf 103363622961166) (lf 139104396091627) (lf 139104396091627)) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3252619) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 8412471988117571960860) (lf 95119098552453) (lf 95119098552453)) (node (lf 7449731087) (lf 17180917811) (lf 7449731087) (lf 7449731087)) (node (lf 16443547861) (lf 84667093516314) (lf 16443547861) (lf 16443547861))) (node (node (lf 83417800140907063963435012) (lf 1026927927893983260) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16040452263) (lf 9371756729744811786280) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057693) (lf 87965493886984) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345000124) (lf 17180917828) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 981886983952629915) (lf 1035935129162006586) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622837) (lf 1144019866924875840) (lf 16711622837) (lf 16711622837)) (node (lf 6913024071) (lf 120955675049996) (lf 6913024071) (lf 6913024071)) (lf 3326211)) (node (node (lf 88521357615247) (lf 1134993977180651550) (lf 88521357615247) (lf 88521357615247)) (node (lf 9298023808193998979228) (lf 9932529684) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 69826572574823) (lf 1062927584633339918) (lf 69826572574823) (lf 69826572574823)) (lf 3375425))) (node (node (node (lf 221195) (lf 3408255) (lf 221195) (lf 221195)) (node (lf 3154452519) (lf 8412670146501176623132) (lf 3154452519) (lf 3154452519)) (node (lf 14832804051) (lf 129754385449028) (lf 14832804051) (lf 14832804051)) (node (lf 17249018041) (lf 10737975328) (lf 17249018041) (lf 17249018041))) (node (node (lf 7822122132367603810436) (lf 1135014319085289502) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1482805) (lf 963862685677174824) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 4698177544) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 103358791188540) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51129505521685) (lf 1035944475614822484) (lf 51129505521685) (lf 51129505521685)) (node (lf 16845873339) (lf 1117024657037197408) (lf 16845873339) (lf 16845873339)) (node (lf 8120999977) (lf 9445723834631716569100) (lf 8120999977) (lf 8120999977)) (lf 3211535)) (node (node (lf 35736342749213) (lf 864793392700719162) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819325087) (lf 10335739930) (lf 12819325087) (lf 12819325087)) (node (lf 1080995317913796782) (lf 87970862596116) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3162443)))) (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (node (lf 7084274890716363292816) (lf 1117024658647875696) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1153027620096901280) (lf 98417297113124) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 2007219) (lf 8117414150532183326740) (lf 2007219) (lf 2007219))) (node (node (lf 87420906365063) (lf 131954482741360) (lf 87420906365063) (lf 87420906365063)) (node (lf 12550791341) (lf 9298275991627431346204) (lf 12550791341) (lf 12550791341)) (node (lf 2040021) (lf 1152998479010824200) (lf 2040021) (lf 2040021)) (node (lf 70926889607261) (lf 103365099356196) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 18143619768329) (lf 1080971124496269356) (lf 18143619768329) (lf 18143619768329)) (node (lf 1564857) (lf 9150611975841031946284) (lf 1564857) (lf 1564857)) (node (lf 12987084341976450695200) (lf 8117234002149041668108) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70926621089889) (lf 8707863122861712195676) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 103914654638229) (lf 1117018065000661092) (lf 103914654638229) (lf 103914654638229)) (node (lf 68723570810909) (lf 974856) (lf 68723570810909) (lf 68723570810909)) (node (lf 68726792478821) (lf 720654010268516366) (lf 68726792478821) (lf 68726792478821)) (lf 3178785))) (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 29140078338083) (lf 6862900449926877265948) (lf 29140078338083) (lf 29140078338083)) (node (lf 876611) (lf 16577691740) (lf 876611) (lf 876611)) (node (lf 8389566565) (lf 738675005847797786) (lf 8389566565) (lf 8389566565))) (node (node (lf 5570256915) (lf 1116999920173121560) (lf 5570256915) (lf 5570256915)) (node (lf 15906218149) (lf 1035914782559698974) (lf 15906218149) (lf 15906218149)) (node (lf 16846151899) (lf 999880487445102600) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719085) (lf 12617023548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 32437673631771) (lf 107214464090164) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 1080966172667281466) (lf 3825639465) (lf 3825639465)) (node (lf 7315693605) (lf 8117288045344570212364) (lf 7315693605) (lf 7315693605)) (lf 141303956250817)) (node (node (lf 18144022454287) (lf 837755302262030364) (lf 18144022454287) (lf 18144022454287)) (node (lf 139101174472885) (lf 1062947927746248716) (lf 139101174472885) (lf 139101174472885)) (node (lf 132507057823917) (lf 122055320911886) (lf 132507057823917) (lf 132507057823917)) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 9297915703657241051164) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430150867) (lf 103366106054716) (lf 14430150867) (lf 14430150867)) (node (lf 991351) (lf 1062934181703106586) (lf 991351) (lf 991351))) (node (node (lf 83418980840616371656237060) (lf 1135014318951071772) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403384938639) (lf 8486340035802906968104) (lf 131403384938639) (lf 131403384938639)) (node (lf 12839492374438441861148) (lf 11006148616) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2089087) (lf 15972810822) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 1144021520219095098) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416524441) (lf 9372062987713613070400) (lf 12416524441) (lf 12416524441)) (node (lf 1108016365720846502) (lf 140746884644876) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3178761)) (node (node (lf 105014166282383) (lf 92368641196072) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523358271) (lf 98416223354900) (lf 8523358271) (lf 8523358271)) (node (lf 61030076833839) (lf 8707863079980758712334) (lf 61030076833839) (lf 61030076833839)) (lf 3178821))) (node (node (node (lf 1206988891270258698) (lf 3277185) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11745435815) (lf 963856088607408156) (lf 11745435815) (lf 11745435815)) (node (lf 14832803989) (lf 129754385449030) (lf 14832803989) (lf 14832803989)) (node (lf 8389615723) (lf 129753110380576) (lf 8389615723) (lf 8389615723))) (node (node (lf 7822230220957885309060) (lf 878307491728326696) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 93091568007182266614972436) (lf 1134999473396383784) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825364418591) (lf 140746078846984) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841401) (lf 120952453644356) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 33537050976269) (lf 1144030866671910996) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 8855473108646722584676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925227) (lf 8781713105571002810380) (lf 1925227) (lf 1925227)) (lf 3195157)) (node (node (lf 53330676293663) (lf 1135009370343440442) (lf 53330676293663) (lf 53330676293663)) (node (lf 17114325151) (lf 1062947928685772826) (lf 17114325151) (lf 17114325151)) (node (lf 7584211053) (lf 8117288049742616723476) (lf 7584211053) (lf 7584211053)) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (node (lf 864779649745617040) (lf 6641530511643681980440) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1859779) (lf 12617441340) (lf 1859779) (lf 1859779)) (node (lf 2023603) (lf 999880487445495828) (lf 2023603) (lf 2023603))) (node (node (lf 86871083442310) (lf 878287699444989976) (lf 86871083442310) (lf 86871083442310)) (node (lf 102266259734690) (lf 7822176178857304195102) (lf 102266259734690) (lf 102266259734690)) (node (lf 136353804877976) (lf 9529573384) (lf 136353804877976) (lf 136353804877976)) (node (lf 70926889361469) (lf 122056797306916) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10330428900450345598996) (lf 954870335063883822) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564851) (lf 864790090944610356) (lf 1564851) (lf 1564851)) (node (lf 6913040483) (lf 9445399575458545303564) (lf 6913040483) (lf 6913040483)) (lf 116061638510497148659695712)) (node (node (lf 121508719763613) (lf 1117019164512288870) (lf 121508719763613) (lf 121508719763613)) (node (lf 95509714830349899516968988) (lf 12013043720) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 62129722662957) (lf 8707583856803861233678) (lf 62129722662957) (lf 62129722662957)) (lf 3457315))) (node (node (node (lf 1409392645) (lf 3309935) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 8412426952121298173980) (lf 55528894341157) (lf 55528894341157)) (node (lf 1925315) (lf 15838576691) (lf 1925315) (lf 1925315)) (node (lf 7852433461) (lf 10335338522) (lf 7852433461) (lf 7852433461))) (node (node (lf 14161240211) (lf 878294296783290396) (lf 14161240211) (lf 14161240211)) (node (lf 103915460010125) (lf 9150620975343705309214) (lf 103915460010125) (lf 103915460010125)) (node (lf 9224371956933029675162) (lf 846761396367736840) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653501) (lf 129754989428796) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85232590957988797898440714) (lf 1116999922052169780) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543129) (lf 9150666026733141884986) (lf 4362543129) (lf 4362543129)) (node (lf 134706081079461) (lf 90169349013516) (lf 134706081079461) (lf 134706081079461)) (lf 1157564759124345024)) (node (node (lf 52229017165839) (lf 1026906486611935260) (lf 52229017165839) (lf 52229017165839)) (node (lf 103915996946589) (lf 9529876494) (lf 103915996946589) (lf 103915996946589)) (node (lf 1080994218402152620) (lf 846754799835119630) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3391803))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 6641602578041397330052) (lf 9150359765465805717532) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8043744303020015894674) (lf 999902477677985843) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2040055) (lf 8707863086577828479002) (lf 2040055) (lf 2040055))) (node (node (lf 117110136283283) (lf 878300893987373086) (lf 117110136283283) (lf 117110136283283)) (node (lf 434227) (lf 7822284270745919422504) (lf 434227) (lf 434227)) (node (lf 121510733455517) (lf 573448) (lf 121510733455517) (lf 121510733455517)) (node (lf 115457138711704186634616894) (lf 130856648556636) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15944730714125) (lf 1026927930309902400) (lf 15944730714125) (lf 15944730714125)) (node (lf 67624193466427) (lf 9371972926716181774420) (lf 67624193466427) (lf 67624193466427)) (node (lf 7584145509) (lf 999876089398984716) (lf 7584145509) (lf 7584145509)) (lf 3326217)) (node (node (lf 122608365592719) (lf 1134999474738790440) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 135799618715668) (lf 4228243487) (lf 4228243487)) (node (lf 110620845065368920025317422) (lf 84672327663636) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3293509))) (node (node (node (lf 774704907479523460) (lf 107212988088350) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745419399) (lf 1026906483659112476) (lf 11745419399) (lf 11745419399)) (node (lf 1761367) (lf 1153051255569743923) (lf 1761367) (lf 1761367)) (node (lf 8255266875) (lf 846764695573987360) (lf 8255266875) (lf 8255266875))) (node (node (lf 5838725143) (lf 1080971124227833896) (lf 5838725143) (lf 5838725143)) (node (lf 103915996881045) (lf 9150611973642008690728) (lf 103915996881045) (lf 103915996881045)) (node (lf 140202699612319) (lf 999920069864292360) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808625) (lf 999920069864292420) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 85837127663781805736280084) (lf 1080981571400237142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 9372063007504822370404) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449960547) (lf 6936642382528994508814) (lf 7449960547) (lf 7449960547)) (lf 3408153)) (node (node (lf 53330676293657) (lf 116557897007188) (lf 53330676293657) (lf 53330676293657)) (node (lf 11806492703664705601592) (lf 16577200160) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 141303419363565) (lf 738671707447132180) (lf 141303419363565) (lf 141303419363565)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 11208532131) (lf 9371702677753190219800) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 974916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859795) (lf 8191345242015231868948) (lf 1859795) (lf 1859795))) (node (node (lf 88520417992845) (lf 878304192119652376) (lf 88520417992845) (lf 88520417992845)) (node (lf 128655344124066) (lf 9150341752166807830558) (lf 128655344124066) (lf 128655344124066)) (node (lf 6241869851) (lf 990869989521211400) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658288700) (lf 846766894463025188) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10268893333) (lf 1035935128356700206) (lf 10268893333) (lf 10268893333)) (node (lf 1564823) (lf 9298239976024551850036) (lf 1564823) (lf 1564823)) (node (lf 15504023779) (lf 693631312992616460) (lf 15504023779) (lf 15504023779)) (lf 141304359002353)) (node (node (lf 121508719730829) (lf 1135039060579942512) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 1112470481216372748) (lf 139101174472891) (lf 139101174472891)) (node (lf 13429734148749317144620) (lf 738668408778031118) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 88255274414894044227608580) (lf 7084306414808068325404) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7449731143) (lf 15972810803) (lf 7449731143) (lf 7449731143)) (node (lf 16712114357) (lf 130852219371546) (lf 16712114357) (lf 16712114357))) (node (node (lf 29139004497941) (lf 878307490923020316) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062952877763625100) (lf 8412526037910170271784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 51133398294557) (lf 999883785980035080) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664395965) (lf 14764703812) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 120409073901723) (lf 954870335869190202) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639513) (lf 1035933474257371200) (lf 8120639513) (lf 8120639513)) (node (lf 134155788370084) (lf 8707601870102859120652) (lf 134155788370084) (lf 134155788370084)) (lf 3195139)) (node (node (lf 52228882915343) (lf 837756401773658142) (lf 52228882915343) (lf 52228882915343)) (node (lf 7084401006900703232156) (lf 98415820718094) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1957999) (lf 78070023749646) (lf 1957999) (lf 1957999)) (lf 3277117))) (node (node (node (lf 1188972292462395396) (lf 3441021) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 8412526040113556504708) (lf 810733701276532764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 51132995510293) (lf 120958292295748) (lf 51132995510293) (lf 51132995510293)) (node (lf 2039929) (lf 8117306070738196004896) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190661) (lf 86867861594142) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482931) (lf 9371810772940340330536) (lf 1482931) (lf 1482931)) (node (lf 121510666338460) (lf 15972810760) (lf 121510666338460) (lf 121510666338460)) (node (lf 141304358887647) (lf 140752387571806) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 51129237069837) (lf 1135014321366990912) (lf 51129237069837) (lf 51129237069837)) (node (lf 11585104751532957909018) (lf 1117018059967332448) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7584145449) (lf 1062926485121712140) (lf 7584145449) (lf 7584145449)) (lf 3260685)) (node (node (lf 8191210140627843104910) (lf 1080958478233501740) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575599) (lf 1112519959777230868) (lf 12953575599) (lf 12953575599)) (node (lf 132507192058031) (lf 8117261028144852451348) (lf 132507192058031) (lf 132507192058031)) (lf 3227975))) (node (node (node (lf 94568470126724) (lf 107214464483380) (lf 94568470126724) (lf 94568470126724)) (node (lf 1384489) (lf 1144000075715575836) (lf 1384489) (lf 1384489)) (node (lf 14967038163) (lf 738667307118723080) (lf 14967038163) (lf 14967038163)) (node (lf 16980598971) (lf 1062937480237973536) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671546515) (lf 878300894926897196) (lf 10671546515) (lf 10671546515)) (node (lf 6936804533563976614036) (lf 9150666016837537234984) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139652943790238) (lf 1071986461069115400) (lf 139652943790238) (lf 139652943790238)) (node (lf 70927023743041) (lf 1071978764487606340) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 121506840682651) (lf 125357412614240) (lf 121506840682651) (lf 121506840682651)) (node (lf 68723570860085) (lf 9372063014101892137072) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846266603) (lf 8191020979543525720078) (lf 16846266603) (lf 16846266603)) (lf 3162395)) (node (node (lf 88521357631641) (lf 1135024763506229334) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197744801) (lf 1112511164489383968) (lf 141300197744801) (lf 141300197744801)) (node (lf 140753663541484) (lf 9932668948) (lf 140753663541484) (lf 140753663541484)) (lf 3490135))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 106113677893785) (lf 138548129792096) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027620231151800) (lf 98417297096740) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 2056437) (lf 130851816718356) (lf 2056437) (lf 2056437))) (node (node (lf 9961593105863866925062) (lf 13087408224) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11342758052) (lf 9150620974244193681436) (lf 11342758052) (lf 11342758052)) (node (lf 14430150809) (lf 990868890009567240) (lf 14430150809) (lf 14430150809)) (node (lf 16846119099) (lf 8707854082677108604960) (lf 16846119099) (lf 16846119099))) (node (node (lf 7895918115861830975622) (lf 107213927219244) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 516153) (lf 9371909854331165917228) (lf 516153) (lf 516153)) (node (lf 70925010329633) (lf 6936642381429482881036) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889525345) (lf 1071977664975962182) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 121506572230797) (lf 139651063988320) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 84665818103816) (lf 68723839311917) (lf 68723839311917)) (node (lf 1925347) (lf 8781343811501069385742) (lf 1925347) (lf 1925347)) (lf 3490077))) (node (node (node (lf 1597603) (lf 3244397) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 9150620972045170425880) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768159698950) (lf 2023494) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121131109) (lf 720660607338283034) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 1026927927625547800) (lf 1204243) (lf 1204243)) (node (lf 59927477723149) (lf 783713203023888414) (lf 59927477723149) (lf 59927477723149)) (node (lf 16846135515) (lf 846758097832804360) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180253) (lf 1062939679261245476) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12416458905) (lf 878307492533633076) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361316282518) (lf 8486457139288823463994) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6778806341) (lf 6936696424625011425292) (lf 6778806341) (lf 6778806341)) (lf 141304224751857)) (node (node (lf 8117414155484147122316) (lf 711654512695427100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 139100906021021) (lf 98415686483980) (lf 139100906021021) (lf 139100906021021)) (node (lf 139104127639781) (lf 9530015758) (lf 139104127639781) (lf 139104127639781)) (lf 3522869))) (node (node (node (lf 90169886736517) (lf 3375481) (lf 90169886736517) (lf 90169886736517)) (node (lf 125905692598437) (lf 8486258964412544385052) (lf 125905692598437) (lf 125905692598437)) (node (lf 1974417) (lf 17181335680) (lf 1974417) (lf 1974417)) (node (lf 16443547829) (lf 990876586591420442) (lf 16443547829) (lf 16443547829))) (node (node (lf 83418980732527781374738436) (lf 1035935127148740636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819226767) (lf 7822257249148155150376) (lf 12819226767) (lf 12819226767)) (node (lf 68725718556701) (lf 87965628104712) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 14764703814) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 981886983818403986) (lf 1080971125435793466) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12953526441) (lf 9371972915721065496640) (lf 12953526441) (lf 12953526441)) (node (lf 7449927751) (lf 122055186694156) (lf 7449927751) (lf 7449927751)) (lf 3514795)) (node (node (lf 105014166282395) (lf 774711504548495400) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 12013699092) (lf 4362592315) (lf 4362592315)) (node (lf 62129856897071) (lf 8191345238716696985614) (lf 62129856897071) (lf 62129856897071)) (lf 3408193))) (node (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 6912548903) (lf 8855392004271011168284) (lf 6912548903) (lf 6912548903)) (node (lf 14295916693) (lf 130853897093188) (lf 14295916693) (lf 14295916693)) (node (lf 1153058410315284664) (lf 10737991712) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 7822230220957885309074) (lf 1144021518340046878) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 33538661720085) (lf 1026913080728879144) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701911) (lf 122052099473416) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881518900173848766) (lf 990895278289092668) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 33537319477261) (lf 1080980471888609364) (lf 33537319477261) (lf 33537319477261)) (node (lf 138001394393243) (lf 1144046255204073568) (lf 138001394393243) (lf 138001394393243)) (node (lf 8121098281) (lf 8707863078881247084556) (lf 8121098281) (lf 8121098281)) (lf 3244303)) (node (node (lf 53328528793629) (lf 102264245846074) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325179) (lf 16577151002) (lf 17114325179) (lf 17114325179)) (node (lf 1144046262788374702) (lf 6936696429023057936404) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3195211)))) (node (node (node (node (lf 548883) (lf 3277151) (lf 548883) (lf 548883)) (node (lf 725166411895472272) (lf 1144046256412147824) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 565315) (lf 1071946879254511652) (lf 565315) (lf 565315)) (node (lf 2056439) (lf 8707709960891962720276) (lf 2056439) (lf 2056439))) (node (node (lf 96217938927759) (lf 136352529252472) (lf 96217938927759) (lf 96217938927759)) (node (lf 12550774947) (lf 9372062967922403770396) (lf 12550774947) (lf 12550774947)) (node (lf 1745049) (lf 666610811518697480) (lf 1745049) (lf 1745049)) (node (lf 70926889558109) (lf 11006410788) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 18143619751945) (lf 1116999921515298860) (lf 18143619751945) (lf 18143619751945)) (node (lf 1515687) (lf 837768493180338228) (lf 1515687) (lf 1515687)) (node (lf 1585337444088922144) (lf 8191020978444014092300) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70926621089857) (lf 8781650099156684619868) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 121506840682645) (lf 1135032463510175844) (lf 121506840682645) (lf 121506840682645)) (node (lf 95507501207548606221221916) (lf 2023432) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 59930565189677) (lf 720654010402734094) (lf 59930565189677) (lf 59930565189677)) (lf 3211553))) (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 7084261378811794538524) (lf 29140078370853) (lf 29140078370853)) (node (lf 876635) (lf 14898937907) (lf 876635) (lf 876635)) (node (lf 8389566549) (lf 8781388854094412939290) (lf 8389566549) (lf 8389566549))) (node (node (lf 10134659219) (lf 1135014318682636312) (lf 10134659219) (lf 10134659219)) (node (lf 12684992653) (lf 1080950779504492574) (lf 12684992653) (lf 12684992653)) (node (lf 14967070875) (lf 1062930883167813640) (lf 14967070875) (lf 14967070875)) (node (lf 141304224719069) (lf 12617039932) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85231410240267290920763402) (lf 1026927929504596020) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825639449) (lf 1135009369001033786) (lf 3825639449) (lf 3825639449)) (node (lf 6778560549) (lf 8191075021639542636556) (lf 6778560549) (lf 6778560549)) (lf 1157564759124410608)) (node (node (lf 52229017165851) (lf 864776900026302492) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557073053) (lf 1153019920293822476) (lf 106115557073053) (lf 106115557073053)) (node (lf 139104396091565) (lf 129751902421006) (lf 139104396091565) (lf 139104396091565)) (lf 3473719))) (node (node (node (lf 1543626759) (lf 3506553) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 9371702679952213475356) (lf 125906229502117) (lf 125906229502117)) (node (lf 14698586323) (lf 135802303053884) (lf 14698586323) (lf 14698586323)) (node (lf 1040503) (lf 1071941381092065306) (lf 1040503) (lf 1040503))) (node (node (lf 86321931657363) (lf 1144021518205829148) (lf 86321931657363) (lf 86321931657363)) (node (lf 131404458745999) (lf 8855274917277769089064) (lf 131404458745999) (lf 131404458745999)) (node (lf 12839492372788973043740) (lf 1062939679260966920) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 70927023726687) (lf 17180917830) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 18143888236557) (lf 954870336271843392) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622825) (lf 1026937269984690260) (lf 16711622825) (lf 16711622825)) (node (lf 135255434215590) (lf 8117414146134136815628) (lf 135255434215590) (lf 135255434215590)) (lf 3211529)) (node (node (lf 122606352326799) (lf 1026913083681701928) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341807) (lf 135799618699284) (lf 4228341807) (lf 4228341807)) (node (lf 69826438324271) (lf 8781650056275731136526) (lf 69826438324271) (lf 69826438324271)) (lf 3195205))) (node (node (node (lf 9887652997285959254020) (lf 3309953) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 15503532199) (lf 8412679153700431380508) (lf 15503532199) (lf 15503532199)) (node (lf 16443416725) (lf 1112511168515915868) (lf 16443416725) (lf 16443416725)) (node (lf 8389615675) (lf 130852622024736) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 107213658783784) (lf 1237015) (lf 1237015)) (node (lf 103916265447573) (lf 1144006672785342504) (lf 103916265447573) (lf 103916265447573)) (node (lf 105784551419033653416149022) (lf 120952453644296) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023841393) (lf 122052099489860) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 51129237020685) (lf 117660831187030) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 9150621013826612281444) (lf 1548349) (lf 1548349)) (node (lf 7449976939) (lf 5682263785514463297550) (lf 7449976939) (lf 7449976939)) (lf 3227925)) (node (node (lf 35736342732825) (lf 1144016569598197818) (lf 35736342732825) (lf 35736342732825)) (node (lf 1581121) (lf 10737836064) (lf 1581121) (lf 1581121)) (node (lf 70926084202605) (lf 8707583860102396117012) (lf 70926084202605) (lf 70926084202605)) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (node (lf 864779649611399312) (lf 756688306724732952) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1459221260487139394) (lf 16577429564) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 2056419) (lf 1153002877057794068) (lf 2056419) (lf 2056419))) (node (node (lf 95667176464518) (lf 878288798956634136) (lf 95667176464518) (lf 95667176464518)) (node (lf 128654538801314) (lf 8412471989217083588638) (lf 128654538801314) (lf 128654538801314)) (node (lf 1794139) (lf 846754799297871880) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 129753378816036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10330428896601853558792) (lf 963877534318641198) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466535) (lf 1080962874132398132) (lf 1466535) (lf 1466535)) (node (lf 7181475939) (lf 5903651734897633214476) (lf 7181475939) (lf 7181475939)) (lf 116061638510497148122693696)) (node (node (lf 103914386137229) (lf 1135033563021803622) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557187765) (lf 4698038280) (lf 106115557187765) (lf 106115557187765)) (node (lf 68727060930605) (lf 8781370833098833657870) (lf 68727060930605) (lf 68727060930605)) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 9150296715071022415900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1925339) (lf 15839158380) (lf 1925339) (lf 1925339)) (node (lf 16980582645) (lf 120956614574106) (lf 16980582645) (lf 16980582645))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130304812884133) (lf 9150666011339979096094) (lf 130304812884133) (lf 130304812884133)) (node (lf 1810525) (lf 84666958954504) (lf 1810525) (lf 1810525)) (node (lf 141304224522429) (lf 130854501072956) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85232590957989897410068490) (lf 1135014320561684532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120705081) (lf 9372026955618059157562) (lf 8120705081) (lf 8120705081)) (node (lf 134156258156770) (lf 738667309266403340) (lf 134156258156770) (lf 134156258156770)) (lf 1157564758855909568)) (node (node (lf 52231030448159) (lf 1116978479159509020) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100905971885) (lf 12013649934) (lf 139100905971885) (lf 139100905971885)) (node (lf 1135039063399415980) (lf 846754799969337358) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3440955))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855906) (lf 9297933718055750565916) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1744981) (lf 1062952878165819452) (lf 1744981) (lf 1744981)) (node (lf 2089207) (lf 8781650062872800903194) (lf 2089207) (lf 2089207))) (node (node (lf 86321931657349) (lf 878304192522305566) (lf 86321931657349) (lf 86321931657349)) (node (lf 483379) (lf 7896071247040891846696) (lf 483379) (lf 483379)) (node (lf 139103053766813) (lf 14764703752) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138711701987074490430) (lf 140752253354076) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 33537051025429) (lf 1035935129564659776) (lf 33537051025429) (lf 33537051025429)) (node (lf 11585104751533025091634) (lf 9372026969911710318676) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8121016421) (lf 1062926485121695756) (lf 8121016421) (lf 8121016421)) (lf 3178765)) (node (node (lf 7010483411371519295630) (lf 783720902826508332) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 990890334245060628) (lf 8523341871) (lf 8523341871)) (node (lf 110621361578709332567638062) (lf 6936669407425293664276) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3342661))) (node (node (node (lf 85771571798148) (lf 107213659177000) (lf 85771571798148) (lf 85771571798148)) (node (lf 15503581351) (lf 1080949679992864796) (lf 15503581351) (lf 15503581351)) (node (lf 52232641470535) (lf 666609712007053320) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114833147) (lf 8117414157129253093408) (lf 17114833147) (lf 17114833147))) (node (node (lf 10268893331) (lf 1116999921246863400) (lf 10268893331) (lf 10268893331)) (node (lf 134702859460773) (lf 9371972902526925963304) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202699579551) (lf 1062970465587003400) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 1062970465587003460) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521223397525) (lf 1117010368419266646) (lf 88521223397525) (lf 88521223397525)) (node (lf 68723839311931) (lf 9372081021903331885156) (lf 68723839311931) (lf 68723839311931)) (node (lf 13355992209000642732130) (lf 666610814739972110) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3424537)) (node (node (lf 10625756950164884652056) (lf 1135023663994601556) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 96718788228421268288241696) (lf 846764694902824992) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194349) (lf 8117306064141126238228) (lf 16175194349) (lf 16175194349)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3309929) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 7822284261949826400280) (lf 1351843) (lf 1351843)) (node (lf 12027736550504854511682) (lf 2023492) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1859763) (lf 8707854076080038838292) (lf 1859763) (lf 1859763))) (node (node (lf 9731956877) (lf 878307490654584856) (lf 9731956877) (lf 9731956877)) (node (lf 1417261) (lf 7895981169550786134046) (lf 1417261) (lf 1417261)) (node (lf 8255168603) (lf 999877188910170120) (lf 8255168603) (lf 8255168603)) (node (lf 114852565098911132447113276) (lf 8781496945983028166692) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10805780631) (lf 1080971124630487086) (lf 10805780631) (lf 10805780631)) (node (lf 2023615) (lf 9372026952319524274228) (lf 2023615) (lf 2023615)) (node (lf 15772459235) (lf 8117261023746805940236) (lf 15772459235) (lf 15772459235)) (lf 141304359002305)) (node (node (lf 6936696433977169445004) (lf 1144046259834699888) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 103916399665309) (lf 1112473779751305228) (lf 103916399665309) (lf 103916399665309)) (node (lf 13429788193594314407980) (lf 738668408912248846) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 99517145063587) (lf 7822176177757792567324) (lf 99517145063587) (lf 99517145063587)) (node (lf 5302181903) (lf 15973376110) (lf 5302181903) (lf 5302181903)) (node (lf 16980549861) (lf 140747824168986) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 8486313014205142695976) (lf 1433647) (lf 1433647)) (node (lf 68725718605853) (lf 1062934181702746120) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104127525053) (lf 14898937924) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 120409073868947) (lf 963877535123947578) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 1080969471202164800) (lf 12953526453) (lf 12953526453)) (node (lf 1099008066820260004) (lf 103363488743436) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3227907)) (node (node (lf 52228882882575) (lf 86871083057182) (lf 52228882882575) (lf 52228882882575)) (node (lf 9298023808194401697964) (lf 1062947927880466446) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 62129856929895) (lf 1062927584633323534) (lf 62129856929895) (lf 62129856929895)) (lf 3309885))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8412526040113757855876) (lf 7822284264148849655836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12544308438262509879364) (lf 135804450734148) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13872528070710259515448) (lf 8707601881097975398432) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117110136316053) (lf 107212987695134) (lf 117110136316053) (lf 117110136316053)) (node (lf 1532083) (lf 954855486422417448) (lf 1532083) (lf 1532083)) (node (lf 138553297944732) (lf 17180917768) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304358887615) (lf 130857722298476) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 51131384569883) (lf 1144021520621748288) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819341499) (lf 1135032458745249888) (lf 12819341499) (lf 12819341499)) (node (lf 8121016361) (lf 1071933684510670860) (lf 8121016361) (lf 8121016361)) (lf 3293453)) (node (node (lf 8191210140627843072142) (lf 1135001673762045996) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 738675004706947098) (lf 12953575583) (lf 12953575583)) (node (lf 140203907735727) (lf 8781343814799604269076) (lf 140203907735727) (lf 140203907735727)) (lf 3260743))) (node (node (node (lf 1171471) (lf 107214867136570) (lf 1171471) (lf 1171471)) (node (lf 2751782921) (lf 8486529180390187106332) (lf 2751782921) (lf 2751782921)) (node (lf 14967038103) (lf 9395339272) (lf 14967038103) (lf 14967038103)) (node (lf 17114816747) (lf 990879885126320160) (lf 17114816747) (lf 17114816747))) (node (node (lf 14429642899) (lf 878304193461829676) (lf 14429642899) (lf 14429642899)) (node (lf 9002857885867424759972) (lf 9298239969427482083368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 139652943757470) (lf 78074720927756) (lf 139652943757470) (lf 139652943757470)) (node (lf 70927023611969) (lf 1071986461069115460) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 86322065875085) (lf 126456924258400) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860061) (lf 2023475) (lf 68723570860061) (lf 68723570860061)) (node (lf 1941739) (lf 8707529813608332689422) (lf 1941739) (lf 1941739)) (lf 3195163)) (node (node (lf 88521357631633) (lf 125353990062176) (lf 88521357631633) (lf 88521357631633)) (node (lf 106115557171361) (lf 11006271524) (lf 106115557171361) (lf 106115557171361)) (node (lf 958547) (lf 9932685332) (lf 958547) (lf 958547)) (lf 3539287))))) (node (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 106113677893777) (lf 139647641436256) (lf 106113677893777) (lf 106113677893777)) (node (lf 1153027620231151776) (lf 90167939989540) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2007267) (lf 140747421515796) (lf 2007267) (lf 2007267))) (node (node (lf 9961593105864873598986) (lf 125357412974692) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12349415590) (lf 9150666010240467468316) (lf 12349415590) (lf 12349415590)) (node (lf 2040023) (lf 999876089398525960) (lf 2040023) (lf 2040023)) (node (lf 9372081034554964132026) (lf 8707863089876363362336) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1253401) (lf 1026927928967725100) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123072213014) (lf 1144008871808598060) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 70925010313249) (lf 666609715228344332) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889525313) (lf 1062971565098647622) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 121508719730843) (lf 1035953271707844708) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311901) (lf 417800) (lf 68723839311901) (lf 68723839311901)) (node (lf 2056427) (lf 87970459942926) (lf 2056427) (lf 2056427)) (lf 3408159))) (node (node (node (lf 873787397950718084) (lf 3309933) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 24741763391523) (lf 6198817663272125448220) (lf 24741763391523) (lf 24741763391523)) (node (lf 745551) (lf 14764703795) (lf 745551) (lf 745551)) (node (lf 8121131093) (lf 8117288053041151606810) (lf 8121131093) (lf 8121131093))) (node (node (lf 1812111379) (lf 1035935126880305176) (lf 1812111379) (lf 1812111379)) (node (lf 12684992677) (lf 864777996316704798) (lf 12684992677) (lf 12684992677)) (node (lf 14832853147) (lf 81368424022024) (lf 14832853147) (lf 14832853147)) (node (lf 139105067180221) (lf 8707854084876131860516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 828750302635278484) (lf 954870335466537012) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1515577) (lf 8855392020763685584954) (lf 1515577) (lf 1515577)) (node (lf 7852630117) (lf 720652910756888588) (lf 7852630117) (lf 7852630117)) (lf 141304224751809)) (node (node (lf 8117414157133615890572) (lf 756690508969213980) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557138605) (lf 135799081828364) (lf 106115557138605) (lf 106115557138605)) (node (lf 139104127639725) (lf 9530032142) (lf 139104127639725) (lf 139104127639725)) (lf 3359031))) (node (node (node (lf 1105927) (lf 3408249) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 8855193845887406506012) (lf 125906229469349) (lf 125906229469349)) (node (lf 1966224) (lf 17180917879) (lf 1966224) (lf 1966224)) (node (lf 16443416757) (lf 990876586591436826) (lf 16443416757) (lf 16443416757))) (node (node (lf 83418980840616371656237074) (lf 1080971123422527516) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16040583343) (lf 837761896110571560) (lf 16040583343) (lf 16040583343)) (node (lf 12839492374438441861204) (lf 990879885126008840) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 9335178535360133824700) (lf 14898937926) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 981886983952621714) (lf 1116999922454822970) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953526425) (lf 9150666030031676768320) (lf 12953526425) (lf 12953526425)) (node (lf 61029808136231) (lf 129751768203276) (lf 61029808136231) (lf 61029808136231)) (lf 3547567)) (node (node (lf 122606352326811) (lf 837761899331797032) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592303) (lf 9933086740) (lf 4362592303) (lf 4362592303)) (node (lf 69826572574767) (lf 8707854072781503954958) (lf 69826572574767) (lf 69826572574767)) (lf 3440961))) (node (node (node (lf 1206980094170578948) (lf 3506559) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 6912532515) (lf 9150539909450900865052) (lf 6912532515) (lf 6912532515)) (node (lf 121510330785941) (lf 135805658841156) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056315) (lf 120957017227296) (lf 2056315) (lf 2056315))) (node (node (lf 7822230218758660702340) (lf 878296496611885096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93091568025198314593337380) (lf 1035920280117837864) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332690001951) (lf 129749620391944) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 1153024867290349628) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 51129505521677) (lf 1117009268907638868) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325083) (lf 1144050653250650208) (lf 12819325083) (lf 12819325083)) (node (lf 1621357445350457384) (lf 8781650055176219508748) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3260687)) (node (node (lf 35736342749209) (lf 1080966174814896186) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819226783) (lf 98416626008090) (lf 12819226783) (lf 12819226783)) (node (lf 1144045712696983726) (lf 720657308803399700) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3244363)))) (node (node (node (node (lf 548899) (lf 3318163) (lf 548899) (lf 548899)) (node (lf 864779649745649816) (lf 1135043455203901560) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 581699) (lf 12616958003) (lf 581699) (lf 581699)) (node (lf 2023651) (lf 81368558632980) (lf 2023651) (lf 2023651))) (node (node (lf 96217938911367) (lf 138551552508028) (lf 96217938911367) (lf 96217938911367)) (node (lf 15772115117) (lf 9372080982320913285148) (lf 15772115117) (lf 15772115117)) (node (lf 16711852185) (lf 693632409685573640) (lf 16711852185) (lf 16711852185)) (node (lf 70926889492573) (lf 11006427172) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 31337759285257) (lf 1135014320024813612) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515671) (lf 7822284277342989189172) (lf 1515671) (lf 1515671)) (node (lf 1585337444088905760) (lf 8707529812508821061644) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 70926620958785) (lf 8781713149551467921500) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 103914654638221) (lf 1144039662764933220) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899919687708) (lf 103358119960584) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 68726792478765) (lf 8117288046444081840142) (lf 68726792478765) (lf 68726792478765)) (lf 3277089))) (node (node (node (lf 2483101701) (lf 3260783) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 7895918118056491204636) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328519692063621130) (lf 14899142750) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 8389566517) (lf 103364428267546) (lf 8389566517) (lf 8389566517))) (node (node (lf 10403094675) (lf 1144021517937393688) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 1144001175227203614) (lf 15906349229) (lf 15906349229)) (node (lf 14698569883) (lf 1071938082556772360) (lf 14698569883) (lf 14698569883)) (node (lf 141304224719037) (lf 120958896275516) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85232590831888008332066826) (lf 1035935128759353396) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 8855473085556978401338) (lf 8120639541) (lf 8120639541)) (node (lf 59930162274341) (lf 8707583855704349605900) (lf 59930162274341) (lf 59930162274341)) (lf 9482770506747171700928)) (node (node (lf 18144022421519) (lf 954848892573876252) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472877) (lf 1153057303689166860) (lf 139101174472877) (lf 139101174472877)) (node (lf 139104127590573) (lf 130851414065166) (lf 139104127590573) (lf 139104127590573)) (lf 3522871))) (node (node (node (lf 2617368583) (lf 3539321) (lf 2617368583) (lf 2617368583)) (node (lf 125905692565637) (lf 7822194192156302082076) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698602707) (lf 990895278289027123) (lf 14698602707) (lf 14698602707)) (node (lf 974951) (lf 8707854079378573721626) (lf 974951) (lf 974951))) (node (node (lf 99516071190675) (lf 878296495940796446) (lf 99516071190675) (lf 99516071190675)) (node (lf 1071961176664227982) (lf 9150422822457658785832) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441811996) (lf 12616957960) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 115457138711704186634747998) (lf 122060555403356) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 33537319477275) (lf 963877535526600768) (lf 33537319477275) (lf 33537319477275)) (node (lf 9150449853405299277976) (lf 1080980466318442580) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 135255904018598) (lf 76970512121868) (lf 135255904018598) (lf 135255904018598)) (lf 3227913)) (node (node (lf 122606218076303) (lf 1035920282936459304) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 81368558493716) (lf 4228341791) (lf 4228341791)) (node (lf 69826438291503) (lf 9445732842930482954254) (lf 69826438291503) (lf 69826438291503)) (lf 3227973))) (node (node (node (lf 95117487743109) (lf 107212585435160) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745419427) (lf 9150548916650155622428) (lf 11745419427) (lf 11745419427)) (node (lf 134705007206549) (lf 1062971569863491678) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833451) (lf 140748226822176) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080579607) (lf 1026927928699289640) (lf 2080579607) (lf 2080579607)) (node (lf 101716973625493) (lf 8486529186987256873000) (lf 101716973625493) (lf 101716973625493)) (node (lf 105785658228184424664121374) (lf 122052099489800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841377) (lf 129749620408388) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 51131384569877) (lf 1026938375871692886) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738222026805) (lf 9150666049822886068324) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315742819) (lf 5903624714399380570126) (lf 7315742819) (lf 7315742819)) (lf 3277077)) (node (node (lf 53328528777241) (lf 105562780729408) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738222010401) (lf 12013797408) (lf 35738222010401) (lf 35738222010401)) (node (lf 8657969263) (lf 90169885884436) (lf 8657969263) (lf 8657969263)) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 8486258962213521129496) (lf 1335331) (lf 1335331)) (node (lf 1459212463387459588) (lf 557107) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2056403) (lf 990873288056553492) (lf 2056403) (lf 2056403))) (node (node (lf 95668115996815) (lf 878297595049787416) (lf 95668115996815) (lf 95668115996815)) (node (lf 128655344124076) (lf 8486258965512056012830) (lf 128655344124076) (lf 128655344124076)) (node (lf 6376104027) (lf 78069889089544) (lf 6376104027) (lf 6376104027)) (node (lf 68726792364093) (lf 130852890460196) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428900450345598984) (lf 95663954616366) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466519) (lf 1135006070466150452) (lf 1466519) (lf 1466519)) (node (lf 7181492323) (lf 84671790792716) (lf 7181492323) (lf 7181492323)) (lf 116061638501487749844697152)) (node (node (lf 121506572181645) (lf 1144040762276560998) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557187757) (lf 12013060104) (lf 106115557187757) (lf 106115557187757)) (node (lf 68726792429613) (lf 90169483231246) (lf 68726792429613) (lf 68726792429613)) (lf 3227941))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 9297870667660967264284) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15705260226) (lf 15838666860) (lf 15705260226) (lf 15705260226)) (node (lf 16712114405) (lf 122056126218266) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 878300893853155356) (lf 1220629) (lf 1220629)) (node (lf 130303739076749) (lf 8412490009113151242280) (lf 130303739076749) (lf 130303739076749)) (node (lf 68725987057755) (lf 84667093172232) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104664527069) (lf 140750105870396) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 102815008792731) (lf 1144021519816441908) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825541145) (lf 8855392024062220468288) (lf 3825541145) (lf 3825541145)) (node (lf 1099008066820260004) (lf 738667309400621068) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1157563659344281792)) (node (node (lf 17044242358287) (lf 1134992877669023772) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100905971869) (lf 16577052686) (lf 139100905971869) (lf 139100905971869)) (node (lf 1135037413930598572) (lf 8117414147233648443406) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506491))) (node (node (node (lf 91269532598407) (lf 3391869) (lf 91269532598407) (lf 91269532598407)) (node (lf 8412490009117514285188) (lf 9371720694350722990108) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 51132995625029) (lf 16576462916) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023655) (lf 90170691190816) (lf 2023655) (lf 2023655))) (node (node (lf 99516339658901) (lf 878307491057238046) (lf 99516339658901) (lf 99516339658901)) (node (lf 417827) (lf 864783493874843688) (lf 417827) (lf 417827)) (node (lf 139103053717661) (lf 14898937864) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358985967) (lf 129757271130206) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 51129237069845) (lf 1080971125838446656) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665754) (lf 1080981565830070358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913040425) (lf 1071933684510654476) (lf 6913040425) (lf 6913040425)) (lf 3195149)) (node (node (lf 8191075032088930599054) (lf 1026915282704957484) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 1112510064172433428) (lf 8523341855) (lf 8523341855)) (node (lf 110621361578709332299202606) (lf 693635711039127572) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3162439))) (node (node (node (lf 94567664820356) (lf 107213927612460) (lf 94567664820356) (lf 94567664820356)) (node (lf 15503515783) (lf 1116978477548699676) (lf 15503515783) (lf 15503515783)) (node (lf 52232641372183) (lf 693631310173929480) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980599019) (lf 87965628399648) (lf 16980599019) (lf 16980599019))) (node (node (lf 10671562903) (lf 1135014319756378152) (lf 10671562903) (lf 10671562903)) (node (lf 134702859460757) (lf 8855473075661373751336) (lf 134702859460757) (lf 134702859460757)) (node (lf 139652943790294) (lf 1062971565098647560) (lf 139652943790294) (lf 139652943790294)) (node (lf 70927023808577) (lf 1071977664975962180) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88521223397517) (lf 1135024766928781398) (lf 88521223397517) (lf 88521223397517)) (node (lf 33539064504365) (lf 9150666050922397696102) (lf 33539064504365) (lf 33539064504365)) (node (lf 16040960235) (lf 666610814874189838) (lf 16040960235) (lf 16040960235)) (lf 3490073)) (node (node (lf 10625756967207516225564) (lf 117657408634966) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11806492703664705568800) (lf 135800424005664) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 17248952559) (lf 8707601874500905631764) (lf 17248952559) (lf 17248952559)) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 15235063971) (lf 7896071238244798824472) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 573491) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224480056518695862450) (lf 9445723839029763080212) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715087) (lf 954870333587488792) (lf 10805715087) (lf 10805715087)) (node (lf 33538124849165) (lf 774706003769131038) (lf 33538124849165) (lf 33538124849165)) (node (lf 6376087579) (lf 1062927584632881160) (lf 6376087579) (lf 6376087579)) (node (lf 141304224768237) (lf 90164651655204) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 101715631349909) (lf 1135014320159031342) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 864793389479493690) (lf 1368215) (lf 1368215)) (node (lf 15504007331) (lf 8781343810401557757964) (lf 15504007331) (lf 15504007331)) (lf 141304358969585)) (node (node (lf 8117288054694580748428) (lf 1135043458626453624) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 139100906021045) (lf 12013633548) (lf 139100906021045) (lf 139100906021045)) (node (lf 13429788191944845590572) (lf 8707601871202370748430) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391797))) (node (node (node (lf 10000375941) (lf 3506547) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436579) (lf 7895963154052764991516) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449862223) (lf 15972884590) (lf 7449862223) (lf 7449862223)) (node (lf 16980549845) (lf 846761396904886298) (lf 16980549845) (lf 16980549845))) (node (node (lf 46732801155093) (lf 963877533110681628) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026049777679) (lf 8855247895680004816936) (lf 61026049777679) (lf 61026049777679)) (node (lf 68725987057749) (lf 1071941381091704840) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 15838576708) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 837756402579759250) (lf 107214866743354) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416622761) (lf 1116998268757999680) (lf 12416622761) (lf 12416622761)) (node (lf 134156258156708) (lf 9395798028) (lf 134156258156708) (lf 134156258156708)) (lf 3252619)) (node (node (lf 52231030431759) (lf 1026907586123563038) (lf 52231030431759) (lf 52231030431759)) (node (lf 9298023808194401697948) (lf 1071955127135223822) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 69826572574827) (lf 1071934784022282254) (lf 69826572574827) (lf 69826572574827)) (lf 3326269))) (node (node (node (lf 106507) (lf 3359103) (lf 106507) (lf 106507)) (node (lf 1368103) (lf 7896071240443822080028) (lf 1368103) (lf 1368103)) (node (lf 12544308438262509879316) (lf 122057803939908) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 17249018101) (lf 8781388857392947822624) (lf 17249018101) (lf 17249018101))) (node (node (lf 117110136348821) (lf 1035935127282958366) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466531) (lf 8412670153098246389800) (lf 1466531) (lf 1466531)) (node (lf 1135028616763703452) (lf 990895278289027080) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9445881521099734106334) (lf 140753327095916) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 18143888187405) (lf 116561319559252) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 1144039658134208608) (lf 105016045559963) (lf 105016045559963)) (node (lf 8121098341) (lf 8707854071681992327180) (lf 8121098341) (lf 8121098341)) (lf 3326221)) (node (node (lf 8191210140077751713934) (lf 864790094165835828) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114341567) (lf 10335182874) (lf 17114341567) (lf 17114341567)) (node (lf 140203773452463) (lf 9445426601454356086804) (lf 140203773452463) (lf 140203773452463)) (lf 3293511))) (node (node (node (lf 25840603750407) (lf 107215269789760) (lf 25840603750407) (lf 25840603750407)) (node (lf 2751766537) (lf 9150611967044938924060) (lf 2751766537) (lf 2751766537)) (node (lf 1108007568553951382) (lf 846753699786227720) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114816731) (lf 999887084515278880) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671546503) (lf 878307491996762156) (lf 10671546503) (lf 10671546503)) (node (lf 9002857885867424759956) (lf 9298275998224501112872) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1144036915530088606) (lf 5682263784414951669772) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889590897) (lf 1153052355081388100) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 103914386186389) (lf 131954482479200) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738221977645) (lf 98415686025224) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040943843) (lf 8781316789903305113614) (lf 16040943843) (lf 16040943843)) (lf 3244315)) (node (node (lf 106113677910173) (lf 126453501706336) (lf 106113677910173) (lf 106113677910173)) (node (lf 141300197728417) (lf 12013830180) (lf 141300197728417) (lf 141300197728417)) (node (lf 1007699) (lf 120956211920916) (lf 1007699) (lf 1007699)) (lf 3178845))))))
set_option maxRecDepth 524288 in
private def p33942 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb2404c4d15a15205c40ae8d14a15334ac0ac8e26a14f18542c0854d0bcd429604b85dd09f5428e28384caa1430b741b5509f859242762c18294a137141c5a050998e363dc284bc5870c3d0a3e1478436a12b128482050938552424610e8298a11f084410683470809422e009908a907720ec300508d807e05f405780e8a117007412950738592160c8395089a0f6187a843c0370a521cfa840c4a121021362814c1cf20511dae3a688530ed5421618d84029fbf3d342948fde83f31d6c3c781f8a10703243b6c8430ed91dee3bd88510f951fe642587f8a10312840e6907f890213e283ec21d04b141ee2098585086d41e62c385850c3d410e1649042a0ef128426e47918f821e4283ac5810afe187a839c29b003a0262838c351053541be19e84029073096417783248fe320e43f8506d838e409a835c10d005a029c0615069804610da833c10701c541962568142a0c7088c14d50618c0e1854363505f8bee1b6c2f2505d9162080c45d50458082411282dc43720b3104c30f505782ee01d282ac3470805414e28084caa0a30d14202504f85de039a7f2d00d042510a621484271fc9413600e902aa09700540a25049886a0a6a823c2a91ead1eee41887ba8ebf1f043af5045855201ea3c7c8310f1d40562c1829b202a0a5a400c8531001410e2c185e4a08311ac26d503f8136409481ec013012540ee2c18436a0731b6c27d5037859240d62c18f6aa06718fc360503182d2132a817c0af0d9140b61a8902b8b060a6a814c0af204f12b40a050258136408e0c88074a04300ac03444ff8cb2195427f501f8cb2195427b454b862a18742a5501d8056016a80dc3610285406607183a901cd405e0a69001014e3f6a3c0c8310f01405610e82baa027087414d46a38d461abc30f5011843a095a807d00900d140361fd84010649402e17082df004d402678c859ca00f197c30f50058e6e17743985003859202527ebc0371fad400602f803302be019a7ffc1c903960c92413c80f104d3ff621a84f89f0f19541f28f868dc719543714ffb869a0a1a7fcc2db01ae0d0417f4ff78bee111a3b0c0590ec221443a54ff5824208527f9cd2302b6399a7f8c30f0616077a3f6c7ed085d3fbe3ac805b0e9f210c3a74fab8bf2111a42fcfab10bd208e42988229fdb0f7c39184089fd7059c71a435785aa04ac1ab4fe985aa0d5a430c86110bd1996329834d0cc93f9e24f81bb025d3f96053812e9fc73f540344fe18ec61f3642987cc9fbf209420c4fdd8d7a13727edc12f1fb33c743aa4fd780ce105c7eac75f0f821f527e9c7db10861d923d0c84b0f413f4605f82e88f6321843d84fcf82b6375a7e6c26d0a993f2e6f38d07029a375a6eecd11029a37727c7cf8f05d13f2632986649f03194c7c04fc78176044a7e2c4630c3d3f0e1ee84089f8304840704fbf8ca60d347c04fbd8c2e1b0a7ddc3e90bc53ee61a28fb787be10127dac0dd09b51fd67d587f49ea307041838f510f111e960b78d1c8e8f1d1c3d242e985a60ba27d9c6550cea1b7a7d8c8590fe13ebe0ab8e249f5b0b6c1d5833d0c820bfa7c5c6571f153eae43088449f5316b43624fa781823e96260812b1bb53e8e3e38849909621227d0c63d0d853e7e3a2884c86070b6c1814f9d8cea1b027cdc2db067a0bfa0edc79f108d075e0eb831b03b53e660ab8d149f2f1d5c429878c9bab37540ad8e0a9f2b146c29a477590961dd27c9c6530c6e3e2c18686649f23194c31d83430cc93e3e7c68112907321643b947498e9220e43004f8d8f3e1dca7c5c51b0a993e263e2879f90b21e7a7c3c6810dc50cae19582d304fe09f479482ea8f4f1d243d383069f0b044c793c3071e4e1dc2796c4491e5a3c5a7c1c2750bb6153a7c0c6350cc937460b38dd09eff18641924f7d8cea187a7bdc64506011dde0ad814d1bd51d163a287769ef30b7432a86810c3d0bf616d82fc86030b6c1804f779d7e1a3c75d4f758cda0d5616a83549ee721843fa4f718cea1b827b7c57d1ed53db6090818d04293dae10e82949ed33d9c0624279843609e27b3c7d10edf20c43b746c9894e050217dc2db05f51b1636486050d8914fe31f86c68a730f1c1fbc3f7060e3c9c3e1440b8a72181c29f440788160c2c2034f6596862d943868b669ec7071c7b0c0af02813d7e32185349ebb0d2c143418983123d6e01f8074903b3d3c29487d30ace1d063a0881c9eb30adc7abc04100ed209641287cf90861f3a7aac31908093d4e01f819700e93d4642587aa9e2b0d2c17080f51e290a2636d85e5086a13da142c285061a0a227a7c40d0a5200c420c473f80d21d6439f87cf08313d36294859a9e971d6c7a4c83110093d1e206852f007a10627a2c02f04fe016a7a1c57d086d3d062bb84369e7f0ac42d94f3d8fa61e66407879886bf0d7c0e2813e9e7717d42bb85b29e7312b421b4f378d2e167a034c05f00d13cd6025805a9e67005c1588076810b01840424f31868e1022797c4791e5b18043fb8f2b90b220ea3ebc8510fad3ca6183879d1e4f21843d34f25821a07d2791c05101093c863aa8f1f90a21d8278ec8510ef53c6e3be88530ec53c66413880f0eb91e5e4218796902f206440b4f17889211e278ac65704da0c925bbc3e50d020daa57dc2750aa12be657d8b770ac22be257dc5530aae2bea789c07105752d66327865116b1) (ReplayFast.packedGroup 6 0x57c8d151b180a210f40d5814d235f020c7908066a35b0aec4eb51ab8d6e11bc26f51a98aee3ce28d3c27f1e6946960248058a34700dc29491a1a30a019a8cfc10d00b13f4e2108fd3010546762c18f38a3370a5414c826b07c20b3a8ccc501098d465e15b804100f54656158807aa3273f5486d51918446148241bc1bb106d463e8c18f22a31b11040dd8086a317038432380e294a72a1c2d58a52a31311ac072518780d246167ea8418a3071d8c3ab8068a30315ec8bfc5790c3d45f63228302a2f7029c0a987e4a2f3088c29d517784a6095c29982fea2eb108415e85410bc545ce3af87eca2e3431430f857b086d45be164829aa2db148c20c5119887644628b5c75300b945a625883690289459e2208856a28b11048a251658162114a8b1c02104ad458688b8084a1bb437417f40eb88423f4c79140e581d60054072515f8556095a8aec4a5094e42828adc29d0b6545660928214a2af00ac13f911f21ca40728aac5a5086d454e257861ea2a30b247b750b98d6e1a9486290b90c3d453e0e190f0a29b010c12b802101c5452e0a99100a29342f4033514782da116c41e511d8ec61d943ab87cd0e9e447481051458376020a8a1c45b018915d63e08574a2831ac42d8513f88b6105a89ec6890b6144ee04a81fd013144e61f286810dcd44de0258fe788763f9a89ac7190d8544ce049805306491e5e3cb875900d91e063c0842ea263103402587430faa105a897c0a5026544b624d8132a257125c26451298faa449e3af8066a24b1d540335123883e448420b51198a5a4462890c7d70f95447e2968418a23b00dc795911b845e106288cc4190a8a1f2c3eb8420a22f0af47b7511587c24282889c7d90eae019a888c7d70e9543e687c910aa21f00fc074510d8db613da41fc36b216a20fa885c0a702ae04ba884c68506d5441e07d80ff004d441678f8082a2071e043b38082a203029c09750ff8ec643f63e68f4ea1f7162c266458f88b600ec2c7858d099a201486d50f98ef6436a87bc7cb09361ea287ac041055201ca879c56100b543c60ba8f60a1df125c3f650ed893604c2873c16d006601b2429c17510a5436e22d841aa1a7010c87350a78f262192843c49b202f029c0994fe78a8a10822e9c5d31fb720cc3ef4fd78056019a78bcfe1011121b624f883690d7012404148598232047c192485780920212429c0af01c5214610c8306909706ec3f28843800a020a420c0490eaa3c7c042483f8c1a429a41ec05f1fad20ee03190168e7f00dc39f483780663f6a418c40d210d206620690da8fcb018c7f3477782a61dda20bc40d082d106e206841a882b103420a4419881a10621adc2d506b511e632884788f93194478b465d8c961972369c64d0da51b5632686d48d9f193436746d18c9a1b42212c40f08490d6616a8358826b018c09a412d80c604b2099c063026504c60318130883b103c20e4423881e108a210c40f084104be031812e810f018404342e785a60b9a175c2d305d50206030808081130184044408380c2020a20fc40f083d019e02f806680d7017c035406d80be01b23dcc7c90f711de63e487788f83212c3f2479390961e4a3a1c7c10e851efe3e087be8f371f043cd47838f821e0a3b4c7c10ed11eb642987ac8023214c008479590a61e523fdc8190ff51fce40c87f28f0b20643c24219906e086240fc8591075203e42c88568f6721643d94809901e21b23dec80f0f791fae418886a8e7b210c39e47db90861f6a3d4c8510f511ce642887388fd321444044601908218023f3c83f0c011f9641e86008aeb207c2ba442f8fd210ba3f1c7e7085d1eb63f2842e8f571fac21747a98fc610ba183c7ad060d1e4e3d583068e771ea418342198f260862008c73b00211d0e3a180108e7b1cf400847398e7200427e6c40d0a5200c48694f23887a01847914fb98cae3f327b8c6551ee13e0e32b8f8295f71c8c7dc46df8caa1b7a373c6550dcd1b8632a86e088a7104422946e58caa1b9205ac2e101690bfe16d82fe8a9b195c2a646138cae2bea2a8c6570aa1152632b85488a9f195c2a745218826148223fc65908fd152e309854aa1d71c947df4f6f85563dba5acc64b16b120be22a84da8bab1754277882f101b20c44064fdb80be054c0538fdb00d943a6010828d0289439e192811f05de0382872c7cd0e99431625290c4a1c70a741a8856b0531438613d852304ad20ce4078832a1bf1b342ea50dd8086095a86dc037054614bc39f50d98cf60a6286bc0610e9a1d8c02c808321ab041c0d4820ca1a71064868c8250b35433e02c87538f821d4a866c17b0d91432e34b84ca9e57012c80e425d860e180479587a884ab097400b8254a19301541658094a18f0cf41a380e0a18b128c30f4b7796ee410a3d7c3070f921eba3bec8530ef9430e1549036a1830d1420150638b0a418a85fc32500aa0b0404c4e239c46349468c81511a99388e711814d02ce3902711ce7502b6388a85ec74d0eaf214c3ab50bb848a0a1285cc411086d3b9e772868f1dcd42de14d90b585ba2dda859c95112ba1bd44ac4805900a20c43e850b18036024a857c67f0dc542960928324a1330b141925081813e073404b84a12102111c27d84ff214a0fa484c50ad8dba0b342f250ab868e421409349ad880e26b21b5c2dd07c60daa68acd1502ca053c0b48d1ca153)) (q (ReplayFast.packedGroup 6 0x34ca41bc20f146e2ef463484a7094a0ffc94883fb0802128424a84350e5a178c32a82bd05862f649708299053a2fac84992e50a42431417082db25da28ac9788c5f17722f2c5d2883717cd4bc629492e8a5db010c07052e5841e2ef421a85e3057a10041fd872d0caa2fac14e84e10a46093c12692e5064a4bb4977c0ad01c14bb610784a707fe1284974d2ed1c72380c05392e8a5db4bac97692ef014e37ec4188d02a5df4b9c62a873f881a1cfa62acdfb02a63152973cd451a064b9c69e52ed9c6220c468b52eb99fa20c46d252e99c72380c76b8eb325ce36b2972c61d1ebd2fae10783ff041a028415d4a2b94562faa805c431062e015c8054c559d7a4b946d24bd9890213825dec4350e421cac2f04a378cae083c1ff84a7094a4a446348a3694570b6c5de8c5518de2f640dd8155145528de9718e4309161382515ca3714520dec51552e782aa4b968c687e59e361f92971d02b20c60b7c8624e438bbe176c3964c69841e129c25283ff2522083421a86b109a21ab4393871d0e5217842f282bd1c86124a5f4cf2317a231a48bd8be898d72ef47918c6aa5c310c4010801d002e041494c522d8086039407182db2459390e32b85410946129c2508435086211cc23f8317020603f486282230532009c14e802900de0aec0218e0f1a8233f4791843d0eca1f6c20e4e0fa5be3c7c3eb8e0f1062390c20e8f230872372a721cf071c9646346e14e0f9e3a4b847078e431dda45ec6dd52e18fae3c7c2118f230096325a96fc75500d14b7632c84a7094204040ef910906260f9c83190c4a04b129425382c920e6442480a902b002e4092839c20f252241ca882c049220a1d5296dc1a909f14b660c583ff041d4b5e421812ea5ab05b49548f4b09914b4e3e6913ea5a3014421052cf813a01d2214c14b08514b3621a813b05354b2e01b9256a5931b3427752c7802a01d2804d00900d94b16028841ea58712b40e384f8a583421c064837b09994afe34b84cca217126c88552bd85624aee2be8298a573201426647bf8f7e201a95bc3ff04294ad63c18806a567105c958c80509914abe3668a7aa55b070c04942ed85da0382955c02105314aa6019816d00cd4a9e025841ea54b056c951c03700cd43ee206803708b605b403387550eb21d6c3d487cf1e9243ec20d52a1893e440294fc0af253b0d840a2529b9f22094a3b9c26b050517f6078832d02261dc43b98f730f3e11e42fe82e8a533009c805826f0649045e07781e9022d4a5e33b8679086d4a561ea86d0859b0b340e58096a527064426d523f806a14ac91f529187b24282947c6690da13f46316833307063f42946c71b07d217747b84f9f8c4e044c7cf865ca517190433d90a106160f847b782fca5130f2c1fa5287876e3fe2942c0bf02250dae09b836aa5070f24940c703066a19747d1cfa307e949fe2bb85b4a4fb19d43715053892e414a918c0610376127c9188082a4f7128421b5279806a0a8c0345247881e491a2b3c5670e821f7a93bc3eb0dcd49d6229917ea4e7011c049525382ee494a938c18500f149be7fe84f707d61b82936c10b238949ae2bb85b0a3e747cc7b05269886a16ca933c17b24cb129c26d5263857a3c8a930c43509b5497e01f819700f5467e016919ea4bb118c2349180a4b712b40be8f60a4b300ac92bc16700cd4956092811d0649494e0e3820ca4a344143a5524f89361322926cf49098d3d8e0ba8f62a2ff16e42d9867722fd492e39e8758a493073404948298356020a3cdc79b1051491e7f3856d2425491636d84fca487012c8e4c02b2391490635884d8a47f166c78c8068a47b126c3d6523b839a13ea91cc03300d148de22081b3010d48d625681dca4671f2c90852318ed21fb2917c031087a21ac7f0cfe10831482e322920aa2df160c8b7522d815a0c92915c12301c548a620c87d30faa1e643a98235000e016a913c6890b6d489633d90a0a4473cf411a52218ea6016a90fd121083148760e88092a437007414a52198a36187a8f3c4ab23cd1eae41387aaa42f00f4297841aa42b014421e8082a4271f6c3f152118062105c02c845520cd1a663a48698a41f12840cb9040a41b0c7c0ee520b849a0bf2903d207082d482622d913f240f201489552058eca1f6c7f35203835204ba8ffc7d10faa1dbc3a991ff018947d601d804b23e9480626e84db0c7e19dc30f51ff800a01628fec7430faa10628fdc455082d47e605391ca87cb1a041f286e0a3ef012401d91f5a33e439489f51f387c6051289fc03b227d1a5639d8695103d47c60d98503237d47be025802d233e47b63a591eb8fae3f9a8f4d12b236e1da440351e78b0e10da214c02d0092467c3a6874b0efa3c7c21451e5835621aa8f1c7db0efd416e352918120b547862508f42a3bf10fc3d451dd86820bfa8c2d18500d9476e16582cd064947662339180a2bf08748af51d78942136a84cc2c1213147560e881d3064944ae281912aa3a71d343ab8fd685e30bc4192469990aa1a628e8c067239f1d648e6c7cf1e9d08fe11f8026a39706b424f812ea393057c8a4919ea09f048c82751c780a6015419247f38fe61f9a8e2c44908f2117c7d887f6a387126c0d59103025d4706091811b064946fe8db91bd83ea46ee3c78766a36f11048db4429835610a404151b9814e03128dbc1b3010546d623d8452a367) (ReplayFast.packedGroup 6 0x962558c43d2589297e0dd886a949b0a7c03646dd832201e22efc19901c9134e313865c851b0fac372424f849e366c2948d9e849f14b42958dbc81eb0124928805a81db2f141728bfe8117297c10e84d30d6a1ab40768a4d0116129c21a85f71fee2fac10490c50e6a1b7485a828d05320b0c2ef9191049e03d48524a5f89a61ad43568a5f0d621294253843505762ac455e8746956b42d42f24ab195720a5252fc4d30d6a135425284a714be4a4488480a10421297e04584d309aa2ef452690450d622ac241bc27f1805134e526808b094a129c52f84d315822ad48228373157e20dc5de82b115612afe1ff8abe86e703741b94ab594be03b45268435156a0ffc39b8731200a17cc32a85d908d243143a39191052a0a9c2054ab5949a129c252883701162ad41048ff6958304940454abf855a0f0a52fc4e10322297a07cd0b50bcd03d621880f901ea009a55ec5f717d52ae616382bb21420a6252fca5f149a022c25284a709c220dc1028ab58e6e40142f9901481db182c16e82df086a0a6430e8a2b01d92ace01b806881db0c540458f5d01da0b7c21a82dd05320a74305828d05920af416d808b020e2ad4849907d00522acc5cc8b7f10622e4a559cab300b21d343a587570f9a3c7c6358f4f00d22e923b0c0490ec2021255ac0ed05ba0b7c21a8299149a2ac40454ab38092012c5dd4ab18bee3fdc10480a10e6e1ad415d4a9985b60b848874a9785860b1c1924a5f8326297635a84e0949b12440454a2b8a6a0aac29d40ed8d621a72045c08b09aa03b42fb8ff7040e197c39b484b9e3a3c7c220884a906f42d4948873089a317cc93f4243867602fc7cf40ed886a129c252808b032606340c880ed09a6090c1468a1d106e1342510c419143f3cf411d483789aa1a7429184a1094e064c0c68191057a052450f8a15106d287e25384a11fc5287632c8653092513460458193031a090c14682bd086a129c252819101da12843a38299053a134429192e8943701240288c82942b00dc8d040fd81fa009a268c243051a022c0c88193086a1d1c14c82bb053a13540c684d1094e12940768a1504b200a450d91910bbe176c50e873294370af40c8818d0326286c8624a1d840e3fda50dc4a70942286c5d592f11749286e96f8f1f1e3a31ac5f492f1177128561618435142a431450bc309050d285616191911ff6390a3a3c2df04464312268cf9b05fe0d0c802428d8e8e4b8a121c4a7094a022c0c984d5216a4a442fb873281db0b2489d8013003a015414a902b05ba42d48508b770bce0c2c2f98f8b0576153414382590c0e0bfa045c4a5094e03b416487470116409483986b10d3a442412192e2811703b426884a3094e10c41ff86b5054e0ab410a820f09c2022c0e48a150c8e11bc1df80b5008a0a340134a158d6a138415682a705921d1c971828d0946129c218846b016a01140134747886a195c32a85e689a30b2425184a7086a0a5414b801d05be088c04a80990406442435a83c309c2191c8628f790ca61cc21b9c64706010d665158d3c86570a941518e8a84973acc14f8e9484871ab432184e08103012404040ff87ce0f8c81540fb88d24312076c4a1094e0d6421a8431096a134427086b10d6a1ab488492dd142e077c18b832301fe03ec86292e30a22088c15e8027053228948c885410bbe3e0c5128ff103be0c7c121829d00520c8c07681e10dd216ec2498727042a01bc15d8225245a092c50e8a1f0656143c40a87a10ff20dcc52e8e0f1fc50dce3a38af515a22b0c5268a1b0c620dcc05f832905d11d1e97483310ac218c459a8a89163a0dcc173432b86562d945af856115d90cae326832b15ca2b1c5718a151572290431882d506e619c4224832d01760ba4300c7470c010cae97483cb0c9a15843188b2b14ea288458a8373017a0cac6524a1f94be287c59e8b390ac22b5a50fc50f102a1dd43fc8a5d143d297e5a28b490ac22b6a50fca1f14be2b5455a8b1094bb13943e44a1d952e2ac4559850f1532205452e8a1d161e2b4c3ba8ab5866e3f1a559cadd0ac22d3254cc50f14a62a62558cb530ac22b8254cc3cb0da21b5433884e516412a5e5938b4f16aa2cdc28783cb0ce21b44529c86110252896127840a8487090c1414a17863a0f9c97144d1942e13442fb8a1989161cda2fec4e50bf9285e1ac82031fed0226028843d01110d6663484e108d20d6241bcdfb1c62029c62a469d886a17cc2d8435998d2138410784a7094a0ffc9488401106e17cc93f82b105562fac97182c3091617cc93f829d1c860a0421a85b109c20bf42c48455094e12d434e83591432289450b8a53150715745414a259562157455a4a19966615745974a178256285c1be83791635285e71f8c5f1a310d6657e8a99148e2afc566866d0c5e0df409583588d3b138422a84a708d6285c62f8a2514322a5c68b812b0d3928962b2855b15662a1458c8a25166204ac05d8cfe8d3b29142ac8a4886b31a741ac8a9b8f62215254bca9b0ab22a5a50ccacf0ab22b2a50bca170aca156c5428b19144a4b845bc4a179432156454b8a45142e2b2c55e812b0176375a50cca4915fe2b0450c92e181760e2c7044fe39a2e33f468180a725cd317e01b8fe3082d2fae21a8be78cae19542f048378bee20da5ecc0510092334a5e5c04900b52ef621a807b146f005c14c4a2b8542))) (q (q (ReplayFast.packedGroup 6 0x103403082d905ae014421e87390e7a492c3aa8765029205ac0348f2301062f0c14f82bd035240bc7b78bdc970b03dc0ee477f806e103403082d905aa0b5c5c28159212a314c0dd849f026a1dfc39e8049171d42560088b8502b2313c0a98bc3029242525c2c061081a2e1245cc57d05aa0b4c8f084fb216a22e462a8923031a0c0c35b930aa593129c0bd84dc838b071480d5083806e0b64169908325454abe1ed82cea55715f4919c6bd0b6d13b624b84eca1c30d84955813e8023004461d8443006e103403082d905ae2e1c024873d26fe3f649258765029205c404181a917862f7c9c08c0e98e714049574bcf8a024b225cac15b27090046206806100222e16925805100922e52434c03705ae0b4c296829f04711c4e0ba81c526820f641074011a6fe00445c28bce8977191429a4011806e103403082d905ae014421e93830e721cf400887cb10d21d943ec841708323c8c21084c1098a12ec15e85410aa615543f1856b0bc6179c2fa85f70d961c4c6394b8582923f6401b840d00c20b6416b9389270e2e14024915724661ce45ee80210eaa1d2c3e5806900b6106414e90e0a713010c5c3804922ae2ff29c3c0af029200dc5c39233881a018416c82d700921ce43a592329fb3056c9528fd9270b0b6416a912ca4970b6416b803724964a8a7ddcfbb0bc14e0e20782d905ae00dc29491fca70302bc978537f806e0b6416992a908b64dfa7f1c0431fc5464e01b919325514dfe0b69083a1061d625a2cb79168a4a8a41ec40d10794df62fc85b4a6f7116c90b5379830240ba9bbc4a109b14dd6253818709bd48260b1920886bf05e41af5373838e12b40bc8140a6e315f41ae8296a6df0ae403b50719faa439a10bc217057a41c29b6c52d13994dae15886dca1af012486b5369819e009a9b3c45518bd4d9602491b6a6c7125c2655361886e41662089058a39f473c965535f8aee0adc2fa85b2a6bb155c5a7535b8092467a147c185094e02749678079002a00641478144a6b3497c0cb803f015e129c84680e309be19041a082a905f947e60a591f8a44f132c2b59226a6af05f481451b9821a052c8dc535597d21d2a9a9c40f092e10e43d44f63895a3d8a9a8c49709994d3e2be8294a69b028436e510982764422911d22308314d2e0209284a69344fc089476b8366110428184970ed54d1e2208082a68b00fc03d5221a4421f529a1c49723bd3f7e2068fdea37f06cc8df503da07a4a129a0c0af027d4cfe0508446a67b05b40b58cde8d3719b434d4e2382a6055c6af4d159a2a388a99dc4e71621477632380dd23b94ce619d84d2a66f11ac17f53358c461972999c46b09b14cc66e9815b1a054cbe31782e8a65b18a4173532b867a4ca632082fca64f035c0ce531f83264c7a587c629161d4c963368fe8a6470fa437251058cd21b4a7ebd1051fad4c8632e869b101f203c423479384be1e4a940c62325014c7e35a84dca63b19c436951d3805601248e9805aa6370cfc322824706014c662918a14a62f158450a4427884e04ba98ac34305fd4c4e1a1863b05f92fa621e8be8a6230ed426f47bb8f761d6a213c42701054c3e35985b4a61b1af42da4fdd83263f72985c64709b14c2644280269f6f0d243908fb6a60f1b2c23984f6a60b09d4167520580a24812981c6370cc91dae3b584eca6031da440852ff875a101a97ec19b234d4bee0c2807aa5f30a7481b52f78d76187a97ac4a109f5406e253818720354bce192909906ba0a4a978c361027d4a7e0bf929ea5d305f47ad52e7853a01ea972d07d2055297e2208a5ea5c70284970c2ad00f1469e02091a6a5bb00fc962c2ad00f54a160508074831302840c45265813a411a928c041056601da8f6c4330bcd44be1a8912ea34f0acc03d4f2582c63c928d0c72904290bee1a082faa2eb160c2f3513b80a23f9a570c85704c60124041802b00b203bc1e98ae0835f10cc013404d809a06bc0415127a4a2016288fc02f234d444621d8b4e8ba710ec2e98b4e8ed720443b48082818701743b580c2a21f110c07a50d3a2220172852c2930042051283ecf870bcd41ce0838212a0d3126c0d58130a04b012c8f68f34a00b063c0394fe385e6094a7e3c17f20513e7e0c583ff07853e6e15a857d16a93cf629985310c3d1756049809503520af42ea4e43865e0baa707c6970ada40226cfc04305e6096401082df0436434a6cdc1b301e931ae1b08296958f12c41b28ac696ef10f45bb4c698d7a064c2db84dd0a6614c48624c55855642425f4c0511e3e1f5c8ba808497770ae403c4bab893605440974ba582d2140c24b90ca973305940364b79806e105a5bbc7d71e3e0144962808308e64b6a5afc04922ad2d5610e836105312d4e21a85a309bd2d3e0258420968b05244174b37882e20142634b358126084c029805520192cce3e988270b312cc67948fd0965f02848234b2b82ce2c9e2659127100d2c860598452963b1f3c20a4b1b9fb2019a58cc4a124812c561969284962303cc3e44b0f865e197257fc01920752bf60c2926495eb0c7c1434ae38696049a570c3371f092b76025805895b710ec20f4ad58042005c0734ad3843a096a568d07d05752b3e224845e942704341728a12959b05349514acb81e647124d9c9b51366158c4d34ac7a0d20512560c1db05d52afe01e911e957b010c0738ab98042) (ReplayFast.packedGroup 6 0x504e16d80e6a82309d42a7540f894e051a8e5c14d2395503631e853c94a71b4c529850aa81737f40a98e32a81340dc665540783261382a02c58705294fc619e8324a1f3126c87c42b380820aca82bd3f120ad500e21f8868a3f71f2c8fd54018f9e2afa9ffc43f0ada10349fec86927f71f2c7a753f996aa0d840bc843502854fde23682f901cd4ad69f792b5221508468068210a7eb44fc40293eea7e70ffc2468214a7e3004c04d92aca7cf3d1c29782a127cd082e049801b01c20cf410553ef8936116c0ab84c8a7db0bbc07253eb99622ef466750059d8a151476942b3856640129f4c6590caa13f29f3c69727414f96164932a81f30b2410e80f9206d4f8e0c680e2a7c304840c582f301c940b610e902ca7bf03c43e453dd85360a5415d93db872e0e8410a53d98e3a3dc29ebc1c921314f568ee82ff0c8213829e9c3db08094f4699480e4a79f1d4c8cf53cd88324f2e412859ea79315b49a150fda1fa1d329d6d3ad08314f1e01092eca78b15b421d87a8a78715b421d87ac9e5f116422b8f2ea3ff00c4086913f08b6058c8ff4f67a27e3d9c8a153c184f64e2a9dfc3df0dc94ede02c805b020e09ec55e537188ca4eda3dfc46b26e103e615380f920550e4e3df8392a77b38845de8e60a777066c03c53b9835a127c27753b78162421a9d3d3a70e994ed61da80e4a767087c290506782fa02bc83353b188f644329d7c6ad09b11fce22487f3159d4eb6291901180820aa480853ab81d2008412d53a985de2af29d3c7cd157d4e9632a865722eb0b248ba53a3876609629d0c7d3273f209c2d0539d878a0dbc940539b85b60b7c12c477b8ef647e29ccc48d09b14e5e0018baaa72b14a42d0539385b60b7c305861d0a6a09629c8c17f02894e3e07b8324a71708749c5538d804e02b484c538b854e3f8a9c4c19909b54e1e1539036a70b08747b5825304ae161425d537f89ea1cc29bac02104a52b4e1538ad2a6e30bcc2ef535987d20f6c39853118db6410a8a1c151006204340539142a163073c8588146a203052c880508da11a05f4253925f26224d62985c19720894ac60c29044a4e71ffc5d2521d843a0d841538292a097209c2cf478180c6127c3c091f8977b0ab41b08183177a412c03d512b82c644aa8efc0af02fe4bb2895c45b2255458e253814290d3018c43450838a6a1914129507181f6136c35d90c481f7137407d84e09c4f141c6e8c3f103ed1dde3bb8dd102be05b47134dd18eee37446ed423f84a208fa7ecc01522c53f560d3930b034539d67a5806c9bcb014c90e4c27886a16d25a9c5b916a616da5fecbfd02e205b46f24bfd9cea05ac6f54bf588b64ac489f4bed80da2f7e7ea841688fb44fc3bd910a83a341c489f410580a6074423e80ad023604125d9c16722552df621d92a690d3127c3d4482f8eb21d3c3aa87d708724d747954797893e06b409842d185b60b741e0412d85c20b740a24011802204b43cb8bec825b0b4441782af02591e5e16882af181e05943cb482f90d22df4417486996fa309c4348797981e0b443cb82ab17f92df615782d0802300445d942d180220b445d947bb894e4a7a1c6c06d0f760e32364c17b038642c4364438f843a04ca168c38f05a204b4168838f105f027c206805f181e309c7ec8171038649cc92542d1871e027c16c82d505ae00dc206805f05a21af40c984e109ba115424a84a7082e1f2c78e8739008e024c0d4813517bd0b461c7809f05a22df47ec937f02f2070c057809306be0154899885907fa082a1c7c82f006e303c5f6816500ce1d743de857d26320e3a434c17110d22fd21c7c2d505a616cc2db85f90d120e3c621482fa106477c35e8523105d4aae0c384dc905f2fb44178bdf029a28528efd0830a462fb461381671429453e057817f00860bcc074508397da4aac206805f184e3f649bf92cb02ce05fc81487550eb630b47a484970a06132c34485b90b6e17d42b591df187522e62589152905f4dd422a846b26e104ce14c9115052904b616c82d5006e303c4178bdf02b2019c3aa8f1d025a04cc0d48495093e22e4616482f825205ec253914f02d620bc84150e18afa43829c1c021027d4dfe5e1937f184d3f665ef8fd9184d4e062be85b6a6e32f0c5f6815f21054cb621a85b6a29f2f7c8a78bc295a7010c1798ad2a657073404b45d38a8a174a98ec019004a094a985c0af028d0bf632282fca5a3181430a853aa2673ffc899528b8cb2040419252878d6649f21c7c3f1071d313e2d9853b0c7a16d2434c16502ce313a3cbc037053e1e5c43451798afa0a6460f9178a1bf10fc86f528385e60952911c03d2445383e1528e0ea46311049185131806244c28e1c151238543e601d90f89b3711046cd523f8c464a0a8fec2a3247d446601e91188b1f10b42c7503d813e40f2834c15120d12e660158b98a0170c548055147881a451a10cc2d70431436e01d90da851317dc14451b5855e4dc28c8c32f2659415e04d9056a1bb10f496850d187a24c72721c6291c852d561538b54a12b0e7c9455087895246d2817c157210d3156868841898a70eac9954c1f8afa31525eec58523210dce1a083728e7b190494340118e7a004401b857d055e309c35e85b70a46103403082d905ae2e1c02491fc971f17d42da473d8e7a307a3bfd0dd04a91cf639e8011184d1cf6607877f006e)) (q (ReplayFast.packedGroup 6 0x58c8f8551380b654467c291a4aa1f141436689bd051a281aa86c4a72859542e2358180aa130ff410a48598126025c009827310b2082c8994181894e060426d40019766059c8f488070002541e3af9256a72312c49c855058d621372a81c47f09254afe0b792beaa030ac493f54ff807e4652a7ec037081a017c24d87a90eaa536aa7dc57d0b0a14da970c19b25c153e60ca8f5aa9ef073c27d54f586a240ba90cc4a9095610d436d85f309a216cc2f086ab243153ce15c94f18d661342a77c5f5088d53b6015806ca9d7060c8d3451f84e2147c2a654e9835648529c6c21d27191e8e17481730f0a1e8aa73c72b1f910bae19680bf05d55396755829f1d192d9e22285b4969753945a58b3f0df62d9a5a5c6f90e222d2aa72c70d0e161bcc5a154e380860bcc12d4d199a9a34140ab8d18a2c301248b054e1812a0f9c04954df8ce20d52a6ec6b109a1536e0ad8066a9b30274223534780924d1a8c4c18d02424622a6bc77d025d535616e82e1038605d409f42df862a0c2414382dea9a70b6c1708fc0a9a31af4a034bb5987a531c5da54cf84fe2e2216fc2df05b6010415b8252a9930ad4a6454cd831e2eea589c17b1625532e2bb927aa8b30c54189857d059e5162a64c2dd05b61af40c983c0a98f0b7c16e916ea98b0abc95dc2df05ba4aeaa61c2a913c527c60c1923493c70c5418982df05ba0a4c14c8583059d277e16e82db13be278c1bd89f0a57b0b7c16e92bca81f0b74170940e847300e411c523586260c5c16e82e1027e48d409650b18ea62f2a596c18516252a660cb8a98963f12b48584b17814e470a589c4a702590b460cd86bd05720b42586c2dd05b62c4c5868b2d06de2c5a586c2dd05b60dd41c18b0c96270b7416d8b13163e0dec5a054c1806e01b43ae882728394e4605783652721528e0b494a2a97f191430f4821a8ae507400091eb1041524ea4987dea0b7128480f84a108d64dc49bb86b720b552f63e5916ca8a3514420b50cfa19e1f52a45c0b329154f561a093d4a97711ec9374b0b96161d62a5cc02b00b242f491c54b7895a073c27c50878166421aa4dc1ad23f2127ca4d54b58bd2159e296854504fe159aa59c0af272152c624d8151214552be02592478876491aa56c02f04fe4092a55c04b1fce44868908f4ea953012c88c54a78a8a17ac13f852b0acf159c88850d3809609fc8698fe6a94b01a43ac874f223d528e34b84cea14b129c0c390a4a8cf125c75043038c820c0a853d18124650fbe1f790a68f3700cca33459b8f36166a526c0351499528624f91e322952c262958b08a93f23ec118890684730b9411c44b989721052416c82b105a1f343ed841900023f9aa4ec7cb157d313e2098433189d526e3be880b09dd526621f878096171f3c20d4b0996122adc2ae8b0a943f2afc2968a1e9dd3054c7204e0d9c1a05b47744fbd8c123ef26eacdd502b205c46ed54978d9a281aa4ac15f02ce059470543bd9ef60ef2a49c8330ba149062359240a80350043ac52ab8d7a4aaa97bc6b525551aa635492f69eff18347bf5491828e06929d5c2f300864eaaa0cc18b0d7a5062a47c3b301cd5236a1e87550f962d12a45c46308a55116a22851d16a9511612a8fd92889210e0d5884317554eae20c84170a4611549d5548982421efaa43c46b14b952160c58ff4a9070d448965073a27e1f443b7845b08fa029c0d49073018952060598144a6334a641398324984f16e4613931909b942961b090a49dd305ac7744e0d9c1a05c470e547f817a105aa3ed0d902653e1619b804910ae020c1318f84a4eb45fc0589274a8f712840c684da9ceb00dc0b88e7528ed51e63bc8112a8ef1a4c8295461a8c2124aa3ac43509bd3e1607783d31f09449e2209126a633052498c5473815e05d40705275a4d249d2a38c1ab175551be256929ea8db07940f7912696a71af45a9546b83664852a34c3df0bc9504e1709412a8cf057c0364f6182fe3d829cdc45526ed337e0b2816719bd20e6021939b003a014c41c5465a7e2039aa31c0f1238937d60b3815f1be94fc616d93f0a8c311cc211545f8f9a45b2a2ec0f7024d516e2218760a8b30b7416f829aa8af15b429485eb18a94f3629793cca8ab11043d454539f220962a28c7d10ede032a9cfd39f0eb9513e2178f4909990e7e1cf8298a1ef43dc89f544d8d121372a25c18d283151262b685eb0b31511e0a491a2a24f012489353c785e64f1aa22c39f0289510e21a858520e2118c90054418042005c074543f82d605c470f53d18242063423593d128314f1e9e38fe2a87b12845bb543b8bda15b4a1d53a18a5e4e847a3543b8d2205ac804543982d601b2a1bc523230d50d632986550e6950ce0e3817906c24192a18c56d0bd63f3225ec05f0fa61f2c3ea88270f521d7c2cf84bd00d950be45c81469c1f05c4707542d8eae1f345a2542b89b23f162348fc4a853059c851c68f2145509e01b84d909ba11540a48beca557129c95551df85e6477a84bc29b20c6425a6cfc18b1b3d4d8e2819362a84b148c569542384d63feaa10c19909c1507e0c0902894bb066452e541d8ada17ac7a6541b806e14a420c516382f6458a95fc45b092e4afaa0cc46b09c1314e090818d09c2083c62980e4a7c7048423593e2a82f0ebc107504f8086413a8e5c43910d12c6e0a68b1b23955056209821f004d) (q (ReplayFast.packedGroup 6 0x15cc0fa40a98ad610e427180b91c0e485479181a903760af471e871321e242bc66e8b4f0a82172c2f38ee0811f39bc05c8e0702423b0c04f808f107a05240ad820d038638f2047ce6f013e15ac05c8e0702423b0c01b8c471886312422a845908ae06d40d481c31c7a4a940ad812f02621d6400280a906a219cc3a787cf0fce1d1404741f5a8be3b82047ce6f0392027c7618c451892023c04a909919ba0c9c9a48058811f0074047829a836b084c04980970036004c13980532a4251920d8c45f1daa3b0c01b805f0872311c621816725961d543ac875b1e3e1f5c3f493530e9e1e3c7a49363176618b4335845703ea06d40d88cdd00962d3c79580590222145c132825c83eb19ac2818497087202e46238c43242a13b427781f503ee36c423b86cb07960ccc58d87e70f82207c3a288650e7604549478547169d2c6e2b785731dbe3b842fa904287e706b43cb84ef03ea07dc1e8837506660fcc3e1c7c30f62537a22fc0b91c0e3b0c01b8c47188612d423581811c7a127c7b68e6f029a2b340d68b1b107a28543aa80ab0c62117c78e91cb0fde04c428a86730e913db666e80b91c0e11ac0c08e3d1d8600dc090944b031a3c6c04f8db114be1d8c88e87571d3201a43df928a9e3704848c4944b1eda08341d5833d07ba101211dd17b1e36297a05cc0b91d8505ee90294e88173443c76a80b91a96337411d8db1007605ec71e84291cde0644050928500f2010474c934521ae511621e8ecca68b1f347a38b0682f702e46a58b0919b902e611d8db1221e3b5405c8e3d02a64a8c3aa884b1db61284a468ecc817301949a2910f1daa02e422a9266817301949a2910f1daa3374aa8817b094e08ec6d8804900c200ec2068c4518921374933846316f220f462f942d0f9605ac05c829d0e9a1ce475b8bcb044e1aa413d94451d3155468878ed5094e337411d8db1009200eca7ac059285a1d32884c0a70076054c7b48b78847753d47378cdd221e3b5401d86c9013e111c71e8ecd0bd208eca778ee1226e159c3ec8e990eae1f347ac8d4b02a62de403684552212125426d84d903264a2a884ccdd226e1f643be9109202d53d60f0934519ba043404e94d91d9a08ec7ac94ef1d32434c7705451a8022932887ccdd28a253d4050910ea9eb53d466e952f8476111aa7accdd227e1f2c3eb94ef1dc244dc766545fa9de3b7a87dc05f092e110487d4b0b85462c2aa28d1471a954d166a58e6f19ba490c766533788d24dda945ceb7053a0a7ca978e990d4a0e3e2be838ea1630ae49a24b0785623b7a40ec031014601949458e99103a09ec20c8523160d20765848e3d006242c415b809d103a36c47708bcb0bea15dca2f528b84fe00c404e8db1231b4e9c5e54b09a31a3a6413f8b08a31b41140be818502ee381c76a910fa3fe39ba584c031161242c488787d50ea62f2c04e8db0a21f2afc20b8e99232e05f40c28e0708b63b52858c0311dbe02747a78db121621f52584d28b25d2381c0188b0900f20ab414e8eb705ca287a584c031029206140c181771daa3adc737845b05ca0434a28481d814202747378db10356443a11dcedf103a08ec4188d4b088a4cda40ecedf1e9e1f543af87cb1e3e17ec14e881d1a9654bc1518eb71d32160c81b8f6b16aa36c415e85dd1c7a02048c692a503523b6c97a8ed4903b0a7476f8f4f0f963c742fd84451eae01dc03c8e99002e00fc1508e071d6e2ef40cd8583053238f4a7a8ed4847717a476f85291e9e1f4c3a085690cb61f543a98799104e20742a085fb006216844188d4b04762c248618bcb1b612c2676f828508162c2474c423b9dbe0aa41568e991d6e08ec34b844505ca3b547a98e06a66f09fc945d0471d313dd627c84fd09560caa583ce992022352a54dca9b1fd10cfe19f9328960b09ac94543f786864cda198c64f066209941fb4b0385b60cfc1924aa3879e3dd254fc71f06550da61b49096953b2a745818a9f09d62c1a54ecb05153a13945514b0589ce13a458254e7849634f2705c16702be382a8e5c40f23954fde02193f698a711ac62950e1855e43828f9c34929cd18ce05791f285d718cc17554df87a2537aa45c4a32915175621f85d4818700b40614c69856a31a2900c4352401553e33e8436aa9b1d54951554b82ee4a123a8c7410ea155262208eb09f2f3e5c95150d3805e434aaa3c6d70bc14a4e2509292aa8b139c758554380a21b6c075c5e50bc20af42a080eaaa8302747a9553f8882018478f87a9001246daa9ed0c9059a44ca8acc40122b14f1620793c49ea3106440284ca82130f4c19b826302123d42a2fc74d28be16ca88dc0310e9e1f3c88d8bcaaa7751f42db5539856e16caa9bc5e11f7642baa9ad1eb0f9544261a88c1ea057400c2c182c9003a007c21b8097221240aa364c09f0d9112e6294856d081a208c3e687ad09725122a99c68f0d2e3adaa98cd5b1a12357401d9456a0e700ec8395091854e4242a97c2a51dbd277616d833f1ffd275e4ed89dd0b22275aa96cebf0be23b0aa95cb770ea954a61d683990531549e7188ebd037636929d1d3a304ad0cae2ee83e90dc1092e195824aaa4b116c4d75523aa2e3afaa90c3db07ce084aa8fc3e1053154761f382cea5170f9c945551b868a4f4aa8cc52b1d192c2e01b8b0b00d9545e1518e8ca25300dc894841aaa2b14a42968d3aa3e3) (ReplayFast.packedGroup 6 0x311675680310eae1f3492c806916f23d3c757829d08aa3acc9308c449cf705345668a15105e3ab271eceb1006238f404e8da326ca366c3b1827b04fe1f349d68e8a9c7b3ac4756913708723ad45a78e991e3e4d948158da288ef3aac66780311d5a38f475791ff1bf211dc22a84170f961f443ea87d71e921d7c89b8ec324b23ad46d18d3d1cf602749ab803f1d6e01d471785070292493a23bcccf1d563ab471e8eaf23fe37e49b8804b0062305460884770fb21f843ab87cd0ea6496420c8f4f157e34f42918eb31d164edc15b8f5905f211148bf4477999e3aac75691371d6a11dc69e8ec31b4602748154ec3a1ba3a6478f8b7729d212b47174e9980621d2c3e58f350aae106273dc5f71fee02746d1843d1562550c2398435221911de6678eab1d5a38f475791ff1bf2012c0188c1518220784032915702ce4b2c23b8e8b234628543ac8eb30a461d3ca778577276e028c82f82ef020a476a23bc167006e4b2c50a9147107a1d543ac8df908aa1f5c3a787cf1d5a333c55f84771d1539be7568e3d9d5639bc7598e3d1bf239ec69e8cdd1b46507c717814d234539ee71e920f1bf139be7378e3d1bf139be608905a9c7b012c921919f1c7a34f43a58447287a02746d14e3d809647bc8cf8eb50e9a17d43e68f4f1d6536c68408e611822490c6fc941f1c5e416c0a691a31d6520ce94993771a7a3aac7568cdd1b46073497a809f26564a3422347df80a210ec2f485f91d6e44ec2a291190d9a1f7c7458833222e175a66ec4a129192c6e22394ef1d6a3aac89b87d90f9a17e475b85e9182a30442b38b791d1611545a98eb109422c6a57fcccf031237e457f8db10fb21f3489f936b1d5d2bfe6678eb319ba3ac499f85e9031237e47598e3d0f961f5c3e98827226e14a475a8ff715fe3abca9985a10b32381e14e858f029201e257fd02309422bfa66ecccf031237e471e87cb0fae381c66e4e3da27e3d1c7578e8b0082408a703c1891bf2333c7fb8eb70f823d3c75787d108b6125ca998501249936c6a778cdda26e3ad2624d14d1d151f067558ccf18921f047594cb3853a1682624c2b1189244dc62285771d69312692f8df90fc21d4c025911f233e3a2c7308c4781423d62622c43909c644dc5a78eb50a8217d4a6e927f0bc23eec93e47c1999e52ac7a78eb50f961f543a9911f1d16010482382a9208a430c05092fb0292368c3e08e60988744dc3f08753223e3a2c60a8c1116d715f41558c1f043a16cc2da85330a6251f433d90590c3e12bc21b4b53a26e1f7c419854508721b342f785d70ba20af42b68f6f1d652c6e2a3937681d7014421e80ea83f349640b381f89617090419f4b098cfa1b7a583c19916a52bde2978b0a95e7116c96a4aef806e05c48c2481f84d60b3a40ec15720e51f9e35884e08f833c7c425936519651d162be82968e771a1409946a59d2209fc66a46958c3618542594459807a4f32213c55b15e50f361e6842715e2155457b44278ac615745b543cd8aca15642af8aee8223044472e852d1cf50446294852b1cb102e60ca90b081570ac492f408181023b0a047c17d2089020605c8e0708b20624737808119ba2c2471e81111b620124055808f103902ae22c8f5929de3a640558ecc8223116404e8ecd1eb253bc0258e9901574464770408199ba1164a97809d1b6202e47038459010205f471e8edf1e9e02e47038459031239bc047c1ab0f963c7c90a8ecc81033b7c3528ed50172381c22c81891cde00fc0478edb188e310c6228c49259e33746d8803100924dc43a2873b092a12b42558e3d035605443e0810702160444071918b08aa187c20b85110f961f443ea8f1f1e3a3d243a98427010241a42668bcb0156098c33683cd0d291f0601887c08e77116405c8e07007e4b3c6d88cdd00921d140188edf0e76038c08387c1a1fa46923a2c6a51daa02e47038459031239bc05280af1c7a51148e1473b811e3b6c22c8cdd0172381c01f92cf1b6200c422a84170f962ddc76646a588b2023c76d80b9241e381a2a3c6a50b461adc9b044599d86116476a808f1db602e470384a11a963114235905b09b6511c76f451788d651ea22ccecd1a96116476180370172381c03387550eb21f5c3a787cf157e106420b8e9908aa337423bc5230096407402c93b70aae041c7c8946088bf12b45bb4459811e3b6c05c8e0702ce39bc0ad8f631c79115e8e987550eb23c7c3a78f8500b1108613f91d284cb00ac88990dc84bb17942f082750a99023e0478ecc83eb027c95641b1831a3c6a054c14d10961d54566408f8172381c207808f1a9600fc0548ee103ea3b547a98197013a36c402891951dbe15b491881b083eb02e4703808f1a96062473780a91dc210e420784970a0607d404e8db119ba018402881b326ca1d8c3b287670f5a1f6c40684ef0b9210820fac0b91c0e023c6a581891cde02a4770803f00ee4ba4a7c8e3d1d6e018c5838497278a49ca0d8ce3d08d64232054c08f1a9602e470381b10ec6062473780a928d636c20d8c7cd011e352c7618cdd006210642918f4f157e3b7c9af8e988153023c6a5809d011e352c05c8e0729f240aa047c0b91c0e3b0c22f8ed5036239bc090808f0eaa1f2c95192a502e238f475b91df157e3a62047c1b11cde02e4703812108be3b5424b805f1e3e3c743eb9353015236c404f808f0ade))))) (q (q (q (ReplayFast.packedGroup 6 0x846a558d48827b00dc09e8ed128ae3b4a09ec1d115de14a47014091841208141ec834105fe181487a860327e24a44322863b1f5a4f5410091dd044e006c7ec8f15027a09ac7b58f6f0b060244108823f15f613ec2448a9d1c0235140e88ece847f26a44ec89db13ae275470685c51ad508462c1820527aa080410484891ffa08442238a9d0bd23afc7588e1319ca3bec6a98ef3005a383a048c2090402024410281e10f8208fc2448ffc8f8312245ac87c0844f0804102834105fe19141ec860327e21814948820921ea18ec7d693d503c208748ee810705b6050421a84ad0b6e3dac10882bd04d609d484c82c304ae00a4244822716b208fc3e0c1b50f821f746a18d031a7e1a5c0b7845b14d11f766af8d0f1aaa05bca9247c1854a383475f8dad19b23b446198832847f3ac46a282a51dad089e54e8eb1044e08fc0b8816f1a1908fe5288a55097e293a113cf0d19e6516c6e2421187b20cf416d865522724fc41108a97213906fe11f82fc837b036c9b441b59d5611dc73081bf044e333c01881bf1a7a1f741088e8b036a3adc55f87d50ebe01b47d594e6836b08447458d3d0fba06f475781b51d62333c0df8abf16361f2c75987d729de2bfa108c4771a7a39843ee82110f8237e40ba8e2f15c23adc0de8eaf036a3ac466781bf16363acca778eb516a63ab258dcf4f100a0982570c1bf088e06d47588ccf0bf217dc75993ff1d691f061088c0f182611dc66781b51d6206f47578d3d1cc21f744198da300be125c01881bf182a304405b81d108b644fc0d2829d25661f2c0fa81c30a02004c00e805500a63adc7568fe526a604947ae858f22ee3aca108cc0f182611dc66781b51d6206f47578d3d1cc21f744198da3092e00c40df8c1518222b846fc845b25661f042808e2f1d6e07d40e1805500a60842570cc0f182611dc66781b51d6206f47578e610fba20cc6d18497006206fc60a8c1102423fd410681c915c211545bc92b30f9614043eb8eb7201a432457fceb5226e3ab2570c043037e305460880e501c60bbc00d9099012920ce018844123a6451c41980668fbb06f47578ccf006206d475884771cc206fc0a4815b02da38bc6fc8121041a06a40e18da308823cd407a90d7268e01a413d87cd0eca0a745bc8419223611542918c48837b11dc73081bf037a34f4113caff1d5906f60328ccf08ee39840de8ccf037e3ab458d87dc836b333c23b8e61044e3aac0c48d3d036a089c23b8e61031234f47558f631c5e333c7b681bd1d5d06d675681b51b623aba0dac4771cc206fc924801d00264cac1398ead1bca07347558227031234f466780311ec638bc60a8c110936056c0909521042606d47f293f12a36115475b841725661f443ea8f490ebe133403687050d1e0a74759825329de3a2c2b38eb490671d643a787551e3e2b82113cdf9044e3aaa115cb770e95089e23b8e61037e3ab457f8d3d0456089c6d18cdd228e3aba115c4771cc2115422d88331d5d089e23b8e61037e492400e8013265609cc6f281cd1d5a2bfc69e805f199e012c206802d182a30445bc87cb0fa21f543eb876f0ebe089c7179109014e054c0838743019201b41098fe505c608ac14e951b04a63a2a113c4771cc206fc9958ccf258611cc5be82268f8300dc20b87cb1e3a04a424d91092296069486a44779d56333c23b87c11d5d11de23b8eb11c7a333a3efd507100d0fce0b191e8837f06fc75542618d1e414a0dfcccf07e634f401582611d5e305460887df1cc2027c6d18f6d1c5e3c6c95492a3204237e40a4829d015e048475681bf29ce010c9fb916901c611542328b790c3e1f2c2c28f1f24c63daa3efc3f31a7a311466743f3999e3aac04e8da30142398401882611d5e47fc6fc803f1d5a0fcc21e8eb11d861f643f0877d0f9a1d4c3b48843082e4694717845520cd1446296827f244509861308d3d0142398466787c11d5509867558ccf00ca09846228e6084c3027c0de422785923ad20dfcccf1ec63ac40df8eb50bea15dc2d98be9297906fe3ef8c42837b34f40de8f1b20d238ba0decd3d006201a414e92a30292368c8398eb1037a1d2c3e591a51796105c20c810704f6115405e8523045e31246fc41bda54605240188069081a01240308c15182630446078f1f14be4d1c71781a9037a06fc93384a7219a458c9bc84dd285a53d405280b30cf637e431f874d0e72187c0878bcb044e09842888850a0e7368c66e8eaca0d3368c3aa8f1f14be3ac4a1e8eac9edb00ac6d18c13181e536c3aa87591e3e1d3c756843d1e56451ca884f1b8eb21f3c6d18f1b1d5e3cd63ac874f0eaa3c7c0f0802b1826303c8a391a5179637e47c28f632a913c6e933845516f13b86024876a9dbf018478f87a90106125496d4e3d9d5a3aac1f9cc451a7a138c1f98e3d1b461f843b493649db7027c2234e998366449a73dcf21236d39be01b9183236d1f7675994ab20563ad21f9cc451a7a02748ff8df925d23d6c7178149093611dc7588e3d0a0610e40d687d90fba20043be878f101a132c0fb84ef0de20fca3e0cc451a7a39bc75887c11d59311662284771d6131167568e991bf239ec7178ed50292059c6228eaf2a1a1f6276ad2a31d9b20bc50a4e99a4863ab2622cead0096455c745804308722d3c73d8e2f015e00c4622874d1e5601642ab8107142a038c0b3846b1d5d) (ReplayFast.packedGroup 6 0xeac1d39380837f01540df437d98fa089e13f8d32827b04f41134305860a056c0ab8d12860b358c0a98e1e85f70bec182812b13621c044db430593d61c044f242fb937a1c044e14279936a27a409589c0847b26c438089b4837f0c6419092990129035e5408a63097e29ca048c0910682035c18c8403037e09ac090823d05f506fe1a080d70632100c0df81211f5906fe1a080d70632100c13c834101ae0c6420182090122114c18289eb0682035c18c8403041202444f481bf0682035c18c8403041202441be89c68a1719a427483d714a50df61a080d70632100c104809113ca02441a080d70632101420181e10412080426289bb0dd228fc42688170a1613a41a080d7063210142018209012227b4391856513cd0c16229834101ae0c6420181bf080a1ba410082090f721314316837d0cda1f0442d885510921ec41ab83050682035c18c8403040208244e04357879e0d5a182ca3f09a60c147f4812b13711ee61a080d70632100c10489d30682035c18c840302420d0406b83190806082417f86451412158c50744538682035c18c8403041247744fa834101ae0c64201820523ba138410489f3037e0d0406b8319080a1ba42018205040202448ee84c308a62aa459483cf02560df43368fe91c821ee49a0885d05fe18843e04453837e130c1a080d7063210143748403040202448ee862308a60ce42b1855d12761f0442d88490cb924ee8ee834112762c8c592864513520bfa4d9c4e907ae44123e0c37d0d35114e5498ac5079e04ac1be866d15361a6a0dfc34101ae0c6420181bf04f318ec54241bf837e0d0406b83190806081410489b2837f0d0406b83190806191454240d789223d7406b413f9186009a06bc9d701ae09e409f87c1037e11144d9425184a228bc53f425184a2290c2aa8a4484a315742b18a7c837f275c51e87c114722d4c1ee831d16b229a404881bf088a025c02b41bf8682191417e825123ba0b6c0df9415086210cc24484528f8304fc4eb80d704f229ac1a087c105fe181c2a647c1947a29a439687c0947b3d745ac813f13ae035c13c8a3d012229ac831854c947b3eb439487c0946b26bc31389b48f830484203450990c2434213cc205264d035e52780d704f208247a993d484f3035c8ee84070a1209e439384e08a131ca4270427981ae04fc3e0925f04f247742708b0b146909e606b84b5027e2d4c1ee8a6923ba0d049ea84e109b63d4c92f84a30412482c58584070dd21c9c39482790a12290c524855f148d142651e8509147e2a1c2b08a7e947f0ce42694509909a205c2844a3d94ce15945324a3594ee29d42b28a4081af035c39e83412652465c36287290e4e418451a8a3c84f3138c23f8278947b04fc2a68a6a946b0d0414340d781ae101c1028209024243d417d4a278e021bbc546423d847a090414940d795c6275c16d8b53063a403406b813f07ba29a47ae8491016e4774536852309122d7413c8a2714ce28d45458a6f0c622b2a513c6250ac628f45138a4b159628fa536c0db016e0d048ee848904f229b4905807a94db29fc5198a6315022d745368623159712fc5654ae385b62d4c18e900d0f81035e06b81a093af2d4c1ee809123ba2d4421a8143040a1cf47fc80d70c8a0bec26c89d715c640425adc02105352d465ac809116b6035c5a84b6f90be43425aeca7714e6158c5204b5b96b202445a983dd26822d4680982fa8cef482c2da413f82922d4c1ee8b59012247741a0813f16de4d0433b8d1509c249845ad4b4d969a13042618b50969b2d342628b5c96e32dcc5b88e79029e39125b9cee51c7e05447384677829219dc5b7813f080e29a47ad844509221cb233bcb6f06824ca4985814906824ca48cb864101221b1c33b909296e305a40ae8e2496df04fc3e0c341024d04fe0a48b5307ba2d64048820902421f0409f8143004241223e0c14927aa0bec82387a4827b05243e0813c96db06d40b8815d1a2d2d6e809932896a70d045a94b5986820f6c5a9c40327e2180c5424b1b84022c461ee81d895ff0f6c13993f094730d040678a38951f1bd45474a7994ee29e43758a7a949f0d045274af982a2360a570c1210f4b1e945708dd502da3ba2570c7a51a312a762758b10950b048417f4a838ca619543964a7194e23b9c7594a718d261a4477a4a6b94d629c45228559148d29c62b28a8294d72924543855b1509114e22986870c3d29a632a83df27e1295637a870116e9293e10280d7024d275e06b81a6884f148c4eb84268f4b293c3d28cff02ba342a3d2c1550f49293e0b58dd494730bfc30480b4945f2a142ab8a4893b72dcc5b886ef16b526a613889a893b310cc012829a93af158c2af88f2884f23d44cc8561131502461ec809113ad0f361e68af916de109c5b649d785f60d04090840293ab1314261895e935309dc0de47dd80aa02523e0c4c5098627ca048c34107b2100c090809084f309e43e08a6b09d629ea3e0c4e909ce29c213cca31145e139451c423f80aa024a113c13d136212fc4d7413d936e27d42608a048123082410083d906820bfc30193f10c0a02441458205211e0aac12090f52522181c09e8ff7044e09e400d8141092a3afc0238d3f1d823ae402f9246827b4774104820501220aac14e90f527aa0f641048201040a04f484742279fee152209ecff7036a04f43ee953118fa)) (q (ReplayFast.packedGroup 6 0xa62542c2b529c52a0634f86ab20b129fe35386b920b129f63e88f490fa6209c0b78697099a29de216859894e7125c347919894df00c49144a6d84420b049a74a698c820bfa04dc09b2999299e053849b08b644fc3e587d11e3a1dbc7a492c094cb4a5c8194a6386320c2c1434a558b6a16cc34485231ea1294e01b86bd261a16c4527c29d286d292e1e392809493128498f4a47892e1b42522c56d293126de2b689b6948351f42da4a3582fa53fa1abc66d06ad283e101808d014528163f28a5e93b709ac4ed828693f7297c0dd849f014e27e6a6b876286c7161c1b1909093ef02c4021819905e6119c07449eb895210da4f4c84b0ffd216e1b082990446216a4f2c43523564762137c26f059d273e01b89ce93c30ac479d49dfa9c207624edc30b059d2746158934e939f2fa496f49c3806a52924e0c58317d126de2f591fc8da30184a2a466f80864e322b9c8610cde1d242b986d08a1712fc0f486ef0a1526d638c927c935f0cec31193208feb189c54e87f50cb924ee387893a93570d247e4493b866a07c47d184d290cf0f9c9c748418c5e0e0c17347fb85d63e3458a43d780e2069a1a1c4eb07ae2a7488287fb10cd0c0631d9314820718ec1a1830081fb040c07e411581e204523f6c3a524491ee60cd8bba8f2710eca7e469b84fe366a2a5c56d08861fb229bcbe90ea91216790934688a73c7c52f43cd829a06ac4d243418d9a526a076cb8901da2ffc16e8341183e30d21a0c0ed17fe0d045cf83cd00862f142298bef24863082229c0ed17fe0f340218bc506822e7c60c803108a630a45898be102a64742229c0ed17fe0f340218bc506822e7c8a38c18879b16240768bff062a0c241439392868303b45ff94c301da49945ff42818be2020209ec5ed201d03b6112861d0c1614ec1a094cf062a0894184828101b60c4c16e82db15922aec0768c350afa53142d88c1106de0de456c8a43080a100c3938207079a53bc2a540ed862a08941848281299e162406d8af101da06d42f58b89027a2ed41568b9f16be3062076c2db15760b74564813d044a0c4c184836d01da0dbc15d818908062b6209ec22501b61874305831506120a0c95d8c350a6e14aca678af10bd604f461e40db81b60a7495d848501b60a7418a8309186a0a8c5ff828708a5121624280db053a2e7c5ff926513c5121606d829d2576121227ac0a12999121661a80db053a0a840da8b9f13c62ef404e8be129f201e45c48c19178a066c0c78c291ece2fba229c61d0c160b6c29a82548753210481043738a02281217dc1ad05671b342828aae81b70dcc5cf92bd01b60acc1d48373173e0bec5c485e9186a49945ff802f18aa306217dc45305f630d2229c2df06822ffa1d4cc3d0c32182c189830905ba15b461a85f9183e4aeca6286e101023f245ff85ab0b5a30442028b0d068229544ed437397120dcc015918718310dce16e82fb186a0d0460f8bfe868314b460c43398056070403442fb8a523062159c5e9056630d406d8c3d0ada2e2461a8fcd18310ace06d9458852f063c97142798142494211ec315050d070685e8f2a81b7070495e8c35038217dc2228309062a0a1c30e860b01b6494429b8bff299e14ac4e640db81021864305831306120b7416d84050d82304434880db13bd07062fa8c35173e2e2481087590f9e3d3c60c41af93a2273c2aa89cc827b531c4f140db93c20dbc4f540cf89ea0fac08086e30c2e11fa048c3d301de1e9a039c34101220eac229849100e6082409380db019e0bcc0d78209063a195449d40dd8bc61b82039c09107520d04039812701b60bcc06780dd06e6114c1d5813d185606be32283a7072a06bc9f883db052d01ce2298091074e0ea41a081c1056601cc06d8f7a8383024410083730922114c1a081211ef60704242931b07fe0ea41ca83ab06da08f413c87b907560ea409e93f91c6909e609e82788383114c090931b06823dec04883ff040207841b9849107520e541d5836d091a04f411e81c104f30c149fc8e50838309e45028a0f13f627ac4e182fb038109e613c8a03139627944de89f70c960ce437582fb05aa0f3c33680f3140e3fa453487930f6909e638089e913f209e40e089c0847b1a6c11e89b6901f335463e816d194507061e781c08d3704f44d789a7136e28d44da89ab0d36203c51f4a3d882213742384297a9f60a5a51cc68720b128be2da853c93eb51d498649f387b610224f6c07b0145275e1ef872108111dde3bb89d71a3a342c0a58d2a8f13346c6a881571a0d1e1e6a5868f1a8d070607984e703821e243c387f90f6611e42ff835688a7123422949e793ce3ebc6f349e782a2058c6eb49d793ae3e6468049d782c6054467f49c782ae345a4ddc209024d26a670e8e231c9d24ee204885d888a1cb2229c85d138e02441d5837308a60e9c1d489bb135224ea4ddc85d01220d041798126935326a44dd49c78682036c09349bb9d7e3aec29580d6935314b406b8ed1103201ec6a1493b9d223a5406b85291d1921761b984530122041c104812107520eac09e8ed119aa37fc75d8ec5005a3d3c02590ce81af2d3406b41af835e0884139829290b752cc9c89152835f08840d7829890ab10c401347c1894e128c05a437381220ea41d584e10f820dca290c52101f51f061d483ab072a137421a90908f730bec13c44538122) (q (ReplayFast.packedGroup 6 0x26426a6d30304a5352e4cc89911a7b15744794d1d8826104498e853b22fd346e2198f811f9218dc2d8460b8612182c7e44d0f8866104c85c86751f413416682899b13321c0c4ab46ff9a1e26044c186ff12fd344e218802303f65242687cd0f13361c2c4cf4d0f8e0a1c044cc4d0d92561bf449b4d079a0e1bec38689a09a0f257437989589a0b34144ad86ff12b134163868707133d3406386898099d7056c71f4c5d989e19d479e4c51836646ba5c7c43314fe2e3a5ebcbd712ad2ffe2ae888c8ec300ac3b048f58ab2156c47a4bfd8aca23c25edc55312a92e660e08b9897af111443f45519f7223aa136c26d0aa12f56320825897a7158c4ac4bcd803201dc97f8074975f0e9414c4bad931223bc2b2898a97532ea447f837712492ea61b8836f11f52e8e00c8077075a01d25ced1d304ca155c50a4867888e036c208801f012a024c92481c90582219c7fd950297370a742918f3a9707063c9424a6782aa00ec5334a6b8c7a14d2526c43109b519e613f918c8b4b05ac52643058bf23b6a124c2e101663cf20cfc0410086343c0cf86b31a1a2e741248207034d09260cf8b9d0e4e0c143598d0f0086092402085a90b4a195c5d48b9b174605bc53545a5833e2e7439385a90b5e169468792bb003210dc3598d010086092402085310cf21e945c14b9d8b5216bc95d819f0d6650d45b5427584ea29aa5c1cbfd14d50c1618280ed183a2e0a182c305033e1acc68780430b522e745eb8bd516d52e766878ebb0a4628542d785a51a1e4aec0cf86b3003201140b58c510cf210da5c1c19f0d6616a45b5419f9a1e006429185af0b4a067c95d8437173a28540218305170630ac33c4b83808a37fa182c5a5003210dc2918a150b5e4aec021816d02b60c1433c8dd2860b05b45e4419f860a2e740cf8d0f0086006401485a50d1210dc5d6849518ba2f345c14bad803216942d78437175a4aec33c4bad8086343c5ce8d0b0032169421b8495060a067c01486891d762e0e59385011d79067e68780430492010400c85a50b5e16a421b8447095a2e0c685819f2576346a0cfc6570ca64fa453581fd033d2e0e2d28019086e12b402180290b5e148c95d8419142a347468d87cb008a1f5c5c18bd3226e2f6a5cecd0f0086010400c85a50b5e148c95d8bad1a3610dc9f48ba917362e9c25681a921f22e725d6cd071a1e34140148523243e340402180410b4a16a45d68c751a4a34f46844bad860a0104014868908b63514546c4970a022cda182cd0f0086010401485a50d12148c5468bad1ab22ebc6898d6308b6346c6b484971a422cdc182816f17fe2d5475b4a8d9a1e34040218041005216942d48523151a2854182943f1d6e33ac5aa8bee99d7464c5aa8dde951b385477c8ceb02da019c3aa87d71a4a3bc489b8efe8cf319e45464d0b808a3f3c7084bfd9a4a15225e6cc5d02da2f325b9cbfd16e605940b481611a1534f689b8d109a4b2dd47c585e09a3b34042d285a91a3a1782690d2b921b5347632b8d1b8032169421b929709523cf268cc4ab1e79343e2d785a500321af400b8437094e51f2686c5a9088d34062d792bb0cea195400c85a50b5e18f42d48f3d13d634047c391789a0f010469f4d058082350a680c6550d662daa5adc3190a9a3eea54dc0e715364c4a1aecb5b02890b1e163858305360a541ae82ba99ff39ec8004ccf805a116c9594c698b5a1c9436242e78f4214ac17348678696219a624c6750c6a1c6436049c7808a271c6a14c4587ba07fc2014c43841241525fecbfd16e634040b78d2a987b19ec3634c358c6e14d2614cd0302c6350a610c71b1ee12dce6108e0b16e63532610cbfd1a492c7625694f68fe32c743f147a787ba0f6c04b43c981de0f243d34115889204543f88460982b0cb405d862f07163e3a609c7271355304626b853e8ff703c43fd47ed826e0f8c3f64b0b876a2c2a607c20520a91ede19e83a708051e1631b91f282e74c940b987850f6d2ffe2808ddf008a34825f7cddb008a347204cd1c701312f86196932e978b030405e8898976b3f2c0228d270296346a048c64f04d202425cfc2091e612e2619e83a7080909d632b827506492dd62f082750bc92dce0b181691a092d7601a829f00d12d668f3908896a7147c2a68413004d2c6e98084ee81ef03dc58d45b38bf216ca5a8c2451ed514262848812969b13ec23f4b298aee2f9c82c90c51e812c9635982f3056a3e7a433c26b10cd2c8e15a90a693cb2794a3a4b0d894a4a5c26f4af185e65104542404582a601146584ac587fe17ea554c54f1f0609dc04a404582be054c710816b016e05245548ac51c5e01146c0809f1db6036c56c82cd21922f94571d13324aa542256ccabb0bf64fcca0341bf8a8a524c89b40459b021af4a0384dd086a10c4032809f091a083410a81c907fa1f045f281c91db6036c04f8c691ffe01140df4ac582d62b140da40fb81f641c423186a895930a9c81a4ac58292054c019815f1c422aa456480ed1c622f947198ac5087a38e4a0d94ab0f961f3471d90d70b0611145f44ac982a62b247184acb8afa0abc9864ac982a62d7c7144ac58d7a31a421a84dc95771af435a85fa955305b40a98e34953b0c3c18581dc8f47030426087a293eb1af44fa4a9ba91e038a268c6b3055e1342549c195234d2a362578f3c949f00dc5274a87873a) (ReplayFast.packedGroup 6 0xfde2a88e4112a60374738895b1d7e165c47f83f712b23984120856311d539864a98413004a006412c8fb91cc10fde7388e411c3e10c4012801909b218e41fb866504b139c6720855101ba02044a88e7112ae1be4385895d18922562738c55112a6009400c8e7112b23efca294e718aa2020437a895d0bce39862aa89549c83387c06e841314d6037421884131ebe136270fce0d1c3e10cc2a88e4f1c82256a728c597046223fc1d98924950f0ecc5434e1f9c3e393e04080dd1eed387e2198e1f1c1a390606e86c51c7f0ee40128bae9c3f387c6ac4257a106095a71ec6450a7938be2ee85fa9ab33564040447787e211da70fce1f1c49388e2098e229c4b260c0408711133611144474e238c6e14f270fce0d01ba10cc01286c50c6a1afc33d8e1587720a62709c4130a6938362a880dd010222ec7068e131192230438486fd1196233431a86750d7d384e2a888bb1c260202706c5511176020470688c91c271c3c4604e0d8aa222ec6a580dd0102104c208865311821c4437e88c7119a371606d86a91891352e21884dc9a171bd44cc4bfd886218e451e4bd58102006401180e101d2123c37f4bb5804a006431e8bd487b710cc1ed9468969b164448349f39cc638c40a58dfa8ee700646e246eb8142408a2a8c0810862008c4f9855117462d343758df90ee60e9c1cb83af028a10c426e801900462b447e0878895a3232c464870111811dce5fe80dd0aa217ec5a689f31746020421980250ee62b4414a90910bba0e6c6ed46eb8aa210cc012952901ba2ff45a689f30aa22e8c0408433176a21dc568909116aa0e541cd86ea976b2e8c2188023074e0e5c1d781450dd70064011888d111e21c43758bb5112203841a38fec969b0d247c08551169a0eb44d586390862137c4f98ba300460e5c0a280191f2203a43c48870969b26ac31b8f9113e615445d180dd004a006412d877315a3548c69f477393e621da2f3c4130ee5154606e89f317fa17ec2a885dd27a60d242f38d0b068e0cf4188830f080e036c0408ddb0d8a2b442188411092629340ff8b4c95a310cc209802500323d7c7e28ad121b1179e20380810032408c3628dda8aa3104c2a8854d17fa03742fd8d0b13e610cc2f38fb717fe2222685c4131f722bec2fd4bfd93e60374a96888a93e7104c4f985510a9a0374a968445132210cc0128d0b2a362ff48284d0b9bae23d44c48637135528ae31e8a2a93e710cc012952913e52eb64c485971335109e2138bac973f104c0128019081614d417a825293e72e7c68580dd08660094a968e0d1c26352c4f982949a97104c18683450a9a352a709cd0b173e037470585fa9c1b3e441a48f8107820f642044e0b810210cc0128295053227cc2ee839b0692376a5cfc0dd2a5a382c685802308620e5c0a283af074e020400c8e0d01c203a42478b9f07be376a706c2ad1769342e06e84310032008c1038203041254b40a08d0b074e0ebc07084dd1c162e0c3c44e0b888a231a685c0dd2a5a02047068d0b118e23042fd8433004a0a5414c85dd0736233437788ca9a17006403d80230862050470587899a161e22706c019086600940118dd501c1382e2188433004a13741cd82989bf310cc01295289bbf10cc01282af0531376e6ed8ddf130a1bac4c14ddf8dea1c044d14ddb933e268437789809bab0e5414c4dc580f6081c03b46138c7e11c22edc4130bb6184a6d8d49f045a08bc4964d699ad2268c37e89829ad31c243788984983330646acc99f0e1e260a1dac433082616d42d882b51aa50e7e1da839e9aa31c4437e88f3251a23e269ec3eb1ee1347675583f11cc5343e2028d0787360ebc14c4d05a606356262ec70112a13066381870913012ff61ec829a8ee717642a4466184b61dca2a8c30d1ea90a0e209855112a908f620989871f7223ba06ec23d082603742fa854881bb037411e8445111108f606e80810866104c6a882830bde3064760823d1a360c341a486610a9a41642f089550cea1c1c4ca423d81020a0c60c8d5101ba104c11e8d051a0e29fc6878b8f1f72109c62e8952971f264c2af8986847b020414185ef1d822d6c6a880dd082608f418683450a9a2ff44c94b5b8866104c5ad423d983208f404042838102354406e841313223ee42a68315061a0c6468d842718ba255c11ec40514fe1bfa06ecd691a3a37146d880811ad2354468e8dc511ea150421980dd0ab230646b1895913163eec2f18345080a09ac5c78245050503760408d691aa234746e288f50a8226244cc8957068a037411e8d3c81bb020421985b51336091437592d10506267418c826b01b935462198be71aa134f62d78c4f14fe2daa47ac8f51a7a26626e2cd1b1b8a0d244ab855b11d534766b480811baa194c7c8860b1a3637143308d1d1bae376c2ad870711de16bc47b4ddb9bae26242d7899b0e1225fa6ebc5530aae23ca6eacd6918ba36c62aa8553133131761f680811b6231726e2c34d1a35317620889991a0a262c68385af1832307462e4db181021c34387897e9b47195433a90589b0725642aa895290830ca44204afbaa362bec8f64115925a2584452896f065a02fc08a4d6b897e23026b4c5f51ac5319ea728d3e98af315c2a28c669ac73b042a28eb897ff2ffc43a4d578a8a355a6acc413004a006494d8d538c6e14ea6a8c4130a92315c63385450bde)))) (q (q (ReplayFast.packedGroup 6 0x141ca3c426986f20204377897b0cd20204377864d01ba18ac248848b1146121c7c8895f12da24ac22482d30a5a149430082ea820702041f682690d96040a134cd0d076609a49818f9306f223dc4ca855b133509a604086190766260c1d989a30bce26543278f91126a0b4c194848b12d20eec3328487092218144bb88ad153e03c40f9891f162a0f1c1348f26877726342ab88f6876702043848d0d076635a430c832b0c0a19941dd43b39a1a0ecc0408709082635a448c80cf078e25b432883c91f2219947dc892b0c7225f4169832912be09a424888a301e22cc21e4c0810c320eec6b443b39a1a02043848d690c32246446e83b307770eec4bd837986f234121ddc8ed0bce155c4be43b3878e020438484131f2219947dc892b0c7225f4169832912be193c134849111463f440778f2886f316ac54340918666104c1e4809104c622247dc8874850710443238470818324ac060895e84632f1449380bb113d07be4b280c112610376040855107660374081cd6912ba256c377895081bb1c1c1d982830ca6040c0a4855101ba02042198431004a006431a83bb09b6137c247848301da416433d878921d62a1c12c829b03de23ac1188d5083df257449c8925113a253c1bc81ef017617f23c4c6fb12ba1be44ab44df8776137c38383b30506194c08181490aa2020421884130822136c4a8892b091e1bec1c088a301b602ec47943bb850618d426f8707020605242a880dd08661b1435f8ac70cf60eec156878889bf1c1c14181030292006401183be87670a0c7c882830206052400c802307660efe074848f01c10ece2a88a4d09be24944ad82830206052406e8081082610446a58a71077e3de431c894d098a0eca526c2830c6a182e3058da289bf0a0c08181490862293424784df1c9e040c0a480190e0e008c1418a4d091e03a421884df126a25a40608e11181313044c14a4d949a040c0a48d4b1c9d293608181490e0e006401180e10aa222b449a81ed01760e047048de7077e3e1c9b9907718691c1e7c882828c331c1c4cd871113050a0e040828318320a0c0818a4d0c320202526c28318ba30245264c5d8506356404042838aa202044ac8c5d0aa225646c180ed1b4618f44a985630aaa0a0a604c103029200640118c091a39360e2a88081180b30148594c5d98ba256a604c55101020b6c3208da318120b6c3208da318093476074846b1a39353632a867501b6416268ec1030292006401180e90c7e154406e80810d7e19d46028c099cf62542526c08108261044387870d149a18fc2388c0512fe195433a80db1f89293652680dd0d8a040c0a48019181203743628103029210c4011929c986b052400c8c09a58a1e22526c103029229325e9c96b018224da479c6a91c1118660a484310032008c60289810caa19d41fb80db20b218fc32084db01d2259c49984c107670304708410391e60ecc06e80810826040c29a863d1831040e61a88f302060ecc04080250032096430c870f08263ee46048bd28c3330d408180250032096c47983b31c3e383404084330c32135c1dc8c05130219d41fb832b1a3a499c85b461991e61862686cc19010112ee20984ba986b020447980dd1c1a0ecc6c18c1891e7040c06e8025003223cca298a87882630d237dcd0d0e221bec4c248f381022a1c1d9827b11e61c1c7124a879c3e10c48758e7087e3009400c8d4d04b5040e70f8e0d07e22a1c98981990205360e04083b71b052a1e1f883b31c1a03740408a870c32360e3208f9d18092a1e2198025150d18660408c1907650fc61d980810c320fc460c4d598e0635621f8c619076602041f88d0187ee34044bf43f78e221c3c4cc43f181020ecc30c8e0d1c3e301432a84d707ee0374209841101b61aa46c1870f12660fc4119890d0576064468e43f1980a3a6c1f8836f1cb2251c93390b49b0726046c1856311d9360e2098fb9181315544be4c05980a261437b8980980b1c3c37e89a08c330ecc06e8081181218d430c8c051892199447686fd11f123ce1d980811f7e23ca686c99d0dfa25fa479c8f30e2223b2602c6531c3e104c208860b0d51186660486351c1a387c1fb85230766037404082310c32301436083b91b6108c631a8653082610443549059189219ec68682311d360dbc49f86fd1295302670f843109161362383c7090e0e25fa1fbc3b31c3e037404083f7082623aca068bd392f61c3c4c548eb882610443298e2312f61c4437e89891b8a263a1fbc3b301020fdc4c6870912f50fde06e840a876703741fb840b0aa2104c4a98e411ca2256c1d988eb1f7243ac6c18954876715444a98e5112b603747208ebf01b60fdc70f8e0d082610445e983b907661aa46d88c0897a715445e983f70aa239444ad8e0d12a23a2c49282311d36037431a86c10cf624e47308ba89d17154406e80810c824c4c36089590cea39ee37a895c9ca315440408e5118ba25622eec3e90bba207a730cf1310fd39462a880dd1d7e020434883f71c1a394414288ea9ca3394474d931304622492728cebf1ca23a32720ce0d0aa2037404089571c82256c2a8808112ae1c144a84e418866104c012841112a21be4385895d12b218d46248f791c290fde70680251c8200641fb93a30aa2254c70f80dd08623afc1d9825b077239844ac8e718cca18e426c43b3876e0ecc4ad859711fd) (ReplayFast.packedGroup 6 0x120403a84dd01c61e9446288c90aaa04fa2d5c0c102260d1409b872b08263ee420885ab15ea11fa2d5c97112ea15544b744c38866009400f881f0516024c0fa9249098504de06085f902261cac23c83ff07f61c8c1a285f7086610c4012801f08e613dc09b881f0516024c0fa84c38392213c099447988261884311862b0a6a262a09bc0c102261c8c2098fb903c20d1439583ff026e11e445784e5114511e623c80c10dd20c9c422884d10c2205c261897d130a246433487fa8987030437484e509ce143c47284c3188a233223cc9a109ca260209bc01f012a030408987230e560d140f086e908263ee406d888d026e229c45785ab114504de0788137064f0cec32e4137908a21344308f73102e11e428685ff12fa26143fd89188227078406085f70826036c21980250822007c10a8213026e1cc432a83eb0226138c92486d9103e187c310832706d64f6c14a432781821ba419385dd111a197442688170a1a2212089c0c10bee04dc39882130ee6220c89c811313b1177619d833312b10d3632e888c864f2274455889b112e0dd45254113818217e420985f7042649dc3028535227219540f08fb901b609ac2ee8fff13ba0c9c1a68113113a22ac44c939d11350d3631786231265044e07881e101821ba42088771022602dc4338471096a0d34287835592fa26042aa897a869b03043748815102621243d8865d06a904de06085f901b610cc21884130822194c38f8a87026e1a1c8034137869a194c109821501b610cc2098025003210441f1813710ca187c1b5863b27b6198414a4865869a10c4243828709ee0c7c427c01f1efe077c41cc26b01291b3e1f08c1e8c8b006403a8ba3181d16ae06086e9082616ac4328849161e155444c88a5048e191429d45ab8cd2030437485ab112a1fec44b879d160a16ec45084e50d9d1fee2e792948ef3009400c801f004621fc98481f310dd1dc606086e90ee21de43d8884f266a0d564ac89470cda0f141ba83548f3b09aca8e477382061044080937f08fd040e08180c112b509a60608269134518de2a985290a5a229c4b1892f017e37da2c9c43308261a0431b82450b6a14d217ec2fd121e2d3448542fd975a16542c9898c845b0894116822f10f60bf44434709891a12244408883097e4cec5678873016e51721bdc8d506f6234a383c4e712f11c162e289968ddf170c48d46ed9312156c4c346818826354a1ddc3bb11ea15944c846659192159446343f189460fc2323c43524dd05ce391817287670f7c1d9463980622b7230cc41113d5185e16087dc8c0312849c443c980660f222fec037083116ae37789b28aa30d244eb44df84d63d72247c6351825120e1ef93d881831a24060420b887a550a08fc11f04150fc630b94ba87bb00f450f43d980aa20e21e7c40d24950f26152943a878f103c9e143c182d2389a0f7c4131f7103061e0808106561bfc6ed81ef018210cc01284071c160f9414c43c183de02041958ddb07be1bfc06084310032008c97f844517123fb42038ad109ba2f341a3839701c20efe0a287768777104c47a854d13250de66d888ef11d208cc473432b818207bc1a4808104d20cac4eb83ba865707bc0608269010210c400c802306560b8c1bc89850922122c457848709b225ac07380bf09ee12fc6f585051c350de61a48fec865707bc1a4832b04d23e4449b432b83de03047f641ef820602044a8870517ad04ae0dd8e208183033c7c88103019e03044a8849103c22494040870512ae0de44a980dd113a122c4a68487129e14b43fd40c1819e09a4218841101820c6c18983df07ba0f641d983f9130a252c47284fb0c7611fc49b897906f65512060c0cf0692101400c8023018204ac1d68b89077e0eb40678bfd072e07bc1348433004a0a6c157832b13aa12441188dfe865738bc46641ef8862064c26e412b819e0de413484330862009414c812b07320cac1f884dd119a26144888937131e130c1198e908183033c1a48405086610c401281ef05320e6426e8433004a375421985b50ee6020413483bb019e008c1e083f117aa3e1c7118bfd26e60304382890b118e26244ea8597135107be0678349080a10c41d68b8909ba2f545fe834901ba02044d58d1b0c6e030438288c703de26244ea85291c3903064bf88c1018225ec4ea85911c390eee4ce870513090e2e21880190046039c26c81a4819f02040678701004a006400f80230dfe11149844357848a102a0b9c32b216904ae1ec833d0775033e1348103086600944ac89a107be033c19e8b891baa1012067c93302062564067838b02e5033e08189591266033c09588ab17c202ec0b9c8c9040e2232095c0810dfe2604081895904d226841ef81e108620064011834704120804102840511c2050446484dd00ea130c1958947079e04ac5f780b702e50cae21980250655033e040810312b209a44d086ff07be10cc012879d0f62033c45583470402081420288e111920d5c4a3832b8d020e5c1958294819f09a44d083c701de03c447080cf12e90f1e0818959126607844468207182a2322134c0810d9609a46ed43bb872a10121d9c43308620c741ec8a3884d3020413483b30dda1bbc4bf43b393361be44c142698d9602042188019004609a4248848b115a121c4c18f9112d213644bb84f7126a039c27280f1017e0cb43e48e1b0ffa)) (q (ReplayFast.packedGroup 6 0x10c44ae8233034604a414188ff0b5a30f43638fd51272199c1e8835b0f66218c86884e3064e1992141cbf31a4606d454082a51cd508ce079841308222fcc35142158cb604fc0798c050c52368c385870f07ed07c6079812d027e1de406c873d110a21fc37480f30866009419a81eb110221ec26988730c4e211c3f6879f10fa0dbc17480b71c2a069a089c0f30c6a044c4468885010204fc387887e822704b408980f30c8221ea089c0f30d5e069c31a888d016e03cc35586af0dd218f4310813f161e044c1978847044a1e7c15d82e903e2241c1bf895283e308cc43b412d827e03cc00c8023025a1de410a81f10dd20a0c310863f0d5e18f431a864123161aac5b98893117a230c46488b7017e379c6f6852f02250a0e0f8813f025a1de410a80ed01e610c46d1888510e2224414181fb203e2fea141c41308221a8c306861e83e32214040813f025a08543bc80f30032008c382870f0e12038c2ec86fd027e07c407680f30506368c38688cd12d62f4c334470d8866104c20882db0602368c30f8ac70eee2332384c08101e618fc36c4705827e21fa334c4c11bd518a609f895101e630144c08da30e1a036c4bf43f781b6255a141c13f01e60fdc6a68c0483e3194c32a8c04825b04b407680250046006400f93090cd21b64040813f10fe21c40f8836d01e610c420984110d46368c329901f112222341e581fb12762fec4408121050618a236cc13f10fe03cc38886fd111635344484669827e21fc07986af0c6a0204330c70f111904b609f80f30862009400c801f00461984094812d22d221fc438930903e219a443d8329070219dc310863f0f46220233bc0250046006400f930901e610c420984111b46187c448901f03f63ac2334c0250046006400f930901e610c4209841123ba19044408da30c3e1304448901f03f631b2330c66115c221c2332c94f09ca2572330cd1510e1191600c8023117a038c3d2462f8032008c8634629803210440118fc108e1188e188831d0805183621880230cf61a840a28d148bbb177437c86f313011776685897e81b303642ee45ff8e52101a2eec63f0987104426b84708907104c2088369084e195c1a5863d1ef90f6e379870b13090d2e20983430a9104fe09f80f30826009400c8411003e008c1a5808107b6195433a84832612130c44580ed0e16187c2ecc6351119130e07986750caa09ec209841101b6176430f88890c6a2ffa1edc8910696221404080f30dea123c446434b827e03cc39487271116159444641fb89860d2a09fc0f310ea0f6c241813f112222242ee888b0bfe1c9c0fd45ff81e602043798fbf11191776079848311221ca48758081111a1bd444243db90ea03cc2198413004a0f6c7dc87291a0e2bea1edc87506860f6c1a280f30866009438e8d0e8b5716ac382899c8b57171c2e7899089bf0c8418a8a80898b138c272832712e103ce2238413111e03042fc85f70a92222407988750aae2ffc54388868987138c2728327110511e64b4859112c90bfe12682fe87f710cc33b85b0877700dc8c243878c52044a1bdc3ad06f50e0e33288b286f710cc2da8b9e86d323d447889910aca264a1a6c3bb11ea23c21a5c4e910e50d0e2198019003e008c5ba8b530bc10cee2ac890c83b724c44cc8965065e46440ed84d285ff104c71e426d91fe0e0c47d42058ca6195439742018402266410089910aaa2622100cb8f0aa615644c541fb8ab2223209fc41304d903ce22380f3111d04de1878af481e703cc09b80c10bf2030437484131f72222443f886f068a1cac391828708f22234448826b0676197433485ab10f103ce09b80f3018210c40128019003e008c531813f09161c7c2438ffb09ee0c7c135809503ba224443793091102142c439413f818217e423c84131f720a14112813f111221ec44682470aaa221a09fc0c10dd20ca4420879f108e0d3209bc0f3018217e41a5849108f20a147ae8225063e049c05b8137091a030437480250032007c0119309110204fc446833509a504fe42288471ee63ec4384413781821ba4446811310f601cc43f4113865e2b0458740f3818217dc2fc843102260d2c24884df08f2298c1428225273212242468121026e1cc4079836d10fe22340f0813f247e292c0fd88d081e707842188019004603cc0fd8075040222ec3d28145258644e2100c88d027f030437483350cba213440b813f14960e1c438413f81821ba448c8913116a131428740f3886213e489c86e70c0a0bfc09f80f3129e25d41008928827f235c46888e106f6292a079c0c10dd203cc10284e70a1a04fc40a8967129a212419a865c840b25444c0892b04030e0c91f413f81821ba43e487f70ff21e7c40a850d12a22104495413781821ba421880230e460ffc10082050c8a05043d288cd117a22c41a188be8227044c09b8345027d0c9e2088241820211fa09fc433004a0a6c1358286826f03042fc81130e5611e41ff83fb0e460d142fb86e908263ee406d8433004a006409b84c3027e4284aa5829527ba0914120836912e225e44508975122a19a419385ab90be1fea1b4c4130822196430f84810c9104fe06085f702260d141fd83ff098617e420980db004a104430686050a6a0da409f41c78862071c27d413f8182044c39583ff0e460d142098fb90862009400c801f004616ac27b84fb188a) (q (ReplayFast.packedGroup 6 0x41ba121c8c9112622f412188b684db0c3c84242698ca6024421984310032008c16d863b20b21a1c1ca830101c6081c14140f383e210c4134809108661114396865304da124432f80f3076a384c18482db072a28e2184c1f1076a194c2198431004a00641848ffb050a0c5412d9059072e1a1a184c2e7004a006412c82ff0c6e375c4c842ff8dda23ba173c01900464062136c091088a09b2141c3490032008ca0980e70c760ecc201426d83e209a4396843109b209b41a4826908060c4c32f83b284db09a404884310032008c050820907fe081c10180e302821e9432288b111262304466850b119507c60f8812981221114094822d0467104c1008fb9084d08b62098a6a83e3123c136822d010204fc0f8422d845a194c209841101da1a8a116c32f0c6a04a462482830dd21c94709848b090e12441a581b5045a26144ae894b12f2265c45782e706de0bfc0f982d501e224dc585833111f108b61a1834b061208b44bd855312f908b621884f7065208b427282330aa625ba194ced90b86255445381f31286142428643098c9a25fc4a2898912ca22a44b9899105aa19c4318851301e213947964283825202046248334846713144be4129846609b4194808104661954048844505060f7c184812914fe4144213430985ba0c246ef8404865308cc32a871b0e32137c54080190046007c5a9833e846708cc34f835501da0ca21aac2330bf2137c1a5835515020cfe184833e86ab0d2c188833f850e0da2119c09101020cfc2228232867f020419ac091088a123c0f8432f85ba19ec194c6530c6a4162193c3af080d044e5d489390226248a174cb53069909b631a87190c1507ee136895b03f62492136c26d126a0dfc487426d870a09b2169c3130765071e25d80250032071a145c037231d08ce2ee89a107b62672116c215130a1c1c4724215842a237427288d8842b13a4275896c81bf104c20880de83f70b8c1c4826c838f094c205412d886204b209fc445012104b63218a3c825318f46d140f38e560d2a06fc2db0c82187a048c13f10fe009400c801f00464c2404880f30db21c3c2ec4091812203cc09684d71102104c20880810d5a1a8406f887b065204a41b7887d05ba1fb47bc861f10e6224432c865311061fd4446412981e6024435086ad0d6a04a2096c09101e610c443884db0c7e085404086b50d42037c43d8381025303b433b411386fe23f206fc0f301221a8435686b50826104416d861f062229a406f846b1439037e218873d1f69036633a863522690246079801901b201dc03a83b9027e009400f802310fe4c2422385ad18d204a444686e90e36192c06f887b03f60b4c587867b0fda0a2c4228c1110e621e47b9888126760244441848910dd037e06c844701e6006403a807702521c6c448813f10fe0ee4634888d0dd216b40128023003e4c24320873d01be1b1c43788810cce0ba499c40d9888e08cc0408113025a03cc20987250e361c140e38fb9045a04fc07981fb0fda084c06c8489111a22444398881066a220a0fdc0250032007c0119309111a224443e81fb10f62dbc587422d81e60edc19f824704590bfe4a5837112210b9e1e583c5129508b644688870aaa22220e3c2e701e6044c096813f086600940e3873d04261fb414c41c785ce03cc20980250032094c0e383790c7a0bfa0e3c12d022608cc38282e7045a0cbc012801904a60204079871b0e4a04fc1ad81a506aa071c30286ab064e0dac1098489070e092c6994387921a244448088cf12060cd619a87f486b700942198bae86ab04b4089823305ce08b4197808101e61c6c39281a5038e0c9c2fc8c3c864f04b40d281130862008c6898147064e124a197c2e7022604b40798433004a062c0ba947c845b02040798725027e18fc26180d9016e062c1a7822c85ff16a429e422d911a21dc43d8875045a0e1a173c0f3082628ac079812d077216b415d87050466020438d87250866009400c82e7176a096461e86c70536199c2ed80df111a221417f898f11de25841748a3e81bf037c26142ff8ac6155447842e98796211443081fb0da50b9e079823301021c942098fb906aa03cc58584131f7204b41dc85ad05760894382823301021c6c3928113027e0b9c33d836b187a0a2c29f82130c42223424483350cba2114430888311220cd41e584e505d21b544b185cf12250ba627287f50daa237c2e788d085cf0784174833505ce24b44a0898f06de4a247c4919085d324cc4d0894706520dbc3e1928885cf078419a86250aaa265c497894306de4a2475982e70f8d08ce09f823310fe198444242839a0225444ac870b12ad08ce0798635042904a61dc8fa88227044c09482158db222120f8c7890df62542094c081025203cc2238725111904a6089812d027e03cc21980250cb6085404081f101da368c39a82e90346069c1418233025202dc4828951130a16b41e58c3d0d8e0aec49f8667044a0a6c1ad85db0f6a25f43d08e430aaa24ac17f897a85d310cc71f42338226085404081f101da03cc1418877025a069c0d181290226085404081f101da04fc32d80f31b461cd411984310b5a30f43638fd50cce0ba43d9887d078a0d6a174c33510c6211c26982e912960f2c36984e309ca0c9c49e42e98f8a218c1e283f506de0ba40fd90d085d324dc06f896a846703cc6d18081027e) (ReplayFast.packedGroup 6 0x551a096c1290ca6030406e865f1726416200fc1290ca6030406e84130032007c011834b16a6152418a86d703e104a6094813f018204b406e413f838e030406e81730e52137c09f81ef1f16109a09fc0c101ba05cc38e813f132e071c359820501da2a02102c0c1012210c432c901f0c463184101821482e7071c06080dd0866081439185b50b6205cc85d836882e7081421981c70182037439185b1041216d41ef8655012210c42098019003e008c0f7854916a61b5c18f8315061a416412284d9045a05cc1358e11137608c2116c091040e0dec607824c84130cf421985b5074e0fea102c0c101ba217404841c7812211140e34201846205cc70841c7840208140e38426840b080409f80c10862104c7dc8991121225f4119822d1ebe265426c89630b2a12fc77a4201882208041a580c101ba104c2a486db0032008c00f8b53063e11fc186831516b607bc04884310466120c2058f5f0e6e13642498209024e310c5498308840308041ab836883e700ac7f794ec827f04fc06081f31d7d04fe09f8243040a42ec47a426b8032008c12fc0e9091a0382122c4330c7e190c2d8423184620ba20f9c091088a1624121824503e6242c1ab88f4848b090c2c481f311ea102c122833a849b024421884d9050603ca0f9c1f30485091e15081b48487150409f8200847b030406e86b31896313454041f3853a02440f98445040b030406e84330826104447a85b5189e18f43598247040a2f9c1a18a810e3a3de40898c4a840b030406e84df18ae285c54041f3853a030406e8433045a102c0e3813f0e6e0d14143826b16a107c632f905883b7059c62841038b5624742d586ef1241038e06080dd0dae0d0a067c0e3115903060ed813f03e20304081843303de1cdc2458487049a508c10280cf0bc612fc0f940cf827e033c0f8899b131a154c4ca4205827e033c4b089650aa6258a0f9c1f303e2030408181db027e1cdc245843109b209ec21980cf0b623c3c2949005047907ce0ed813f03e203040818737284607bc2458487049a104c39984110cbe3de4248843109b2033c37482e7060212fc17f80e3048607cc1998ffb061e143c12f8973040a251440d865101e20b543d7430192ca258c2e2891285cf04fc0f882e713350bfe0f880c10206076c09f8737091610c426c827b0866033c2d88f0319ea00c481242e7932a171448f424d882603040f8813f02061ccc20887370cbe3de406786e912f625fc4a8898312fa257c4b6893f0c561644327851308920b5433683750d31090e09f80cf0182255c2c88952840b104c20883cb078a26747bc894483b707c40608103027e081406784130e6e1ccc32f81a70a9a152418a86d720b1069e17f8dd71322158447840cf83e2030408180cf0d0204b609f8736819f024422280cf03e2030439b8102819f12440f880c10206197c70980cf0862136429180910866104c00c8411004611145b38733076a0adc1268f7901ce04b41c581a7028f07f40a3412d804600640738431028a19143d282e7142a340a067c4131ebe07c406081030bf22862060c091088a090c11980cf012204b410381f103b60304121872d07be0c041d690c108060c347c5834c860310cc20985b51ebd04b6067848d03e2076c06082430e5a10cc20980250032104401183010c8604b47bc80e10c5e0cac9058298865710cc20983a705e628ba180c2330487122c06741db819e07c40ed848b133d076e048844503e2266c0ed81f1133607bc12142e9917a0b9e1188893017e22da079c3ad07ad038e45485911149033e0488445019e038c07983df0032007c0118fb708060c341a282e8819f10cc01280190046033c173811b00e654a407441db8aca23da067cdf903e2033c0b9c32b12d2302446540cf81e6033c07181730e421c8c0f8843109b2076c1198523081628548d38d4283b7076c07980cf01c605cc39181f108621364048843300460c0420591a70eee05140a08397173e07bc50785e2860303cc07181730e421c8c11941db81e6033c07181730e421c8c37481f1086213641b6830106560ca40ed8232865727546b588bc83b712ec205822503b50ca6768830f8bd63b4a180c4130a92266c4cf82438ab226520b9c1f1010204fc2a886fe81c707c404884310032008c104820709b2038c0b983ff018225a445688cb130602f42608dfe82e7024410384310046080c0a080190412038c0f884d903c2033c07983ed02e60ca43d28ad120ba224c464808101de1c8c12188c70abe12ec46141738122081c21880230406050485a80190412038c3908301065605ca067c0f303e2024422280cf076a3eda067c43303e203cc2188091061e033c22285b1040e008c10181410032082407184d903c20fb437f808107fe100490583290f4a417444980ef04850ca6050809082e710c4011814109b225a446589491306238c7d38934819f024410384310046080c0a080190412038c26c84330b6a16dc39181730f0a02040678ad112d222b44a4898311c602f47d2430f81e60f7c0f884330aa20cc418782b1065216d2198c09108660d141428b67056a100a187c0f30aa207c418783298e46179c06088f7133e15744ca430f81e615441ef81f1086610c42d885b509b20c263db84310826006401183690a9a0c34201837b072e03a41df83828507006401180e705ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4e158839302ee01e22b0c4550a46106a2afc5051ba11576090850e8ab30874155947d0b71154e7b7876924c50cae2bb9003055e0caa2a8c2b9261907be1589195002e07ba095c1b3025514f601994388a770b54252835b0be614c42998b288a4f141c34584ca8a33155c211450f856a11dc01094e28a1b070c089450b802e4652284c0bd16f1137e017869a840b06ec10241e5a53e216c9c884ad08da07921ecd2d107b1135e1dc941687b31a5425986090a75079630482f7096602bc0bf80e883c72fa41c34115822a1b0a067c11b05b2033c19241bd84fe3a52069c1e503c62b5a068c21f00860f64a0a8259037a0344069838083e302740f844d388b64ae489f44c98a5a1312067c0cf0bc5131601892210831130e18c8f8b1f7513066528171195112ee15281b4891f056c658409985b20262243c12123bd120e9e381b488f30a749b3447785e6062c976446f82e206d222ec463230208ca21bc6a109b110ce23791d888630ad4919435b8be60d6a07cc58301f110ae00a8ab8884f4b4c3ec437f8af60dfa20ec5792765104e2be8412865700741954413855e31aa1d3c46b03020e9a208c5230bf91016345868d0ae9100e4fc92148803064c07d43fba55606d21fbce3102b63aea08ec125023a42fa1fac17128ed0f7e28c885087b71d2c31c43d78afe3f121e8c57f01f507be2be930d03dd0f167688f591d210efe1388583040d0ed686482cd0767495459a421580a208521d3c517072f314c7f893d0872b0ac42be8f332a750e4e158857d1e6629021c5c17720d90e1e3e5913e870b09fc07a4383892a08ca19fc33f1c510e069f6922c86ff12ac119437b892a43c21bcc2b525050dd62c18b5486e3109498385d086df129c11e436b8afa0abc9194369894e09c21adc57722810d5e2c1826886ab118c2349078869b15e4141434b88ee02021a4c5a713c90756191831d03aa4fa21a2c6b7266d0d0e216859c867f37bc92d8e9286771a5c81843358c9e194420e433397d6407a198c10d1d310cbe2be8f3e86570b2414a431f82d20e4c9b1430f82d24d8a184c16915f10c06344936285ff018c91e42fd84d612ca00cc01922a90ba600c8b0c85cf00645ac42db8032299216cc019263103f600c80fc837b00640de42d580323d02169c01923510a6e00c866e850700648b8427780324782138c019207509be00c919c84d7006494b4269803249ea126c0192531091600c91e68487006479c423d80323d0a119c019086d009e00c802684632fa43e5422d8032532a10ac7e52289003e007842b0b3608d2105c5830415082622d84c8840f1cec14c4205a20643b2100c29907ce09ba001c8030eda000a0fdc2ad205507c61648f3313a107be2be8a40838f05544fd41a789ce4a9a0b9c02f0cf1051e9d3911e828311ec27b413f8db63492096d1d5013104a60b890ca822b1824259411382ea4d02081c2d705b21ce2079c1bb0882056c8d740e3893620ea06fc19724be129c065c019015e00fc0a0863303ba43a488340c789c606cca8740038196000c06340dd80a210f48e180032361033e00c827104ee009a060c019215e553c37140bf803210dc83d901f24010246048814d1fd502467f98e20804b0d840bc93830535008e27990ae803f09fc74940198122111400c86210182007c2c48e1300460d2c1a180251ac6261a012c01f0a4e0062011c0190c4204a400f85891c26030406e87210e32286400c8023131a18c44b44023803218b43158960803f04a406080dd0046007c38c8342803f008c00c86210252194c0608433003e16c463180e320b1008e09486530182037421980231dfa3194540801f0b61008e01181290182037438c84130a92040c00f9423034d008e00f80190252030421984130b623bbc24585490a8a26543168962803f04a40118593086600643108e130b6a0ed408980c101ba122c33183fb003d008e09480c101ba1c9c06f401f819e0454169822c803304a406080dd003e006438c87270e4a037c4ab895306962f6a00cc01f0252030406e8091086610c401280190046044c096813f0e420d0c245848709b209a407380cf040e03cc2da8a87017e0bf412d8eef1dfa52b4751413f803e256c09681290ca6030406e843108261044245865f090e13644a689510e66253c22484bf1ef2194422e8eeb18b6316449c87ef20b219b43a480e30a8615244aa412d8252030406e84310e561c7c4a8895b0916121c26c894d0cca13dc25f8ef282271244094401f803e04a41978433004a04b409480c101ba1c64392834b07da069c06fc1290c6a0cbc32980c101ba384c34f823d0b5e037c089401f8122111400f82db0252194c31d905907da030406e841308221ccc0718f7901823b04094848b0826152409f80c11ac504fe21884d9025203044ca899112fa258c4a185eb097e0dd477a83b51dc9007e1f681290182037404884130822111424584910cbe1ccc7bc81150252030406e865f012211141da8e13003e069c0948433004a04b6a11829a822b104c20880c101ba1ccc7bc8433022a16d40fd8e1305fa3aca08ac0cf00460064073843109b2024403883d7028e0e2a067c0230032039c21884d90182080205fc01f025a04fc09486051c26030400c802309161244073811519ce33a46718ca7019e11e42a280bf125d04fe06080dd0866) (ReplayFast.packedGroup 6 0x17d41954665895e19923e3c4af164107963dd81e4818f16ec06347c5881a1fc2068c60f01a11b7e25d902081933ecc36f867f09b100d620680350ada0a8c29780c88f872d7c66b47ab8f563a423dad43319611eae75d8b5f19a9167e74889b71da1003e2b6802f0886018429585eb04fe167c00787aa8f67395ca568e648f6350b43ec47a596be26dc75f47a383524de409547a1854a01b23c6c1ab1c6d1e2e256823c882b14a441187cd082a512212bc21d04ad105620a87898d124e6a3c2c2771a891dfe0c787788e473aec76881b504521c8a3bcc29d00f11dc63b884f88eeb1ac49be47738a5210342b687731e9d119e8eb8467017d1dce3e987cb104e1ea4a24849528991dc669e84f68edb14a4416475184fe14ac02e87510ad11816302938a873b0a64897802684a70e742ff82528e93065c0f74743a6e211eca45819c8e7b06ac8d74229836a08a40404735894e1cd239dce0101be38da37dc14f0df512f6150845b02de12f20f4c45b03d11cde250901f01f51cd60c284dc88d311a49d743bf843a0aa41df472f8a563a3a379c1870de51cb683e93408e57160c97246b7a5a20e521b5c21d055615f41b585b70d6e1dfa34cc69922ed0d9e0e1811302ea0d9c42c411f8126004c08f4729829a32c2393cc1f1ede08f41f0915c84b70aac60f8f6f22be096c53683e116051a0e3418cc9197606ac64e472582b232c2391c2a127411c865de8cb08e3f509425d4349831a04848d042ef832e0d2492f41e583ca0d8451b429b80863dbc12d82ef0535191632288328db3056c41e42db832241dc949863f094209a480f86d905b51c7613f82a105ca00f2388c8010936489c17f470fa5c240aa29ec2a50a7915fe13482450afe3f1457e40c384fe030a386c19315c51c2e111839e88bb2c641a2845c8e1304ac9a340c3814e055417280c28e0f02e40da4705896a271c99846ff82d2057471046fd84fe395a369c7570efa4e5c92b468382561b4a071c1ab01c508863418220852b088c14a44cf88aa133a342c23706ee44b21dec1690cee01321b2c4972a7d02ce8139065016618dc7ec8365297d0c765aa830b886a4a7a110c68504650826a6282af0afa104c1b082990042088411182cf255e0c7418583e7285e1ae41de85b683d3029c01d849b02a2082486d90f903d23da237dc52908161bec5198071137d1bee2058529154112f634b852f242e12f43e9842d209512f695c921684531a443498ed0819312f490b407f814e018c064812f045201fc3a1403d8a5e00f2308c523225111c6301861108e2287200cc4a900311be654b8ac88def2ccc86d462b88aa18aa37ac193094e0d843328b550b0a4802379c4a7203606a41b08087057a0d72266ca67103a0ffc0da432da5523aea08bcf6f0d9e4c12062c49b014e442c81784cd018a0324551832d0f6a1dd408b46ef87fa0fe419245d79fb6175a376c52907751b669d890748c4f160c55a901485ef0bdc31345718ae23b940ac8e448ae305c467543ef8c0a457a1eac161009f2ef40da404d8882140c24b8ba5009a1ffc2b6953e809b06cc24b8ba502d21ffc4038f1f0fd254fc3c891b7009a021c277857103ee013c94a83d507dd1b5e879859e8dab17ac70744e994a213a452b41df81fe077a369cc91035a323a041c12b010508c61188abe8d5f04848ef8eb28d5b4afc402913e8d4311042e1469b82ea08322c5c7550eb61b447a4858b26a1170e01585c28d330c34167453f84d614fa1f9c05107e51a360158b2a802b008400a468b88b629f489f46878a5614a4750408b811609c2340c44323c919e62f78a748cef06cc9b291bb0abd19c658486df0cdf19fc119466d8aa2066c15c925d13e919a6203834b167917662ec81651f2d121624290208cab1a4c32a43f596ba3d2c1fa466780be3c7c3d485c110ad13ae5b28aad09d62d5a305cb4b0c16199c38786fd16f5199e3058b4b16921bd45a3466582f2520232dc435094a128c79e85b08c7715f415585b48c0b3dbc2ffc6cf103d156637286df061618147e445278a4e18ec50586f51419149e5038a030de6280224cc4990a4d13062be855888774cf426043bf84de0efa05fc4a1017d06fe21d81be81230194048445180c6196a00ac01508a10e4ea668392886f129421b4207886a081a1e7c05f079d0ebe1d785fe883b14c420e466188d6508232ec6510fe5151e06d85468c9b1944797403d807a28822b9c64d0ae5196e20690f68cb31c044d7454b80c2152a32ac171164d194e23291648c9f181c30a86c28c970c4419082868c8b35042378ec488a3114407ec0fd08fd12a62548d188c771c2c37c8a10889b113c22684928c6f00549ba462f87d60302315c03717d918a653c8a27151e2a2a313c46d01c91896021915e8c4722e40d1425b843a0aac12d462187d60f9c2f2460d88ca3cf2305cb4b1eca2d8c37b8b3c863f0b9418f45f3821a01248f845e7836a0b946b845dd82de2fd22edc3eb24f917660d981650abd173e0b794768b8b057442545c38092076a2dcc9df012516be3c6878b0efa3c7c96b45ad8a0e06ac95a4209a1b6201410445ab88b634822d4cd970b4f0a7c0da411980860bcc0c5811925dd166e280849717e9165696884c30dc63492195c32b0592410c80190b52099164e25382d48b2339d4040457594ce06d22b2c2bd1e2d)) (q (ReplayFast.packedGroup 6 0x11cc21e83350faa1d4c3e8876f00620124030840d02063c7478f845b09c62ddc90a8f230c722f2c0848edf092a06e40db8263021e029c0ab856f00720c1c10c91308e0312849498b7723f5042690a8f23234a04245e5466b8c72114e442874a807b114c7008453007a074433586f780ca3d3c5af87d5111237ba335cdff0cb2340c0508f4f0a523fdc22387d30fa202042f488271e921a3c13085a102921de232ccde30c2743fc9b24453807a114c30988a71d9d184e229803d03a23b3c3098d450142111c2f485290d160a5c7584613a3ee39a21edcbe907b5114e01e81d108a608ec87d858f8f56211471a4453807a0744229858f08b61104018861301423fdc89f86ad0fa21f347a48a731d6e063c86b46138be61ab409a93bc8b1f15a40508ff7088e17a42c5c0a1052e411c3918e908ad300c41988e6688a700f40e88d430ad217dc229456988b6148601880810f0e2a32229c1d1007a350c229849708b611040308f4f0a521f443e286ad026a3d242b581b51a2e29cc5aa836101020df4142840b0cca0ffc56f86131431114e2f98d22870f22441c34135837611f201ec1d1007a114c0768521179238041eb81348a4303b46f188af1bf9114e01e8369008a468a044c191269500f60e880891bfa3b1c6a0804908a202840c89023088e3fdc36e90f5144a17a4040829d1d1e0a14397827f007a4e845218ae501761c043a8445180620cc4732408981da07440448bc91a0638041e881359e9e114c6e9408981da12d40188049011230c46a283d11c6e3d3c29484290fa61f5473488270e821d4c05081912046111c36e934b144a17a414e8e93050a007c9ca8c550e3a2b9402e85690cd61962044c031026a022405084471fee1b742f48081053a14a420c87d3104e4e543488217a5c206d2044c031066203b4206804900c22fcc1e88f4f1c4204ac3e580a7093e472c78f8f1d011104d6018833101da103402480611742348c7a787cb1e3e3c741eb8d17014e127c0dd91cb01131ce409a80890ad6085a1ebd2c924ce21cc13583d683a30744668407f80fe4fd20e8c1d119b10fce5218155052e3aca1e8c87315fa16041eb41d199a60fcc1e88357194610f403291b319823354407852903a221fc2c784510f690fce1e880ed00ca10346518cd707e63354407858a87e72e34a0d87cb0faa3c743af917b0a7a32c445581b487a3334c65183d107e63354294820b227e02043e9868f0be2209c37b85a10ad6163c121815719610fce1ab83d199a6328c63e83d10076335c66a845b07e633040508ff711250fce22d83f287a30f4463e4403814e052c0d5840287a300ec02880ed171a335c29484190fa61f2c4138f1f0fae43742a091b7198202840c89023088e1b749a58017144a17a414e8ccb1e9a4e842b586890a410b6e0c882db07a209a245ac34b135922ce6fd88b199fe3af2457c037236201445e48dd31c0222ac456c4bb1cdd162e22d91932552125c2c540019d8a3b1c22d8000915721cc0c383d086bb061c1b0835c9153029c0a58214914f14a48c948a5840206d2451cc471005228613b8d66913f1c6c27b445388a61f2a33ac6150cea097244ec64f04b90e4e2fa80a107250d3e1a78324822b05d40c5811491372db46a148618a5a34ca2cac5f50aee1654430863a91331eac6a148978bea15dc2f08fbb250d225669284c30181224e040868f1519224621e840f00c21ea42b58be8911f1b7ca19888d8056222ea6d8e30910f1da44434889806201243af875320421b7c95191a500b60a740a4810704f64f1c6ff83750e09221e01880490ebe1d4c81086df00b6087414e8ac904f63f8c15e91671c0122165bb843517d1220e7198dfd22f63b1a176c18b05d921465498850910305cc72b487f89762bbc0da487d8d1e17c42cc487b9bd2071c73941ef90c621cc0f7487990c607ba43bc40d246121d65cd85fc90e7129c119487190ce068a437c0a31349219e2fa85771e760ee42d848658bea15dc4308595056a49fa42dc85b1bb9218e2bb82330bea1354a77807124fd0bf617e823290c33494261927c862f349437187c906323e2a189c31706260774a07485fa42a3c1207ac43d01e921760d581b31ca9216e0af814b1a3d2166222866890a30aa410e904504e205f41034195832a4b72427c9bd088a2ab2074c0e924564ca2105c5f70415213654983be9093007c66b484799ba3b62422c83106ea12ea420c02b2361094e60f8f6f043a094c34c482d829a057c6e94829896a059c61442018afa0abc1b0841304024382042c0490886021415e8f6f1e8a395a40fc2a9102d0fbe02183ee88cf0664233481ba26e392a219d23308662c1a1cecf1d0739205e25784b11e7a49a240ad1bd10d5204e17f8763105120163e58b7890070284a66857d05623ccc03c934f053205dca8f86b721411fee01b807d1ede0fbc15e85231fc2459a3fcc57d055608748cd938b0e4d1a662be82ab183e3dbc10e919b07c21a623fac31d09751fce02895348fe314bc90b82a127951fb62be82b11e6604ca3f2c57d048a090c1c740c589360144923407f82ae031201cc03900fd1d46017875084133e6c104466983c219a2063c6e9018d032e0be80ca8deb04646cf40838882020a1b3d4d506cd15fe596857e8cdb2c4c37a42d185a219b21c7c2ab071d1f2621a95368657) (q (ReplayFast.packedGroup 6 0x3662bb85f5006253bc134807d110a074407587cb020e028c11984f1082e106422a852309263cec2d882b901b101be012805700de0b4c02292a30aee17d43aa8be9228e08b4762406f804a015c01c85f500de4cfc11681e280df17d4169857704d208cc24a806f0bea39941c38e6680df043421491ff0cd6391a02bc15500de00e4012805703c2380411585770bea2f9c0088031009203b46ff8bc701e620cc5af8dd302e237bc0da8233056a205a115c5f50aee21cc5298dd31bfa06d40ac8b9c80af00e40aa806500de00942fa857700fa015c0518ff70b2a3cec14e90210eaa2fa470c84411c2e170c6f4415580de00942fa813500de38040aa806f007200946ff8dfd0aee00c42fa8be90f961ffc20c85231e7616c43448d030572378c18781b482ab01bc01285f500ae04d699f8d0280af00942fa8039088e01bc018807d0146015c6fe406f807204d4012806f228e3b142fa857717d207443e58509173901be2bb887300de011495187551e3a220a09ac039006200942fa8135267e05540f1cd410bea15dc5f487cb227e350a0aacd410bea15dc5f4874b179635142bb88731a2e0df40aa81c729ba0ad40da41558aee21cc2fa8d1706fa071c0da8895086104d61158155004a078c71082d11cfe04d473e42d18bea15dc5f487cb227e399a115c1e3007200941158577046617d45f380ed103e2202115c025007205540f18d290aee08cc01885f517ce2fa43a587cb179644fc5fc8d2b103e09fc72d421980620cc20f1c0250072055408681d1006247fc1988f0083a317d42bb83da82ab00e401880250aee17d45f38873088e0424710815505a2015c43d8e7e80af218c2fa857700fa03ac5f487cb00ad055603e80a2821317d42bb833126b610a49aa8e48807300e46514103939e2fa414e87cb08223cea01cc0250bea15dc01c810305a60424022914725461d545f4822d19d904262bb82690211040e012810302aa06de8a38cd482ab17d42bb8873008a4a8c3aa8be919de212c65b4103807200942fa8577020604262fa8577267e32140f18c828207111c43980a118ee321c0538c83042a05545658c7e807300942bb803905a6040c6628cb7035611f41348cec820717d41698577110a1f2c89f822d198e32e41c18402807300942bb80390212040c4398cb719de02a46624109807200940378051228e33cc67f8cc680df17d42bb8873008a2fa4aa64039804a00e4037810399de33149048cec80df17d42bb887310f2320a01cc0250aee17d401c8be90f9644fc66a4039807617d42bb807d10e653bc5f480eb0f9600e4431805780ae1f9c2b0835a80af15dc11984a50bea1b8c44a87c906360c6479d851f0f82015c03788548073321c63c88a918ed009601c8ebf004a00e46fd4025836e07840e88219004a00e41ab8eb9005a0cb43ac874f0eaa3c7478f84e3009201842078f2302060af488f8c1b1d760424746902d205d08660db802500720c1c99f80db04323aec0508ff701021a3c14b822b0d8a3a34205852b141108ae13c83be836f074401280391cc609bc0a9c4291c6104a6115935a804b00e46fd80391d7a054c0e88039036e08ec1898583047611040248ebb1c62125c954816d0eaa1d6c7eb8f1f0fae3d240d4916704c20af404080250bee06d42f181290a82139c2128eb8862738c45898c1d07ad06de0a98039036e0c1c0508ff7052e1b140408ebb04520dca183c0391a7d06de0a9844103a200b401c8d3f01120da403e8e8d2a4e0e120a9c03902a63af40e88039009233fc731415380723af40e8803902a606dc01ec03d1d7506de0e88039036e1c243b1877d1cc647e471841b7805a01f418983d106622fda0a9c02d0662349a01ece630be63af201cc0391c0600f401c81d102a606dc8a38ed1036e0b6e66e8ec8836f06dc6a380a100620124768913f0faa1d4c02c810724a638e40b98a671d2a09e475941b78942407c6a3933f01b60b6a0a9c03d007207440a98049036e451c8e48e84836f01248e48cdd1d01054e01e803903a2054c0db82639d9239ac8fa8ed0836f128480f857f1cd610a471c41539a5e4d6c8fb874b1abe50f46ad403d8072380c01c81d1007a054c6a38ed70476451c76880ed18720f5c71c4153807a3b5c22080a11fee00c420680490b7601840a98ed108b644fc3e587d70206291c7648c3701022ac45a78a8d08ea150c20241538112102c050844701120a140c880db18723a541eb852d04fe0fcc71c403d8092054c01e81b723923a1a0dbc049047633fc710914706d2399a0a9c1531d0e31bc638842923ee394c1e88f0a82a700c41988e6a807b00c46b283311a5d00e601e8153007207440db8dfd19ba1bda0dbcdfd1a064cfc2f480a11fee00c43808dff01023d3c29481730d1e1f4c6f7882719663d5a0a9c03d007207446fe8de31e9e14a43e5922f16ee06ac2568dd2807300e429491a3232601140a983690b1d00e601e81d1007206dc7a785290fa6209c131933f01423fdc2f480810d161a3c0da877f0b41098e7a787cb0fae350455884732586345c382849b08fa134c0d492450f0d06de07681b7267e17a42fb858b0433128480f82da836f0d5c6a14039807a07440db91f7007239920dcc68f0be221f470385a0836f3d3c3e587d50ea64d6c733943d1cc9043e5bb93fa807344fc3e587d71562) (ReplayFast.packedGroup 6 0x399466986a11d8d03d60b38b9c81d312ec41840b18072019403e802c814b14dc8104057887a01447e94039814a009401c8057031202c42bb85f506fa03a40e8803117961d343a587cd110a2afc69b40e9807202c402b85f5004a062450d80a5190234d46a784531e8902c60128039014a062463e8d3f06fa286ca8a84c4814b02c42fb85f50bd2009401c80570a2e3d8c0c480a518fa34fc6a18d41043a351ca9981090a521f4c3e5882716ee168414e8206814b02c42fb85f501b6009401c80570a2e0624090818b05ee0bcc08c80f5014a2e9c07440a5824211dc05293e108aa286c11280610062350421e9131082e1f2c3ea87d70ea62d3c133843d0fae0cd478f82d71e46485402c8bcb07a603bc19b83de81eb009408c82f303162e04074c3630df20a9c35f83fd078502c602b80390666009405887e50033010c0c582b50aba534c00c927e8163009401c8057031234fc0c480e91a8202c46a34057807200940c4805701ea0df40878d55190234d42bb85f5005e2f2c9aa8d4e821f03d401c802503120df408785770bea286c0e8803117961d2c5f484c91a6d074663d82311905043e01c80250312015c6a340f5804a015c01c807d01ea15dc2fa8be7021e2dac15589e2821f1574592886481eb06246a34057807200940c48d3f00ae162401c8025031203d415d835908160a14a8a837d156d03d602b8589007200940c48121011603a46a28025031216246a08d43092e010c08487cb0fa23d2444885f70a42020422a826110a6226a074c18918f9022e0c6918908d6512c17c82e901161b0202bc039004a062469f8039004a062402b85892a2a286c63e82270989037e0c58121231211ac8208c53290e3e4425182410925015e01c80250316048403e91df023211dc01082e115924e2c0ef82c30c961bbc1074039804a01f401c80df0aee17d45f3805726e253bc051837f046600fc80581dd01d239dc66180f51cb103a62bb94ef004a01f405182d30466125405c822d16e238c475c8ebb047606d202bc0df004a015c08740df8072398c01c8ebf0072037c08781d1004a483c0da8ebb0d2e05541058eb881bf00e40878e631d7e037c0e88e311d7a06d40748ebb174a17143ff40e9836a053c012803f08d6065c2708cd1140a029442880e881bf398c75f802500fa037c0e88c1b182e3af46688ebb077a06d2087c0391a7d03d6442874b223d033e23586008073009403e803926e2033c2bb85f505a6111c19980a3045a0dfc119803f0172125480581dd021e00c40da80f50dfe22040f1822b047706ac21e820b0b5e0f0404040f59cce38d43528ec5035603d2087c5f519a6043c66541dd9e7a54e2087c8852939033e01c80cf021e0774024823b1d2a14b413f84c4847714a4137888103c606ac917822b82e63a3a0f1c1731c510776426802482ab1b1420380810696426a087ccd9004a483c42681d119aa332c0da8cd327ce082c14040cf8072009403e8c7d0146043c0678d2300fa028c6a0820b06ae05540d18d15116905560248ad32716148c13d84c4821f54542058285044e2732067c03918fa35046a384ad021d02c644293fa8073009401c85f502aa28d43a480718aee08cc01f85f517ce1a540389539056e0b7c93f82fd01621194227904f04ba130c4da80cf092501c62bb8233017200fc2fa83d91e7616c417e80b108ca3ef407480711fed034e05c846b032e497c8cb87e709c20c9c142834b03ba007c51d80d31521077622081b3145a51b45534155807201f40a9c0a329dd00e601c815302aa0094428888082ab054c01c802500fa07740eb81e304560094428840b02a9078e012861310a24d943b2874f00923d1474a41dd82a600e4012817d015e078c0ee822b82e6214475441dd83ba00e40a9802500fa037c0be80af03c63ac47678169208a102c1428529003e290a0f1c025007e01249b287630eca1f343a7921083bb054c0e8c1950049055600f82850d0e1e3454a41539a46351401c93650ec61f340844135881a43ba084cf4f1a8d03660bf9235086a3d8431981dd170a0c8c08082f70ca641d201cc03918fa009402bc057146a15dc11986950bea009405c825d216a19fc2598609056245e419740578bea15dc4398748807b17d479d8fa124fd00e601c8c7d1982336401e802519aa335c6588151032a06d44f48ba4807b3364012807d02fa00fc97489ed0196125466a8cd7170e2e2c28181b3177a06d419d804d100e1e441e040398072009401e84451ea500f6012819720820da46588cc1004a11ac0cb926109c22a646698beb08d653a407587650fb62ac486e84730a82178c7dd89b509260b0c8e0403980fa0da40eb802d0bd217dc6438c79191604ac282884e805b028c2234025807237ec0128039007a04d2012c039004a00b46fd4025804a17d499f8056805b00e47318025005a0b4c06c803902a500f6012822d005b00e401285f5005a4cfc02b81091bf6036401c80250aee08ec01e8873026b3ae401c80250bea15dc5f487550659042601c8ebc807b00e4718402d807237ec01680d9007200f2016c0d9005a00e4012857710e6042473140d980723342037c5031635015e69f8039804a00e402b806f0bea15dc06c813517d237f209ac7550f9621d481040d98bea04d42fa857717ce03646848bd102e608cc6f984a92a71)))) (q (q (ReplayFast.packedGroup 6 0xa9479b400180023ae410180e3036e0004028844302be00cc05b8ebb24ae46bc3aa81a90fae22cc25684f908e6151421242038032000476040e38002080c0718e30840706dc71a81b7006646c476241b78032080c2508233203e06dc04080ed000200cc1f88eb91d8209948d88ebf1c620f240da8187017d06de0768001006606dc8d882030942407c2348e31048a41ec1738fc5210d080e0db8051000222c20dbceb90003050c032807d003240043ae882701da00041018ecb184a06dc250802d047217e476485292892091483d86891f8a4dda11cc14300fa019411c802c84cb0d148c0423984ee17ea0dbd0010eaa3c7c00c82031d96000478e875d0f32209c0af80b71d8e220c67f9237094e001c15e81b70102176428286cd036a0d740c38b0914f506de15e8ecb25ee06d40db8e8f1ede3b2425d941c8407000480087550fae00640288cff00a23f9c4234001a0021d5400087d700a200648a38fe71da500060008ec5114e3b22000c20320021d543eb913b00023b140718ec70f1638ca000d0010eaa3c7c27181b3242a0002101d0010eb63d243aa8f1f0032080c0d9912b10bd080e00c8ed90afa00640198203048646c471d42278bf200b2101c57d04ee090c72680e31e0907162f690de836f0a7c296823882d710342a54143844e06dc0a1801904ca3b020a1c267029201140b592672592129c0da8019038a4bdc55d8f710102122c293860b04060e6c0a14267844e099c137c0191d81099e11381b70066019c3aa87d7047744dc75c4227847606dc030801904de2d7c113844304ce0af414091a3173a3b22140c149008a05ac3b98eb31d2a0a9c85242279dba310474b88312346089c25d426fa28e006476991471da252ac762423b836e019413784430502451c13382bd04763dbc44c423b84de06dc221828104ce0af4118c231173a3dbc11d428184de110c0db8eb9227652b43f08e8d0ed24582132ceb91d7615140b6826484df00641378ec1228e3b4a137c0191d8200640db8ecb04622e72133c03310ae1d843b187570f9a51fc95141b7836e3342115c5450d9a14045b041b7845606da120ccd317b208b62138fe6845708ac1168231808a05ac1fd422da5461d5478e822b0afa09dc66b917b10e632c2115c20519b208ac25d81b502d65302115ccd9171a08b43aa927925524a8c1158cca845b3364102856d171a03b4221840d00c23c7c3d48495045a335c87d886919aa32c40c994430de508b666c856d01da110c3da94fd19aa064c83d873684573354113c66d0089087e3f9941a840b006466d41df808a1154308415d8a8a2b9a081c5eb0b3903ae15881a10a16081a06fc0430536014c12d406f888206cc037936481b311040ae820481630a8c665408386c60dd4259403d80fa21ba01cc1b30882141440a810d1bfd00962c185f5257a0ac45f39219007900660418eb90072006404180b100fa00942fa808b0242014421e81e10bee17d475f8025016e306c60b8cd11d7600ac2c180d901be38c4446815b08ad037e02180811ec605d4057871316aa51cc8b486e30d8a06d47c881710c510366a8b89c31d1902c600c85f70bea020c75f85e9007202c475c8e6319a2020475d925902ce141c015868f0eba09948e98b27104e155c53b40b181063ae41b480390106398c66888411c61020e00c85f50072009403e80830162022c76480b7045502c600c8083007217d401280b7016208ac76440b1803200e404185f51d9201f403280a306d20d5c03e81d72346052473283cd1c650296851842d10f9020e00c8083004a00e42fa82270242506c8d187cb02923c7c90a81a9088a0832041c019007217d40418cdd014a336476880f51cd50296a0d91a30f96117c0484083807217dc2fa8025014a077c03e80e92836468c04187cb0292036478f87d71e46485486e82bd0352150439640a58bea0da40418e391cd602a476b408380a22064a0d88310f960a7478f8f2301060af481a8e92803303b400c8eb90032037c2bb8039004a02c45f48755014a0b4c28b8cd10056222c75d40a581be15dc01c801901622fa43aa80eb004a04845f3806500fa087c668810309a202945b58c66820700ac08182310ae2019a081c57710ca3cec2d885db09ad006606f8577007201f400c82dd062a18742a685e3057a278c60f829d05162e5c5af8c0a8033040c06f857717ce00e401280b1045a08ec00c8b6a8477334c5af8e8e845b037c0588025024207840818039002215dc5f3807d043e08ec11685770d6653c452785b0847707840088025041608b2118c5770e262254060889d0b6108b60328ec718463b143228cd28417219410584791e75087e090818d231211aca2594190fce41047c890b9074e128c249821f008603f2105c57710ca3cec2d88867276906060b28fd68207037c01c85770205037e03e8025016200e406f808b17b23afc75d8eb919a2060475e88850eaa223a0c0c0390056009424b80f3112238c43aa90210dbe121ca8b40df80720094058820b044e3b22045c46b0a2e022c0c080df072d089e66c8b5f173a3a540458ed102b605c43578e38811704843df808a8417082c05b8227045701946698f4f16be1f544448e8e844f082c05b8517103214a42fe8cd31d1e221c3ea420ba83627043e541df887a074676b8ed119b2170c735410f9d8a) (ReplayFast.packedGroup 6 0x336c76080011c0a043c7658e6d007a3d8c61d8ed3187e037471d410f807a337428b81b681e700dc39e40c79db206cc73640a98c0a1f9201ec00101e60a04054803d1d7a398c35080e2807b02a4087828101e6012401e85bb0226031c710828b1159031e089840d015203cc01e810f0ada031c024950b0256291c9fd412b9cce1eac3fa8e6e822702a408780c7050203cc7348e372a16473c76740a9822603cc01e810f018e0a04221800100c2038c0548e35031a1dca054c0010502031c08980e3081a043c09580f3007a15b4054814509761b7c242875503520dec3684145aa16121c2cf412b9c6e542c76741138226031c1408e371d7a04ac24382e0825703cc01e8181021d044e063810f01520a04079803d005604ac09081131c620c743d28e8c8227062c24b856d088601842068135085e1da43f5886b03524b64107808107da1b342f6868f0a021c52087c0c701520a04079803d088616ec0768ed71d7e30e471c950b015e3b440e882d7024205d438991690dce043c0f28361053a0b44089410f80ca06d412582bb02e213a424240c7815200040638e0281eb37cc5aa8dd8818f03cc01e80c701da03d414085bb000201f46e98bc91bde043c6ff818102f24fe490e8361054e2d543ce8665086a41e40a282f50c6d0606015812b8daa06d2087cbc924ce19b46fd84550976317a063c28101e600f4221800100ca01f46e98e011bc6028c35081b31fae37fc0a48165094e13740da80c70d6a020207ac03d015200044db8e0281c738c46fd950b1d7502a601e85bb00fa02a409580e32a1603d40ba810f1d9e06040b882011d61060661780f503c20044079803d08864a8c3ab82dc821f02a409580e3015e542c01e85bb00fa043c13987aa821f03d409580e302ea00f42dd807d114a125c071812b01ea05d420680f3007a110c2dd806102e24a8c7eb87550eb606a478f93430cce3d2408988570b9a51dc89c80810bf22a2207ac12b01c6542c079803d021e060476780f51cd1060600885bb00fa06045f88e67106605240b888a4830316ec35081b3200a015a071c12b01e600f422180011c02038c6f186a126ca06cc6ff87631fae4aac3ab87cd0301038e0f08001178e004401584430b7601f416e87570f9a019c5bc845524ce37fc0b880e285bb00ac02480010e9a1d8ca894181a92a129c5a2412b85ba0a04079803d088616ec0da8e37060e38840958180860f2f8c0008dd3002201f40f083071c6a1fe41d3430780ca2db441942dd850203cc01e85bb000201f46e9860503c50a2e0008dd300ca01f471080a30d420a7c71a40a9850238c4079803d00020a2c6fd950b1d7a3aec0548eb8851703cc015803d08860a2c03387551e3e215c15e8413222e5392145c28b029200f42dd807d04010a2e0328c67000237ec01e85bb00fa0a2a0f2c30b03c90a2e05782738086009e7b7821d0d9e009c13982ce85030a2c1408eb102b203cc01e84431d7a4a8c3aa8f1f10ae0b7476b911705c31f0c74942dd85020a2c758815923463af2140c28b01e6297c3b187570dbe0b7475f80f305160b7452f87630efa1d5c24f81bb036a0564140813106a2307c74642dd94be1d8c3ab82c325450a6e0d58fd685170a6c079828b0eaa3c7c52f82dd185e30b475e80dd1d8d0a6e01e844301e60a2c3aa8f1f10d606a43408a5f00023804734948918a50a2e079802b29b600041458dff053604840c5828b01e600aca6d8049007a16ec03e8ebb1d9e103481087ab24620a749e384770ad600848cd42dd94be3b3a14dc28b01e600aca6d8e67159a3aea145c03d0b76019403e828b01460a6c14fc6611576111a14dc0011bf600045668de2851700040c9828b29120a6c70186bd29a20ad4a6484dd08c612949968bc91e790a6e0798049007a00042b68e0110ee37ea145c19301e60a2c16e9040851701240008def22ae37ea140c29f02b253b210fc497179d03ce6698cd1007a03cc102c21f19b103ce66880f300a200f488c8fe70fb21f342fe85230b7601f41f78cca81e7000465140a98886018481083a90eaa1f5c9a985cb222100f600c80f31da6081400c82812a163b040548e55007a3ac40ac828a807b081400c82811d8202a4a858e5500ca01f40cc904105ba3a240eb885d029a00f2054d50b053606648208e3b05ba02a473642dd8cc21aec235819924c204848c48a1d0e8e0e7a14dc441053606ec7eb82c382b206d214dd50b1c75076e35e866081e700640008e05003203cc71d820500320b0c76081db05363b7493c8e9685371d643e78f4f1db9076e102801905363b0402484410056076c73682d7890e0b5c23792a285af02bc0ba804300921d643a787cf24210b460d484848587081414d80f300320b0c76080430ff50b0e76080490586455c71642c38092110401581db187601f45af8e5f181a05d4419817104023a7214dc0191db103ce1028019005601240798ed881bb00aca6d87590e9e1d5478f8001087a18e406e8f851e550a2e5ce8f08850300047024267936e3a3211cc4bb298108c621b84690c3d050e282834081c708240da4001828600040718203803239b20dbc0191d05038e0a180011cca080c22181b70002050c89b87e11cce1da442b8e63057a08c40714203836e00040a192a90eaa1f5c89b8e64836f00040a18cc081c7087c73540338ada)) (q (ReplayFast.packedGroup 6 0x48341674181801e33442f98dfa818f006466d8019001e031c76091f51d95031e063801900fa381476081c51d2e060405485291db906060248181098905561148154838b00640b98ec0818f031c0e2418184de00640c08cda838b003c00c80b31db2125c28185f300de4d9470286cb0ec61d9c400878f032a06d40b48ba507824d8c0fb8edd01021a241f685f90e6506060c080191d9648bc2ab80568303006400780b3035206ac8fb80c71c0a496c71d40c7801e00640f080c6818b065405940858c8e13dc255867d046500f60628fe6801f02140c081d103c6003c764804901660624701822d1d7d003e0f18181007a15b405980a100c20714007840d01ba3d3c34b87cb26863ac2007c0b3208e01841008eed1dc63a7c24b800e8403529ca3394ae83c702cc14b81d104de02cc0c4803d00323b6476e81b50d5a38120c0c0b31146078c24b80b3031200640c08caf19f60a5c670816f0d2e134c674418183c602cc0c48cd300a20604656822d19cd060624b856d0301078e0598189007a00646778cab19f201441168ce483a3228c05941c5852e02ca0dbccc11cc652ac732408584060214731844300c212e43ec913b1cc902167358e651982080c89b87e10ea61da404240dd801a20947a740b38002350406e80b3000200640db82111aad06de0008d3f087a44845a740dd8002351c00c81b701ba00046a240dd81ba00f403e80a3088e17e40008d2318fa02046a08507295a1514699811713fd06de0008d41038a00040db8d3f18fa012406e807d045a181468141c589c6037400081c501021b34280828506fa2bb42ac8fb3277e2ba4575870315ad07160cf81b781ba00046a08c7d036e52b469941b7800206dc0408ba100fa009a0dbc50101ba1b3437481b7092e138c25a8001036a1a4c0e284c70996173c22a889b1a060484429871300861b94142837d15d9071606e87ff0fae000489d8d40833f17e40cf41b781ba00046918d410366151402b419f8afa0abc98740278bf215f47b78c1f055618ec36785b30d661a7c850819f0492009a0c0c40f08860184909913a82f315b40e2400d8a525122004c1790012110c0068179893615b422188130a9600143c19470828b2e941b287fe801b00348e1412ba0f20a5430f410f81720adc8cb804104a503ce2a285eb06e100f601e8019021e03ca03fd13f0fa23d243b787cb1e3a00ec22d8a6700fd043e0c4810f1946090466d410f814200cc99f810f0256228c05085fb099a38ea095c1891c09043e02480a10066062499f810f0256311ca6681b5028a299c0bbcdef223237f20a2ce29223238ca095c1891c0644fc3e587d710360284533881d158a3aca087c443081a01842b6810f093647343f1410f814200cca558e3281e703bc01e80b3003200046a08049000201f4a559119045a351c69980a91a0503be00c80dd80023522062c4b90fb102ce0008c7c807b000469f8019014200cc4518ebf007a38c424d8ec100c201aea578eb8801f1a5c150800e807b01846748cb5018a338a019c177258e0e2a000c03d006615f4121827700020fdc01e80330afa090c00080b300d6037421091d31c5609ec9c587e481bb00cc000806b0056037422180ef01e6536c21087550eae3c7c78e8857172a0af416e8f6f180d03ce019803d04ee000475d40ef80d60374221829a800303bc035804922ae00cc008802b007a037422180010afa090c08787550eb23c7c3a7885700b20af47b78c0103c603cc7c2410fa54600f4019857d048609dc059806b01ba16ec032807d0152078c0ad889881df01ac059804900660374221803d203a474c3a6874b02921d5c3e68f1f204217f45bc8857053a148c22a82bd0afa4d3c3a282430b6e4254a2040b3821e00cc0778011007a02cc0f0806b01ba110c2dd800100ca01f45e382dd04ee1f9410487571bfe1c14951410f81de01ac024800122ae37ba077c0011bf502ce0008dfb007a00cc0358049000202cc8ab8df31bc209dc6fa8b9c816701ac06e8001006600f40768049088608940598de90afa1f9407980f4816700f40358cdd00ca00cc01580dd204a2e742a2827b02922dcc3bb8057056a12b412181a909fe15e4059406b8002328c6688033007a03742dd807d0152334c02880dd2232332a019c033007a01ac16d8ebf00d700cc077803d094241040a493330d1201ac06784ba80d703742b6806b0eba209c08140f3829a03ca077c033007a00046fd8cdd1bf900ce087804901ba00cc077826701ba043c024812b006603bc2b6859f0816110c01e806500fa53f429481e31ec651bc051824b235903be75f91571d2900ce08780dd0b7605140198ed11d760ca42b684bb1f9900ce0a281b5007a043c06e844302e23f5c0d493e901ba043c221802b02e2019c3aa8f1f10ae0afc15e87590e9e1d743de88271fae0874095804301da00f49b8804923a6016413d80ef066e4e1414e80330a46096417182f9212e0d441c6839103ce1a5c3498c37186614e2019c1710066285475f4145843a04ac01e810f01ba16ec03e946f27162b4c153827b233616147af93e10122474a095c10f01ba110c00080611c062f1c6ff8bc31bf6468c25c816705b9043e06e8cd1040a334a06ec0191d9600f406e8cdb005646c40008e051c763b04a8584ad021e3b4a089c2650465043ea9592ca81bb) (q (ReplayFast.packedGroup 6 0x284736405780ae034e0048cd480af006402b803901670024a568ec480af0024769404d80123b4466c8ec9005a3afc00c8edd0072015ca5a933e805b00046a38001009a351401c802d18fa00bc02480191a92110c0048d4301da2e84059840129a24aac30d86070c2a34fc22a8d170a5a06ec20d82af0aca04aa059c001005a00e4112828506fa01346a28c7d0012350c00c8d4900fa0e9c0da8d0305ca071c68b92c90d623ecc18180810d9a2b0a026c001001209dc6a1402d80320024000807d009a2e840768d43094200b411985f901a501360008d2301de013400c80011a8a06cc05984070696020428286cd154e0a345a140b380fa089a026c019001200040268d611a62076c9558d111a3e216c0538d5d042a2282026c0011a4600240008d4303b64aac6818d170f0a110c0a1819f010100e6026807d0166010408b82b7003200e497e925f0d31043e1f8861880730064004807d1856009c0048cd5188e399c00c9197029201f404080391d9e043c3f24039801219dc3838038822f045c7644133843a04cc12b89db14c60a4ca0290a0826718542c28132822f002476880b30112336402bc01900fa3b74735854500ae47bc0d581b31c06483c39d40b38002351c00480010166350a069c3f104c9032e30d86070a622c8a063ca6304a902ce00c807d0afa0aac7b58c1f25760f8408b85ff059e1074190830d06d614cc862823c809b0024000804d016634ec13b8d388167013400480b31d4e006490784a1199a37dc0628e5d02523a92062c4a101424cfc0c8929320ee120424691a10ee102ce00482771d21013602680011a65013674a804d00df0024748404d809a200c72b404d9d26013403780b32a1637ba059c1e100fa075c0f08def199600c4069406f815637c2026ce8d00760cc4665403d807e05f4065807a801f17ec2234009809a00f4007806f0102141c06384430166126c0a881ab001216bc66c8f251c0502ce026800f03c212d4037803d02aa02cc5de8dd3196238cc8fa8e30809b003c0f084b500de00f40628154807b02cc01e800f00de0204283801903c212d41bf804d017206d41a584070d262d043618fa10c9e18d459c8b3f0a92155459d404d809a00f400781e1096a05143c581a0828b02cc0268183003201f40a28dfb194605cc0878dee828b01bc04080c70886003c0a285ad162e01246684145801e38c48fb8cb0811f05dc6fd404d80de003c059919701e602e4026808e81e7020428381e1036a0d2c203816914c1023e007806f0102141c0638679001e058c043cdfb194605cc6f7404d81660ac42228078807b013475e803d1d8d01be026806f1d8e01bc0268ebd007b014402680c70886018401e913b22323b5c3f085531d2501be0378087028a014420780b3018e110c0078ebf19a215b4a5391ef10263a346fd808f1c61021e75c806f816601bc07680c70886003c20680f3037e031c22180611d92021c2b680dd0a5212fc25b87c481e7031c221806100a203cc01e81d081e701440f180b280df02cc079806f030207140e8805103c701340638019001e01f411691190a8a015c0d481ab27d2009c19f41d18166031c00781e1096a336413181730a8a015c7018e950356023c71c41c580de3b240c0840d016603cc07680c70886003c0dfc37f0bf230946698bd923fe05cc6fe8e8f26e228d40ee8e330ad6204a0c0ceb901e601bc75f8145818e0064007807d19a252b48f78dfb01523a32079c04d1d7a003c026806f1dae3b1c2fc80c70032078403e80f303ae38dc0d58145155a17042df85bd154a2abc55583e926090516028840f018e110c409800e81e701340378ed71d8e013400780b3146a335c8fa8e0080df01bc02680c7088601847638051007a3af2037c06f0ed21d4c063800f0012031c221800f0166021c43581a901e638cc92d935b1bf903ce07994ab1c6103ce25684fb0d9603662b685eb037d021e063844300c22f64669803d19a101be063856d08861f5441a87e100de021c06c84ad17b205140798cd2828b031c89b8f4f1d71036665891371c65021e0638009001d01be02680c7001e078403e806f03ae38dc24d81ab11b6152a037c04d001e02cc0378e011d7a201c3ea845b26f6528c74994eb1d6101be02680c7001e0784059807d007e05f475e807b081a032c24a854a809b031c2218019001e078403e84e3092e140c0d9804d010e1da4037854b122e071446d406f80de031c221800f036601340438767101a125c28184ef0eca1f6c3b4806119b23afc09a85c9169e3b22037c0c70886003c0d9804d010e1d9c40684970a0613bc365878f0ec620040e8808100de05a40cf81b480df17e428181f707da0c04399404d83a2020407680b3001e140c15e81e3036a05a40378b87171a2e2c0268cd9056217e42be89d10e8a2f642da822306a219ec8db876b0d121aac06c861f0ec611cc65887c71002133a037c00f03c606d40e880810a06125c063844303c202cc030807d00de3b849b286cb0b9a171c2398769026a05141028181146a3afa102c4e303ae13ac2fc8ebe83c702cc00781b30a06125c27180c703c201f45de81d711b6078c2a580090ed24d9465841e383a202040cf80b3032a003c66c85f31c050746059800f0366125c06384430d9a087c037880b10221df43c887690782210c9f541c587ce) (ReplayFast.packedGroup 6 0x906271824104a60a02120c16902a2095c15f8a350481095e2bb82330bea2f9c15c80b929e649fc79d826504ae1f2431e851b1171094e01885030aee17d424b80dd0572295206ec4970062140c27180410afa0ac41298a3501ba06ac25a827107b23cea129c1bb0bea2952099ce21093604ca06ec21d01b904ce12582e31c410376103823c80830514020828b01ba081462381d11eb20a0413985bb23fe092405c8027010217bc283885880830374102919700820ac42dd925f04a5037605a94ad050100be017852d04fe2afc53784c50fa61f2c00380050f323c74342404f85f2081406e8281009e06140a2821502662a4c7b3824882670374099828081bb08140c2814529d606d434b80dd0501013e0e88303031209240a2954b0082061402784bd04090c0e0c2821503a20624180824914ce0512180c2970369061614583010336061414082f9026715b42c485bb028a08142f58fcd00820a74099430185020be42b68145040a17ac7e6804125cd0be614094a701690bd602584c485c7055c2d542e18bea49aa16ec14904c10b6e89b80b285af1f7c5d94283819610cc4fb853305050b46a0092a2800300042f342cf800216a215fc0010611093e000824e856f000497542b38002327a154c00119410a9e0008dc6854300046e1429b800236f214ac0011b590a4e0008d92851700046d442818002324a139c001176d09be0008bb884cf00046be426580022ec2131c0011af109660008d7a84af00046b6424b800235ba124c0011ae109060008d72845300046dc42198002361210ac0011b0108460008db6841f00046bb420980023262102c0011b2d080e0008c9a83db000464a41e3800236620eac001192107460008d86838f00046c541c5800233f20dfc0011ae906ee0008d7e836700046e641ab800236ba0d2c0011b29065e0008dc8830300046da417d800236ca0bdc0011b1105de0008d8e82e700046df416b8002325a0a2c0011b4904a60008dc0822700046d540ef80023642070c0011b95034e0008dce816b00046d340b3800236ea053c0011b19021e0008c8c810b00046d0407d80023672037c001178101860008bbe80a3182421582f9016900f6366843f0a0a526a01cd40124b100b60928213041a0ff40d240298036004c0704019813e0d9a004c09d1eb10006014800919ae00a400480011d7a00b4a558ec680130024016803d00a2000401c80090942021c00c80c5007a483c6fd8e6302523342024c085046500f60438009241e00640628e651bfa3ae4669802d1e9e43949ad40399fce10543ec4001803200046a480090052006476c920f094203147028cdb1cda04a4765400980320024769802d0012335476294ab1d7500a601e8039009200a40168019001200046a18d492a1615b469f88771a2d00f601c8029005a00640c4803d032e497c23587a3053a13849a386890ec6208c0308ec10bd61684154951880c300a40c4803d0f4600e49a387630f9a3d3c016403d8052062401c80490882138c01680190012018403e8ed31d76399c2b6840d26ca1d8c91887ad1c6a125401e4039805200b400c80d32a16336c6588cd10ada10345ec9230805300e466880ef00de029c01c8029030a00b475c94a7208a3a32053c26f007302cc037802925ee03bc01c802d003206d40538cdb043239b4044871d1d2d029e053802d01de01bc01480b325ee06d42b681450e6a1a2406e8cca814f01bc07792b1005303bc0378441005a006403080a70226028481186dd032200a414e816b1c621dcc71d416b805a006465a9457197d044e0538e21014e00e40bd8e30814f03bc0378039088200b400c80a702d6336c6688cc10ada044a0b5c0a10dba0a74016801919b633440a1c82119a5029e01c80a7093e06ec077806f268e28140e387630ed21f340a18217014227cc0b5802c828700b400c8f4f1d8102ce0bb8143005a02cc0db414381de05cc040850502ee1b340d980b300de138c00c807d02861cd47d982b314f62a747e1945d168607b45114143805a050c220803902ee15b4206878102f70864658417382ee02cc03780ef0336101c0b94177828605dc00c80390432336a0bbc0b3040505ce271802d00320d2c04081b50d9a1a442828b431f662d020a1c26f01de02cc01c84410102398c66881430a0a01240868e3107aa46fa059c0ef0142111c01680190b1217ea037c17700de05cc05980d282ef05dc0778009165e399a0bbc1e10072002475d856919a905ce00480191da5051657e873508aa1a243f8400d8a52499c96484550d12106c412800c822710343c040ef807203bc01680011a8234fc028804d80760132043c019000235240008d4118fa00b400094ab1a7d015e2b685450eda1742026cfe70a52487a01cc0011a0600e404380891bf600b432c8ca2807300246ff402d803200b40f08057009a01f4076836f007212840ea845d022500e6026805706de00b40a28039196205ec6694039807200bc0a2802d04fe52b46cd8ec6828b0064016803919b6137c76c4117886a15e42bd85a32855044e25081d5021e044a016c02d028a028402b8117009a33047318277056239a492f8de3007200b405094ad08a1051602b8039044a00b40a2804c822f015c026802d0072089408b81458f720ac42be8f3300f2274414c81850d6e445208bc02d0032))))) (q (q (q (ReplayFast.packedGroup 6 0x1860538cdb0ada0a04668809d19aa018465194f9007e06d403b8697053a11648238cca80c333541408cd1013a44fc3e88f4900c206d495f8a6719ae051c65840618502334404e9251199614bc0308013012606a487c8720814f0a0403ac09d00710186a7c80751706066c0c18cc119aa328c0f48cb080730b24801858303f6486a011c5f520860b2426882af236a008c84f801d215100a675c8039005203d4325813700c2000c669837f01da029c8ff8d0926e202a2053c0310c9609ec112802902ce49648ff8a150eaa1d642918f1d0e9e016c002857d0fca307c06f80a681eb00e4030800319a63ae46a0816723fe28546fe85230c4902a60218f3d04b5029ea4180f480733a3c66980610006350401c8eb880c30034732403384fe3a3a014c209016600040e2800d014e059c8ff82d1041e02a403e400d80c200a400081c5001a0514019810fa28e0922019c0610052051400081c5001a3d8c090821502b6043c01994ee821f018405a8029050205140d594a901520812019c001038a111450a82d10a46081428784c0805301840198215028a003401481c503120a5c2ba8248805301840a2800d00660854014824908b61b62014c061052a00340a28033042a043c1518205043a12ec14e815b050200c424d827301da04849b894e303160bcc02193e10c864eac0149079073a1f2a087c15b0dda0a52019c00d00c20a540a28f63006609240e2845b0076043c5ef90e6821f018401981c5286612ea019c0a1006502fe025822c801b02fc0e68061001a0714250819109ba4cfc11980db0e36161408784f6801b073405f806103fa29240a2800d03fe06aa006c037036a003411c8159042907f603081fd052907fe1ab81cc83fb073405f84a12a0a2c647d581fd20fd07c601b802b19a1043e250901f23ae112c90040c5868a03b42508233021e0d3205fc1cd094209c406281f1094209c40248473046615ac122901f20f609dc030810f01da145c2008fc5017e13640a4868903fe0acc14d82a100961ec456d41ff810217b40ff81bf079205f20ffc03709764022062c061018907c6250827103e1031606281c483e301840d541cd85160186101809f24920074009801b039a4fa49958de503e207fc0bb908101da4264092802d04220bb4103923b07ca018433e82988423073404f8de5265603b49f49099058a080c9248013003607c40ff81772102049401682131712084407342198062448a108c09f265607fc0e68edb09023dd2101c09f2492004c0ff81f100ee0ac400741ff81da07349f4809f26562cd40ff83e9091213f20ffc09f039a4fa411f83b283e3027c9f241ef83fe2c420f6c2971d6d07763948c77029631d20eac54709b106ee1fe809f290906ce2fb9310834b1404a4b417b813e05ea0cbc46320f105ee0558eda82ef2c7c1f28b1c82e71b34282816b8a8a2d820b0cc27053a2acca138759086a1f3c20885b0828f073c58f824302730a4404b4133813a494207fc2c92006025c00e805301fe4b340ec40618dc2074c030411582464ea2010c0210436413c19240eba9e2219479d40dd8d3a0b52060c10d03f102e613585a3022a08ca055c19315b1026ea058d40811f10e421f8eca810b33dc7548f0721a63c42038c3e90181000e00080030af6021404e823309620e540018071000102162bd800105721a9c2db807180124b42001c001000602743dc828f0fd901be93b86e700c30fa404b40038afa08cc0018061000208cc04e82b11e660a643f6813900f1018624a80010012027404d80b917764dbc0a481830026024c0d484470bd217e4040802f00e201fc283806f00c101fe7108e6308fa378a038cdfd1c6611f475c406f8082328c668807f196101867608bf51c090106025808f045a04348698e8c805f3b4c7628e911d76159c66a4025a3c644da001c1f100030094120857704661254030802f048621cc1c9800103da05ec758821102fa140c0b18cce800300940378161048215dc119802f095e12c4439824300c202dc020820505020004089828b028a0434895845b000501be120839303a100be03082410aee08cc2fa8025016e00bc134933f01d500be0308025016e00bc0f0806f00e2465c8be820503c2075c05b81b502c20b94514808514261a0a042c1e1215629640f58a5a80e32784120406f80c2090401280b710c60682017c2410bea0cbc12085f510f209042fa95010a4609042fa8025016e1a2499f802e80c309042bb85f5004a02dc15c84f50aa249fc79d86890a4601bc0178061048217d42bb8551004a05148ff828a80df09042fa82b924fe1ae479d84f50aee08cc5f3824313e222e428d889680c3090415c8f3b0a4617d493f86890aee154427a8233092a00940ea820302c616ac0b5402f82ee04cc0e3402583de00bc03884b5004a094c12c4025805e15dc1bf84b50466018404380b900490186017837f0aee18640208205028a051c05a40418aee17d45f382df03b900be038804100de06cc0dd806106fe02e40c48a350452069410c814f02e602ac0cb82a9005e0e3c04240ab85de09a2038c04101ba05cc2718249146a02ac03840dd81ba07be12085f50aee092c0f7826284970ac492f828a848301040d540dd808209040dd80b9031208a40d2816901ba0aa2120c24104ae0e4c125425789c612d4129ca3500e1) (ReplayFast.packedGroup 6 0x8c0d580b1038a009c0a2805f081a4f249fd4027804606ac14a80270052181405a8145017e0922014c205016a52a40a24027804606ac013802903c605f4a5481808053008c0d580b1038a009c0158171059e01b43aa87d7226e02cca28807c804f00a414a8273004d00a604080230162071401481b50a02125c015865480530a5408d80290225046e0898023016207140d5800d226e1f643ab8119a4b20742058c1ab0002013c14a40af8056495c0b38ecc8047008c1404087a9c2093404a4047813e3fd404a809307fa4f5a011c1370046011c66a4023810e07340f88023016201b43aa8cd1081a017c0f28cd72792008c66881cd19b6332c0fe852f077500d604f81bb2a79008e66881cd0046011c01a938719aa02bc8a78cb119b6079466b856d087e53f2057c087008e335466881cd015e046422d8ca28233079409a8cd6815f008c9c38cda810f011c0438cd480c34e1c16490032192025c00e8053213e45bc1638361064a076409293da804733440308c7d008e008c66a805f023e00dc0e6811900da021e0b3848f02e2021c0578cc0823310340f287552792335a011c02319b233440308cdb02320a740fe903706b104660308c7d0046011c03080fb1982337c37640fb8592405404f90c9012e070c41f40478046334407d811902361b2409b811f008e338467d87250dd9047e01184bb19b1011e66880fb02361b2409b802303e2027c0f2814319ee3acc65e8725093e01b43aa8f1d0fae33c47f38047000a480c049411b823203ec08d803509b60524668806118fa008c66d823919b1046e660811901f612542538cb10236018c668840d0046018463e8cd9036a336c0f8814d0ada10fc8b987a0823733440f2802300c2321c67b8cf9029a08e208cc0fb0046018416483692056111431340fb81f6334401a802300c22e3408f84e124c2136c35d88730e8e04640918cdb02f6330465881dd0235048e84f83a322dd047e0f28cd7030e064c6608cb100c203ec63e849f035a20ec651411b998210340118061023632245228c748237127c66081ad0046046c2b6883b1959046e20694032a9903ee01a8a5d01f6027c0d840fb806a018409d8b8116fe066417490410cc203ec93084a30d76088c1cf85df0246046c84c811f074604aa09dc119033200d452e8cc10f7632c427080ed0d76136c930814d03ca06b45c680810e8e14141cf8a310bbe048c08d813b023f128c3a39099212d04660f28cd6815f027c286836706c22e42043ccd502ce33042478149010e10ec0fa81c300364bc2043c061038a05b4043409987fe521201ac1ff08aa0794011806119ae0a045c68c7d01da336466d843f040633541038cd1006a04d4665814902ce203c0b88043198202bc0da809f03860d7c08c811f0131081e0f28cd7004633640308c7d091e334409ac497087e15b402f840d006e04d49e4944f0ebe1f2c03685970835080e0f28cd703fe336c21f802319b215b40308c7d08aa33440f8840d04063304103872919622bdca4c88691996328c3aa87cb00da1c7c20d420781da2e341aa8872840710340308c7d0502079466b86c9196221a440241ff88aa04dc6688c5f03fb008c66c829d05465024140413b87c604ec0ec41fb801a1d0a0f2c06103ca31f20b5c16b088d07960e6800d198233440f291b3194507960e681e5097603b42338cd505023f1c65882a319960a7481b8cdb0ada334c3c98cd083d31a3c2f883432145079666881e5039a003466082810a520eec0a490290e5107960e6800d1982328c3cd87590f9e506c668416b82d617ea0e6c02319b105ae12284a108d241ec173942b08f6227a09cc269039e04e458f41618af608ca054c5f90151032e0658400826f018463e40f5887e087a054c6b102c1008e140802319820c14040800d19ae02a466a8501013e334c22385f51552336c33880c58d9a05aa054c023198233441408305013e15f40308c7d10e60cac0d88ca3008a02a40da872728a2332a011c06118fa334420680c519ae15f411980f519621ca401181371e7616cc9968cdb0102079435e843f0d9a141466a871110164ee209bc06118fa03d43948cd10556332c29681cc8047018463e80f50e52334429181cd018a335c07a8cb1035a018463e82810afa08cc0768b8d026e020428281e50046336c21f803d0d9a328c9dc81db10161b4c66a41e5810214140f0806118fa081c1a58407043a332c2d38b00826f15f42fc819f0eea2dac1ec40f599a215f411980ed171a018463e8873096212bc66a816701ea328c09b85231e7a332c0e681e5036a169c57741cd853a0eea09bc0f51946031466b857d050221cc66a850300c231f40b38cd1006e08cc24a80ed171a037c6658137053a0abc03681b50eb639d47a48081099617e489e41378afa03b40f285b3036a169c2c840f5818a335c2be887319aa140c0308c7d0466334424a8af2818b15f412181e100c231f413b809119aa33440768b8d0502018463e9147142a328c291852d01be332a054ccdb1f5602040308c7d19622e3402280a7198200f40628cd6814f1af47d5800d032619c4a68848b0c510186030800319b10186140809d00c2085c140806106da334404e8f53194600ec0538cdb0ada02a4665852f048e31542f4844681533344140809d00c23d4c651803b014e336c7ab829d28ad)) (q (ReplayFast.packedGroup 6 0x48e1648000823f0b14000409f813e000204bc0970001024e0498000812b0254000411b839e000208cc1d30001044e0e1800082230724000410f83960002046c08d0001027604e8000820745d40004069805609ec7338e6d1cca44dc02587d90fc21d5c3a9806700d201640a48171053a041c24141018f6639b207ed099000103be00094110fba153a074cc251882300ca538c3881c300043d393590e620fac04b4087810e000206dc00100aa20e206ccd491a8203646a340d7a5f20002069cd43036a05a46914071800218bc0388096819330a469140bf85560a0c39340bb829a4522024c4a1009102d62a285d681674e9400040a38bd6174a050c02b05ad022e0e0925880fb05dc00040758d261a3c759404f89620582021d1510001005e0d98000801f000404e8039000601f4021800d0046003c37e827f006637bc8fa8e8c801f00040218003013a0034a6c840b15522f74142800f1bca013c076802300fa272c4e681110116028429489e7134e0684156807500ee271400b85970532274c21a8c2102821a8a050cebf23fe380a045c00103a61e9c4dc81eb139101f603e80228087000404e804321e901f6762807d0096003476880839e9e1f5473393cf1bfd01f67758001013a01f401c8ef680fb003466a8e7923de384203dc52d04fe290a03ac001000653640768de5074a0e641d080770026005c049809500720a4416092f30bf608cc33184f30e61013e188812708e1010e000800d028e04cc0d0403b800202740a3403784ee00a600e80010942407c0768029013a05aa014c023006203b4134856b0942407c00685870b0a3f14a1591d70d1200a40fd82311cda348c7358081097604f2014c4a1203e03b413485870b0a50ac35486b507e1009eaa08000803b009c1ab80291cd2000404f900300020b24000809f003a3fdc3958001013e0b3422380db29de432403286570e1a03ea014c029000200dc04e870e806f00049d294c71a5a027c03080fa805300042fa8edb29b234b2013cecf001a399a00ac0750001001e5318f5d0701000600a802700020a5401481450086071401b80150d1e14a42f88007036a12ec0b8939f0f41001e00a800703a2059c8d140078be214a400a868f006e001c00681130046125c2808f4f166e1f4c22a882727c200ec2d0402980520202021c145000200a40408295000e00fc0c480150d1e14a42f880231e9e1f4c3e888271e92168414e807b029202940e84001a9de010c0a28001038a17d40148007014601f4090820a808700040068152805305140218029009e0a5403ec0230002071400a80a3001a02d408981b502e23b52027cff7004e0052021c029033e0a52014c145000e00a40e280150046009c05a852905ea09fc428820480770a8c1024029802a008c014814500fa074405780b4805300a400a80270bee1624003814501d2062c1ff8a1927c2102c12780d68053001c0908015004e17dc2c4802903160bdc96c83ff286a00ec38c85830c4217942f094231f2a1bd40a28819040900ee01480070242003400a8027096a160c0a288190466113404182048053005401385f700ca162425a80290b0600ec33a86c68077001c090800d0c1211b4320849301ca2b540ba947d01fa010c15d4029802a009c2fb8589096a197c36385810ce90056003828b005206248c4944b004607143448015007616247c8808b290e06ac25d86df1e32028201dc0150516001c0149189031a11ac7c887e70529005614580070052063482084a3024200342358493002a11fc9f181010086314a014c28b016602ec0d5803b00ca001ca85846b00520a54113804e817702fc14a40b3851602cc08f803a816700ec03280072a1611ac25d8a5d033218040518081042a07440898505029a26c2027c0c9009d02862b68102809f075c10a81d102260bec040403b838a00ec00082948077001c0e2950b241e075c92f829d0002013c0d5811303a2051410a81ad032a214437d81b4800f001c145803b001a0744011824923fe051201dc145016600ec08781c4807702cc05d803b04b204a489f87d3104e034c050802281a7000407085291fee06e406940a1814247d4077403b8492116c01d841724121f447a481d1000202847fb829508b61ab453981ec8177001c013828a81670a2c003c1450232046c05981d104920a5401d8123038a06440448023040a14bc20582851e9e09fc28883dd0faa290c00380bb22d5048e08d8295023202cc08fc065056d02ce14e840d016609cc0e88249052a044c9a6803b038a12ec15182050cda011410a9125093e3c7480b8351212215ac2c194030355046e08c80b300020714124802303a2044c08f829d023600040e28727059d047e00081c5016a02f602592392972317c05e882f0775046e7ee86bd29a24aac0ef932c8233092408d8145004603b4059811f02320714139829502260f447a7877b0429047e01181ab023e04640e2411f896a061414a411b800207140118119a48602d205fc00102a502ce2508271005102c621a83168053003401381ab004600a40e28001030a0a4c153920f054247bc1334029804e0a2c0148277052900a60d58023005252ac05a402980521d543eb82da805309bc00681c72042400415281bf08ce05f2013c023016207140138029028a01f67a787d502261d7c00681188053) (q (ReplayFast.packedGroup 6 0x1492180e3029a019c3aa87d700823af421c849f23962d3c9e2856b0a823b0409184450bc501060158ebf005a027469f81f1013e398c00280e3029a019c3ac874f0eba209c75d8dfb08d63ae4011804b04d2033c9bb856b09761a2436b9008805b01040168e63008600e475c80050046012c69f81f12392016405d80e28087001475d8023008200b47318eb9020e04346fd80e3004e34fc0f8814d00ce1d643a7911f1d1a1efc0b5404180563afc75c8ec1004601040b18d3e808300b47318ec1004600ac75f8eb9000a3aec89b81b30fb20a7c3ab86de805b00b47fb8ec10046003475e80051d7605d4718849f00c600ac0358ebe805b001475d8c1d01da00b409a8137033e05aa016c1770bf600ae75c80051d763074076802b036a00b475e802300823eac22394ef01de020403881171d8203141198873226e141425287d91cc60e3c3ab800303623a3469f85a51bf501060028ebb00463ae460e80ed013e398c02085f90d62010c76081b3295a490432d8e8c8087010404f8e63013a34fc0028ebb004600ac0da8eb901da537429d829d1d1a09fc5cc4041813e398c01581b5013a34fc0b280051d7600b475e8081080e0d2c2828a61088a19a42f78ec104e215dc25280b109aa16c2016c00504ee3aea015c0051d7600ac13b8ebc8057001475d8023000634fc95581db1bf6011475c804b0d7a307407684e3005609c42fa80eb0cb60a740f9827f1d1900ae0018d3f000a3aec95581db1bf6011471880231d723b0489b87d90efa47e4731809f030e029c04040059d7201f4015802d023638c40208ec11e3a003473181a9175600148f540418056010ca7780230082005c04040419d7e06a4015800d1cc601f478e811b1c62126c8808dfb008612d437485070d1e055434694f91a7d00b602180970246008c03e87d7226e3b02015c0411a7e00ac7318c1d005a017c75e849700fa03b475c80a11d7e4f1406a8ec0805b010469f802b1cc63af424b804300fa3c7425a8c1d01da37ec0608e31229606a404b809300a600b407e40c1808234fc02f802b1cc63af424b804300fa044c04b8eb901423afc9e281231d81028602194ef01ed01060158e63008601f478e8189028a37ec7188063221606a40a380231d72063c001904702d63afc1008ec080573af4020802b1a7e125c021807d29f24ba475c8e3100c6000c0b58ebf278a3b02020c023005634fc05080410101028601180a1005634fc021807d0fd203d401c8ec0814300ac69f8043035206b40498e3100264ba409e80771bf6060c14e81b5008202041a58693063e411c74640419d72010c7fb904700823b02015c503008630740b3802324b20284015875b08aa07e4060878f020e37ec0fb81a9012e024c00d801300a6039c57f89ee8057017c281849700fa1fa460b92590056028434687590eb61d3c3c78eb900964d4c21c80d703ce016206bc62d0a06125c79284ef09da0f2c378844908c215cc3f7404380fa1f5c021823b0045010e7608043013a34fc04f8e63004649643ad8f490eb21d3c3ae882702ce3ae488f8e8d01ae07a40408193002e06d45d28ebc80873afc04e8d3f013e398c01192590eb21d3c03e87d71d7244dc88f8ec100863a32068c13320be04fc36d812901a2097203ec75501b6398c03e809d025901f603e8081024a3eac75f4125824a3b040938d3f1d72008c0b1d047294e3a32093c0db1cc61d54093407d824a036c73187ff0dd205fc75f94b11c6201f475e8497174a0984a1481b502c634fca7c8dfa82ff036c7318755000604b669f8127a4b2008a092c0db1cc61d540119259007234fa06dc7ff183a03b4006809f1d7a049c06d94ef0332063475f812501020b7410641279d72003475e84970046027c76080f71d7e52bca53805f1d1a411c69f40f79d823ae40068ebd013e061c077808100e208aa06dc75501b6005469f40db804600ac92c8e63013e044c71894ef02b63afc03680d72a2d035601a80fa819b2854043c52301bd01ce1a381e1024e124401180ed0302415406d808703720eb406a817f019a07841a38181081217dc07785f920aa01cc0dd8097012a03dc02a908b025a102c0d741bb85b2180c3078535271606be41b81ae837307841a381810812021c2fb80ef0bf2415424882512716102a043c1e1068e0604204905501da12440dc8095010e09d206dc0db050d021e1a383b101aa0334541808683730d1c204905500aa06e48e083b1150506e61a380730036004c12f81268147028c76485d31db9028e7e68eb901463b020d9ceb91bf647bc76041ab8a3a29aa00cce631cd650c4736400180320002037c06f000103fe07f8000827304e4000406180c20002023c047000100d601a800081f703ec00041a1a9b20002004c0090001037e06f8000833f1c340004199aa7a00020cac5b9000103460688000823b047400040f981f200020c9d387000106361da8000825b04b40004039807200020c3c30500010616571800083031e9c000417d8c2e00020bdcb35000105de76d800082eb1b24000416ba05600020b4d4b7000105866f28000820b04140004153851e00020a3d03d0001051682b8000828740dc00041418baa000209ed2cf000104ee8148000826f0b340004135a1920002099d0ad000104ae81f800080ab0154000405380a60002094c2cb0001) (ReplayFast.packedGroup 6 0x2b349518ab316f217f40a48165053a115429181b5160e4eac71c88191c51002e00a809d00163514076905b0049002ea85809d1a2e2e843ca877d000a00c4076849f035a00940ed81b5029e04bc09880bf001634cc1be852d046a0ddc11b40258f9a007e0848004802b027c0078e651bc60054a858e20802b027c002804b002a39a421c809d1a4600c424f801f0e9a1f6402c805b169e041c37e85570f7e0b0c50a401f800a027404f8d2300be10343ab87cd0f5a4a8c5598b790bfa056414e84550a4616340da8b071cd5005604e809f1a4612d400284e3094250b400e80290fb239b403f8adb08e60122007c02b002a0094007801f013a027c01b802d1cd100de0259243233e35143a687cd000a490c13b8108801f02dc767800d1cce490c0078d42803f009400a802b000a007c00e802d006e52ac76c4037800a007407684470bd200b47348c311db23b5c2b3804d1d2500b601b8004803f0054012802d0096001408692430296007c01e82771a8e411c1428e950816030c03d819b036900f600a8025009600b40869243003e1624134856b088e17a42509243007a09c4044403d800a052c01885291fbe106414e87d30fa201e4413876f0336166483583890369007e00280311a8a411c00f805d0e9a000c3e68f4f1dad00b60169243007a00140188447027209a42f48d170ad609dc8238e391fbe38a414e93bb048d00b6016800d0272388201ece3702a63512016ce6902ea38da012c02b1d8a00547638025027238cc22385e9094208cc2b5800d1cca001401882771d923d3c29487d30fa2209c3b785990f1246e2012c02b1d8a0054763800d1cca001404e8d4120021d6413b87cf1e9e3b2200ac02b000a00547628025013a027c6a08e6502be40043aa8f1d23f238cc25391a3047a3b22012c015005a35040158ec5088e009400180390bf500b6002802b002a3b1422380250102309405b80ed00ca00b4a7781171d9621cc04d8e33007a399405381b528a21c9c747402d80ca001401580151d8a111c0128c2509c603b476485fb00ce3d3a012c005006210347fb8fab011e3b2c7648f4f0ada515c3e58869053a38cc93892f70976350200ac015005a0204021809f030e00947fb8088804b00b40408043030e027c00a804b00560014076802518563b44020941b031a1f2c0d481131e3a271c9508e34804b00b40408043030e027c076817702ea3fdc05580451dba30e471c80250352025c0bd811f02390116022800509761bb2021c02d00860202044c0051a9252ac6a34043802a00ac0218005005603b49218bf31cce01fc73581b7234620c40448e6c80ff02a4002402d802a10e4025802b000a1ba4016809f0086490c8ab8e5700fe39b436694ab00d6445c735407f8056001400a80432486399c5f980ed00fe39ac8d188310113011445584ba80ff138c00285f504e215dc05e84a50162456a021c04b000a348c6a1919f23de1d346a4877d0f9a47e408485931a2d00b6374801509c600ac0028043005a348c6a1850500e201fca7781090f963c748fc83691a2d01fe07780c51a9100b637484390096138c921844700e217a403f8e6d0bf600b4041c6cd222e01aa03fc005248653bc735941b0f961f5c03ecb4f00af15040814043802a138c015800501da010ca7780571a8630ac768941b00cf1f543af853d00cd015e0b58137026a03b4059819e8087005421c804b0056010c04b82bd00ae1b34035c5ef016a3f9a02bc6e9000a03b46208d491da605dc0ba85fb008a045c0538233036a1294a289115183e3a5a021c6e9002a00ac0d48113008635247698e3b02ee011443685fb014e169c3938e9680870054015800501da1b340218d43174203642f785671a66013606587268087044c0d486e9009600ac00280450086111c2fd80a7004a52a43938e28804b127c012914a808738d4a508fe680770a349918096805b001472b85671cd9005604e84390096138c00a802d233e1d2c3eb8b4f0076111c025919f0e9a1df48fc809d208e010c0a991ef1c75010e142809d000a3fdc2fa8081081614144fe89cb0a5206f201dc09d0096001401580b7010640148238ed1078a3fdc14286a502d621949b64015809600ac00a8003008200ec0bb4041800a3b440268ed2807717ec04e80ed0dd604ac0c88089002604448ac80e901fa0252016c09d000a411c72b8101050a1bf429694ef08162732015c005005600ec2718043228e47d40168d23013a0102021c02b0086001201dc02b000a00ec021d1ff1cc900ee25a80b7000a451c8fa8d231cd2003e01d800e8057001422d8031001a00ac763804b228e105c6a287d5028a1d4c71b805b1092299c13c81b48057010c0a2802b1c66055c04f800514ce20742cd81b507fe0202015c043028a125c04f800508b6012c21c82190056166c5fa808109ce13940c3933f1fee11f471c85e900ae38ea021c09f001a001407680430096451c5d0822d1a9253bc6a386ad00cf01840da4043800a451c6a04041800a44fc3e88f49006244ac24b8e65009601042808081045a3fdc7364041800a116c25a80b7256617740b681b5177a0322016c005227e1f447a4876f0f961f5c05b802d225601fc7328e210872069c9f7402d800a38dc8a18e68805702dc382816f0601001675c802d004600ac04e8d3f03e2017c04f8e631d7e)))) (q (q (ReplayFast.packedGroup 6 0x1492c87590f9e17f2003c005013e002c00380110066007c7628e65239e3b2200fc005003e3b44294800510323a4450a873f0fea024200fc04b000a007c73588191cae00f426293c110fd00f600285291cd500de0a4813b0121007e00280af000a49643ac874f0c72042c795827b02ce2854291883d08aa1d6c7a487cf0eaa1f5c02583cf01da506c2ab8fe7003e06f476b8c3908463b7424c8115020a11cc54b8289010100ce00880070016027c04e800f000a378c6ff8e031052468a008c005000e002c04f800f006637f46f18dff007a00440578e008023027c6f1800524b21d643a7863902161d6c7a487550fae02744148a15009600442ab8fe7003e108c702849908e60204144808d248900ce0028007013e03b40268033184a39940b380368087037c7474033809a00f413d8032807b001c045804280670134003800b013e03b4019809102e2059c022804f036a2fcc01e86fc806700140038033142901160b88167036a0de437e40338096001400392a30eaa1f5c28c8033000a001c41e845525461d643a78639020e287402685f90016027c07684730926197c02280510dfa01a4068882f1cd1014629184730bf2001441e845525461d643a78639020e287407684930cbe49d414e80f10ca20cdc3aa87d70eba1ef40258011015e455c13e8fe7003e4f7c3fb87fd0f3e1ebc175805101ba16c476c93712301014634486b3036a0d4c1c8404d800e002c04f800f000a3b14733804b009209ec02092a3107a28543aa8759105e18c42ab87d70e9e108c9368638809301240024033800a001c005803304f60134762804986720bd414e85231e760122026c03304f6010c002800701da49640b387590e9e3cac61280cd0509010e0028007013e399419c8f2b05ea0a743a585231e761f5c89b8e6c80670014003800b013e00c4019804306723cac17a829d0e9a148c79d8757009249648128e6c8093001401890251da5011621a91652301010e003800b1d8a027c7328167184a0014076803785a228540438e8e80670204003800b013e001401b8ec51cca49640b3850700664c5c3ae8a151012148c2b18379036a0d2c3498716806f001c005809f006e0524048813b008205c40b381b50dfa0de443280688083024402780ed1856399c3528165036a0de401ec60d229d00de02580050102001c00792a3107a28543aa87590c621f5c3a78639006e042c0148557105e47142114037800a001c95187590e9e18e40838a150a4620f422a800b013e1bf4417806906f22af473482e10c820dfc3614029800a4a8c3ac874f0c721d6c7a480110932042c00fd2a30eaa1f5c50a883d009614942ab882f0c9a108a003c01f013a350402580050062001c02d800f1a0609ec9c5837c803f02746a08005001e340c04f800b003e005e08480159a8e06d46918d430f961f443eb8f49174a351400a81551a2e018c24d93c5002e352200fc09d0016027c06981b51a8200140038639020e012c018805b1a86003c6818ba11a4603b400f852308321f2c3e887d71e9200a46a284390a06481ca3b8b4f083e115404084730bf2124c1be865f1fce156c2988d4914ea188c1384029974203b49b8837f1e7a0df200fc09d1a82012c0028031000e016c0078d03174203b406f837c800f02746a0804b000a002c6a1800f1a06027c69180310e9a1d2c40087cd0fae106420b852308aa001c6a284390a06007c0da80d3174a4d8c6a3868905c23f9c6a4401f8a461f34002801f1a8e2184002840d15e20ad48a781490e22345a00fc0051e8e2b4c6994007813a003c681809f1a82002c003801f0e961f5c00a800500621d343e6841708aa1064291804b1fce2afc6a48d3310e22bc2003c09d0016350c04f8d41001e340c3a587d7002a0014018874d0f9a105c22a804b1742348c0d180f3003e17e47f38abf1a9234cc36d857701a22dd4003401f8e9a1f3404e801e802b348c6a184ad28de046c0b4878b02aa40e42398b7d1a91002e04e801500163504012c00f1bfa0014a858e33029a2b343ac875b0f9e1e3c0128ec904ee076c76381b5035a157c03f8080804b3d3c002400b802a02740078005006203b4025800b0e9a1f6402c805b020e042c13d8029004a2e84a85846b006e351425082690c02416c9b8810526ee00f42398b7d1a9241d40d5837d00a24fda01ec4f71892124a01bc09d2a16012c21c8b4f0a820df47f380f91a91009613d80292a16001413d802908d6017c02584b5081a00dc11984db0ad6052441e83cf254628543188755004a00b201bc27b0052001450e803d0a4600dc62f883d053a08bc0a4814d229a38a201ec4a3086a00140768a150292059407284e1036a1c2c3544037806e10e49ae40378c62012c25a802da38a1462015cf1d0c6200b2014c04b000a12d404e8d03178600a46e9882d159a20f450a875508aa148c3188f1d00561284700802d8872472c3cb841f0a2a19cc32e402b813a340c04f800509b613640ce83b9076e1af412a8e03103237ba014cbc9000a03b4253887300521f543af92a30292137426d863f032d00a6439856b094e001402f8bc3096a10345bc85fd168a18c43aa8025238a0da45be8e04804b18c40258439169e107c3d48513093a1972005c005002a027400787570016340c566950d1ba5002e3e68757000a0054018950b0016) (ReplayFast.packedGroup 5 0x1402f80070062002c006801d00263b1c7678c31000238dc24d815b003e3b5c0108ed9278a1d543e5806d08323d1c25d852315a63a4a010c00d1dae30c4767800501da00d4294887e803f0034618804b000a00c407694ef1db244647f38e9300221f62009c01d0016001c00981870102007c762804b087205dca7785e91da6020c017401f8016004c0c380810a02001c0068071003a04840bb94ef004a03bc00f802102b6031471d402182420094a7781870102140424b800d00e2001401892b308aa069401081210316521417b80e513560eac3144021836a0fd474b838f0442307a00fc187010214040068ecb1c661b340ad8a7b031602e40da869316d1004e00e800b000a001c0188121004a004c7198ec51d92056c00f8f4e80270484012800500be00c4076802118563b4471a849f0026043c015802902b206d401a8185256e3b4c02a8081078e025441582bd02f100a60158c2b01da00a40c28055008d00a6768806500be00a2015ced100ca017c0a4818b005306d43d080fb0eaa4f147694013824200140768093012e0834109801b0026014ca9082d90292062c19e84bb0c56039a012c1130d35008621c804b0242003400280650062103407680211c7230e40ad802501f63b74014808102f606a47f391190fb23a543ab877d05fe087403690e321d900a6374850100ea1b34362803b16d1009661c8121001a03b40c59485006a4adc9df8edd18e60202010c49702420194076802102922db40ad8ff5256e2f941fc8081006a06142808e3b00aa15b42f686cd0281008600280312836007e3e887d51e921d7c130806d0102026425d401d8016001c0bb81b10692512a005c00b003a0094732401d801612d4002800f0096007400f8021029a2b341e7883d142a1d543ac86310fae1d3c79586390056042c0164021809600140039157004238a471c883129560a740a18e3a80433eaca7780811c7609dc0778e3700e205ca00fd50b00150076005950b17e6002c076801d1cda007c05f8100803f0014a558e6a803b388425a8005000e10341ab94ef003a39ac21c93fd0ad603fc11940118f9a45b406f400b8016007c005804b000a003c008804904f60104951883d142a1d543ac8631105e155c3eb874f0846518c31c4011800a002c01081b502e24a8c3ac874f1e56001c00886fd29de01a2010c00b00960014003803100222fcc8ab8e57056a00840758e6d00d24092010c2f3056a0014076816106fe4dc401b8f3d018e20f454284550041004692c87590e9e3cac0b3800700523eac040400b800a03b46128ec51cca002c29180111d9214b402140119d8a39948e780048017)) (q (ReplayFast.packedGroup 4 0x2b40ca40138bd20682008c329005d003e00680070002002401f8077053a0014765943100063b22006c00700720006003800f29de003c000800b000a35040068ba10012001c076810900c203ec00a400f800235240028ba11a82002401880ed001d0036002800117423504004803101da00346a4800f811244dca5487d9002234ca006c00d000235040058009000a003c68b82d328de005a007c001001a348c00380050016350c0a894ef1a8e042429487d30fa2209c7a480a51fee0202005c00b000200240138d41000e001400794ef02121f2c3eb83571a8a01c421c807c801f001400384470bd2000400480271a822e840768d490112159c05f8d328017000400480271a82001c7fb8fab011100260058081001e00046818dfd000e002401c8e0480130014a5585ef0ace380c0048dee8017003c0008d031bfa001c0028ff7034238142fc94ab1c05000600780011bfa002c70084390096001c00280131f5653bc0408e050d9a446403591171bdd004e00780011c06003c0008dfd0016380421c8005000e3d3ca5587cb1c0a1f5c7fb8b4f00e2015a005c00f000200145e48007001a378c0058dff0942111c09c882d107a11540ea91a31c05002e000800f001a378c6fe800500ca001c4149259142a1d543eb8529226e380ca778e048003) (q (ReplayFast.packedGroup 3 0x1dc14e94f9001603b4001817d003203a42058bdd002206840aa800502c24dc4122861f08da197c00780130c82005408c811f012d00568e0834e802703b407082f10c91003e0c083af0f6e1922002c00b0002001c00494f925d206248238003000a003401f8077053a0064008815500263d6c0a48031002a005c00d800f0e62038413680730f6e07bc073809708aa0af490380a31dae15b476c400f800e0024000818925d20054005800d00060044002803f00ee0a7400c800f050a03bca7c80310a7e09ac36386090c820bf4073856b020e3f7c04281bd1dba140c0ae401b80de161c33740178916124454d40158036) (ReplayFast.packedGroup 0 0x230002001c0048189208e0a1400680ef007e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33942 : (runProg 6 (evenMask 217) (s33942,get4 s33942 0) p33942).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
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
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h24 h38 h52 h85 h88 h100 h102 h103 h104 h108 h112 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s33942 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3743,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z809,(R (R Z4885 u8 8) u112 112),Z809,Z809⟩,⟨Z1651,(R (R Z6355 u24 24) u88 88),Z1651,Z1651⟩,⟨(R u57 Z2929 57),(R (R Z7233 u24 24) u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4016 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R (R Z1036 u68 68) u88 88),Z5181,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R u108 (R u100 Z2251 100) 108),(R (R Z6721 u68 68) u98 98),(R u108 (R u100 Z2251 100) 108),(R u108 (R u100 Z2251 100) 108)⟩,⟨(R u121 Z3144 121),(R Z7458 u99 99),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4336,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1357,(R Z5457 u112 112),Z1357,Z1357⟩,⟨Z2438,Z6902,Z2438,Z2438⟩,⟨Z3276,(R Z7782 u99 99),Z3276,Z3276⟩⟩,⟨⟨Z704,(R Z4664 u112 112),Z704,Z704⟩,⟨Z1512,(R Z5956 u68 68),Z1512,Z1512⟩,⟨(R u101 Z2740 101),(R (R Z7056 u24 24) u88 88),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z5038 u112 112),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1788 u36 36),(R (R (R Z6458 u24 24) u88 88) u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2946,(R (R Z7295 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u104 Z394 104),Z4092,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1113,Z5216,Z1113,Z1113⟩,⟨(R u101 Z2304 101),(R Z6746 u68 68),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3187,(R Z7526 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R u108 Z604 108),Z4420,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1391 91),Z5672,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2537,Z6931,Z2537,Z2537⟩,Z3297⟩,⟨⟨Z720,Z4728,Z720,Z720⟩,⟨Z1534,(R (R Z6056 u24 24) u88 88),Z1534,Z1534⟩,⟨(R Z2779 u38 38),Z7093,(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3841,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z920,(R Z5081 u112 112),Z920,Z920⟩,⟨(R u37 Z1973 37),(R (R Z6488 u24 24) u88 88),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2979 121),Z7347,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z478,(R Z4164 u112 112),Z478,Z478⟩,⟨(R u85 Z1186 85),Z5349,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2342,(R (R (R Z6781 u24 24) u68 68) u88 88),Z2342,Z2342⟩,⟨Z3206,(R (R (R Z7650 u24 24) u88 88) u98 98),Z3206,Z3206⟩⟩,⟨⟨(R Z666 u69 69),Z4492,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1423 91),(R Z5736 u112 112),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2594,(R (R (R Z6973 u24 24) u88 88) u99 99),Z2594,Z2594⟩,Z3326⟩,⟨⟨Z747,(R Z4781 u8 8),Z747,Z747⟩,⟨Z1551,Z6164,Z1551,Z1551⟩,⟨Z2810,(R Z7140 u99 99),Z2810,Z2810⟩,Z3613⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3881,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z938 27),(R Z5141 u112 112),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R Z2141 u44 44),(R Z6552 u98 98),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u108 Z3094 108),(R (R Z7423 u24 24) u88 88),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z506,Z4244,Z506,Z506⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5389,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2381 u102 102) u112 112),(R Z6837 u68 68),(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3259,(R (R Z7687 u24 24) u88 88),Z3259,Z3259⟩⟩,⟨⟨Z683,Z4600,Z683,Z683⟩,⟨(R u85 Z1481 85),(R Z5846 u112 112),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u52 Z2660 52),Z7025,(R u52 Z2660 52),(R u52 Z2660 52)⟩,Z3382⟩,⟨⟨Z777,(R Z4836 u8 8),Z777,Z777⟩,⟨(R u91 Z1590 91),(R (R Z6246 u24 24) u88 88),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2853 u103 103),Z7188,(R Z2853 u103 103),(R Z2853 u103 103)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3750,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z820,(R Z4892 u8 8),Z820,Z820⟩,⟨(R Z1657 u88 88),(R Z6364 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u121 Z2933 121),(R Z7238 u98 98),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z326,(R Z4032 u8 8),Z326,Z326⟩,⟨(R (R (R Z1041 u68 68) u88 88) u116 116),Z5189,(R (R (R Z1041 u68 68) u88 88) u116 116),(R (R (R Z1041 u68 68) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2258 100) 108),(R Z6728 u68 68),(R u108 (R u100 Z2258 100) 108),(R u108 (R u100 Z2258 100) 108)⟩,⟨Z3158,Z7481,Z3158,Z3158⟩⟩,⟨⟨Z567,Z4352,Z567,Z567⟩,⟨(R u91 Z1378 91),Z5494,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z6908 u99 99),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3280,(R Z7789 u99 99),Z3280,Z3280⟩⟩,⟨⟨Z708,Z4680,Z708,Z708⟩,⟨Z1518,(R (R (R Z5982 u24 24) u68 68) u88 88),Z1518,Z1518⟩,⟨Z2753,Z7071,Z2753,Z2753⟩,Z3463⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨Z885,Z5060,Z885,Z885⟩,⟨(R u37 Z1881 37),(R (R Z6470 u24 24) u88 88),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u57 Z2950 57),(R (R Z7308 u24 24) u88 88),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4108,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1127 85),Z5282,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z2313 101),(R Z6758 u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3194,Z7558,Z3194,Z3194⟩⟩,⟨⟨Z618,Z4440,Z618,Z618⟩,⟨(R u27 Z1395 27),Z5677,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u52 Z2553 52),(R Z6937 u99 99),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3305⟩,⟨⟨Z724,(R Z4753 u8 8),Z724,Z724⟩,⟨Z1538,Z6080,Z1538,Z1538⟩,⟨Z2790,(R (R Z7112 u24 24) u88 88),Z2790,Z2790⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3860,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z925,Z5085,Z925,Z925⟩,⟨(R u57 Z2067 57),(R (R Z6492 u24 24) u88 88),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2998,(R Z7365 u99 99),Z2998,Z2998⟩⟩,⟨⟨Z484,Z4180,Z484,Z484⟩,⟨(R u85 Z1190 85),Z5357,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R Z2351 u38 38),(R Z6788 u68 68),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3210,(R (R (R Z7657 u24 24) u88 88) u99 99),Z3210,Z3210⟩⟩,⟨⟨Z671,Z4508,Z671,Z671⟩,⟨(R u91 Z1427 91),Z5749,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z6980 u24 24) u88 88),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3341⟩,⟨⟨Z755,(R Z4788 u8 8),Z755,Z755⟩,⟨(R u27 Z1559 27),(R (R Z6188 u24 24) u88 88),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2817,Z7161,Z2817,Z2817⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3887,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z954 27),Z5163,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u108 Z2155 108),(R Z6582 u99 99),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z3106 57),(R (R Z7429 u24 24) u88 88),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z510,Z4264,Z510,Z510⟩,⟨Z1330,(R Z5400 u112 112),Z1330,Z1330⟩,⟨Z2392,(R (R Z6846 u68 68) u98 98),Z2392,Z2392⟩,⟨Z3264,Z7720,Z3264,Z3264⟩⟩,⟨⟨Z687,Z4616,Z687,Z687⟩,⟨(R u85 Z1493 85),(R Z5852 u112 112),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u52 (R Z2673 u36 36) 52),Z7030,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,Z3390⟩,⟨⟨Z784,(R Z4846 u8 8),Z784,Z784⟩,⟨(R u91 Z1597 91),(R Z6258 u99 99),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2859,(R Z7193 u99 99),Z2859,Z2859⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3757,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z827 u112 112),(R Z4902 u8 8),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6450 u24 24) u88 88),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2937 121),(R Z7251 u98 98),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z347 u69 69),(R Z4048 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1083 85),Z5197,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u108 (R u100 Z2269 100) 108),(R Z6733 u68 68),(R u108 (R u100 Z2269 100) 108),(R u108 (R u100 Z2269 100) 108)⟩,⟨Z3173,(R (R Z7506 u24 24) u88 88),Z3173,Z3173⟩⟩,⟨⟨Z582,Z4368,Z582,Z582⟩,⟨(R u91 Z1382 91),Z5600,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2488,Z6915,Z2488,Z2488⟩,⟨Z3284,Z7846,Z3284,Z3284⟩⟩,⟨⟨Z712,Z4696,Z712,Z712⟩,⟨Z1525,(R Z5988 u68 68),Z1525,Z1525⟩,⟨Z2764,Z7077,Z2764,Z2764⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z898,(R Z5066 u112 112),Z898,Z898⟩,⟨(R u101 Z1898 101),(R (R Z6476 u24 24) u88 88),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2954 57),(R (R (R Z7333 u24 24) u88 88) u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4124,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1131 85),Z5303,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z2322 101),(R (R (R Z6767 u24 24) u68 68) u88 88),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3198,(R (R Z7638 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z642,Z4456,Z642,Z642⟩,⟨(R u27 Z1399 27),Z5699,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2574,Z6944,Z2574,Z2574⟩,(R Z3313 u112 112)⟩,⟨⟨Z731,(R (R Z4761 u8 8) u112 112),Z731,Z731⟩,⟨Z1542,Z6102,Z1542,Z1542⟩,⟨(R Z2800 u102 102),(R (R Z7117 u24 24) u88 88),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z929,(R Z5095 u112 112),Z929,Z929⟩,⟨(R u121 Z2106 121),Z6512,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7387,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z491,Z4200,Z491,Z491⟩,⟨Z1254,Z5362,Z1254,Z1254⟩,⟨Z2361,(R (R (R (R Z6819 u24 24) u68 68) u88 88) u98 98),Z2361,Z2361⟩,⟨Z3233,(R (R Z7675 u24 24) u88 88),Z3233,Z3233⟩⟩,⟨⟨Z675,(R Z4528 u112 112),Z675,Z675⟩,⟨Z1447,Z5805,Z1447,Z1447⟩,⟨(R Z2646 u99 99),(R Z6995 u98 98),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3357⟩,⟨⟨Z768,(R Z4796 u8 8),Z768,Z768⟩,⟨(R u27 Z1566 27),(R Z6198 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2827,Z7173,Z2827,Z2827⟩,Z3637⟩⟩,⟨⟨⟨Z287,(R Z3980 u8 8),Z287,Z287⟩,⟨(R u91 Z977 91),Z5171,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z2168 u98 98),Z6680,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z3118 57),(R Z7434 u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4296,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1349,Z5404,Z1349,Z1349⟩,⟨Z2420,(R (R Z6853 u68 68) u99 99),Z2420,Z2420⟩,⟨Z3268,(R (R Z7740 u98 98) u99 99),Z3268,Z3268⟩⟩,⟨⟨Z691,Z4632,Z691,Z691⟩,⟨Z1502,Z5860,Z1502,Z1502⟩,⟨(R u37 Z2708 37),(R (R Z7041 u24 24) u88 88),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3432⟩,⟨⟨Z793,(R Z4857 u8 8),Z793,Z793⟩,⟨Z1622,(R (R Z6303 u24 24) u88 88),Z1622,Z1622⟩,⟨(R u52 Z2870 52),(R Z7205 u98 98),(R u52 Z2870 52),(R u52 Z2870 52)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z852 u21 21),Z4949,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6454 u24 24) u88 88) u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2941 121),(R Z7260 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z4072,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5204,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z2284 37),(R (R Z6739 u68 68) u99 99),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3180,(R (R Z7511 u24 24) u88 88),Z3180,Z3180⟩⟩,⟨⟨Z592,(R Z4396 u112 112),Z592,Z592⟩,⟨(R u91 Z1387 91),Z5644,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u57 Z2503 57),Z6921,(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3291⟩,⟨⟨Z716,Z4712,Z716,Z716⟩,⟨Z1529,(R Z6018 u68 68),Z1529,Z1529⟩,⟨(R Z2774 u38 38),Z7084,(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3833,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z908,Z5072,Z908,Z908⟩,⟨(R u37 Z1969 37),(R (R Z6484 u24 24) u88 88),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2975 121),(R (R Z7340 u24 24) u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z460,Z4144,Z460,Z460⟩,⟨Z1141,(R Z5345 u112 112),Z1141,Z1141⟩,⟨Z2335,(R Z6773 u68 68),Z2335,Z2335⟩,⟨Z3202,(R (R (R (R Z7643 u24 24) u88 88) u98 98) u99 99),Z3202,Z3202⟩⟩,⟨⟨Z654,Z4472,Z654,Z654⟩,⟨(R u27 Z1403 27),(R Z5732 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2590 u98 98) u116 116),Z6953,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,Z3317⟩,⟨⟨Z738,(R Z4768 u8 8),Z738,Z738⟩,⟨Z1546,(R Z6130 u98 98),Z1546,Z1546⟩,⟨(R Z2805 u102 102),Z7126,(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3596⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3875,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z933,Z5116,Z933,Z933⟩,⟨Z2134,(R Z6545 u98 98),Z2134,Z2134⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7401 u98 98),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z498,Z4224,Z498,Z498⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5367,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2376 u102 102) u112 112),(R (R (R Z6826 u24 24) u68 68) u88 88),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨Z3240,(R (R Z7680 u24 24) u88 88),Z3240,Z3240⟩⟩,⟨⟨Z679,Z4544,Z679,Z679⟩,⟨(R Z1472 u21 21),Z5829,(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R u52 Z2652 52),(R Z7000 u98 98),(R u52 Z2652 52),(R u52 Z2652 52)⟩,Z3375⟩,⟨⟨Z773,(R Z4808 u8 8),Z773,Z773⟩,⟨(R u91 Z1580 91),Z6222,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2837,(R Z7179 u99 99),Z2837,Z2837⟩,Z3644⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R Z3996 u8 8),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z985,(R Z5176 u112 112),Z985,Z985⟩,⟨(R Z2193 u44 44),(R Z6716 u68 68),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3137 121),(R Z7447 u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4312,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1353,Z5409,Z1353,Z1353⟩,⟨(R (R Z2430 u103 103) u112 112),(R Z6876 u68 68),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3272,(R Z7758 u98 98),Z3272,Z3272⟩⟩,⟨⟨Z700,Z4648,Z700,Z700⟩,⟨Z1506,Z5866,Z1506,Z1506⟩,⟨(R u101 Z2732 101),Z7047,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3439⟩,⟨⟨(R Z803 u8 8),(R Z4880 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1635,Z6326,Z1635,Z1635⟩,⟨(R u104 Z2899 104),(R (R Z7227 u24 24) u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R (R Z4886 u8 8) u112 112),Z811,Z811⟩,⟨(R Z1653 u88 88),(R (R Z6356 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u121 Z2930 121),(R (R Z7235 u24 24) u88 88),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4020 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R Z1037 u88 88) u116 116),Z5183,(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u108 Z2252 108),(R (R Z6722 u68 68) u99 99),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z3149 121),(R Z7459 u99 99),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4340,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1358,(R Z5481 u112 112),Z1358,Z1358⟩,⟨Z2439,(R (R Z6905 u24 24) u88 88),Z2439,Z2439⟩,⟨Z3277,(R Z7784 u99 99),Z3277,Z3277⟩⟩,⟨⟨Z705,(R Z4668 u112 112),Z705,Z705⟩,⟨Z1513,(R Z5964 u68 68),Z1513,Z1513⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7057,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z5041 u112 112),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1789 u36 36),(R (R (R Z6459 u24 24) u88 88) u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2947 57),Z7296,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R Z4096 u112 112),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1114,Z5221,Z1114,Z1114⟩,⟨(R u101 Z2307 101),(R (R (R Z6752 u24 24) u68 68) u88 88),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3188,(R Z7528 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u108 Z607 108),Z4424,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1392 91),Z5674,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2541,(R (R Z6934 u24 24) u88 88),Z2541,Z2541⟩,Z3299⟩,⟨⟨Z721,Z4732,Z721,Z721⟩,⟨Z1535,Z6060,Z1535,Z1535⟩,⟨Z2781,(R (R Z7107 u24 24) u88 88),Z2781,Z2781⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,Z5082,Z921,Z921⟩,⟨(R u37 Z1974 37),(R (R Z6489 u24 24) u88 88),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2980 121),(R (R Z7353 u98 98) u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z480,Z4168,Z480,Z480⟩,⟨(R u85 Z1187 85),Z5351,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2345,(R (R Z6783 u68 68) u98 98),Z2345,Z2345⟩,⟨Z3207,(R (R (R Z7651 u24 24) u88 88) u98 98),Z3207,Z3207⟩⟩,⟨⟨(R Z668 u69 69),Z4496,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1424 91),(R Z5737 u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u52 Z2597 52),(R (R Z6976 u24 24) u88 88),(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3327⟩,⟨⟨Z752,(R Z4782 u8 8),Z752,Z752⟩,⟨Z1552,(R (R Z6185 u24 24) u88 88),Z1552,Z1552⟩,⟨Z2811,(R Z7142 u99 99),Z2811,Z2811⟩,Z3614⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3882,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z941 27),Z5159,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z2144 108),(R Z6558 u98 98),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u108 Z3097 108),(R (R (R Z7424 u24 24) u88 88) u98 98),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z507,Z4248,Z507,Z507⟩,⟨Z1307,(R Z5390 u112 112),Z1307,Z1307⟩,⟨Z2382,(R (R (R Z6839 u68 68) u98 98) u99 99),Z2382,Z2382⟩,⟨Z3260,(R (R Z7688 u98 98) u99 99),Z3260,Z3260⟩⟩,⟨⟨Z684,Z4604,Z684,Z684⟩,⟨(R u85 Z1482 85),(R Z5847 u112 112),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u52 Z2662 52),Z7026,(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3384⟩,⟨⟨Z780,(R Z4838 u8 8),Z780,Z780⟩,⟨(R u91 Z1591 91),(R (R Z6247 u24 24) u88 88),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2855 u103 103),(R (R Z7190 u24 24) u88 88),(R Z2855 u103 103),(R Z2855 u103 103)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z824,(R Z4898 u8 8),Z824,Z824⟩,⟨(R Z1658 u88 88),(R Z6366 u99 99),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u121 Z2934 121),Z7242,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z331,(R Z4036 u8 8),Z331,Z331⟩,⟨(R u85 Z1070 85),Z5190,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 (R u100 Z2263 100) 108),(R Z6730 u68 68),(R u108 (R u100 Z2263 100) 108),(R u108 (R u100 Z2263 100) 108)⟩,⟨Z3161,(R (R Z7501 u24 24) u88 88),Z3161,Z3161⟩⟩,⟨⟨Z570,Z4356,Z570,Z570⟩,⟨(R u91 Z1379 91),Z5496,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2458 u44 44),Z6911,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3281,Z7834,Z3281,Z3281⟩⟩,⟨⟨Z709,Z4684,Z709,Z709⟩,⟨Z1519,(R (R (R Z5983 u24 24) u68 68) u88 88),Z1519,Z1519⟩,⟨Z2758,(R Z7072 u98 98),Z2758,Z2758⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z888,Z5061,Z888,Z888⟩,⟨(R u37 Z1883 37),(R (R Z6472 u24 24) u88 88),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u57 Z2951 57),(R Z7310 u98 98),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4112,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u85 Z1128 85),(R Z5293 u112 112),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z2316 101),(R Z6759 u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3195,(R (R (R Z7633 u24 24) u88 88) u98 98),Z3195,Z3195⟩⟩,⟨⟨Z621,(R Z4444 u112 112),Z621,Z621⟩,⟨(R u27 Z1396 27),(R Z5689 u112 112),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u52 Z2554 52),Z6940,(R u52 Z2554 52),(R u52 Z2554 52)⟩,Z3308⟩,⟨⟨Z726,(R Z4756 u8 8),Z726,Z726⟩,⟨Z1539,Z6090,Z1539,Z1539⟩,⟨Z2792,(R (R Z7113 u24 24) u88 88),Z2792,Z2792⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,Z5086,Z926,Z926⟩,⟨(R u121 Z2093 121),(R Z6494 u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7367 u99 99),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z485,Z4184,Z485,Z485⟩,⟨Z1193,Z5358,Z1193,Z1193⟩,⟨(R Z2353 u38 38),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3211,(R (R (R Z7658 u24 24) u88 88) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z672,Z4512,Z672,Z672⟩,⟨(R u91 Z1428 91),Z5751,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2642 u116 116),(R (R Z6981 u24 24) u88 88),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3351⟩,⟨⟨Z758,(R (R Z4792 u8 8) u112 112),Z758,Z758⟩,⟨(R u27 Z1560 27),(R Z6194 u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2819,Z7164,Z2819,Z2819⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3890,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u91 Z967 91),(R Z5165 u112 112),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u108 Z2156 108),(R Z6590 u99 99),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z3110 57),(R (R Z7431 u24 24) u88 88),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z511,Z4272,Z511,Z511⟩,⟨Z1331,(R Z5401 u112 112),Z1331,Z1331⟩,⟨Z2401,(R (R Z6847 u68 68) u98 98),Z2401,Z2401⟩,⟨Z3265,(R (R Z7735 u98 98) u99 99),Z3265,Z3265⟩⟩,⟨⟨Z688,Z4620,Z688,Z688⟩,⟨Z1496,Z5853,Z1496,Z1496⟩,⟨Z2700,Z7034,Z2700,Z2700⟩,Z3413⟩,⟨⟨Z787,(R Z4847 u8 8),Z787,Z787⟩,⟨(R u91 Z1598 91),Z6282,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2860 52),Z7196,(R u52 Z2860 52),(R u52 Z2860 52)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z828 u112 112),Z4908,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6451 u24 24) u88 88),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2938 121),(R Z7252 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z4052,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5199,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u108 Z2272 108) u112 112),(R (R (R Z6736 u24 24) u68 68) u88 88),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3174,(R (R Z7507 u24 24) u88 88),Z3174,Z3174⟩⟩,⟨⟨(R Z588 u44 44),Z4388,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1383 91),(R Z5601 u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u57 Z2490 57),Z6916,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3285⟩,⟨⟨Z713,Z4700,Z713,Z713⟩,⟨Z1526,(R (R Z5990 u68 68) u98 98),Z1526,Z1526⟩,⟨Z2766,Z7079,Z2766,Z2766⟩,Z3483⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z901,Z5067,Z901,Z901⟩,⟨(R u101 Z1899 101),(R (R Z6481 u24 24) u88 88),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2956 57),(R (R (R Z7334 u24 24) u88 88) u99 99),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1138,Z5304,Z1138,Z1138⟩,⟨Z2325,(R Z6768 u68 68),Z2325,Z2325⟩,⟨Z3199,(R (R Z7640 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨Z643,Z4460,Z643,Z643⟩,⟨(R u27 Z1400 27),Z5702,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2585,(R (R Z6947 u24 24) u88 88),Z2585,Z2585⟩,(R Z3314 u112 112)⟩,⟨⟨Z733,(R Z4762 u8 8),Z733,Z733⟩,⟨Z1543,(R (R Z6121 u24 24) u88 88),Z1543,Z1543⟩,⟨(R Z2802 u102 102),(R Z7118 u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z930,Z5099,Z930,Z930⟩,⟨Z2112,Z6513,Z2112,Z2112⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7389,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z495,Z4204,Z495,Z495⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5364,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2362,(R (R (R (R Z6820 u24 24) u68 68) u88 88) u99 99),Z2362,Z2362⟩,⟨Z3234,(R (R Z7676 u24 24) u88 88),Z3234,Z3234⟩⟩,⟨⟨Z676,Z4532,Z676,Z676⟩,⟨Z1451,Z5806,Z1451,Z1451⟩,⟨(R u52 Z2648 52),(R Z6996 u98 98),(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3359⟩,⟨⟨Z770,(R Z4797 u8 8),Z770,Z770⟩,⟨(R u27 Z1570 27),(R Z6200 u99 99),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2829,(R (R Z7176 u24 24) u88 88),Z2829,Z2829⟩,Z3639⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z3984 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u91 Z979 91),(R Z5172 u112 112),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2170,Z6705,Z2170,Z2170⟩,⟨(R u57 Z3123 57),(R Z7435 u99 99),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4300,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1350,Z5405,Z1350,Z1350⟩,⟨Z2424,(R Z6869 u68 68),Z2424,Z2424⟩,⟨Z3269,(R Z7754 u98 98),Z3269,Z3269⟩⟩,⟨⟨Z694,Z4636,Z694,Z694⟩,⟨Z1503,Z5861,Z1503,Z1503⟩,⟨(R u37 Z2712 37),Z7042,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3433⟩,⟨⟨Z796,(R (R Z4869 u8 8) u112 112),Z796,Z796⟩,⟨(R Z1628 u24 24),(R (R Z6304 u24 24) u88 88),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2887,(R Z7206 u99 99),Z2887,Z2887⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z859 65),Z4951,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1737 u38 38),(R (R (R Z6455 u24 24) u88 88) u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2942 121),Z7278,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z381,Z4076,Z381,Z381⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5205,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z2285 37),(R Z6742 u68 68),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3181,(R Z7512 u98 98),Z3181,Z3181⟩⟩,⟨⟨(R u108 Z595 108),Z4404,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u91 Z1388 91),Z5648,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u121 Z2516 121),(R Z6922 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3292⟩,⟨⟨Z717,Z4716,Z717,Z717⟩,⟨Z1530,Z6036,Z1530,Z1530⟩,⟨(R Z2776 u38 38),(R Z7085 u98 98),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z909,Z5077,Z909,Z909⟩,⟨(R u37 Z1970 37),(R (R Z6485 u24 24) u88 88),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2976 121),(R (R Z7341 u24 24) u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z471,Z4148,Z471,Z471⟩,⟨(R Z1147 u88 88),Z5346,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2336,(R Z6774 u68 68),Z2336,Z2336⟩,⟨Z3203,(R (R (R Z7646 u24 24) u88 88) u98 98),Z3203,Z3203⟩⟩,⟨⟨Z660,Z4480,Z660,Z660⟩,⟨(R u27 Z1404 27),(R Z5733 u112 112),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R (R Z2591 u98 98) u116 116),Z6956,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,Z3319⟩,⟨⟨Z739,(R Z4772 u8 8),Z739,Z739⟩,⟨Z1547,(R Z6134 u99 99),Z1547,Z1547⟩,⟨Z2806,(R (R Z7128 u98 98) u99 99),Z2806,Z2806⟩,Z3602⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3876,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z934,(R Z5120 u112 112),Z934,Z934⟩,⟨Z2135,(R Z6546 u98 98),Z2135,Z2135⟩,⟨Z3052,Z7405,Z3052,Z3052⟩⟩,⟨⟨Z499,(R Z4227 u112 112),Z499,Z499⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5372,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2377 u102 102) u112 112),(R (R (R Z6827 u24 24) u68 68) u88 88),(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨Z3245,(R (R Z7681 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨Z680,Z4548,Z680,Z680⟩,⟨(R Z1473 u21 21),(R Z5840 u112 112),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u52 Z2654 52),(R Z7006 u99 99),(R u52 Z2654 52),(R u52 Z2654 52)⟩,Z3376⟩,⟨⟨Z774,(R Z4809 u8 8),Z774,Z774⟩,⟨(R u91 Z1584 91),Z6228,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2839,Z7182,Z2839,Z2839⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4000 u8 8),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z989,(R Z5177 u112 112),Z989,Z989⟩,⟨(R u108 Z2197 108),(R Z6717 u68 68),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z3138 121),(R Z7450 u98 98),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4320,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1354,Z5412,Z1354,Z1354⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z6881 u68 68),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3273,(R Z7761 u98 98),Z3273,Z3273⟩⟩,⟨⟨Z701,(R Z4652 u112 112),Z701,Z701⟩,⟨Z1507,Z5870,Z1507,Z1507⟩,⟨(R u101 Z2734 101),Z7048,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3441⟩,⟨⟨Z804,(R Z4881 u8 8),Z804,Z804⟩,⟨Z1642,Z6332,Z1642,Z1642⟩,⟨(R (R Z2907 u88 88) u116 116),(R (R (R Z7228 u24 24) u88 88) u98 98),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z815,(R (R Z4887 u8 8) u112 112),Z815,Z815⟩,⟨(R Z1654 u88 88),(R Z6362 u98 98),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u121 Z2931 121),(R (R Z7236 u24 24) u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4024 u8 8) u112 112),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R (R Z1038 u68 68) u88 88) u116 116),Z5184,(R (R (R Z1038 u68 68) u88 88) u116 116),(R (R (R Z1038 u68 68) u88 88) u116 116)⟩,⟨(R u108 Z2253 108),(R Z6725 u68 68),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z3150 121),Z7476,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z560,(R Z4344 u112 112),Z560,Z560⟩,⟨(R u27 Z1363 27),Z5487,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2445,Z6906,Z2445,Z2445⟩,⟨Z3278,(R Z7785 u99 99),Z3278,Z3278⟩⟩,⟨⟨Z706,(R Z4672 u112 112),Z706,Z706⟩,⟨Z1515,(R Z5965 u68 68),Z1515,Z1515⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7066,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3813,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,Z5048,Z883,Z883⟩,⟨Z1791,(R (R (R Z6460 u24 24) u88 88) u99 99),Z1791,Z1791⟩,⟨(R u57 Z2948 57),(R Z7297 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,⟨Z1115,(R Z5228 u112 112),Z1115,Z1115⟩,⟨(R u101 Z2310 101),(R Z6753 u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3192,(R Z7536 u99 99),Z3192,Z3192⟩⟩,⟨⟨(R u108 Z610 108),Z4428,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1393 91),Z5675,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u52 Z2544 52),Z6935,(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3301⟩,⟨⟨Z722,(R Z4751 u8 8),Z722,Z722⟩,⟨Z1536,(R Z6062 u98 98),Z1536,Z1536⟩,⟨Z2784,(R (R (R Z7108 u24 24) u88 88) u98 98),Z2784,Z2784⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3858,(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z922,Z5083,Z922,Z922⟩,⟨(R u104 (R u100 Z2056 100) 104),(R (R Z6490 u24 24) u88 88),(R u104 (R u100 Z2056 100) 104),(R u104 (R u100 Z2056 100) 104)⟩,⟨(R u121 Z2981 121),(R Z7356 u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z481,Z4172,Z481,Z481⟩,⟨(R u85 Z1188 85),Z5354,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2348,(R (R Z6784 u68 68) u99 99),Z2348,Z2348⟩,⟨Z3208,(R (R (R Z7654 u24 24) u88 88) u99 99),Z3208,Z3208⟩⟩,⟨⟨(R Z669 u69 69),Z4500,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1425 91),Z5742,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u52 Z2600 52),(R (R Z6977 u24 24) u88 88),(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3337⟩,⟨⟨Z753,(R Z4784 u8 8),Z753,Z753⟩,⟨(R u27 Z1554 27),(R (R Z6186 u24 24) u88 88),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2813,Z7158,Z2813,Z2813⟩,Z3615⟩⟩,⟨⟨⟨Z247,Z3883,Z247,Z247⟩,⟨(R u27 Z945 27),Z5161,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z2147 108),(R Z6562 u98 98),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3100 u116 116),(R (R (R Z7425 u24 24) u88 88) u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z508,Z4252,Z508,Z508⟩,⟨Z1324,(R Z5397 u112 112),Z1324,Z1324⟩,⟨Z2388,(R (R Z6843 u68 68) u98 98),Z2388,Z2388⟩,⟨Z3262,(R Z7691 u98 98),Z3262,Z3262⟩⟩,⟨⟨Z685,Z4608,Z685,Z685⟩,⟨Z1483,(R Z5849 u112 112),Z1483,Z1483⟩,⟨(R u52 Z2665 52),Z7028,(R u52 Z2665 52),(R u52 Z2665 52)⟩,Z3385⟩,⟨⟨Z781,(R (R Z4842 u8 8) u112 112),Z781,Z781⟩,⟨(R u91 Z1592 91),(R (R Z6248 u24 24) u88 88),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2856 u103 103),Z7191,(R Z2856 u103 103),(R Z2856 u103 103)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3754,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z825 u112 112),(R Z4900 u8 8),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6395,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2935 121),Z7245,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z334,(R Z4040 u8 8),Z334,Z334⟩,⟨(R u85 Z1073 85),Z5191,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u108 (R u100 Z2264 100) 108),(R Z6731 u68 68),(R u108 (R u100 Z2264 100) 108),(R u108 (R u100 Z2264 100) 108)⟩,⟨Z3170,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3170,Z3170⟩⟩,⟨⟨Z576,Z4360,Z576,Z576⟩,⟨(R u91 Z1380 91),(R Z5591 u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2460 u40 40) u44 44),Z6912,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3282,Z7835,Z3282,Z3282⟩⟩,⟨⟨Z710,Z4688,Z710,Z710⟩,⟨Z1521,(R (R (R Z5984 u24 24) u68 68) u88 88),Z1521,Z1521⟩,⟨Z2760,(R Z7073 u99 99),Z2760,Z2760⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z894,Z5062,Z894,Z894⟩,⟨(R u37 Z1885 37),(R (R Z6473 u24 24) u88 88),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u57 Z2952 57),Z7318,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4116,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u85 Z1129 85),(R Z5294 u112 112),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z2317 101),(R Z6761 u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3196,(R (R (R Z7634 u24 24) u88 88) u99 99),Z3196,Z3196⟩⟩,⟨⟨Z639,Z4448,Z639,Z639⟩,⟨(R u27 Z1397 27),(R Z5691 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u52 Z2557 52),Z6941,(R u52 Z2557 52),(R u52 Z2557 52)⟩,(R Z3311 u112 112)⟩,⟨⟨Z728,(R Z4757 u8 8),Z728,Z728⟩,⟨Z1540,Z6098,Z1540,Z1540⟩,⟨Z2794,(R (R Z7115 u24 24) u88 88),Z2794,Z2794⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3863,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,Z5087,Z927,Z927⟩,⟨(R u121 Z2096 121),(R Z6496 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7368 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z486,Z4188,Z486,Z486⟩,⟨Z1194,Z5359,Z1194,Z1194⟩,⟨(R Z2354 u38 38),(R Z6803 u68 68),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3219,(R (R (R Z7659 u24 24) u88 88) u99 99),Z3219,Z3219⟩⟩,⟨⟨Z673,Z4520,Z673,Z673⟩,⟨(R u91 Z1429 91),(R Z5796 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6986,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3352⟩,⟨⟨Z759,(R Z4793 u8 8),Z759,Z759⟩,⟨(R u27 Z1564 27),(R Z6196 u98 98),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2821,Z7165,Z2821,Z2821⟩,Z3633⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3891,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u91 Z971 91),Z5166,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 Z2159 108),Z6656,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3112 57),(R (R Z7432 u24 24) u88 88),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z512,(R Z4288 u112 112),Z512,Z512⟩,⟨Z1345,(R Z5402 u112 112),Z1345,Z1345⟩,⟨Z2404,(R (R Z6850 u68 68) u99 99),Z2404,Z2404⟩,⟨Z3266,(R (R Z7736 u98 98) u99 99),Z3266,Z3266⟩⟩,⟨⟨Z689,(R Z4624 u112 112),Z689,Z689⟩,⟨Z1500,Z5854,Z1500,Z1500⟩,⟨(R u37 Z2703 37),Z7037,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3415⟩,⟨⟨Z789,(R Z4848 u8 8),Z789,Z789⟩,⟨Z1606,(R (R Z6301 u24 24) u88 88),Z1606,Z1606⟩,⟨Z2861,Z7199,Z2861,Z2861⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z829 u112 112),(R Z4945 u112 112),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z6452 u24 24) u88 88),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2939 121),(R Z7256 u98 98),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z4056,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5202,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z2276,(R Z6737 u68 68),Z2276,Z2276⟩,⟨Z3175,(R (R Z7509 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R Z589 u44 44),Z4392,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1384 91),(R Z5634 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u57 Z2493 57),Z6917,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3288⟩,⟨⟨Z714,Z4704,Z714,Z714⟩,⟨Z1527,(R (R Z5993 u68 68) u99 99),Z1527,Z1527⟩,⟨Z2768,Z7080,Z2768,Z2768⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z906,Z5070,Z906,Z906⟩,⟨(R u101 Z1901 101),(R (R Z6482 u24 24) u88 88),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2973 121),(R (R Z7337 u24 24) u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z455,Z4136,Z455,Z455⟩,⟨Z1139,Z5307,Z1139,Z1139⟩,⟨Z2329,(R (R Z6769 u68 68) u98 98),Z2329,Z2329⟩,⟨Z3200,(R (R Z7641 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z644,Z4464,Z644,Z644⟩,⟨(R u27 Z1401 27),Z5704,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R Z2588 u98 98) u116 116),(R Z6949 u98 98),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,(R Z3315 u112 112)⟩,⟨⟨Z734,(R Z4765 u8 8),Z734,Z734⟩,⟨Z1544,(R (R Z6122 u24 24) u88 88),Z1544,Z1544⟩,⟨(R Z2803 u102 102),(R Z7119 u99 99),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z931,Z5100,Z931,Z931⟩,⟨Z2117,Z6522,Z2117,Z2117⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7390,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z496,Z4208,Z496,Z496⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5365,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2365,(R (R (R Z6823 u24 24) u68 68) u88 88),Z2365,Z2365⟩,⟨Z3236,(R (R Z7677 u24 24) u88 88),Z3236,Z3236⟩⟩,⟨⟨Z677,Z4536,Z677,Z677⟩,⟨(R Z1469 u21 21),Z5813,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u52 Z2649 52),(R Z6998 u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3372⟩,⟨⟨Z771,(R Z4799 u8 8),Z771,Z771⟩,⟨(R u27 Z1571 27),Z6210,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2830,Z7177,Z2830,Z2830⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z3988 u8 8),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u91 Z980 91),(R Z5174 u112 112),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2181,(R Z6714 u68 68),Z2181,Z2181⟩,⟨(R u121 Z3132 121),Z7438,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4304,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1351,Z5407,Z1351,Z1351⟩,⟨Z2427,(R Z6871 u68 68),Z2427,Z2427⟩,⟨Z3270,(R Z7756 u98 98),Z3270,Z3270⟩⟩,⟨⟨Z698,Z4640,Z698,Z698⟩,⟨Z1504,Z5862,Z1504,Z1504⟩,⟨(R Z2722 u21 21),(R Z7043 u98 98),(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3434⟩,⟨⟨(R Z799 u8 8),(R Z4874 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1629,Z6305,Z1629,Z1629⟩,⟨(R u104 Z2888 104),Z7209,(R u104 Z2888 104),(R u104 Z2888 104)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3799,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z5003,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1786 u36 36),(R (R (R Z6456 u24 24) u88 88) u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u121 Z2943 121),Z7280,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u104 Z383 104),Z4080,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1095,Z5214,Z1095,Z1095⟩,⟨(R u37 Z2290 37),(R Z6743 u68 68),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3183,Z7520,Z3183,Z3183⟩⟩,⟨⟨(R u108 Z598 108),Z4408,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1389 91),Z5649,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u121 Z2519 121),Z6926,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3294⟩,⟨⟨Z718,Z4720,Z718,Z718⟩,⟨Z1532,Z6040,Z1532,Z1532⟩,⟨(R Z2777 u38 38),(R Z7086 u99 99),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z911,Z5079,Z911,Z911⟩,⟨(R u37 Z1971 37),(R (R Z6486 u24 24) u88 88),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2977 121),(R (R Z7342 u24 24) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z472,Z4156,Z472,Z472⟩,⟨Z1148,Z5347,Z1148,Z1148⟩,⟨Z2339,(R Z6776 u68 68),Z2339,Z2339⟩,⟨Z3204,(R (R (R Z7647 u24 24) u88 88) u98 98),Z3204,Z3204⟩⟩,⟨⟨Z663,Z4484,Z663,Z663⟩,⟨(R u91 Z1421 91),(R Z5734 u112 112),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2592 u98 98),(R (R Z6971 u24 24) u88 88),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3321⟩,⟨⟨Z742,(R (R Z4777 u8 8) u112 112),Z742,Z742⟩,⟨Z1548,Z6158,Z1548,Z1548⟩,⟨Z2807,(R Z7134 u98 98),Z2807,Z2807⟩,Z3603⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3879,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z935,Z5139,Z935,Z935⟩,⟨(R Z2138 u44 44),(R Z6548 u98 98),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z3075 u44 44),Z7408,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z501,(R Z4228 u112 112),Z501,Z501⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5383 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2379 u102 102) u112 112),(R (R (R Z6828 u24 24) u68 68) u88 88),(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨Z3246,(R (R Z7685 u24 24) u88 88),Z3246,Z3246⟩⟩,⟨⟨Z681,Z4552,Z681,Z681⟩,⟨(R u85 Z1475 85),(R Z5841 u112 112),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u52 Z2656 52),(R Z7007 u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3378⟩,⟨⟨Z775,(R Z4811 u8 8),Z775,Z775⟩,⟨(R u91 Z1585 91),Z6237,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2841,Z7186,Z2841,Z2841⟩,Z3647⟩⟩,⟨⟨⟨Z300,(R Z4004 u8 8),Z300,Z300⟩,⟨(R u52 Z999 52),Z5178,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u108 Z2203 108),(R (R (R Z6719 u24 24) u68 68) u88 88),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z3142 121),(R Z7455 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4324,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1355,Z5413,Z1355,Z1355⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z6889 u24 24) u88 88),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3274,(R Z7766 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z702,(R Z4656 u112 112),Z702,Z702⟩,⟨Z1510,(R (R Z5906 u24 24) u88 88),Z1510,Z1510⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7050,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3443⟩,⟨⟨Z805,(R (R Z4883 u8 8) u112 112),Z805,Z805⟩,⟨Z1644,(R (R Z6353 u24 24) u88 88),Z1644,Z1644⟩,⟨(R u57 Z2917 57),(R (R (R Z7229 u24 24) u88 88) u99 99),(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z817,(R (R Z4888 u8 8) u112 112),Z817,Z817⟩,⟨(R Z1656 u88 88),(R Z6363 u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u121 Z2932 121),(R (R Z7237 u24 24) u88 88),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z324 u8 8),(R Z4028 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R (R Z1040 u68 68) u88 88) u116 116),Z5187,(R (R (R Z1040 u68 68) u88 88) u116 116),(R (R (R Z1040 u68 68) u88 88) u116 116)⟩,⟨(R u108 (R u100 Z2257 100) 108),(R Z6726 u68 68),(R u108 (R u100 Z2257 100) 108),(R u108 (R u100 Z2257 100) 108)⟩,⟨Z3155,Z7480,Z3155,Z3155⟩⟩,⟨⟨Z565,Z4348,Z565,Z565⟩,⟨(R u27 Z1377 27),(R Z5493 u112 112),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2451,(R Z6907 u98 98),Z2451,Z2451⟩,⟨Z3279,(R Z7788 u99 99),Z3279,Z3279⟩⟩,⟨⟨Z707,Z4676,Z707,Z707⟩,⟨Z1516,(R (R (R Z5981 u24 24) u68 68) u88 88),Z1516,Z1516⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z7070 u24 24) u88 88),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3462⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3816,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z884,Z5057,Z884,Z884⟩,⟨(R u37 Z1879 37),(R (R Z6469 u24 24) u88 88),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2949 57),Z7301,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u1 Z411 1),Z4104,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1126 85),(R Z5261 u112 112),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z2311 101),(R (R Z6754 u68 68) u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3193,Z7554,Z3193,Z3193⟩⟩,⟨⟨(R Z612 u68 68),Z4436,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1394,Z5676,Z1394,Z1394⟩,⟨(R u52 Z2552 52),(R Z6936 u98 98),(R u52 Z2552 52),(R u52 Z2552 52)⟩,Z3303⟩,⟨⟨Z723,(R Z4752 u8 8),Z723,Z723⟩,⟨Z1537,(R Z6064 u98 98),Z1537,Z1537⟩,⟨Z2788,(R (R (R Z7109 u24 24) u88 88) u99 99),Z2788,Z2788⟩,Z3572⟩⟩,⟨⟨⟨Z88,Z3859,Z88,Z88⟩,⟨Z924,Z5084,Z924,Z924⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),(R (R Z6491 u24 24) u88 88),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112)⟩,⟨(R u121 Z2982 121),(R Z7364 u99 99),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z482,Z4176,Z482,Z482⟩,⟨(R u85 Z1189 85),(R Z5356 u112 112),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2350 u38 38),(R Z6787 u68 68),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3209,(R (R (R Z7655 u24 24) u88 88) u99 99),Z3209,Z3209⟩⟩,⟨⟨(R Z670 u69 69),Z4504,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1426 91),Z5747,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2613,(R (R Z6979 u24 24) u88 88),Z2613,Z2613⟩,Z3339⟩,⟨⟨Z754,(R Z4787 u8 8),Z754,Z754⟩,⟨(R u27 Z1558 27),(R (R Z6187 u24 24) u88 88),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2815,Z7160,Z2815,Z2815⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3885,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u27 Z951 27),Z5162,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z2150,(R Z6564 u98 98),Z2150,Z2150⟩,⟨Z3105,(R (R Z7428 u24 24) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z509,Z4256,Z509,Z509⟩,⟨Z1329,(R Z5398 u112 112),Z1329,Z1329⟩,⟨Z2389,(R (R Z6845 u68 68) u98 98),Z2389,Z2389⟩,⟨Z3263,(R Z7696 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z686,Z4612,Z686,Z686⟩,⟨(R u85 Z1487 85),(R Z5851 u112 112),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u52 (R Z2670 u36 36) 52),Z7029,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,Z3386⟩,⟨⟨Z783,(R Z4845 u8 8),Z783,Z783⟩,⟨(R u91 Z1596 91),(R Z6254 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2858 u103 103),(R Z7192 u98 98),(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3756,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z826 u112 112),(R Z4901 u8 8),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6449 u24 24) u88 88),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2936 121),(R (R Z7248 u98 98) u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z343,(R Z4044 u8 8),Z343,Z343⟩,⟨(R u85 Z1077 85),Z5192,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u108 Z2265 108),(R Z6732 u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3172,(R (R (R Z7503 u24 24) u88 88) u99 99),Z3172,Z3172⟩⟩,⟨⟨Z579,Z4364,Z579,Z579⟩,⟨(R u91 Z1381 91),Z5599,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2461 u40 40) u44 44),Z6914,(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3283,Z7840,Z3283,Z3283⟩⟩,⟨⟨Z711,Z4692,Z711,Z711⟩,⟨Z1523,(R Z5985 u68 68),Z1523,Z1523⟩,⟨Z2762,Z7076,Z2762,Z2762⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3822,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z896,Z5065,Z896,Z896⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R Z6475 u24 24) u88 88),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u57 Z2953 57),(R (R Z7332 u24 24) u88 88),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z437 65),Z4120,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1130 85),(R Z5297 u112 112),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z2320 101),(R Z6762 u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3197,(R (R Z7637 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨Z640,Z4452,Z640,Z640⟩,⟨(R u27 Z1398 27),Z5698,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2560,Z6943,Z2560,Z2560⟩,Z3312⟩,⟨⟨Z729,(R Z4759 u8 8),Z729,Z729⟩,⟨Z1541,Z6100,Z1541,Z1541⟩,⟨Z2797,(R (R Z7116 u24 24) u88 88),Z2797,Z2797⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3864,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z928,Z5093,Z928,Z928⟩,⟨(R u121 Z2102 121),Z6509,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7385,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z488,Z4196,Z488,Z488⟩,⟨(R Z1199 u88 88),Z5360,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2355 u38 38),(R (R (R Z6818 u24 24) u68 68) u88 88),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3232,(R (R Z7673 u24 24) u88 88),Z3232,Z3232⟩⟩,⟨⟨Z674,Z4524,Z674,Z674⟩,⟨Z1446,(R Z5798 u112 112),Z1446,Z1446⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z6992 u98 98) u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3353⟩,⟨⟨Z765,(R Z4794 u8 8),Z765,Z765⟩,⟨(R u27 Z1565 27),(R Z6197 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2824,Z7166,Z2824,Z2824⟩,Z3635⟩⟩,⟨⟨⟨Z285,(R Z3976 u8 8),Z285,Z285⟩,⟨(R u91 Z973 91),Z5169,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2162,Z6678,Z2162,Z2162⟩,⟨(R u57 Z3116 57),(R (R Z7433 u24 24) u88 88),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4292,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1347,Z5403,Z1347,Z1347⟩,⟨Z2406,(R (R Z6851 u68 68) u99 99),Z2406,Z2406⟩,⟨Z3267,(R (R Z7738 u98 98) u99 99),Z3267,Z3267⟩⟩,⟨⟨Z690,Z4628,Z690,Z690⟩,⟨Z1501,Z5857,Z1501,Z1501⟩,⟨(R u37 Z2706 37),Z7038,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3417⟩,⟨⟨Z790,(R (R Z4852 u8 8) u112 112),Z790,Z790⟩,⟨Z1618,(R (R Z6302 u24 24) u88 88),Z1618,Z1618⟩,⟨(R u52 Z2864 52),(R (R Z7203 u24 24) u88 88),(R u52 Z2864 52),(R u52 Z2864 52)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,Z4947,Z830,Z830⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6453 u24 24) u88 88) u98 98),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2940 121),(R Z7259 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z4068,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5203,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z2278 37),(R (R Z6738 u68 68) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3178,(R (R Z7510 u24 24) u88 88),Z3178,Z3178⟩⟩,⟨⟨(R Z590 u44 44),(R Z4395 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1385 91),(R Z5636 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u57 Z2499 57),(R (R Z6920 u24 24) u88 88),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3290⟩,⟨⟨Z715,Z4708,Z715,Z715⟩,⟨Z1528,(R (R Z5994 u68 68) u99 99),Z1528,Z1528⟩,⟨Z2771,(R (R Z7083 u24 24) u88 88),Z2771,Z2771⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z907,Z5071,Z907,Z907⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R Z6483 u24 24) u88 88),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u121 Z2974 121),(R (R Z7338 u24 24) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z459,Z4140,Z459,Z459⟩,⟨Z1140,Z5321,Z1140,Z1140⟩,⟨Z2332,(R (R Z6770 u68 68) u99 99),Z2332,Z2332⟩,⟨Z3201,(R (R Z7642 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨Z647,Z4468,Z647,Z647⟩,⟨(R u27 Z1402 27),Z5721,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2589 u116 116),(R Z6950 u99 99),(R Z2589 u116 116),(R Z2589 u116 116)⟩,(R Z3316 u112 112)⟩,⟨⟨Z735,(R Z4766 u8 8),Z735,Z735⟩,⟨Z1545,(R (R Z6124 u24 24) u88 88),Z1545,Z1545⟩,⟨(R Z2804 u102 102),Z7122,(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3595⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3874,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z932,Z5101,Z932,Z932⟩,⟨Z2122,(R (R Z6536 u98 98) u99 99),Z2122,Z2122⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7399 u24 24) u88 88),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z497,Z4212,Z497,Z497⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5366 u112 112),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2374,(R (R (R Z6824 u24 24) u68 68) u88 88),Z2374,Z2374⟩,⟨Z3239,(R (R Z7679 u24 24) u88 88),Z3239,Z3239⟩⟩,⟨⟨Z678,Z4540,Z678,Z678⟩,⟨Z1470,(R Z5819 u112 112),Z1470,Z1470⟩,⟨(R u52 Z2651 52),(R Z6999 u98 98),(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3373⟩,⟨⟨Z772,(R Z4807 u8 8),Z772,Z772⟩,⟨(R u27 Z1572 27),Z6212,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2831,(R Z7178 u98 98),Z2831,Z2831⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z3992 u8 8),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u91 Z982 91),(R Z5175 u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2188,(R Z6715 u68 68),Z2188,Z2188⟩,⟨(R u121 Z3136 121),(R (R Z7444 u98 98) u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4308,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1352,Z5408,Z1352,Z1352⟩,⟨(R (R Z2429 u103 103) u112 112),(R Z6875 u68 68),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3271,(R Z7757 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z699,Z4644,Z699,Z699⟩,⟨Z1505,Z5863,Z1505,Z1505⟩,⟨(R u101 Z2729 101),(R Z7044 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3437⟩,⟨⟨(R Z801 u8 8),(R (R Z4876 u8 8) u112 112),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1631 u24 24),(R Z6312 u98 98),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u104 Z2893 104),Z7212,(R u104 Z2893 104),(R u104 Z2893 104)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z866 65),Z5004,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1787 u36 36),(R (R (R Z6457 u24 24) u88 88) u99 99),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2945 121),Z7282,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u104 Z388 104),Z4088,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1112,(R Z5215 u112 112),Z1112,Z1112⟩,⟨(R u37 Z2291 37),(R Z6745 u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3186,(R (R Z7522 u98 98) u99 99),Z3186,Z3186⟩⟩,⟨⟨Z603,Z4416,Z603,Z603⟩,⟨(R u91 Z1390 91),(R Z5656 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2529 121),Z6930,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3295⟩,⟨⟨Z719,Z4724,Z719,Z719⟩,⟨Z1533,(R (R Z6054 u24 24) u88 88),Z1533,Z1533⟩,⟨(R Z2778 u38 38),Z7092,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3840,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z918,Z5080,Z918,Z918⟩,⟨(R u37 Z1972 37),(R (R Z6487 u24 24) u88 88),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2978 121),(R Z7343 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z475,Z4160,Z475,Z475⟩,⟨Z1167,Z5348,Z1167,Z1167⟩,⟨Z2341,(R Z6777 u68 68),Z2341,Z2341⟩,⟨Z3205,(R (R (R Z7649 u24 24) u88 88) u98 98),Z3205,Z3205⟩⟩,⟨⟨(R Z665 u69 69),(R Z4488 u112 112),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1422 91),(R Z5735 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R (R Z6972 u24 24) u88 88) u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,Z3322⟩,⟨⟨Z744,(R Z4778 u8 8),Z744,Z744⟩,⟨Z1549,Z6162,Z1549,Z1549⟩,⟨Z2808,(R Z7135 u98 98),Z2808,Z2808⟩,Z3604⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3880,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z936,Z5140,Z936,Z936⟩,⟨(R Z2140 u44 44),(R Z6550 u98 98),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u108 Z3090 108),Z7409,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z504,Z4236,Z504,Z504⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5384,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2380 u102 102),(R Z6833 u68 68),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3258,(R (R Z7686 u24 24) u88 88),Z3258,Z3258⟩⟩,⟨⟨Z682,(R Z4596 u112 112),Z682,Z682⟩,⟨Z1476,(R Z5842 u112 112),Z1476,Z1476⟩,⟨(R u52 Z2658 52),Z7024,(R u52 Z2658 52),(R u52 Z2658 52)⟩,Z3380⟩,⟨⟨Z776,(R Z4827 u8 8),Z776,Z776⟩,⟨(R u91 Z1586 91),(R (R Z6245 u24 24) u88 88),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2850,Z7187,Z2850,Z2850⟩,Z3649⟩⟩,⟨⟨⟨Z317,(R Z4008 u8 8),Z317,Z317⟩,⟨(R u52 Z1005 52),Z5180,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z2222 u99 99),(R Z6720 u68 68),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z3143 121),(R Z7456 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4328,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1356,Z5415,Z1356,Z1356⟩,⟨(R Z2434 u103 103),Z6901,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3275,(R Z7768 u98 98),Z3275,Z3275⟩⟩,⟨⟨Z703,(R Z4660 u112 112),Z703,Z703⟩,⟨Z1511,(R Z5954 u68 68),Z1511,Z1511⟩,⟨(R u101 Z2738 101),Z7051,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3445⟩,⟨⟨Z806,(R (R Z4884 u8 8) u112 112),Z806,Z806⟩,⟨Z1648,(R (R Z6354 u24 24) u88 88),Z1648,Z1648⟩,⟨(R u57 Z2924 57),(R (R Z7232 u24 24) u88 88),(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33942 ok33942)
