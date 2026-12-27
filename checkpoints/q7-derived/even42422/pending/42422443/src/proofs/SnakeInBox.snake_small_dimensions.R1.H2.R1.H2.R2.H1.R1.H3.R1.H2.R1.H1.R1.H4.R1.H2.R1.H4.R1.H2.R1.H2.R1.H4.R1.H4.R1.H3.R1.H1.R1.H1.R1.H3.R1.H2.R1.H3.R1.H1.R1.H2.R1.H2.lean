import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s16058 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 792714904452071444) (lf 57349) (lf 57349)) (lf 16040452263) (lf 57731273498665) (lf 3375481)) (node (lf 9731956877) (lf 16711622837) (lf 70926084202545) (lf 8412471988117571960860)) (node (lf 1286173) (lf 118210990497927) (lf 68726792364093) (lf 16577052686)) (node (lf 11342766215) (lf 14698569883) (lf 3178773) (lf 1044909887320719368))) (node (node (node (lf 1543626759) (lf 10335518746) (lf 1543626759) (lf 1543626759)) (lf 97318524526737) (lf 66527500509225) (lf 1134992877669023772)) (node (lf 1220629) (lf 95509714830349899516968988) (lf 2056371) (lf 8265006128515753967656)) (node (lf 6241624093) (lf 745551) (lf 9445881521099734106302) (lf 13288128563)) (node (lf 12416524425) (lf 140202699612375) (lf 3391797) (lf 84671790792716))) (node (node (node (lf 9740205152083657170950) (lf 122058407919676) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 64325255864341) (lf 1925347) (lf 125353990160484)) (node (lf 5838725143) (lf 17114341567) (lf 16443416757) (lf 1008911877164236864)) (node (lf 2080563215) (lf 1835152) (lf 70926889394241) (lf 15972884590)) (node (lf 1450157) (lf 15772475619) (lf 3195211) (lf 1044912086343974924))) (node (node (node (lf 9887652997285959254020) (lf 15570108508) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1466519) (lf 69826438324271) (lf 7084324427007554584600)) (node (lf 101715094446217) (lf 1153027620231119024) (lf 8389615723) (lf 1144037459111051360)) (node (lf 6509813785) (lf 134154714497172) (lf 3178761) (lf 84671522357256)) (node (lf 15906349229) (lf 1941733) (lf 3457383) (lf 891790797719519246)))) (node (node (node (node (lf 155655) (lf 9445624759837960749076) (lf 155655) (lf 155655)) (lf 131403384938639) (lf 66527500755017) (lf 3416479)) (node (lf 9731940489) (lf 16711622825) (lf 70926084153393) (lf 8265006121918684200988)) (node (lf 6241361947) (lf 126458200121478) (lf 1153060609606975676) (lf 1112511163281424398)) (node (lf 1384489) (lf 12839366271999406669852) (lf 3195163) (lf 8707908112678497615880))) (node (node (node (lf 11208302727) (lf 130852219371546) (lf 11208302727) (lf 11208302727)) (lf 864788446912544936) (lf 136904835899561) (lf 92368641327144)) (node (lf 99516071190675) (lf 139100906021045) (lf 9224480056518695862450) (lf 9150485872852442087464)) (node (lf 51131384569869) (lf 12175328519692063621130) (lf 70927023841401) (lf 135802974339142)) (node (lf 15772115117) (lf 1008928926708973726) (lf 3522871) (lf 103363488743436))) (node (node (node (lf 756688309946753158) (lf 140750105870396) (lf 756688309946753158) (lf 756688309946753158)) (lf 12416622741) (lf 13429734148749317144620) (lf 136349106503792)) (node (lf 14429659287) (lf 12819226783) (lf 974935) (lf 1116998268758130752)) (node (lf 6375858207) (lf 14430150867) (lf 70926084087873) (lf 135805524607068)) (node (lf 1548461) (lf 130307766132963) (lf 3342667) (lf 7305577264003856629774))) (node (node (node (lf 1171471) (lf 127558247841886) (lf 1171471) (lf 1171471)) (lf 2023591) (lf 140203773485231) (lf 900803495874592792)) (node (lf 101165338624136) (lf 811075) (lf 16980598971) (lf 9150621013826612281444)) (node (lf 6510092313) (lf 1108007568553951430) (lf 3178765) (lf 846751502910849032)) (node (lf 61026184060967) (lf 61029808365639) (lf 3260781) (lf 122055320911886)))) (node (node (node (node (lf 1204359) (lf 129752305074196) (lf 1204359) (lf 1204359)) (lf 26941189365801) (lf 62129454227529) (lf 9664593987)) (node (lf 1204243) (lf 16845873339) (lf 2056437) (lf 9150611967044938924060)) (node (lf 33537051025421) (lf 1646791) (lf 2089087) (lf 12013748250)) (node (lf 57727649128457) (lf 1826911) (lf 3211553) (lf 78074720927756))) (node (node (node (lf 13355835527) (lf 122057602613296) (lf 13355835527) (lf 13355835527)) (lf 864788446778294416) (lf 8255299691) (lf 1135001673762045996)) (node (lf 117108525703317) (lf 139100905906333) (lf 16980582645) (lf 9150611973642008690728)) (node (lf 103914386137229) (lf 7449731143) (lf 70927023743073) (lf 16577708126)) (node (lf 128655344124076) (lf 1843297) (lf 3547567) (lf 8560181039900245147660))) (node (node (node (lf 900812294652559497) (lf 127556637229126) (lf 900812294652559497) (lf 900812294652559497)) (lf 93696104730989123072213014) (lf 139104127639781) (lf 7084252369413516525592)) (node (lf 14429708439) (lf 4362575921) (lf 2023639) (lf 9372062987713613070400)) (node (lf 122606218076303) (lf 14430134419) (lf 1157564759124410592) (lf 8781280757807751200776)) (node (lf 15906349229) (lf 1876195) (lf 3195229) (lf 693632414114856974))) (node (node (node (lf 87420906365063) (lf 129757942218856) (lf 87420906365063) (lf 87420906365063)) (lf 3825639465) (lf 139654017663150) (lf 1026904285441196056)) (node (lf 85232590957989897410068490) (lf 1867976) (lf 16846250171) (lf 1144050653250650224)) (node (lf 15369347241) (lf 6376104027) (lf 3293453) (lf 8781541966586139164680)) (node (lf 61027123585039) (lf 9076870068535266394310) (lf 3285391) (lf 140747018862606)))) (node (node (node (node (lf 1409392645) (lf 792718202986954778) (lf 1409392645) (lf 1409392645)) (lf 11216124826914795126824) (lf 57731139051561) (lf 1026906486611935260)) (node (lf 10403094675) (lf 9224227824150620029082) (lf 2023635) (lf 8264898036627138740254)) (node (lf 4093878293) (lf 13490512009) (lf 141304358887647) (lf 16577331248)) (node (lf 128104984289447) (lf 123710025195735) (lf 3211569) (lf 81373255860236))) (node (node (node (lf 1122313) (lf 140749300564016) (lf 1122313) (lf 1122313)) (lf 1482931) (lf 1941739) (lf 1116998270368809024)) (node (lf 954848893111279762) (lf 8523341855) (lf 16980549861) (lf 7084360466799689891884)) (node (lf 103364630315148) (lf 7449731087) (lf 70926889590881) (lf 16577790056)) (node (lf 33538393350157) (lf 17248821471) (lf 3293511) (lf 127552744914956))) (node (node (node (lf 1155085) (lf 1071965570348056646) (lf 1155085) (lf 1155085)) (lf 1515671) (lf 1135037413930598572) (lf 9297861658262689251352)) (node (lf 1677910025) (lf 141300197695665) (lf 1153058410315284664) (lf 9150620998433449492552)) (node (lf 2080612377) (lf 51132995624981) (lf 1157563659344150720) (lf 78074452492296)) (node (lf 103915728511117) (lf 16443580645) (lf 3211615) (lf 8560081961807954444302))) (node (node (node (lf 95667176464518) (lf 140753327095916) (lf 95667176464518) (lf 95667176464518)) (lf 3825541145) (lf 70926084202605) (lf 1116976278525575192)) (node (lf 981871590655615122) (lf 98530627489893313900199942) (lf 70926889492573) (lf 12013633548)) (node (lf 15302295720) (lf 6376087579) (lf 3244303) (lf 127552476479496)) (node (lf 97318524477583) (lf 1908841) (lf 3359091) (lf 6936669407425293664276))))) (node (node (node (node (node (lf 90117) (lf 8560081965106489327636) (lf 90117) (lf 90117)) (lf 12819226767) (lf 66528037642343) (lf 3408249)) (node (lf 97316511015049) (lf 12953526441) (lf 70926084186217) (lf 8486258964412544385052)) (node (lf 1946378261) (lf 126458200129735) (lf 139105067180221) (lf 98415820898318)) (node (lf 15503532199) (lf 16846119067) (lf 3227925) (lf 1062924286098636808))) (node (node (node (lf 4764852231) (lf 122056126218266) (lf 4764852231) (lf 4764852231)) (lf 97318524493969) (lf 108807456308923179341512744) (lf 774706006990356510)) (node (lf 83418980732527781374738436) (lf 106115557187757) (lf 1859795) (lf 8412616109902717845544)) (node (lf 33537050976269) (lf 876623) (lf 9445881521099733975230) (lf 13289021510)) (node (lf 15637749897) (lf 122610245099679) (lf 3359031) (lf 693631314603229196))) (node (node (node (lf 9740205152083657170948) (lf 127555966140476) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 11363716799950966136882) (lf 2056427) (lf 1117018061578109028)) (node (lf 10268893331) (lf 12819325103) (lf 991351) (lf 9150593972437638709312)) (node (lf 6375596055) (lf 15034024080) (lf 70926621089889) (lf 16577839214)) (node (lf 12685025453) (lf 128658297356515) (lf 3244363) (lf 1062926485121892364))) (node (node (node (lf 10470162573) (lf 15838576732) (lf 10470162573) (lf 10470162573)) (lf 1564839) (lf 110621361578709332567834702) (lf 774702706307989528)) (node (lf 84122707067016) (lf 1153027620096901296) (lf 17114833147) (lf 9298276029010826690656)) (node (lf 6510092319) (lf 1761367) (lf 3211529) (lf 96766150443016)) (node (lf 15906218125) (lf 2007269) (lf 3309929) (lf 8707754993589701623822)))) (node (node (node (node (lf 548871) (lf 9932865556) (lf 548871) (lf 548871)) (lf 131404458745999) (lf 66527500754985) (lf 3383707)) (node (lf 11879456909) (lf 1531963) (lf 13577380161132323242088) (lf 864776897878818844)) (node (lf 15944730714125) (lf 1646665) (lf 1153060609606910140) (lf 9932529684)) (node (lf 26940786663433) (lf 12839492374438441861148) (lf 3277083) (lf 8781695088973470040072))) (node (node (node (lf 13355786375) (lf 103365904662576) (lf 13355786375) (lf 13355786375)) (lf 797232803100295312) (lf 1925227) (lf 1116985076229275688)) (node (lf 117108257235091) (lf 139100906021021) (lf 8121131061) (lf 1008898683024703528)) (node (lf 86322065875085) (lf 1925339) (lf 70927023808625) (lf 1466460)) (node (lf 15772115119) (lf 1144037465621479582) (lf 3277117) (lf 846753701934104588))) (node (node (node (lf 900803498022609030) (lf 1062952873400959036) (lf 900803498022609030) (lf 900803498022609030)) (lf 12685058197) (lf 13429788193594314407980) (lf 1144050654458658936)) (node (lf 10671546515) (lf 17114325167) (lf 2040055) (lf 1135012667536048192)) (node (lf 52228882915343) (lf 14698586323) (lf 141304359002305) (lf 140754065293404)) (node (lf 1417357) (lf 15638241507) (lf 3408215) (lf 81373390077966))) (node (node (node (lf 9961593097067773902854) (lf 129757271130206) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 2023575) (lf 140203773452463) (lf 1008889886931681304)) (node (lf 85231410240267290920763402) (lf 15369674953) (lf 17114816747) (lf 1117018059967430756)) (node (lf 1297089471254331416) (lf 1108007568553951382) (lf 3195149) (lf 8560136001704948105224)) (node (lf 61027123601455) (lf 108203214755541699262988326) (lf 3309933) (lf 127552879132686)))) (node (node (node (node (lf 1196166) (lf 130851816718356) (lf 1196166) (lf 1196166)) (lf 35737416605737) (lf 62129454227497) (lf 702645114417414168)) (node (lf 1812111379) (lf 138001394393243) (lf 2007267) (lf 9150620974244193681436)) (node (lf 51129237069837) (lf 15638012103) (lf 70927023726687) (lf 16577151002)) (node (lf 10920940896786848227366) (lf 69825498701911) (lf 3277089) (lf 639588119074684940))) (node (node (node (lf 13355901063) (lf 127555160834096) (lf 13355901063) (lf 13355901063)) (lf 434227) (lf 16040960235) (lf 1144008873016803372)) (node (lf 117110136316053) (lf 9298023808194401697948) (lf 16712114405) (lf 1035920280788975656)) (node (lf 86321998758028) (lf 5302181903) (lf 70927023743041) (lf 15570108467)) (node (lf 15704998060) (lf 70925010329693) (lf 3162439) (lf 9445624755439914237964))) (node (node (node (lf 106507) (lf 129755660517446) (lf 106507) (lf 106507)) (lf 1515699) (lf 138554371817700) (lf 8264843990133075312664)) (node (lf 14429642887) (lf 8657575997) (lf 13872528070710259515448) (lf 1026930673720262728)) (node (lf 122606218043535) (lf 14698569875) (lf 1157564759124410560) (lf 9445363544462503018504)) (node (lf 15906218125) (lf 134706081112293) (lf 3277149) (lf 7305703364793423233038))) (node (node (node (lf 96216999387271) (lf 130857453863016) (lf 96216999387271) (lf 96216999387271)) (lf 8120639541) (lf 139654017630382) (lf 9150611964845915668504)) (node (lf 102814874558611) (lf 1867988) (lf 16846119099) (lf 12013600776)) (node (lf 15369412777) (lf 6241869907) (lf 3326221) (lf 9445624753240890982408)) (node (lf 12819243183) (lf 9076870068535266394278) (lf 3309935) (lf 1044913185855602702)))) (node (node (node (node (lf 1105927) (lf 8707655920994969059354) (lf 1105927) (lf 1105927)) (lf 11216124835161333678124) (lf 66528037642313) (lf 1035913685866692636)) (node (lf 14161191059) (lf 1548349) (lf 2023603) (lf 756691606333358110)) (node (lf 6241361941) (lf 1908937) (lf 141304358887615) (lf 12617932860)) (node (lf 12416589993) (lf 140202833862875) (lf 3309873) (lf 666609716838957068))) (node (node (node (lf 9740061028098481635332) (lf 1062946276331192368) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 1532083) (lf 16040943843) (lf 1144019868133081152)) (node (lf 954862087250813074) (lf 12953575611) (lf 16980549845) (lf 9150449846254446313516)) (node (lf 1302559) (lf 15101141137) (lf 70926889590849) (lf 15839158380)) (node (lf 59927477755949) (lf 17181712606) (lf 3342663) (lf 129751768203276))) (node (node (node (lf 1206980094170578948) (lf 8781650087062056714310) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 2023609) (lf 138554371768492) (lf 8264852997332330070040)) (node (lf 1677893641) (lf 869299194305118384) (lf 1121531563521933496) (lf 1117002666804641864)) (node (lf 4362330141) (lf 64327672045589) (lf 3162371) (lf 8707502788712033533960)) (node (lf 130304812916909) (lf 1908965) (lf 3318163) (lf 103363622961166))) (node (node (node (lf 95668115996815) (lf 140753461313646) (lf 95668115996815) (lf 95668115996815)) (lf 12953526453) (lf 62129856946225) (lf 1134990677303492632)) (node (lf 981886983952629915) (lf 98531217785703672605851654) (lf 70926889492541) (lf 16577036300)) (node (lf 15302295724) (lf 14967070931) (lf 3260687) (lf 129751499767816)) (node (lf 105015240155279) (lf 62129454243941) (lf 3391859) (lf 84672327663636))))) (node (node (node (node (node (lf 155653) (lf 846758099980615700) (lf 155653) (lf 155653)) (lf 16040583343) (lf 62129454243913) (lf 3187075)) (node (lf 9731956873) (lf 16711688377) (lf 62129722695729) (lf 756690506821730332)) (node (lf 1946378253) (lf 117661167575174) (lf 141304224653501) (lf 135799216242702)) (node (lf 15503581351) (lf 1126021967331868826) (lf 3277077) (lf 1071931485487595528))) (node (node (node (lf 9597689991) (lf 127553684439066) (lf 9597689991) (lf 9597689991)) (lf 106114751733905) (lf 128108608659657) (lf 86871083188254)) (node (lf 83418980840616371656237060) (lf 139101174472891) (lf 1859763) (lf 8486403086197690269736)) (node (lf 51129237020685) (lf 647179) (lf 9408965512754617893054) (lf 13288529990)) (node (lf 128105521225897) (lf 140202699612319) (lf 3408183) (lf 8559982881516640485388))) (node (node (node (lf 92918464454791) (lf 129754989428796) (lf 92918464454791) (lf 92918464454791)) (lf 11363716797751741530132) (lf 1941613) (lf 126453501788262)) (node (lf 10671562903) (lf 12819325087) (lf 1040503) (lf 9298167925027583557696)) (node (lf 4228112399) (lf 5839167571) (lf 70926621089857) (lf 17181892736)) (node (lf 11879686285) (lf 1876069) (lf 3260747) (lf 9445777877827245113356))) (node (node (node (lf 11543904397) (lf 15972810844) (lf 11543904397) (lf 11543904397)) (lf 1564823) (lf 110620845065368920025317422) (lf 8265006119719660945432)) (node (lf 101165338640532) (lf 581699) (lf 16980599019) (lf 9372063005305799114848)) (node (lf 4362313753) (lf 12618104422856248672278) (lf 3227913) (lf 7305757404690416893960)) (node (lf 130304812884109) (lf 1892455) (lf 3178861) (lf 8781541969884674048014)))) (node (node (node (node (lf 548883) (lf 122055723565076) (lf 548883) (lf 548883)) (lf 8781505959783715618958) (lf 57731273269289) (lf 3539327)) (node (lf 11879456905) (lf 12819341499) (lf 111830139851395718072385586) (lf 1008892085954936860)) (node (lf 33537051025429) (lf 57729259986953) (lf 1139548161054703804) (lf 9933086740)) (node (lf 57727112241161) (lf 12839492372788973043740) (lf 3326235) (lf 9445777875628221857800))) (node (node (node (lf 10134610055) (lf 108863462883376) (lf 10134610055) (lf 10134610055)) (lf 864788446912544912) (lf 7449976939) (lf 1035922481959714860)) (node (lf 117108525670547) (lf 139101174472861) (lf 8389566517) (lf 8486529186987256873000)) (node (lf 103914386186389) (lf 1917146) (lf 70927023808609) (lf 2023516)) (node (lf 12483674284) (lf 1144037465621446814) (lf 3309885) (lf 108861046964236))) (node (node (node (lf 900812294115631238) (lf 13288308806) (lf 900812294115631238) (lf 900812294115631238)) (lf 16443220149) (lf 13429788191944845590572) (lf 5829873772398985314328)) (node (lf 14429642899) (lf 17114325151) (lf 2089207) (lf 1144019866925006912)) (node (lf 87421577519247) (lf 14295916691) (lf 141304358969569) (lf 7305541231908302716936)) (node (lf 1941677) (lf 15906676963) (lf 3539287) (lf 666610816350584846))) (node (node (node (lf 9961593105863866925062) (lf 130856782774366) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 9076653869361316282518) (lf 139654017663206) (lf 9150593950447406153752)) (node (lf 85232590831888008332066826) (lf 15302557896) (lf 17114816731) (lf 1117019159479058534)) (node (lf 1297089473536049180) (lf 1108003719927611542) (lf 3244301) (lf 8781496930589865377800)) (node (lf 61026184060943) (lf 131407143526599) (lf 3342701) (lf 129751902421006)))) (node (node (node (node (lf 872488965) (lf 140747421515796) (lf 872488965) (lf 872488965)) (lf 62126769446957) (lf 66527500738633) (lf 83572548304920)) (node (lf 5570207763) (lf 12819325083) (lf 2007219) (lf 1116978477548830748)) (node (lf 51131384569883) (lf 13490512009) (lf 115457138711704186634747966) (lf 135800021549082)) (node (lf 11879653543) (lf 105784551419033653416149022) (lf 3375401) (lf 5682263784414951669772))) (node (node (node (lf 13356032135) (lf 129754184122416) (lf 13356032135) (lf 13356032135)) (lf 417827) (lf 15906726115) (lf 1008911879311720512)) (node (lf 117110136348821) (lf 4362592287) (lf 16712114389) (lf 9150620980841263448104)) (node (lf 103364630364308) (lf 7449862223) (lf 70927023611969) (lf 15570722920)) (node (lf 15704998062) (lf 6510338141) (lf 3211591) (lf 9395994636))) (node (node (node (lf 122891) (lf 130855172161606) (lf 122891) (lf 122891)) (lf 1564857) (lf 130307833233580) (lf 702645112269930520)) (node (lf 7895918115861830975622) (lf 8657575985) (lf 13872528070710259417144) (lf 9150611991234194735176)) (node (lf 855771350710796430) (lf 981902380739747986) (lf 1157564759124213952) (lf 6493893499862860808200)) (node (lf 12685025453) (lf 15906709733) (lf 3342685) (lf 96766553096206))) (node (node (node (lf 96217938927759) (lf 140753058660456) (lf 96217938927759) (lf 96217938927759)) (lf 4362543145) (lf 1144045712696983726) (lf 1035911484695953432)) (node (lf 120409073885339) (lf 1630279) (lf 2072701) (lf 16577003528)) (node (lf 12081004712) (lf 8255152219) (lf 3162383) (lf 9127559176)) (node (lf 11879702671) (lf 9076843046387410583718) (lf 3375473) (lf 1062927584633520142)))) (node (node (node (node (lf 1006706695) (lf 103364428267546) (lf 1006706695) (lf 1006706695)) (lf 11216124835161333678120) (lf 66528037642281) (lf 85771571560476)) (node (lf 14161240211) (lf 68723839311925) (lf 2056419) (lf 8265006123018195828766)) (node (lf 4093878285) (lf 1646729) (lf 140204578824415) (lf 16577429564)) (node (lf 11879653513) (lf 123710025195679) (lf 3326257) (lf 6936669403027247153164))) (node (node (node (lf 9740205143286557491204) (lf 108864268189756) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1466515) (lf 16846282987) (lf 1117015862554853472)) (node (lf 954862087519248530) (lf 12953575599) (lf 16443547861) (lf 1135001672419770412)) (node (lf 2080595983) (lf 1835208) (lf 70926889525345) (lf 16577822828)) (node (lf 59926672416781) (lf 6913040483) (lf 3375433) (lf 130851279847436))) (node (node (node (lf 1206988890263601156) (lf 9445795924111591833670) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1564851) (lf 1957999) (lf 8264898033328603856920)) (node (lf 3825410069) (lf 1153027620231151800) (lf 1153058410315186360) (lf 1117015860944175200)) (node (lf 6509813789) (lf 14295916693) (lf 3318163) (lf 81372987424776)) (node (lf 130304007577741) (lf 16443613413) (lf 3342687) (lf 846754801445732366))) (node (node (lf 95668115988614) (lf 12416622761) (lf 70926084202601) (lf 7084261378811794538524)) (node (lf 981886983818403986) (lf 98531217821735768159698950) (lf 70926889361469) (lf 135799082024972)) (node (lf 6912548903) (lf 16846151899) (lf 3293455) (lf 130851011411976)) (node (lf 131403519221903) (lf 66527500755045) (lf 3539315) (lf 693635712649740308))))) (node (node (node (node (node (lf 548869) (lf 108861583835156) (lf 548869) (lf 548869)) (lf 16040452239) (lf 62129454243881) (lf 3219847)) (node (lf 11879456911) (lf 12416524441) (lf 70926084186161) (lf 9150341751067296202780)) (node (lf 4093878299) (lf 126457260597382) (lf 1153060609606975724) (lf 999897533097164814)) (node (lf 15503515783) (lf 53332555817045) (lf 3162395) (lf 8707863076682223829000))) (node (node (node (lf 10134560903) (lf 129752707727386) (lf 10134560903) (lf 10134560903)) (lf 7084346957107568115856) (lf 128108608659625) (lf 1026913083681701928)) (node (lf 86321931657363) (lf 103916399665309) (lf 1728691) (lf 900812291967615016)) (node (lf 51131384569877) (lf 876635) (lf 2105473) (lf 16577511494)) (node (lf 8560118009301034123400) (lf 1144037465621479638) (lf 3473719) (lf 96766418878476))) (node (node (node (lf 110512261177481) (lf 130854501072956) (lf 110512261177481) (lf 110512261177481)) (lf 12685090997) (lf 13429788193594314408036) (lf 1117019161089736806)) (node (lf 10268893319) (lf 17114325179) (lf 974951) (lf 9371954901322555981888)) (node (lf 6375596047) (lf 6107619411) (lf 70926620958785) (lf 135805256138844)) (node (lf 15906250925) (lf 1603345245998456930) (lf 3293515) (lf 6493920524759159963662))) (node (node (node (lf 11544002701) (lf 17180917852) (lf 11544002701) (lf 11544002701)) (lf 1368215) (lf 110621361578709332567638062) (lf 864774698855563288)) (node (lf 101165338640520) (lf 680003) (lf 16980599003) (lf 1035953266137808996)) (node (lf 6510092317) (lf 122609976631495) (lf 3293449) (lf 103363220307976)) (node (lf 1433647) (lf 61029942616135) (lf 3195245) (lf 9530212366)))) (node (node (node (node (lf 77978150488493595035746308) (lf 127553281785876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1450033) (lf 66528037642341) (lf 123154966773827)) (node (lf 792713258540826760) (lf 12685107355) (lf 2023669) (lf 8486529180390187106332)) (node (lf 51129237069845) (lf 180326886875144) (lf 1153060609204256956) (lf 16577101844)) (node (lf 31339370061833) (lf 12839492374438441811996) (lf 3178785) (lf 9445804897225986129928))) (node (node (node (lf 11208351879) (lf 11811913776) (lf 11208351879) (lf 11208351879)) (lf 864788446912512144) (lf 7449960547) (lf 1116987275252531244)) (node (lf 117110136283283) (lf 139100905971869) (lf 7852433461) (lf 1026913081534218280)) (node (lf 103914386186381) (lf 6375989319) (lf 70927023808577) (lf 14899634270)) (node (lf 15704899756) (lf 1144036915530088606) (lf 3350935) (lf 891789698207891468))) (node (node (node (lf 900812294652502150) (lf 122059079008326) (lf 900812294652502150) (lf 900812294652502150)) (lf 9002857885867424759956) (lf 13429788193594314358828) (lf 6346382606463792283672)) (node (lf 10671546503) (lf 1581121) (lf 2023655) (lf 9298276011418640646208)) (node (lf 105014032031887) (lf 14698602707) (lf 141304358969537) (lf 76974940848136)) (node (lf 12684992653) (lf 15906676963) (lf 3178845) (lf 84671925010446))) (node (node (node (lf 9961593105864873598986) (lf 140752387571806) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 4362543157) (lf 131407344877742) (lf 8486529178191163850776)) (node (lf 85232590957989897477251082) (lf 1736904) (lf 17114816699) (lf 1135043453861691504)) (node (lf 1297089473536032792) (lf 1794139) (lf 3260685) (lf 108860778528776)) (node (lf 61026049777679) (lf 131407143297191) (lf 3211631) (lf 130851414065166)))) (node (node (node (node (lf 1409359877) (lf 96767358402586) (lf 1409359877) (lf 1409359877)) (lf 62126769446953) (lf 66527500738601) (lf 711654512695427100)) (node (lf 10134659219) (lf 16845856923) (lf 2056439) (lf 1144000075715706908)) (node (lf 1946329101) (lf 15638012103) (lf 141304358985967) (lf 12013928496)) (node (lf 11342766217) (lf 105785658228184424664121374) (lf 3178801) (lf 6936642381429482881036))) (node (node (node (lf 7305658333200028598407) (lf 130853695766576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 417811) (lf 16846266603) (lf 105562780860480)) (node (lf 810733705035423890) (lf 4228243487) (lf 16712114357) (lf 1116985074618597416)) (node (lf 103364630364300) (lf 6375989263) (lf 70926889590897) (lf 15570231400)) (node (lf 1417261) (lf 8657838173) (lf 3227975) (lf 122055186694156))) (node (node (node (lf 221195) (lf 140750776959046) (lf 221195) (lf 221195)) (lf 1515687) (lf 138554371817644) (lf 9150287705672744402968)) (node (lf 1253401) (lf 141300197744817) (lf 1153058410315284712) (lf 1035937872975020104)) (node (lf 999903581552459926) (lf 1744981) (lf 1157564758855778496) (lf 6936615357632695353352)) (node (lf 15906250925) (lf 15906709733) (lf 3162463) (lf 792711605917188110))) (node (node (node (lf 86871083442310) (lf 130857722298476) (lf 86871083442310) (lf 86871083442310)) (lf 4362543129) (lf 62129856946281) (lf 9150620972045170425880)) (node (lf 120409073901723) (lf 98531217821735768226848834) (lf 68727732019293) (lf 1112492471449255948)) (node (lf 15302230184) (lf 6241869851) (lf 3211535) (lf 122054918258696)) (node (lf 16040468655) (lf 9076870068535266164902) (lf 3482023) (lf 9445777878926756741134)))) (node (node (node (node (lf 4764803079) (lf 108861986488346) (lf 4764803079) (lf 4764803079)) (lf 11216124835161333661736) (lf 62129453998121) (lf 1116978479159509020)) (node (lf 7748434236364146507923) (lf 95509714830349899919622172) (lf 2056403) (lf 1008893185466564638)) (node (lf 6241361933) (lf 15638012041) (lf 9445881521099734106334) (lf 135802303250492)) (node (lf 15637815465) (lf 140202833862815) (lf 3375413) (lf 7305604284502109274124))) (node (node (node (lf 9740205152082650513412) (lf 12617220156) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1482805) (lf 1958123) (lf 1144037460319125600)) (node (lf 2080579607) (lf 12953575583) (lf 16443547829) (lf 1008905280094470196)) (node (lf 6375596059) (lf 1638544) (lf 70926889525313) (lf 15973376110)) (node (lf 59927477723149) (lf 15504023779) (lf 3162443) (lf 140746884644876))) (node (node (node (lf 1206988891270258698) (lf 14898937948) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1466535) (lf 61030076833839) (lf 756688307798474776)) (node (lf 84122774184073) (lf 1153027620231151792) (lf 8523849851) (lf 1135030259722092640)) (node (lf 4362330137) (lf 16443416725) (lf 3383707) (lf 8707529810309797806088)) (node (lf 12684992653) (lf 16443613413) (lf 3375461) (lf 108861181181966))) (node (node (lf 97316511015053) (lf 12416622745) (lf 62129856913457) (lf 8264852999531353325596)) (node (lf 981886983952621714) (lf 127008023060679) (lf 68727329366109) (lf 12013649934)) (node (lf 11745435815) (lf 14967070875) (lf 3326223) (lf 140746616209416)) (node (lf 11745419407) (lf 57731273498697) (lf 3252619) (lf 96766955749396))))))
set_option maxRecDepth 524288 in
private def p16058 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x221c1bb80ed001a169247dc3e705f523d617d846507b216e246ec01500b514561bc851491b306640fa822e8c7300740354609837a23f2303c01d00d91816018807c8bff07b444645fd801201aa233c42d03da119a2fdc03100ed176e00e8569111201b22ebc02b002509e600a82788b8f125c31c45af80ae23d228ac01911b1134e02b88dc87d7131c1f5436589920d921a2c4c90689130e26184d289ab130c26a44c5898a145217ec2e505f903c602b80f081d7015c07540ef80ae03ba17bc2e505ed0bee17282fa81db015c076406f80aa01ba121c23304850916119824480d7015403542f985ca0be202dc05300b5017e029805e80c3014c030458d8b5e16322bfc5af0afd16fe30385be8b8b18242fd45ad8bb616b22dbc5ff0b6d169630285a4801f181400745c38c0a175a246c5fd09190ca62e283288b83170c19445bf8b820ca22d3c5c7065116962df832884a3169c128455b8b4a0942007c55b001d2236199805511191e8e26787a291bf0d4446f48d1899e234245bc4cb116d22ee26588ba9173133c45c48bd899e22f228fc4cd0a3d149626685248a43133429044db8996136a26bc4cb09ad027e11e809e849f08e412743f5899e0fd21f8c4cf07e121f6267887c87e7133c1f943f7899e0fda0d2c4d103490da6268836886d713441b5449b893623ea463c1cd0b0910a621488c692df00c444b48d980a6042c04988d900c1180e0e081ae8be707040bb44bf82ea12fc30141f983f209b21ecc5db0be50f2e1e583d9095100a627481b2804f009c014826c84f323dc01e8279032523c621f88f092db14041c5496b803e23da449c251091a224c2d24969805e082403c496786960e122d8c14d04d916a612885b10b511626303858892cb072c48242db85060b6a4b1c441036917e60b785d18bf217424b0c07508e1255e1bf815112ad257e2b1856b8c0e15aa31bc2d50c6d257600a893892b70b54424495988e206d4440c23b1101255e07c8955802201da4a9c4ed0a452546280844a929f00540c8805d1162087a4a6c20304d9146e0128048858b146c1058470853308ec1628298919f233c488494b89fa218a31dc2c9058a240231cc49d087a0fd423a46358c7618d4296863892930edc1c5494784760a621b6c4d106d9161e2c380a30c0a16024a2c2d10435250e22184a89283072c0d9493f887e06c22cec5af0b3924f61a484a89277068407080489273064444d45fb8bf6123249bc07d002203fa49ac1b7120924ce49684a880870314143404180860004020493186360cf2132c26505b524be2b7859302dd160e2ff8582925b11041964929888624a2495c025010a01da494c4410951249e2c386050b1d2496103890a91af134446b4923887a10ec254492185a205b248fc179049209b248ec37d087a0cb207dc37f01f5246e28c8470923310fc46dc1cb035d0c961d9838a86430c9419088da922f020448ac1cb00c9244e1dc83408be3009404280788b5717c42d545738b5e15ca488c2071201243e0e580668b2717c42c9490d8c0e1742485c43f08e1242621f832c920f072c0ba4905840e10fc0d7490382420e2a480c43f036923fe1bf80f891fb005402e43a789a213341d348fb84be12941f948f983fa01e247bc015007d23d608288e5012623622c5c5f10b1523ce0e4817691e307dc0d748ef91d20172476c501037e04a4225888300bd23ae11e801291d3220c22548b5802a064445a48e7840e01e22cdc5db0b3523960298019022e016a143c04d00960a1c07245eb8bb617aa471c28701cd238619583a891bf03341b548cf899a0b1c4674523899a148a2bac5750c0a15822e4c5c9065115962ff856489bb132c26e45e78c0e179a26cc4cb09b1206608f881891bb0de40a580ec91b7024c07648d981da221c2b448d786920db246ac5b70bfe15e23d1c18307e9182e1e484a88b2b0b2c2374193832609443058594824f049c3d148d3899a138c28f4603847209ec12745a18b42180a3fcc56b0bf3181c2c845f78ff2044c40245e18bee17822afc55f0bf21232468c3bf07e9168630485a0919f13bc291418d84e208cc0c6859f0489168e2af85a304a1225644a8344919b138c25448cb8476133427784a88b0b10e40d7450f8be21612285c50f0922142a464c4d101920d241b548c7899612cc45d48c589962312171c4bb0a1903a6248849f06c1038e074825901c50b7e171825505bd231614484b509b5230e36386e10a8a1b922f1c09901f10b6614381a6816302c403142d785b20b5c136455d8aba178a460c1e300c922fe28c83b908e20cac1d348bd83060fda45dc28909b522e60c283bf07e522de25984d6916b0174459c219116315ac303859891370c3444d48af8ade174e2f885d2915b0d2c25448ab88720cb2454c4330659229e2198454914b008c451c1ed00d922861bf832c913f1404226405d80a6017244ec08b1131226e00f803e89b312c426c406d80aa01b244cc1c500c9225e0fa8078912b12342e588938c1217ea2d9c6050b65224623d84488b3f09442cf860b8c16168a447c0db02d52236011806c911715a4444c6050ae9221e3028586910b16243038576910717ac2ed8570868b0d141b240a7814e004a440c2c709de0a6243fc87f0dda104c35a487f87f6100435b487d83060fca0d2c0c906d506660d2819904d9) (q (ReplayFast.packedGroup 6 0x2a2e2378473059a10f41cf852295130c342e041dd81160772543c31b07aa0bc24c7c0f7131d0da61a4836893c70dc44f14a85861a23ea541c42d08ee11224a3c31d067d171e2e38946945b00d4009498b83ee28b226cc28509b1130e25584c291bb262c46e49df828e208a25bc015003a277c01f4281896e0a0426d49bb866626ea540c5ab0add29fe082811f10410c0608281170ff5038609e813f0fd1033e08787a0809b034c18088d680870b24025804d019e010c070817f04d929f604480649163087c458805e94f7061410648d591aa23ea10dc57f0bb901be0378a0b043529e608f805e81d704f4082806f0aee15ac2c4805b000a03aa53bc247034205d210cc21904ea086a273c12d09cd29d6125817494e700c40094a71930207b4537ca0b043129b60ef8066911f046c4474475887e11d214ac3af052a03fa535c02b009929a601188fa94cf07f426f407f838a01fa0a0c021028201aa50aca1500790c1e18c802b060d0fc61df83f09323007c186889b132223ea532c8b300bd298e0cb817494c322bc02f4a5f83c210e451743eb8a0210b447443bd82fa0ef41f54145828a18e2519c333146526ee01188890b6626ec036407f80fe019252ec085004a010c49540ed86ee04240764a5b82420ed41b8896c94b3073c0324a57823a018252ac31105d928ce2d98889004628cc035836314890bee00f82fa94a706f402e4a5181a20daa527c3d708b50a1e18882ee8193012c18280c9050d293608f899b8716266c2ea4a4b87720cf251eca3d00c1292625d83608db3047c1a2ca3d00bd03060608344898709cc26146a982a203fa17cc33105f11a9601883048b4303241b642458b420912055c0ab0025106e20d86a908061a9235ac1c9035d030e06380c300250816100820504d91a8e0e681b2883f0334009441188221a8a20dc41d080e1b62202c4050836107c35a488586561b5626784cd08d91b4e00e803e89a70cac0d9403380660c1a20ac261006e23aa0a5c14b110a134a208c4150da6107c20886b08da7105435b84190dd5105620d8421082a1aba351c6a30daa1b4c20b86da8dab104c20e86d48d471a9c354840f0d45262e00e898b0ad1291e0de847b0895291609d83a8948717f40764a4182260ddc0764a3f824a22ec51ec8af071128ee01182fa93d7040c4f54a39820a06f402f4a37865603dc0da4295852a0a5c29040cf819e03140254a358a260e5a474c8e900c128ce01182f8946310e40d94a2f851e06ca45dc019024a016a2c0c01f05f10c8606d81030126028c2c08889110e0c82273c099051e03f2272c4e509ce0cb22abc5570aaa12c445d4a2d887e180a515c2bb128d137e0188078898b137c2624a2989d2251c16188c6944f10cc22b4a2589c6148a192c3710649170617285c094470f9c211855d0b7128860db8060943f0cac22a4a1d805a0b5a4e3c017138d25e61af897894370dfc09585e29433005450bc11f00b528564c58560886b116c22a84e50869284e09e806a8b8323ec21685c09423172c1b249af803e00544d74a0f86ee16fa506c01900b9282e444859692e70efc18345d9866e051c03745a792e6169a1cac5d90729282606b80ba940f054c03b49ef86fa27ba502c37d06f627da501c023066601aa2e0c5b70b8128060f6806e91470ce445149ff89f20edc1c749fd8146002401e49fb81262772163c4ef058e14824e8c147076a27424fcc383070227de1e683dd095127d600f8017061a23ec4c889c693e7174c19449f1933a273c2bf85d493df110c19649ed87b215f2190c01d064127ae00b801d138e158c2b0858911120c82021c043009527a609e863893cf0f6c0bc4891885a2242041c025010527962b588e493c70cd42d241f980ee07e403c494d83fe25320fcc2c903f127861a8836c933b0ed44ce40838106225a4efc5630ad623721aac09b06ce0d524eec13f06f203b24d7c117135e271a4edc02d005e09b24ecc3830702275e4ba82f291f70cc447d45b1829e16c24eac9bd065926261bb813d131203b24e9c923114127464e7816b0af7164c2bd49cf866e273a190c13d064201aa4e7c14700d527360118333027a04144e5c06b1116016a4e4c4331141271e06d803c938b0bec46a806a938710fc45049c1835e06cc0bf82c3041926fe0e980668a1f143c2b7414b866e052c03742f786620f9c17b49bd886e10d621a84a8849f05d40bb83df049d26ee17d81e707ca11ba2ecc5bf0bb126e61f082f0936f0bec46a888c936b07340bb49b383ce10e40e381ae88a3114419649b1870212a24d5c9ab12b926be4af805a935b075c22a49ab92be23f24d4c1cd08a902d60e680b4934f222c44649a584fa130412741dd83ba01924d1c3e105e5182e1e9860a934311fc45a45e1877e0fca128c5e104a1267e1a4836a93030ce44c0499783ea231a05ac3e105e610e44cb817b02ee09f405a499d86e20e224cdc57300b526661618946932f0f7422c84bb05e502d605a824e932b16d42b5805a932712ec28449918b6615824c7c4f30531263613680cb8196033c009498b911201aa4c4c58b0af601aa4c3c189045d261627684a8930713e4243844a93030074451497f8822104c01f497d88ea0eb41f2836305f925ee0fa807a92f30d7425443ed87da0f0a4bbc327071525d61e883e3095125ce1ec846492e3) (ReplayFast.packedGroup 6 0xd52066c0cd13c127f600b89fc8b830cc42e04b3589d60cb2599c35d07952cc61ab89f0965f12f41b049b780461464238846d03ce0f944db4b2d866e015444485a50016273a567c2e5159d2cae0898339027a25c42b48a17000200144c44a1d91f225a450e4aa581122a92594c1cb14f9291e2168a468927128c2498360964f10fc103832d00f6263c4804a0186722802592c08700f1267e1818033133d2c8e2808848964307240d94b1f88ee0f9c216833108c92b2e16181b2834b128c0d24a6f94de01b24e8c11b13a127964f2857693e3267408f89f10baa0004559c573142d03f61c180fc81f72acc07d49839112228a4bbc0350bc20bc213cc5691112260413c479d885a11ec565406f88f601ba372c1bd14f215c42b785eb0ba6260c19389dc8da3220c53c46c7874a11c2299c01500c114c602f85710ade17ac2e98977089914ae1f08aa2818f031c29586c30a661b92295c5310a921b42063c5450a8614ac36340c5818a031c03b410f8f561e5c087879c8c7f18f431f4b1d9316211a58dc079059201da58cc39b06592c5e089805a95bb0edc56e4b1586a2033404f49e784762c220cfc19f13cd0f5e12f825316262c541eb81a6962b08e40f1817a962708e40f1817494e708f45394b1187aa0c4c17844df89be1c8a587c23b12212c360db866496170744332c23b146109760e5815d84be097411d81ad036610fc106415982ba05840ac868882bb19940ae86509417282c4a24b09838206b2573c23b15cd2c1e11d81c714612c160e08b0493cf08e44f34b05833a2bb22ebc23d0bad25561bf89549607039c05b4293820a1d8207ec099052603f2580c47711d9278e4f1856891df06fc4774343837e0d0a57fc3c107e522f645e83f102ed2af655e85b895fb0d5c1774afb82a201ea57cc46309ea14442a84aeb86fe05441d44a85803e2a120e1c1c315d5145609f851495ef0d8c2c04af586fe054407c4a8986ee04244a447fd803e0cc4544447989f211e2316c28f02710e4e1c984628bef0f9c31641118bee044409487fc957b0f6423149c7838606ba36dc11f023a1f7236bc4050db61b5c20586a6897f00744e3419b833a12fc55e41958336065413645fd827a17f4076484b823a047c4254af380560c6418240298052266227ec1c708ad0c9627e832494130cdc5044af1827a03b2577c37f09cd178e1608470825b04b42f14aed847205d2535c31914d51da608e811f0ed12bae14781ac923f16c4016891e95d30b5c1174ad784722b5a573c1f71201242e0fa8abe91e307dc4854299853223c231ec5110c6a14bc29a863c853307f44808925038613bc14c434389f60d0a572c1f50c052b8e23b887495c3070c4784abd833a17ca50ac4f9107d11e62168479088d282600e8a14868711e45044279867200742b4856d11121594035806d04f200f218fc31f06850fae09483ea84f302fc15b81ef04f1277608f894989f225220b5c9dd027e05aa4b1c24b1579010e01280850be2010c4954729955e1ca24a1c1b512c6250a54bc3b5152d2ab61978aac95bf06444c84add85aa05ba56dc18507ed277608289dc916722cc5294ad9888606ba56bc27b04d92b5621685a6889f06ec280844e95a722044804ad1885a278a2fcc3b514b604842fc4acf885a0cc42d245bf885a0cc42df43ef87de0c22504c42d0895156e0e5817681b303642ad42478392091c0bd416b82d602445044475899a133c10384748b6308e40bc4197800a03b20a9c1a1032e09b207ec12d01f9037e03a81530b62037a4a2c1bb128925360098097129929d60e48a74820f04fc083493b8392241206fc0df02ad054e012815300ea2b3a2d8c02500ea24ec2d84a578392295a567c93b04d9041e0838920959b14644924acb837625424aac15112aa03fa564c98f03692b0e1bb8ac2958f079c26f4ac5839e113a561c10907112b062e78a5a957f0a3c0e481ac8b0f036c4fd81030126161a0e7cabf043d04be0e7812f00cd2afe2f38598957b026409680b6872b0dc41da8394955b015c556451b86fe146a55dc8df0bad2ae609083b514b617444904ab7823a05b215fc02511d508b60fd807b057e08b255ac1170bed2ace09c851b026d281e0168a0695630cac22b41f9805e07e2557c4cf09a200c418449ad887226b24cec11f133916061988580955b0de42d240bd813204b412580bc9557021455249b1870626c24ccc1b3133206ba154c17b0552116252bc24b02f5146e04c80fe81bf037c28d43eb837e0faa4c4c109131125c602b897088cf11ec23348ed80a623b220dc01514ad0c8600b8320880b101420d441584be1052554c08d128d28ee1998a3a877b10041de4a2f839228ba514c08914b10aa61548a288d4710e43514aa788820f0a46fc4d111bd0936254824d02f5068e0e681a2954b0c7c19f4a35811a0cfa230c461072d134e273828f0386134a1d9c3b3146916562ca846c884f0efc213887c95470c741784aa1890a11220f9c1c3051a07cc0d64a9f876a0dc451f48d58baa15cc45d48a580460ccc46a88a48347068c1eb817681930224015831901912a7604480629537257c02040a98152004a54cc01d139d2a5e1b8838a952b021c4b749fb820627ea549c311067d12d625a84d6937726ec2b04a9186360f6c1784a8f802a25744af8a52951b0b941b8832f0b49))) (q (q (ReplayFast.packedGroup 6 0x1922088c41111a204423c0c10510310e961d2895286070c44182897706051bb618689ae807f005401f4265823e1bb212cc25904c9130e06d8810844b011c11281a689571e243b585010f010916255824484e7096413381a6848b09cc12284c28f2b0b0c351472f863a2662123c1e1048d0aa60e682a8869f0c74177422b869e08aa0aecae702b905ae082816a84f3005413c4723866626da38fc02f123d16fe17285be8bc70af42f141f9850a07e238dc13b13951bb60a389ca8dd7106c4af896a8a3f064428f46e980c222bc1c646e786f60bc459782ee8b8f07dc2e3457b8af62482343c8a106d50466343811d024204643cd4185830a234423646df865e0bea36bc3e71329102646a838c87e30fd40c283f0800311ec0de840903da000445943df87be239235bc33111e91ace0e48a768d5f0684028827f02e91a1e40286870f551aa641987eb01061de2349c06b10551a464ed807c830b11b40c284708d1f0f8422a4687823604843cb468193de24ca10dc21b072d0f6e1ed8a568c8f0b4408e88b08b8f10fc48089c71102171a2f9c1d108ad141e1af85068a771b7436f853b0d8116ee1f38abd1509140e26884cf06051106529888b11450e8e50288a885bb04c453642bb864e111a13dc1ff0b09091e21c8a2f055108b61318255034d08ae1d18a50833710cc25840f986161262035c06b15521d9a035c71d0e3601ac3ed80871316211c086884301f216e41ec8a93107a066c4228b1f03ce08a60e0822c83371c7438d83ce821b0c6c24c406b80d62c7207cc843150a2a4c41e406b913a1ea419c8a911086066c3b3801500d60c4441e899107ce2a140c485b50b7216ec2f383d90afe181c0f385f30382231c5848229078a08ac0ba884504f60aec19d828108ee1b9c16e406b913a1ea4548819b0ece0054421833908ba1c7438d82f105de191c2b4805b00d615e42db8a85107a091c281897513de267a035c101003a01ac303813b03ce11041a5835d069a03e40864647913a1ea4548819b0ece210c19c871d0e3622242d98607150a079c41e8247088117ce5518767002a0bc42f983110312264441e4231837a22442f285ed111215cc451800114a5066e323819d011a07040cd82308c8f1c7438d831d15460bbc41f835706ba27c442089ef12e900a601484568a9f04ac4df444382fe153c0d342479522110a0c0ca9111e6091c1798aa3069a06040d3424d92ea0932221c311050e0d241a5834d060624241968a2d15fd025e53a809702a50a46221829116411786012801287a70dec196424387a6090c22b42a988721a8c1f082a88bb70c444dc459f88fe064453845759636055a2a7c2550419147e00e86d30aea228a072c0c301c9143e23883c107e9140e45c85e108820d34516403f803e26ec01f441f86360bc215ac5011335090e28184a8845b01e4016822b045a0652119c233056a167c121429d85922632121c4ad053a090a069c0d3083d137e28f88d308ad02e605c80bb049604da252c0850681126e27a899a8117022c1a04495885a0ce42e441c5960a1c5a0cfc717160a1c5c0e2819f0e69088e11d823d06fe1aa20e2c717038a0fe41118ae70935088e24a825307f2136c20a8a930622044411189e6838b1c5c28781c503fa021c26f41c583fa12941fc825f05ea0fd4237842b08e6071402986f30e56021c1a08a1900f60e7c2b48a8d0e5d143e38b81c5010e2a4c39186f3002a125412983f909b6126c39f83e71322191c20e86448933021c19f41c58df208ec11c81c5113206b4234c223120d0c864f58469064110862ed88fc881b005456f440b91fa220c448440983da0ce453744058046260a15bc31105e10576587815c817f0adc05f85a288030f744ea43ef8582148a0fcc2c10a9e0b82067c301019d049e24c8360814b0064052412384d207e208ac5390c3d033e3cc80cf0f69029609288bb0a1e0292087c10f08021a42087c10f0d020ff4341410f8816105c3474035806a0fba086c10d156a0434087411182221b5c202840908421aca088c6d7080a1bb420686b6821b04440868795022a1e6a086c10d024d0446091811088031a4c20086868d5b1ab443f86eb0d5e1ba237bc02f00f114c60df85010a61148629086fd02421bda290c11f023a1c7a0c0c181002511a61858afc85970cac1d788e108d20b2c1dc8520948b2acc2ea4a09877224c2274c05511121694035836f1489135e0a38a0887bf222c4e743cf88720734351845508ae0f7c1e7802909d212a41c0832c8963135c45b84b108a52be60438340925f286408f892e93bf051c500493f83ee24fa28fc4eb0a3d180e0bf820c8883180c0e08ad9088225d44eb84a9098205ea4ccc3110edd1b9e2168af9088d038607089df0f9d1ac627989988947128c24e83848d5f101c35846ad8d5a1b9c35783fd0d651b9e20b840b0dcd1ab620e8403081e1ab2033c13100cd275650289d4967704ac4874b3983c610d61f089a306ba0d7c21a4995802a265451d4b37863a2a8c17784bd140a0d744ea4ac188e211b40c283f4955b27dc1784a1586e22b3c560494b88722662105c20b00f907961c183810795019e0f2806684fb08e413e826c9287250c50a8844928713ec4a54297852e250a18ac3150056013a402c11f022e20124f0c2e51559161e00b858688cf0ce4233435586f6) (ReplayFast.packedGroup 6 0xf4c200471f8f2e15dc50942c395221c7c019420d8872073435188c713820b0c10641a5863200ac579830714d6069402544a1887227bc45084a0848710e40e68665079e0f4c12148a3957e20aa305cb070c1512860e6894a85332c3c14c445589420a5a091c2570245090e121845481bf0afc06f40af869a02ba447c0d511f907560ea82f2865311dc194451f802a147a40cc4b5116e0bca0bbc177134a05ea3cac42d08ee06fc4a8471f95220c44181828705e20d9c59746f186aa27bc4eb892d12f1182e4d6843913de0f4c30546e3863628d2323c0d30c8d0f761ee835f05e50c4e18982ef05e227bc59946cf837e0182366c77b0d621dba362c30d11491b0e55d8af287e70c6c133c08f067d00ce18882f106060a1c1e8834906d6099c1f980328d6307b42ff89ed163d06960d2887c844f07041134697913a20ba15bc2b706060a1c010c493004112ee25d8a748d2b02a40ba4691854e127c0ba468f827a272a345c1ff0d660a72023c1cb00ca011c17843c993de0f22231c4bd0d010dee1d583ad06f60df4231424f81b6204a106c20d049d192e0bf86908b23073435188c7136a164413d82c304f918c610b816c8b8f18ec2e3422795b22c2451582268493231c2c882491299162e16f82d30ccd08664f783550431118e46b89d68433275c4ba835f043225e2221c8c707c20734221817686530b941bb8053085a0ca42c585bf0bde16d41f385c105ee118c00483630a2223d20cbc56b0b12065c50b45af827a16ba27ec43909f913c627886308c8f0d741b5435586ba0d52321c1c708721a3a31fc8891366181a31ec9970f7518d606d880688cf06fc233463386e22cb2273ca2f0656139a318c4f3065918be23d879d03da16762f6859d128915ee09083b50af5189e23d881881f70dfc07d457b828e15ec4ef462191da0c9c2334603837206f442245f9837a000402e4035806a237c51640018ae200042b4453b918e1e5453d43058a760c1217fc2ff08d91436172850c84070ccc10145bb924e223a226c97f089915d606d87fe87b311dc1f540018b360f6444480008a9306f4506414b890a087a081c1030295143628685fe8a6b0cdc247c0150ae9049e2478126841b095c10644678252298411a424581b60912232c14715710fb621689e2877b0dc408f83b506890ae616885f884a3005452640b38166039210cc92307d905f621f8958804303a41e44001837a11ec21681ed067208c400088a308ce17fc500821908ca05f41de802105720942297c281118a05e2296c48511d914362bf849489a3143417183e305e513361ee845289830ce44f4445789ea115a063c0c70a5e13042a385350de1130629780c70d9a14b4364423d8d2a08f434544578872073422b44bb918e127e3ca8602820f0ddc083411187f2044223ac3310b750a6623a8298852f127c14b4427847615221f8c32b0d610fbe26684ba8793134421342c986560fba112c2830449048e12f8122816b091c05a42438792090a06fc2c901bd0efe1df83f0892f06e4323423384de08ca14bc497052d125602a84948247099c091426984b609a40d340af82f202bc26045298c5e18c429486328a9313cc1a984a88a6f14f429b453f8c6a18f431f85470c95045608a862084ff068413f80488a772c5400945378a861524367441d8a76107437185450d89107629f853d0a6e1b0a166c2cd082d10463138411083a104c3214591839a05ea25dc4bb119914be06388c30dba14bc360458f81b600744e84575803a099226dc57500ed041e084813d066e0ed408385910b1e16244448a4289670b4455b43d78966136a130c377022628f211ec52f0d2d01164608b1307ae01144754239847a08e4130825316050b16162871e92430b541db816c923f10cc1f089a891a308fc150451d8a3a145c1dd48b983c60812315c9f9065918a603f87ba8c4f18a4313840f0c55027e1a9809e825704ac45c459584a6097c0d38aec851b098c4688594840b0f8445341d5954e25e204bc20f033e0754125809707a205ea06ac1bf037a20aa061c9a711c9025e07e89790179009e125843f03922c8435986b514c60a34102829d004e025c06180d301a922b621b88ac920720940e188428993132417e48f9838604e247aca4102760eb2479c56b142e20ba260c4c106c1238631680fe91ab15a445d432582520c92469c4331235080e01188890b6601b41018a0281e703cc00944d781b6005c26b48c988760f0a45cc909087e0fba157c2af02f522ce0e9802891630dbc19648ad86fa0cb244cc43f145d22161bf88aa8577140415d88409103036c3cc480581b61f2a169c80510720b4c415444b864e112a43fc90913de22b2420c50112050e9e44283a6903317fc0f68a0a900b0b444ad479b84b22b5a3cbc057141d080e09d81e712f906c61468203036107860f08a4e8e47061c1fa4047808e156a277c43f0e450fbe35881b2853307f403d88f90c7610fc0da802d033223c414c822f09de054450e83ee8f132b845934029887200a2324c881127d152e47889c3110108de160854b144908d6094896c801f08d411b800e8c8320bc0adc89d0f6905660ac816302be056c3294427897a24f218acaf3060e2a8c1a7842711920c522d7c3770b5d148e0118333131200144e64187830e004a20bc953166a148a208c641082e)) (q (ReplayFast.packedGroup 6 0x222444688850419126e1ff83bf003220dc416882f049a0ce40118265110a20c21ffc3bf00320ffc41b8835105a20bc12683390046285c2b885690bd6222403681e709362a44419449b8f2a228a1ffc3bf0032134401184c90882126c00c8023099211041ef886d11420dfc21583fe89a3215439287210bf2214a1ffc11700320ccc01184c9088206f42a489cb10ca15c42b4813b0dca17ac2d9887b077228241d48a3310e60d8c1ff8aa0899321dc43185ff1116285a1dfc01901ea0efc42989cd0be606321dfc43301420cb41df89a2818707b4061420d8032028442787250e42277c2fc857710a616244fd820c898f28d43ba449b939a20a2248c4c709910836034881f14be0832230c3b506e2051c31984610bb111c608b80190d1d11961f3830d13290a5e248829688ab124422a444d950a207a20ac3d90dae214a204c05b0ad216cc5428345862220b201fc433007d0ad63218442824b0494204424981ea1df210dc129056908661b7849b1561073e2b2858313f907363ce850105a207342f481890b56234448341cd88f61e7416881ce82ef268c1f08247039a05dc101c249005a16420eec77b03ba1d3a0fbc1f715c2152c48041b39532217a0aac44512862c8c43341158f6a1edc484836f087e07dc238851102230cdc0a3821b153103d607a8059131610fc0348111011e06cc0aa88a11226093408a872d0dca1d1208ac0f51316044421f8155114229fc0348059036609340de805f0ad22a440478913103227bc1e9890904320dbc22280e713ae0c2c1ab823b082a0d142688137076204541018856849b20bc4168523102d055607a811100d224244c58059011e0864548833f061609340de8415089a0d5c0aa889908ca27620aac05900d229fc0aa80e10c2e188c0e48136889b135c22689f110d1135e4f88776882b1dd42268860849b1d8c4188535105d08665498414822303d44848a91087e2a8c18e834f07c60f441a583610432044412688a1149621fc38987450a161cb2126ca9115460c741f183d112120d3c1a580f506c2086408883571316162c326846504990446088873488cb1cc439684650e390936484834f06962a8c1f183d106c20864548843f095213b40c2423b92ea07241268a57092503d6034865b01ea00de4848a91131610fc12e8941006e13cc1888503050e0d2c07340f59212196c07a898b087e01a404787b509ae244c45087bf04761e8226bc65b0e9e2a443dc806903661eb418687b5121203d44c587b709ae119404d87a881eb262c21f87a70ec62504095890f0ffe03d419088168cb724244c58aa3069e0f8c1e8834b16521bec37c87a710fe1edc2c587b508ca1ea2326c82f13e220c2315c35d05dd13be3bf8a4b061613bc39744d78f6e135c3cc458b852222641c24203887e2224446820303ce2b4a0a5c1bb0295142e1bb811f076e13e44ee899b0b9e00144438af0895f10cc36a862a87431dec435853510c50636011833310d60994431410790c621140838826828b28642b785d30ada15942b488890ae216b42f5811f002a00740df850107420c8c19388dd028a0504233838d02c60584150803b095e0632223c949064e111a1ffc3ff05f9121e19980231389055631d80cb02a90b4e28582df05a6212427c84870d95086e1da821a855b0b5424386670caa19ec156858a8c8f22743db45f39386209a14fc2d10a020a7a271c2870c8e0c0a1eac49d09c62b02146c43307aa061414684168a9b008406642358a0206fc36788e90ade0c9c2e9823488a3008457944278396134435e43f192f20a1a100c34b130900de21f81cb12322504487820101ea0fc4153890702f609cc13483d107c600dc2138012889b0054304819112be1b4a0d9c98b011e2a4a088c43f0daa0cf414681850a3a2c6420b88cb095215340d9825f02e20442095c2dd02550b261648450888f13e4241844687430054280844d11d90c7e046831e85ff0e8417f4551856204da212c33d08661092266c433073a0cb2212cb1903090ac621988a70562114a1ebc5050be50efe1a584cc844310cc4698a4b12261464188808f08da0efc11088a682cb0d2c484415982b219340b2867c850b10cc23684530aaa1544212828507ad123e19b8771091e21622ebc85b13e22162266ca49099a0d822e8c357069d059606b816902c904ae0e5812b121d08ee09e85d0804f10fc590823b004d17460848a890ba2248210cc5d704310f6e312833b0d3d026e1ed809a82cb196c34e81650cfd19a6598834e89a313942684585887a10ec4bc82f2851f0c6c20f8b3305dd086618e8af30056140c10c88df002502ce04680b281ff22841bf828f13de070c07f80cd05950d9e35188c70d2208320d2c367060502e60e88439060e16145658a7a8163022455281a48137139c0e48a7514ae0a442ca827304d20f444ba88e312f2026c05c405194fa0224551834f063a05c405880508c8b11dc322446386fe118a1b3c31106ce039a1b5c37f07010706107819f06220c0c143850305e2034c1a484bd12520dac19683990679067647c88fe82eb017c4418a828167067402881c102ea1abc059461593620cb21c0c9ad08a213f2010c311050e008417842c987020e0c4fb8a1e84d70b2437840e792ea0bc204bc09712c609ac12d80e6886b19a4335833b0c29075e0eb84348803) (ReplayFast.packedGroup 6 0x3840348059004e023c015809707e60cfc4e4830b062200fc0c88851104a148c430403f812e009c01589c9007e029442640e180d20164013808f0056025c1f980f50ef61d8c2778779068213344e484890c4a04f43b040a5812e12dc01f8113103d025e04b885501c2009c01580ff10e60c5c525887b10ca286408f856f0ba6029443b89ff06ae0a1a052c027005601a402c80a5011e03fc43987430c15049618880fa81ff009c1fc809710aa1d0c00788130e7e00ac1aa828706220c0c1af833d07321a02052c0971526215204bc0270056038400a89cd10520dfc3a1800f10261cfc04b835f06ba1a0204bc0e1002a02944e6882905de0c6c4398a8f106e21cc0138741001e204c070809700d6051443240a590ee268c007881310ee0f743a1873f01c200541ae89bd014903ee3158aac81c3009c3be40d383322ba2060c1bf0da20ffa052c86500460ccc202852301c1009e18e834f0166003c05280c101a614ac01340dd8a2e2b02013c00f017e0d3c1ae8aa3078a003c01380dd01ea21944368a790dca15c42b4887b0bd622244438a0910e62a84191842b0bfa0386450882881bb2a8c1a784bd063a003c013887710c61cec39e886b13a6047c53c8a4b104e15bc43c813d0b262482069c1c510621c643ff883701ea2cdc41a40c1814a003c06081c510621c643ff8aa3069e0d744178b37106a10b45958463102d0306052852b0181030e25d84a08183003c18e8aa3069e0f1411888110e761cf4435835d13de039a052c391014a0d3c1ab864c817f204c07a8810814b029406080f50a5602fa060c34f06ae27c443240bf8cd2218a013c1bd0c06204439e802710ed02960a3800f13be15dc29580bf037a204443180a5032e209a05fc9df0aee15ac53c8863046202861e28aa2813b0dc41d9402b80561174034809d0eee1dd41b880a10ec602fc286877b150e110a05fc09d005602843b1800f0eba11743b7872f09c60bc458883c504621dea050c09d0eea02843b7828706ae135a050c09d00561ddc37a86f3001e1d7405081d70ef50286011877506e201542df8577139d027605080c1005602fc1d0801d11fa15a444489cf08ba23f42b483390842079c00a801d0882067c398885f0186213c271828f052e0272061c7310b6601545678a8506ee21a44118297051d028601580c1017e028422e8a910066139c3018693037e218c438885302521192050c0a100550306543802b08ba01a415a40bf802a007419c800f101a099440540a589ce180a050c339013b01a40708a7f11b900ae015809d10da0cdc00a801d0809027607a891f074100ae124877b123e1df2007c00f00560284161409592be285a015c0590056003c18880691316099a015ca91001e2bcc050809d005603d4027c73b004100ae0078307063200ac050809507822bfc43e825701ca013a04ac00f15e60c64015801306a2028404a409d801e0c644dc409581a61a1c182401990e227d4429400f8186003c00c806d898e0c743ba4019841a0ce400e801913ca01b200cc20d001e0634061801913ea213200cc1e70672007423881170032028402c871b041e067c04a88210e5a218404e84550796107a04ac19d1041003e0c68391041a0ce4061820f022e006402a8a170ad215b42b988890b6615942c1814101f60b94011888d001e12440f781f1027202fc18680db0076025406080a504e2064a060c37506e6036c248835b070e24bc13a85a90b9a12341b283e905f902560f881ef0672008c24882e500aa1724218842f08be0bf404a835906b6225204ac019014a028c0928271012a12b444940bf872204e400c8a170ad2222444681f103de16cc19c802309220154172800f140605042b785d3022e03fc06e8161017e16a42de85cd061e0f9c17e836501820d1c1c440ff8032285c2b485b301fe2bf41c881390032285c2b485b30672008c248805505ca003c444888d028215bc2c9856d0b0615cc08b80a5014602540b781250b921384256842f08be171450882fc82df222444681f103de16cc19c802309220b940a08391064e0dd40d482fd06c60d9427485cd076216a4137816e83530f9c1f4830f0b7a168c120855e8273006450b8569111222340f881ef0b660ce4011849100aa0b9400781410ae60be451d845f07d217241b9837506ca172c2e685c5077e16a207fc30b063a0c6c53489af0ef103ee00c8a170ada159407d830b097e1cba07dc0c301f6007451a876e81f700642d7818d041a0ce40618117139604ec51a820f022e028402c876f103e038c06d837f01fe228445581390d2603ec0d48853037e193a0c6c20d003206341ef8a170ad2213c2e18889067211821efc84d031b08340618023031a0f7c42f418d803227340118339041e285c13285710ad2208c2f58889111a079c0e18693118e06341ff83d9078a107c43443ff885a06fc44f420d818600641ff820d0666008c4c5840590ca0994436420d87fe030c4c5820c87ff030c1ff885501ea214c42689c90b5e207a1ffc1f707fe2aa43be43ff935e0c345488872877f03741ad82410149083642d85d70ba2123a061c3bf0032126c061820d07fe21344e6882087ff006450b85af0ad2101440f420d90ca16bc41440c387fe0efc061885500460f7c442886c8187126c10680c31099083624d81ed07fe0efc00c8a170ad2)))) (q (q (ReplayFast.packedGroup 6 0x4c07b809e801b17c40f381b70312087433285990b1210e4196836f0be205fc495813b03421a8c2f0829d051603dc04880f10e29000600680230d2e008c0068001107e00ac3ba82dd025e202c1908820805700340008069107d000601580f5001a21940f6847b0672000442f80230376189c4a28037109a165c09d813d111220843038a1b01921dd2000c03f004601140008391005603d40068865036611ec0f6857d0b360b744a2883e800300040068640808b00340008641007e008c1c8802b01ea00340228a9d016204c442688650c4e20fa022c00d0ee900fe011889d005603d40068865004600fc015800d105e11ec4ef81ed0afa01142cd8821128a04bc41f40699452008a01bc2d1006d01160498102807f00344054037805607b4037402b804600ac45c800d10ca003446080890eea2274417872d008a11744c085790b6e2a1c4308a85109a2ce4161402b801a218a011c00d00021ed200cc0db014500360158023006e00fc006845d01ea02fc413832116521dea006c023005600dc01f8a91113a0b0c594801900d20034412881f0d62205a034c8130efa0c84414405586fa2cd2028c12701d20bac0c0823a807f078c4df83e1026a0abc22d40379522008c44e8037008a22e42ed89b916720c2c3a187190e722294393403780462274015803701ea00fc40b800d106d00fe015802305ba00dc02880f5152218bc01f887280a303d4423800d103900fe01b848500460b7404e40378046227402882dd152200ac034873b106a1cf4438877b020e21ac0e5803704d621dc36288528057008c097802b0046243c594889d00d22a4405a80370586006401f8055106e211c4398485013b14040dd842680ab015435887ff13ea1d8a02ac8330c5e210a01fc03f10590066408887700321dea026c80f01b61de201fc0f5107a18bc42a402b9676008a014c3e706e210b423b8501159e16fc2e785b50bde0e2c1c982fc804700a401f80010df21eec3de86fb085a01343db80230f7201543a7858f001a00ac3cc87a10f5203f414740558002008c3dc804d0f6e0dc401487bb007e1ef418a86e30f5a14343d34023800202743a78029007e1ef43dd8477009a1edc1b8833900aa1b0c3d682e500460f9c2e08ad506160d3c0f680b30f4d027600083f9009a1edc1b88029007e1ef43dd80550b1e1ff43cc84e30f5901360008a910f721bec014803f0f7a1eec37c89ef034a1eb4026874f063a0d3c05986b10f4d01360008029007e1ef454887b90df61be44f781a50f5a0f9c3dd8477085a01543fe8475150a013400689f506de14442da813b0f421e64496890d0bce04b41d589790f520ec417983c50575025e1bb89f3151101ae3fe87ac807f000407a87ba8053247c000806b0f6e00a43dc86fb048500a6000806b0f6e1bec01487a70df200fc21c89ef07a6025c3a789810b3e15e40db85b708022a1422c87ad024a292452a40978872000403587b70df61be42008aa280d700a401f806b0002019c3df8147007e0ce40148001013a17742bf89df0f4d01ae00087a70af61ea2033c43907ad00fe00087bc805300a422280010f7a2aa40ee800103ee0452014c4fd007e14140e3802909fa26b40e38b0700021bec164404d861a121a01fc4fd135a12e40e3843908ba00043df86fb007e1edc4f788a10c1614243d087b9096228c415282ab021211f4163823c807f00043df83b7038e11741c883710a26137c1dd81110dc21d3c23e831f0f71003601f800b0672003401fc377085a0ce438f849500121634578402b94b618cc2e7400d801a2622013c929035d003e03381e3118226fc21c88db0d460d9c15384688003003c0358001004e00ac01f8713070226b43888a04807f0004035802706d600aa007c00f007e025c405403f800201ac0268015007e0ce458b863f0ad1025e000806b0e561cb40eb406b8002009c015803f08ba003c0348439114201ac06187fa80d701340008027005600fc22e800f00d2130409e8577032e030c405404d8002009c015803f08ba003c034875d0186009c000802b007e0ce41c08439038e0dfc51881af0ec20a2c0f380ea803b017c4418a468003009c01f8339001e00743ae870d0e16202c4088a19085a00042b48b2b0ffe22243fd860703ce070c03580c1028a0f1420f880e803b009c01f805900d200740478a9315220cfc185804d012e1de439b873304f228644304097807e009c28f86cc809b1d8c4178833002a047c204401d804e00ac026801d0622140c107819f007e117418981c0809b083c0cf8027007e00ac37a877b0eea10b4595876113de134c147806b16021de200eca91009a29fc04b829b002a007401f833900b6272c2b488890b66181c0f3813d089a240a04bca7f002a0074013802b007e0ce403580a500b610b42b889cb0bd60d0c04b813d14962084412830b0829013600a8027005600fc19c809906fe228421584d300d602940df88fd0ae215a42f588890b660d0c31c813b023a146c47f80f3012e0ee452583a9061601341b1858105e621441e28174812f2b8c04b40a5802a00fc431885310e2212c1868414812f0554477403f804e00ac04b81f7012e03d4013802b00b201a4047803f106a2724549824c807f038404b8027005601a402c808f122603d401f88791386209c53f8863027a28643fc8920807f) (q (ReplayFast.packedGroup 6 0x143b1877d01d611ec028829300be15c42f585690ec202e4075805306ee2b3c075842d0e5e03ba028c0eb08f602cc07c85710bd62bbc075842d08920f140028093044603bc02882f281f329e405c40ef81d6050422440b381de02cc18580eb01721da453c85710bd6166c07c876b0eda05040ba40f981d61e74168878b090a052c20c844e81df03ac002816f07620ee405c817b0c420b4a059c0eb02de02e43b48a790ae215a42f585b301de0074448879d09560f1405982f106221d9409e82f70ec20d8c57540ef817229e42b885ad0bd61da4075878b0eda121424b82d10a020a842278189047e0f140bc40ed81361d7a006c0871226048c0fe834100f62a2c1cf850e800b05bc3bd8093010e25bc002877d0126021c3c44005800a1ddc0be874f0ede03b43bc8053001a0dc42df85ef0b6a024c58f81e7164a006c07c88fa81db04340494005812604340c98111010e02e408f81f5112e25bc03d801b027605443b0837709320c2c1a0800515120ee4029878f0f1a17043b9400586ee173c2ea88870ae603bc076828b000a28840d6419382fa064c3a983b915f1064e08880b902fa1d44216808703ea25bc03d874d02a20b941988761012f015c04b41118222024a0c6c4370659060616f81370d1105ee0bd878d08fe1e3a0bdc48109121e2a0bbc4330682133458c85fb030905664e4843312260ee4525851911a6023c1428075115214141d683d3026e0bfc1b685a104b20562094c17d0e9d00a63ba877b00521d9a075c16f0ef500a604981770ec6021c0be874f0252014c14d889712de07d400d876f00f604ec08680eb164e1df42168795066217944b880290ec205443bb417782fa1d3c14d817b02ee0cb20bec917012505ee2158a910a5a1de20bbc32b02ee2b240bb832b0ece05bc3bd81bb012601ec04081b50e9e0a2c3b48a7915020a7a0bbc76702de1dec04982070efa1e742f485d302ee296c3bb417782de1dec04981f50ec6081c3be847b03ce1dd40bb87670b3a1e720bbc32b11421d841e989ef06de05ec0bb874e82f7040c049417782de1dec04981f50ec6081c3be80570dea1bcc0de8a390ae215a42f58acf11221dbc1e2823b14a905be04986f50de605da0aac16f03220554463416f82a602044dc816186221eb20aac155091211fc42a887b0622292a0aaca190ada15942b8859b02a601d40f3821d02aa05a40af83db13710556020830b1371054e2ed80b4828f257c49c41458a32246c45f8473087603343914141878a0bc209ec331065104e6325826c82630fbc2ac412d8ca6196429e8654824b036c40a411987ea11ca02ac32b059601541d74115840e24ec0be4113877a1dd2088c207010e2bec079410b837a014c1da8a790c1e0fb2084c3e70c89041e0a88955114206ac03d41038102296207fc20711ce01ec016863b146e055a07eca79115e2a5a07bc0db125d030654780b4817300343c2400f9172029444e800e814308b416d400f83a61174007854f06ce243a007c8b308ba003a023cb2901ee028444e81df05ba2a4459485951522027c59480931522117402382b70169011e18680468143227422e819f01fe2a4416e80b9018227d415b80a081ef03f407b40ff913a030a07ec0a3004604840dd81cc81ef2274015404788f610b41fc83e701ee1adc0f380fd078a0bd422e820f05e6072c12e890f0ab6011c45e81ad15b205ec13481d5054e269207ec3e7085a11ec07b86b711f616e42ae85b50bce108c108889081ef007c0e58a7d012503d6522899c81e707d4091896f0532171c03d40f1876a27ec09f85ba8003000440240eb80021aa2074c0010db50386000870681bf00043e740cb80021d6a064c0010fc5031600087d6818700043aa40c180021f1a05fc0010fc902e600087d8816f00043e440b580021f7a059c0010ead02c60008790815300043e540a580021fba051c0010fb5028600087d2813f00043f5409d80021fda049c0010eb10246000870480df0004384406d80021c02034c0010e05012600086fe8023004405b4019802e0062022c0010fd100760de801c807f00043f6403780021fc2015c0010fa90036006806d105d00363ba802b08f6003459487b5006e0124022803e80932aac2f8892b010a0afc0e4868b099e1ca42fb8746808b24ac06585f103fe2ca4012808516360afc290811902a6037a01fc0250be2079c042847b00be29942b881890bd6012444883c502f209fc05480e4806f2a440008b290f261fcc01b86db020a045c3e884e70f9900de050817480571dd4015800d10c6008c22e8439007e2c2c0e881b104f6021449585f100ce0cb41d286a3006e1a2c15284cb0a521d2a01fc43900460114351402b804611fc5558860804700043f3400d801a1dd4109802b004606dc109802b08ba09ec21c86a3007e0116495898f065900fe16780378d660a4452f80250026231c3518439057e02144958067065a0a74163874b06a60e141ce84cb0a7d00ae00081b7041e117453e8793037206f43ee87f514be02e429d81a3118e12ec24f87d10fc21fcc3e6836702160f9c341400d800206dc3ba800d14fa1e4c0dc81bd0fba091c3fa400d801a008e49585f1057e008c30181bd0e921a2a011c1b714fa0afc2f8892b0f861bf40dd868b0f55003601281b7010a24ac0068049018a10e43518695065a) (ReplayFast.packedGroup 6 0x2a3c24288b5158e201a007c001001e0c2c0408799010a000c4058a190ad216cc01f8317100e005c4e180450051005e00080850006003c01f80810f32202c50c8317100e15a402987fb002e0ddc4088acf022a204a007c80b001e1fec1bb82f1000202043cc8085000628642b785d3023e0f84408894914962052022caf7102500fe01f80338066000a01fc80b007a1e6450c85690ada16cc2b28001101e0c44403895d150a1ffc0068812802f000404280e30006021c01e80cf026626e401f8159008a036c32a8017105e219423f8a9110c1005e00080850006021c00b87a70f7a2a4423f87b8802f0c2c06d8017142e15b40e783571345011600080850006021c01e880b0f321ffc00a8a170ada1594022880f12ba0552022c70f048500fe000833b010a038c0018087019e04cc015880b0f321fec3ff8815002a0ddc16a83b71336060434684f509120784407402b80020cec18580850006021c06d86550ca600ac1db87bf062226bc42b402b8ca60c2c3da8867105e00ac09685430ca2136432b403d800202040318001020e040c09a4023804604ca01bc001121224c41cd8924801f000400780010102041a019c001063a2972007c9c300520dfc11181510a9a003a015c215042e2a6c299402980020dfc196815115d60ebc02a83b9058e24da011c00112aa18b44ab400f91c22bd2003c00102a2021c4bd4005922e00060028a87013e001c011800508661b54015820f033e000400781db006e229a007c005001e00cc11084330daa1004002843300520bd4179845307aa264a000c03d000a003c05880330006005421988b1008a076c00082f308a60d5c27a80e90dd10006002843300521b5417a81850002145c1464001800a0f34107819f007e0002022c20f033e001421986d500520bd40008a27114e0f541e6803f92f2268a01ec005036e0194453403788020012015c005001e02c40198003005208140db89ab005500ce002800107ba10cc36a802905ea003c0588aa3063a0d3c0c283cd067a0d5c1ae84250a3a03ec0378069161a0ef2003c09f000a14ac0148005001e02c40008003000e0294206809100d2075c062402982a6001200fc1bd081500160118001000a02c401f804702560292002c005155200144c58006800b016401f802b0dca06f401b8005013e007c1ab83bd008a00a4047891280530c74525401f869e0a1c0198002800b00145048357077a0112000c023003e000c4a380a9003e000c1a78001154612f41b0834d0692129c18e833d07720ec4373812706ae0224058808d009222ec51f856f06ee164c2e9838f0056018406f84f9124200fc09d83a30529007e548809f015201b401c8a910002038c06d8017007200a401b80610a320cf41858311016a007c01e85630ace15ac2cd8a190162003c045803f028a00ac0f38191090a087432f82cf0aad01b60008039005202a406d811b01c6028c185833d013a07dc036409d80720004071811b01b600a400789c9013a04cc32a40a3807202a406d80e3076e10d4241803f013b00e400080e30236036c1db852700522a4400789c9033602c409986570a8a03da024c101023e0122036c3b900c200fc27c82ad0055019658388f1038e2b84257864880932a740584001808a008c0008049000e0c5405f80650162003c02380c880cb02dc003834f06ae2a7a024c001009201940018451016901960248065015203c406f83110a060bc41e883e3087e1852032c0b50003019403680030152008c1ab800100562a7c44e80b080030d5c01180a90002161c54f80df0162003c01f82b9025e028a036c06d00ca2a8c25e816506c101b61728023014a02a40038aa300da0f8401f406d808e02c40298ad111a90196024834f005202a41a78003002e007c197802301c60dc41da80db00da027c04e803d086a01942b085b305f6101c20182f30cba10a43364065869e000c01e84350ac615ac4868a190162003c177803f06762104242806501460764015406d80da0d3c001831b05da03c406f81e5121101be070806f09510276186809e8127005410d405f8cde100c3394033818200aa014c023000f00cc02280a50006017c00380b1002a285c2b485b3150a15bc2e985710bd6047c01480b50622292c01b82f1078a111a02fc03301260114548809d0772017c19e4093814a00a400180070162005450b811f0ae215bc2f585d308f227fc1ab83c505e501861dc803680bf0c6c04f4051802a157c2e285df078e06444d0894f007607ac0f4827701b100ce0528029000e02c400183710722014c5488033013e1ff405a4029807e0ad4543803e800f0294023800f007d000e0018092800b0c6c177400382fa1d3c07580070172017c088877d037a001402882f3078a22442f285ed0ae601840018776800f24ec0b780288007000c0038ad0800b05f43a7805f000a06f407c400580be030c05c835700a200140b7817d0f0e02cc1b883b50c0628fc0764111823e02e2061c129018603e61ab811300a21dda065c2e305b61562061c16f036e030c48280ca818706dc00281bd120a030a06ec4a301ba259a059c05102de1e1c1de878280a305f43a7800501d601440de876280a3014418d80b281df13e4241844b129102ce002876301d6292c059405181260144566805f01d602ce3bf86e50ee9017e002876280a3))) (q (q (ReplayFast.packedGroup 6 0x1d4235837a803f0004363807c8037001c42b883913561efa007c4b501c600f424980cf0266002c007801b0f4600ac00ec61b0c3e0ff430c401b821e02bc391401780020afc0128043010a0d3c12d804b01560392006c007122a000c00587a70e2e1c6400a882f143215c42b785eb0ba600341e78834801b001c000882b023a03540778a5b07b220e44188acd106d002e00387390e6a20cc43080050f72014c0068869001621c40de83bd14f20d5c2b48017101e145441289d9065a0a1c2158a8d10a1005e0038833000a1ee4430800b10e206f453c856f0b2615a4443800d10d20ef41ab83b506e2119c42180bd049605ac412400b800a1ee4430800b001a21a408f845701f9002e003800d00160eec00287b9106606e403388428017001c000801710e621840068869076a0dc441980050f721cdc399800b10e21294001845704a1002e000811f00a606f423d801d021629e427f84f7010a15a42b6800315a2159400f82e900160b9c0284017867a001c430800d10d20ed41b880050f72047c419801b027600b443a801710e206f453c80fd0ad215bc27a85c30b2605b416785550a220e5c197831110a1005e0038001003604ec430800d10d20ed400287b9023e20cc45484a50006005450c82190ade164c2598016805b001c000801b001a00143dc88611066149c372887108660d0416689608037000443080050f7224ac001800d10d20dc41da825109ea006c003800112561ce439a8273045a04e414182890ab200fc43a401b800e000443080050f7224ac0018a190ade174c2c9830b08ba003443483b5023e20cc016813f104a006c022832515ba210c06b89630099006e0008007001a21a409f882510c200143dc892b000628642b6856500460d5c1da8739008223dc4b580d7009a057c00d885112c60264350820b006a1e6c05d4045800e0034434813f104a050c0a480050f7221841b883b504a21cdc3998833031e062c2d185a90bea180430684d5098a011437086dd03f20a0436082330d7d01160038861001a21a41da8371106600143dc8217091603dc4978467101e035c4b18842805b1a6431883da801b00040168875159a001c00080050f7200340428003002a20cc439804710e211ec43083eb108606f402281c914ae038c0268662808f00b443a8067094101160038001000a1ee40068085000620cc1e2801f07c221c2016c0070002218400287b9001a02140018a190ade164c08f88330e721cd43728add10e2013421c84010405005e0e88842801b0034438843911420aa2006c00710c200143dc88330dca244c43a40078002265c0068001008a0434043800701e62b9421588551052000400380f303ea020c001802d002a041402d85690ada27842b2887310da226c0238016801b0004022820f033e021c006842d03ea0154393822880ab000404381f500f604ec0418003005a043400a833100aa041402d85690b6625c4542886080ab00040fa8083000600b400a8007104a27d44c887fb008f062453a8226801b000454a800c808b2a54000400d8002011401680830006214c435810d001a21c443b8a850b6a15ac50c8862808b000402280830006214c0868871131621dc54285b5005a04fc0cb8862808b001c413402d800201fc000863d00020434000808712de00040168087122600b402a8047085a2274003804505ca0cc402b87a50f82025c3e24057800201140438123005a01541fb8109008d0116000802d00aa011c44e800701061e7c3d880450f5d0156000808714ce0032023c89d0f7900b63238001000e0e44043802d0bf600c426d80d10d4a0c5c533889d05ea020c00187b90f421ef43da847700ae0de42168046805b22743d6815b0002227402a80570722021c00381f501e6225c03d87bd005a28540ab81f30f51015644e80070f41012621d8118808b0ddc02b806b000500fe20e8537007e150429c86c8807f14dc36585470ddd008e00a80f4800f000432180070c5200040038643010e00fc01180450246083c0cf873d05ae218c0418003002a28642b6856503ea25bc11788530312226a011c001010e011401f8123041e067c32180070e7a0b5c01188d910e1001e000820f033e00fc0038087008a008c0918083000601fc0fa890b0d26012402a8061037e106c2b785d314b61cb4069886080c3083c0cf87b90df6034a02ac20f033e1cc4069886880930004107808712161a4c0fa896f00fe00fc00380450246020c00183410762012402a87ad109e0dc404940558002020c00180870246011401f807f03ea25bc107890b0d2601241a083b1033e008c02a86fb05ae0654117405582420c3400a81bf046a1bac209853080930004107819f0106000c396884d0f6a0b5c18681bf130e1baa023c00100f2079c03b813b0c220cd42d383950b4a0f941b18569061228643d64045800200b40a68076807f0004003808707760d0201cc383031900ce1fd840f0ced008e000808703f6053c03d40178002021c03f80070072038c0078023019e036c309400f801e005c48a8798802f003c00b880f06360cfa00bc001002e1ffc0418003002a001c18083f9001e016c2b48a930b6600344038a851025005e019800107f2016400780150322005c4088913102a122401f88071322204c4e181770aa20c0430e403f801e2a4a00bc001037a) (ReplayFast.packedGroup 6 0x164548800d078a0f8400c85710ad215bc2f585b30ba6002c00f8047150a047c223802b00aa00540228a5b00b61a4a00ac3b9004d003e0048017000600440c880350036005c001800900220644018801700061bb40084009802e000c00a8a91001e008c0108037022e036c472856d0aca160c00440218046003c00b8003002a008450b88e50079008601180170006003c0cf80150ada159444d803100be00840264023801e005c00180150022008c0208a170ada15bc2b285d3113600ec0188039115a0a1c019804506ae0ed45614041801e007a01dc011001e067c00b8003002a003444d8031007e017c016897307e1008e008800f033e005c0018015001a0f4400c856d0aca226c00f803100be0a1c026835700460f2402240198006005402c8a170092016c02e400f801a0f8401d800f002e000c00880190622013c026403b9522002c00780170006003400c802d00960c444b9828700a20d5c4bc8863004627bc4354019802a218c4298147142d003e00b8003001a0f140de86090ae217ac0088a8f001e121455088b5092e10ac0f386b510790026020803b0616002457e8018800f001c050405f800e0d1202ec007111d016e003809a800324ec0004057800e09ca02ac0071071014e593800080a329cc000404d8d4a0002025caaf00010126003883a808f001c41a4045800e20c201fc0070e3100f60038800806f001c4014035800e1ffa019c007102d00c6003882c805f01c4000402d80620002015c007106d00a600380231061007e003882e803b288c5424017863a005a00dc00106221a94539802080232a44005400f80020c443528015001a0f14242805d0ae222d42f581e715421814215822b06590036000800d0102004400787bd1522002c55180030f6a006c3cc82f113ea058200dc0070002003404086f900221ef437d87a71522002c551800305e20c443d68a850b6a295c10185e70f521e743dd400f85e2001c00e8aa300060044548800b001e006c188834510aa201c23f849714ae20f200ecaa300060044548800b001e006c00a80db05e20c2c1888041012a213200dc015061a25ac4c885630ad6285c432400f8002001c548800b001a02040088aa30006064417887a7106e0d1400a8a8511e616d2006ca91000e00445518003152600bc179800b0a5e1ab400d82d90056003c2ba801f0002002c0088a93005e0bcc0078aa3005a00a4006810305e614bc00e8025800e1e9a007c00700160d040088a93005e0bcc2978aa30d5a006c0d38283005a245401280290772003c00e87bd0f7e11fc31b401d94fe007452b8136804b001c48a8aa300160044549802f05e614bc35682730006238c015801f1102093c2068634803f001c551834100160044549802f05e614bc356801b034e0a0c134822d003e0d7c1dd80250aa613940ea40258a4a13ac012402f80022b6c37b83f6805b000446b8a0706d1009619683c30401006e000802f02fe01e2008c00100220094016801b067a0c4449882f3015e002c35684cf0026061c1fa843b058a124a008c007123e0094016801b067a0c4401a803312620044551800304e608b413488e305e600f4464803f003e00dc21e8978806f00dc015800a803f097c00f403f8002232419e832d08de11b41a58209044a007c098403d800e1e8c24e843b065a037406589630925009601689310a5e0bca00dc001005a24c4008801b09ba0954012401b806600b44988aa3000600fc024803d114e06dc00d403d807a1394022850705e501161788049008a2a8c00180e3024a011a01fc02d007d0126024802d0022000446780c68093000401e8011046e249201ec02d007a00fe188833c807b000401e802d1262004401f804b004a0af416080490bc5012e003825704c60b82023c01110de00cc01689311546000c18583110082158c2b0856b0b66002c01583e50dbe001c41c87b310ba15244044045800e20e401689311546000c021c191001500f601e835705e500f6008886f00662a8c001886700461efa01bc4c31102001c2ba800b151e18d201ac02d068100ce4b28000805b10fc016833b05e100b6000832d002203fa015c02b0cea19e41fe8670805700cc02f401f800e007a012c4171249004601b800112ca004200fc253034e16c2008c007003e270c1798aa3001e0d741af82f1004a0cec1dc84b504720044208800a8023001c0008a0712d208b413482d904fa248c008832d073a01da007c3b905e62a8c1788311001d007e17982f1062224c400f80278002244c28c814500e601d41d680cd0025007e0008965000e000400f82df004e0a8c48840279546270c49882f10622003c1af835d00020e9c0ae8207004d007e00f89350001007e00f8aa312620bc41888357000600ac00d80071546000c00587b50f4e0edc16a80348057000c015801b8036002a015c007002a270c015802d023e285c2b785d3007a0edc16a86e503021a241588826807b00541bb8261071a150429e894f001500b64e18a7f005900d60c886a0805b14cc2b6856500162574426402b800e00544e187810a6615bc2e9882f000e270c1db89ff0db209841b788a91035007e0038aa3138624c41788311001e0d7c1ae801f004b026c09b401f800e0004551893104e6238c134822d05e20c4448e82390b0a12a419683c3030609f40088341003e)) (q (ReplayFast.packedGroup 3 0x1ea453a80018002006c3cc87bd13ea1eb2005c00b002200341f08009000a1eec24280170006064400782cf05a21ea4009833b0d5605a40b181670cbe1a6c34280e3005e029a009c009000a1bec37c801700060bbc00987ad061a1a9a009c00d07a200b400d83f1049613c427282b3015a004a007c011001a0f8400480050f76121400b800303220f1410f85990bce1ed422788910f5200043de400b802200341f08009000a1eec2428017000606441e28a930f5a0c3400e87bd0002014a004ca91002e000c0048043001e002c1ae800d05d60d5c0cf80170006007c01f80e713de00a2005c2ef00be003c14380170006) (ReplayFast.packedGroup 2 0x2800100120092000c017000600440c8800d07c2002454883c5000a1eec242800b02e6015c0b888e3085200043d4800705a206ec35d86b9158a198427d82448003005c002805b002e004400480050002000a005c00d07c2002400287bb0022005c001800b0376)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16058 : (runProg 6 (evenMask 217) (s16058,get4 s16058 0) p16058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h44 h80 h82 h85 h98 h102 h103 h104 h108 h110 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s16058 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z7232 u110 110),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1187 85),Z2651,Z3858⟩,⟨(R u104 Z383 104),(R u91 Z1424 91),Z2868,Z5082⟩,⟨Z671,Z1800,Z3178,(R (R Z6144 u44 44) u108 108)⟩,⟨(R u91 Z970 91),(R u101 Z2320 101),Z3412,(R Z6870 u110 110)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z7377 u44 44) u108 108) u110 110),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1230,Z2667,(R Z4766 u8 8)⟩,⟨Z459,Z1526,(R u121 Z2941 121),Z5366⟩,⟨(R u16 Z687 16),(R u37 Z1879 37),Z3259,(R (R Z6573 u44 44) u108 108)⟩,⟨(R u82 Z1029 82),Z2420,Z3564,(R (R Z6925 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z7713 u44 44) u108 108),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1323,(R u101 (R u85 Z2745 85) 101),(R (R Z4890 u8 8) u120 120)⟩,⟨(R u27 Z531 27),(R u91 Z1586 91),(R u121 Z2982 121),(R Z5734 u120 120)⟩,⟨(R u16 Z729 16),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u120 120),Z3280,(R (R Z6647 u44 44) u108 108)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R u121 Z2525 121),Z3663,(R Z7023 u110 110)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R (R Z7819 u44 44) u108 108) u110 110),(R Z272 u38 38),(R Z272 u38 38)⟩,(R u91 Z1385 91),Z2821,Z4955⟩,⟨Z605,(R Z1657 u80 80),(R u57 Z3110 57),(R Z5849 u120 120)⟩,⟨(R u16 Z784 16),(R (R Z2166 u108 108) u110 110),Z3351,(R (R Z6772 u44 44) u108 108)⟩,⟨(R u82 Z1139 82),(R u98 (R u82 Z2586 82) 98),Z3789,(R Z7139 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z7264,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1193,Z2655,Z3875⟩,⟨(R u104 Z392 104),(R u91 Z1429 91),Z2877,Z5141⟩,⟨(R u16 Z675 16),(R (R Z1817 u97 97) u103 103),(R Z3207 u110 110),Z6152⟩,⟨Z989,(R Z2351 u38 38),Z3443,Z6878⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7381 u44 44) u108 108),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1249 u120 120),Z2688,(R (R Z4795 u8 8) u120 120)⟩,⟨Z488,Z1533,(R u121 Z2945 121),Z5379⟩,⟨Z691,(R (R u37 Z1888 37) u38 38),Z3265,(R Z6580 u110 110)⟩,⟨(R u85 Z1077 85),(R Z2430 u103 103),Z3579,(R (R Z6985 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z7717 u44 44) u108 108),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1347 82),(R Z2776 u38 38),(R (R Z4898 u8 8) u120 120)⟩,⟨(R u91 Z548 91),(R u91 Z1596 91),(R u57 (R u27 Z3015 27) 57),(R Z5747 u120 120)⟩,⟨(R u16 Z734 16),(R u121 Z2093 121),Z3284,(R Z6664 u110 110)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z2568,Z3670,Z7044⟩⟩,⟨⟨⟨Z300,(R (R Z7823 u44 44) u108 108),Z300,Z300⟩,(R u91 Z1391 91),Z2847,(R Z5017 u120 120)⟩,⟨(R (R Z617 u80 80) u108 108),(R u37 (R u1 Z1678 1) 37),(R u121 Z3138 121),Z5854⟩,⟨(R u16 Z796 16),(R Z2217 u108 108),Z3372,(R Z6833 u110 110)⟩,⟨Z1155,Z2606,Z3814,(R (R Z7153 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z7275 u44 44) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1202,Z2659,(R (R Z4035 u8 8) u120 120)⟩,⟨Z406,(R u85 Z1482 85),(R u121 Z2931 121),Z5180⟩,⟨Z679,(R u104 (R u98 Z1845 98) 104),Z3211,(R (R Z6266 u44 44) u108 108)⟩,⟨Z1008,Z2382,Z3470,(R (R Z6894 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7668 u44 44) u108 108),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1253 u120 120),(R u37 Z2714 37),(R Z4811 u8 8)⟩,⟨Z498,Z1546,(R u121 Z2973 121),Z5405⟩,⟨Z714,(R u37 Z1970 37),Z3272,(R (R Z6636 u44 44) u108 108)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z2435,Z3620,Z7005⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z7778 u44 44) u108 108),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u27 Z1377 27),Z2784,Z4910⟩,⟨(R u91 Z557 91),(R u16 Z1620 16),(R u121 (R u91 Z3041 91) 121),Z5751⟩,⟨Z765,(R u121 Z2106 121),(R Z3311 u120 120),Z6729⟩,⟨(R u85 Z1130 85),(R u98 (R u82 Z2577 82) 98),Z3743,(R Z7062 u110 110)⟩⟩,⟨⟨⟨Z331,(R (R Z7827 u44 44) u108 108),Z331,Z331⟩,(R u27 Z1396 27),(R (R Z2856 u103 103) u120 120),(R Z5043 u120 120)⟩,⟨Z644,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u102 102),(R u121 Z3149 121),(R Z5870 u120 120)⟩,⟨(R u82 Z922 82),(R u37 Z2278 37),Z3378,Z6854⟩,⟨Z1168,Z2641,Z3823,(R (R Z7157 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z7337 u110 110),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1224 u8 8),Z2663,(R Z4762 u8 8)⟩,⟨(R u65 Z437 65),Z1496,(R u121 Z2937 121),Z5201⟩,⟨(R u16 Z683 16),(R u104 Z1851 104),Z3245,(R (R Z6468 u44 44) u108 108)⟩,⟨Z1022,Z2409,Z3546,(R (R Z6910 u44 44) u108 108)⟩⟩,⟨⟨⟨Z141,(R (R Z7672 u44 44) u108 108),Z141,Z141⟩,(R u121 (R u91 Z1284 91) 121),(R u101 (R u85 Z2736 85) 101),(R Z4856 u8 8)⟩,⟨(R Z507 u66 66),(R u27 Z1572 27),(R u121 Z2977 121),Z5432⟩,⟨(R (R Z723 u80 80) u110 110),(R u37 Z1974 37),Z3276,(R (R Z6640 u44 44) u108 108)⟩,⟨Z1109,(R u104 Z2469 104),Z3649,(R (R Z7018 u44 44) u108 108)⟩⟩,⟨⟨⟨Z247,(R Z7785 u110 110),Z247,Z247⟩,(R u91 Z1381 91),(R Z2804 u102 102),Z4919⟩,⟨(R u16 Z570 16),Z1650,(R Z3101 u108 108),Z5780⟩,⟨(R u16 Z778 16),Z2124,(R Z3316 u120 120),(R (R Z6741 u44 44) u108 108)⟩,⟨Z1135,(R u98 Z2581 98),Z3752,Z7114⟩⟩,⟨⟨⟨(R (R Z349 u69 69) u103 103),(R (R Z7831 u44 44) u108 108),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,(R u27 Z1402 27),Z2861,(R Z5051 u120 120)⟩,⟨(R Z666 u69 69),Z1787,Z3172,(R (R Z6074 u44 44) u108 108)⟩,⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R u37 Z2291 37),Z3385,(R (R Z6865 u44 44) u108 108)⟩,⟨Z1180,Z2647,Z3833,Z7177⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z7234,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u85 Z1188 85),Z2652,Z3859⟩,⟨Z385,(R u91 Z1425 91),Z2870,Z5083⟩,⟨(R u16 Z672 16),(R (R Z1812 u97 97) u103 103),Z3193,(R Z6146 u110 110)⟩,⟨(R u91 Z971 91),(R u101 Z2322 101),Z3415,(R Z6871 u110 110)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7378 u44 44) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1233,Z2670,(R Z4769 u8 8)⟩,⟨Z481,Z1528,(R u121 Z2942 121),Z5376⟩,⟨Z688,(R u37 Z1880 37),Z3260,(R (R Z6574 u44 44) u108 108)⟩,⟨(R u82 Z1031 82),Z2421,Z3572,(R Z6926 u110 110)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z7714 u44 44) u108 108),(R Z167 u8 8),(R Z167 u8 8)⟩,(R Z1329 u18 18),(R u101 (R u85 Z2746 85) 101),(R Z4891 u8 8)⟩,⟨(R u91 Z541 91),(R u91 Z1590 91),(R u57 (R u27 Z3003 27) 57),Z5735⟩,⟨(R u16 Z731 16),(R (R u104 (R Z2063 u102 102) 104) u120 120),Z3281,(R (R Z6648 u44 44) u108 108)⟩,⟨(R u85 Z1123 85),(R (R Z2537 u81 81) u97 97),Z3665,(R Z7024 u110 110)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z7820 u44 44) u108 108) u110 110),(R (R (R Z295 u66 66) u69 69) u102 102),(R (R (R Z295 u66 66) u69 69) u102 102)⟩,(R u91 Z1387 91),Z2827,(R Z4962 u120 120)⟩,⟨(R (R Z613 u80 80) u108 108),(R Z1658 u80 80),(R u121 Z3132 121),Z5850⟩,⟨(R u16 Z787 16),Z2170,Z3352,(R (R Z6822 u44 44) u108 108)⟩,⟨(R u82 Z1140 82),(R u98 (R u82 Z2587 82) 98),Z3799,Z7142⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z7272 u44 44) u108 108) u110 110),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1194,Z2656,Z3881⟩,⟨(R u104 Z395 104),Z1447,(R Z2880 u40 40),(R Z5144 u120 120)⟩,⟨Z676,Z1818,(R Z3208 u110 110),(R (R Z6205 u44 44) u108 108)⟩,⟨Z995,(R Z2353 u38 38),Z3446,Z6879⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7636 u44 44) u108 108),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1250 u120 120),Z2700,(R Z4796 u8 8)⟩,⟨Z489,Z1536,(R u57 Z2950 57),(R Z5399 u120 120)⟩,⟨Z702,(R u101 Z1901 101),Z3269,(R (R (R Z6630 u44 44) u108 108) u110 110)⟩,⟨(R u85 Z1083 85),(R Z2432 u103 103),Z3602,(R Z6986 u110 110)⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z7720 u110 110),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1350 82),(R Z2777 u38 38),(R Z4902 u8 8)⟩,⟨(R u91 Z550 91),(R u91 Z1597 91),(R u121 (R u91 Z3029 91) 121),(R Z5748 u120 120)⟩,⟨Z739,(R u121 Z2096 121),Z3294,(R Z6672 u110 110)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R u98 Z2570 98),Z3718,(R (R Z7046 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z322 u8 8),(R (R Z7824 u44 44) u108 108),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u91 Z1392 91),Z2850,(R Z5038 u120 120)⟩,⟨Z639,(R u98 Z1752 98),(R u121 Z3142 121),(R Z5857 u120 120)⟩,⟨(R u16 (R Z799 u8 8) 16),(R Z2219 u108 108),Z3373,Z6835⟩,⟨Z1157,Z2618,Z3816,(R (R Z7154 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R Z7276 u44 44) u108 108),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,Z1212,Z2660,(R Z4733 u8 8)⟩,⟨(R u1 Z411 1),Z1483,(R u121 Z2932 121),Z5184⟩,⟨Z680,(R u98 Z1847 98),Z3219,(R (R Z6268 u44 44) u108 108)⟩,⟨(R Z1011 u18 18),Z2388,Z3472,(R Z6895 u110 110)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z7669 u44 44) u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 (R u27 Z1258 27) 57),(R u101 Z2729 101),(R Z4812 u8 8)⟩,⟨Z501,Z1549,(R u121 Z2974 121),(R Z5408 u120 120)⟩,⟨(R (R Z719 u80 80) u110 110),(R u37 Z1971 37),Z3273,(R (R Z6637 u44 44) u108 108)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z2438,Z3642,Z7008⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z7779 u44 44) u108 108),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,(R u91 Z1378 91),(R (R Z2800 u102 102) u120 120),Z4914⟩,⟨(R u91 Z558 91),(R u16 Z1622 16),(R Z3075 u44 44),(R Z5775 u120 120)⟩,⟨Z768,(R u121 Z2109 121),(R Z3312 u120 120),Z6730⟩,⟨(R u85 Z1131 85),Z2578,Z3746,Z7109⟩⟩,⟨⟨⟨Z332,(R (R Z7828 u44 44) u108 108),Z332,Z332⟩,(R u27 Z1398 27),(R (R Z2857 u103 103) u120 120),Z5044⟩,⟨Z650,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102),(R u121 Z3150 121),(R (R Z6002 u44 44) u108 108)⟩,⟨(R u82 Z924 82),(R u37 Z2281 37),Z3380,Z6855⟩,⟨(R u85 Z1176 85),Z2642,Z3824,(R Z7159 u110 110)⟩⟩⟩,⟨⟨⟨⟨Z88,Z7340,Z88,Z88⟩,(R Z1225 u8 8),Z2664,(R Z4763 u8 8)⟩,⟨(R u65 Z441 65),Z1500,(R u121 Z2938 121),(R Z5204 u120 120)⟩,⟨(R u16 Z684 16),(R u104 (R u98 Z1856 98) 104),Z3246,(R (R Z6506 u44 44) u108 108)⟩,⟨(R u82 Z1026 82),Z2411,Z3550,(R Z6911 u110 110)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z7675 u110 110),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u121 (R u91 Z1293 91) 121),(R u101 Z2738 101),(R Z4858 u8 8)⟩,⟨(R Z509 u66 66),(R u91 Z1580 91),(R u121 Z2978 121),Z5461⟩,⟨Z724,(R u104 Z2055 104),Z3277,(R (R Z6642 u44 44) u108 108)⟩,⟨Z1110,(R (R (R Z2484 u80 80) u108 108) u110 110),Z3651,(R (R Z7019 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z7789,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u91 Z1382 91),(R (R Z2805 u102 102) u120 120),Z4930⟩,⟨(R u16 Z576 16),(R Z1653 u80 80),(R Z3102 u108 108),(R Z5783 u120 120)⟩,⟨(R u16 Z780 16),Z2136,Z3317,Z6745⟩,⟨Z1136,(R u98 (R u82 Z2583 82) 98),Z3756,(R (R Z7121 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u103 103),(R (R Z7832 u44 44) u108 108),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,(R u91 Z1421 91),Z2863,(R Z5052 u120 120)⟩,⟨(R Z668 u69 69),Z1788,Z3173,(R (R Z6076 u44 44) u108 108)⟩,⟨(R u82 (R (R Z934 u66 66) u81 81) 82),(R u101 Z2313 101),Z3386,(R (R Z6866 u44 44) u108 108)⟩,⟨Z1182,Z2648,Z3835,(R (R Z7181 u44 44) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7242 u110 110),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1189 85),Z2653,Z3866⟩,⟨(R u104 Z386 104),(R u91 Z1427 91),Z2872,(R Z5084 u120 120)⟩,⟨(R u16 Z673 16),(R (R Z1813 u97 97) u103 103),Z3199,(R Z6148 u110 110)⟩,⟨(R u91 Z980 91),(R Z2325 u110 110),Z3417,(R Z6872 u110 110)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z7379 u44 44) u108 108),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1244,Z2676,(R (R Z4780 u8 8) u120 120)⟩,⟨Z485,Z1530,(R u121 Z2943 121),Z5377⟩,⟨Z689,(R u37 Z1881 37),Z3263,(R (R Z6575 u44 44) u108 108)⟩,⟨Z1033,Z2424,Z3574,Z6928⟩⟩,⟨⟨⟨Z173,(R (R Z7715 u44 44) u108 108),Z173,Z173⟩,(R Z1331 u18 18),Z2753,(R (R Z4894 u8 8) u120 120)⟩,⟨(R u91 Z544 91),(R u91 Z1591 91),(R u57 (R u27 Z3012 27) 57),Z5736⟩,⟨(R u16 Z732 16),(R u57 Z2067 57),Z3282,(R (R Z6652 u44 44) u108 108)⟩,⟨(R u85 Z1124 85),Z2541,Z3666,Z7033⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z7821 u44 44) u108 108) u110 110),(R (R (R Z296 u66 66) u69 69) u102 102),(R (R (R Z296 u66 66) u69 69) u102 102)⟩,(R u91 Z1388 91),Z2829,Z5005⟩,⟨(R (R Z614 u80 80) u108 108),(R u37 (R u1 Z1672 1) 37),(R u121 Z3136 121),Z5851⟩,⟨(R u16 Z789 16),(R Z2193 u44 44),Z3353,Z6830⟩,⟨Z1141,Z2594,Z3810,Z7143⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7273 u44 44) u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1199,Z2657,Z3886⟩,⟨(R u104 Z398 104),(R u85 Z1475 85),(R u57 Z2929 57),(R Z5174 u120 120)⟩,⟨Z677,Z1828,(R Z3209 u110 110),(R (R Z6207 u44 44) u108 108)⟩,⟨Z999,(R Z2354 u38 38),Z3449,Z6880⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7653 u44 44) u108 108),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1251 u120 120),(R u37 Z2703 37),(R Z4808 u8 8)⟩,⟨Z492,Z1542,(R u57 Z2953 57),Z5403⟩,⟨Z703,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z3270,(R (R (R Z6632 u44 44) u108 108) u110 110)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z2433 u103 103),Z3603,(R (R Z7002 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R (R Z7776 u44 44) u108 108) u110 110),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1351 82),(R Z2778 u38 38),Z4904⟩,⟨(R u91 Z554 91),(R u91 Z1598 91),(R u121 (R u91 Z3038 91) 121),(R Z5749 u120 120)⟩,⟨Z761,(R u121 Z2100 121),Z3296,Z6722⟩,⟨(R u85 (R u82 Z1128 82) 85),(R u98 Z2573 98),Z3724,(R Z7047 u110 110)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z7825 u44 44) u108 108),(R Z323 u8 8),(R Z323 u8 8)⟩,(R u91 Z1393 91),(R (R Z2853 u103 103) u120 120),Z5039⟩,⟨Z640,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R u121 Z3143 121),(R Z5863 u120 120)⟩,⟨(R u16 (R Z801 u8 8) 16),(R Z2220 u108 108),Z3375,Z6837⟩,⟨Z1158,Z2632,Z3817,(R (R Z7155 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7277 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1216,Z2661,(R (R Z4747 u8 8) u120 120)⟩,⟨(R u1 Z415 1),(R u85 Z1487 85),(R u121 Z2934 121),(R Z5187 u120 120)⟩,⟨Z681,(R u98 Z1848 98),Z3233,(R Z6272 u110 110)⟩,⟨(R u82 Z1016 82),Z2404,Z3508,Z6901⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7670 u44 44) u108 108),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 (R u27 Z1269 27) 57),(R u101 Z2732 101),(R Z4852 u8 8)⟩,⟨Z504,(R u27 Z1559 27),(R u121 Z2975 121),Z5409⟩,⟨(R (R Z720 u80 80) u110 110),(R u37 Z1972 37),Z3274,(R (R Z6638 u44 44) u108 108)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u16 Z2439 16),Z3644,(R (R (R Z7016 u44 44) u108 108) u110 110)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z7780 u44 44) u108 108),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,(R u91 Z1379 91),(R (R Z2802 u102 102) u120 120),(R Z4917 u120 120)⟩,⟨Z560,(R u16 Z1626 16),(R Z3077 u44 44),Z5776⟩,⟨(R Z771 u80 80),(R Z2112 u97 97),(R Z3314 u120 120),Z6736⟩,⟨(R u82 Z1132 82),(R u98 Z2579 98),Z3749,(R (R Z7111 u44 44) u108 108)⟩⟩,⟨⟨⟨Z334,(R (R Z7829 u44 44) u108 108),Z334,Z334⟩,(R u27 Z1399 27),(R Z2858 u103 103),(R Z5047 u120 120)⟩,⟨Z654,Z1765,Z3158,(R (R Z6004 u44 44) u108 108)⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),(R u37 Z2284 37),Z3382,(R (R (R Z6863 u44 44) u108 108) u110 110)⟩,⟨(R u85 Z1177 85),Z2644,Z3826,(R Z7160 u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z7346 u44 44) u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1226 u8 8),Z2665,(R (R Z4764 u8 8) u120 120)⟩,⟨(R u65 Z450 65),Z1513,(R u121 Z2939 121),Z5261⟩,⟨(R u16 Z685 16),(R u104 (R u98 Z1857 98) 104),Z3251,(R (R Z6508 u44 44) u108 108)⟩,⟨(R u82 Z1027 82),Z2412,Z3551,Z6921⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z7698 u44 44) u108 108),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u121 (R u91 Z1296 91) 121),(R u101 Z2740 101),(R Z4886 u8 8)⟩,⟨(R Z510 u66 66),(R u91 Z1584 91),(R u121 Z2980 121),(R Z5504 u120 120)⟩,⟨(R u16 Z726 16),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u120 120),Z3278,(R (R Z6644 u44 44) u108 108)⟩,⟨Z1111,(R u57 Z2490 57),Z3652,(R (R Z7020 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z7795,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u91 Z1383 91),Z2806,Z4945⟩,⟨(R u16 Z577 16),(R Z1655 u80 80),(R Z3103 u108 108),(R Z5847 u120 120)⟩,⟨(R u16 Z781 16),(R u98 Z2152 98),Z3326,(R (R Z6757 u44 44) u108 108)⟩,⟨Z1137,(R u98 Z2584 98),Z3757,(R Z7122 u110 110)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R u91 Z1422 91),Z2864,Z5062⟩,⟨(R Z669 u69 69),Z1791,Z3174,(R Z6080 u110 110)⟩,⟨(R u27 Z945 27),(R u101 Z2316 101),Z3388,(R (R Z6867 u44 44) u108 108)⟩,⟨Z1184,Z2649,Z3841,(R Z7182 u110 110)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z7258 u44 44) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1190 85),Z2654,Z3868⟩,⟨(R u104 Z389 104),(R u91 Z1428 91),Z2874,Z5085⟩,⟨(R u16 Z674 16),(R (R Z1814 u97 97) u103 103),(R Z3205 u110 110),Z6150⟩,⟨(R u91 Z982 91),Z2330,Z3441,Z6875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7380 u44 44) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1248,Z2677,(R Z4793 u8 8)⟩,⟨Z486,Z1532,(R u121 Z2944 121),(R Z5378 u120 120)⟩,⟨Z690,(R u37 Z1885 37),Z3264,(R (R Z6576 u44 44) u108 108)⟩,⟨Z1040,(R Z2429 u103 103),Z3577,(R (R Z6975 u44 44) u108 108)⟩⟩,⟨⟨⟨Z186,(R (R Z7716 u44 44) u108 108),Z186,Z186⟩,(R u82 Z1344 82),(R Z2774 u38 38),(R Z4895 u8 8)⟩,⟨(R u91 Z546 91),(R u91 Z1592 91),(R u57 (R u27 Z3014 27) 57),Z5737⟩,⟨(R u16 Z733 16),(R u57 Z2076 57),Z3283,(R Z6660 u110 110)⟩,⟨(R u85 Z1125 85),(R (R Z2565 u18 18) u34 34),Z3668,Z7041⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z7822 u44 44) u108 108) u110 110),(R (R (R Z298 u66 66) u69 69) u102 102),(R (R (R Z298 u66 66) u69 69) u102 102)⟩,(R u91 Z1390 91),Z2830,(R Z5008 u120 120)⟩,⟨(R (R Z616 u80 80) u108 108),(R u37 (R u1 Z1677 1) 37),(R u121 Z3137 121),(R Z5853 u120 120)⟩,⟨(R u16 Z793 16),Z2207,Z3357,(R (R Z6832 u44 44) u108 108)⟩,⟨Z1148,Z2600,Z3811,(R (R (R Z7152 u44 44) u108 108) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7274 u44 44) u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1201,Z2658,(R Z4023 u8 8)⟩,⟨(R Z400 u80 80),(R u85 Z1481 85),(R u121 Z2930 121),Z5178⟩,⟨Z678,(R (R (R Z1844 u34 34) u40 40) u44 44),(R Z3210 u110 110),(R (R Z6208 u44 44) u108 108)⟩,⟨Z1006,(R Z2355 u38 38),Z3469,Z6883⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z7667 u44 44) u108 108) u110 110),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1252 u120 120),(R u37 Z2712 37),(R Z4810 u8 8)⟩,⟨Z495,Z1545,(R u57 Z2956 57),(R Z5404 u120 120)⟩,⟨Z705,(R u37 Z1969 37),Z3271,(R (R Z6634 u44 44) u108 108)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z2434 u103 103),Z3613,(R Z7003 u110 110)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z7777 u44 44) u108 108),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1356,(R Z2779 u38 38),Z4906⟩,⟨(R u91 Z555 91),Z1606,(R u121 (R u91 Z3040 91) 121),Z5750⟩,⟨Z764,(R u121 Z2102 121),Z3297,(R (R Z6724 u44 44) u108 108)⟩,⟨(R u85 Z1129 85),(R u82 Z2574 82),Z3742,(R (R Z7061 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z7826 u44 44) u108 108),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u27 Z1395 27),(R (R Z2855 u103 103) u120 120),Z5042⟩,⟨Z642,(R (R u98 (R (R Z1760 u66 66) u97 97) 98) u102 102),(R u121 Z3144 121),(R Z5869 u120 120)⟩,⟨(R u16 (R Z803 u8 8) 16),Z2276,Z3376,(R (R Z6849 u44 44) u108 108)⟩,⟨Z1167,Z2639,Z3820,(R (R Z7156 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z7336 u44 44) u108 108),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1219,Z2662,(R Z4751 u8 8)⟩,⟨(R u65 Z434 65),(R u85 Z1493 85),(R u121 Z2935 121),(R Z5189 u120 120)⟩,⟨(R u16 Z682 16),(R u104 Z1850 104),Z3239,(R (R Z6466 u44 44) u108 108)⟩,⟨(R u82 Z1018 82),Z2406,Z3545,Z6906⟩⟩,⟨⟨⟨Z139,(R (R Z7671 u44 44) u108 108),Z139,Z139⟩,(R u57 (R u27 Z1270 27) 57),(R u101 Z2734 101),(R (R Z4855 u8 8) u120 120)⟩,⟨(R Z506 u66 66),(R u27 Z1570 27),(R u121 Z2976 121),(R Z5412 u120 120)⟩,⟨(R (R Z721 u80 80) u110 110),(R u37 Z1973 37),Z3275,(R (R Z6639 u44 44) u108 108)⟩,⟨Z1095,(R u16 Z2451 16),Z3645,(R (R Z7017 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z7781 u44 44) u108 108),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u91 Z1380 91),(R (R Z2803 u102 102) u120 120),Z4918⟩,⟨Z565,Z1641,(R Z3099 u108 108),(R Z5779 u120 120)⟩,⟨(R Z773 u80 80),Z2117,(R Z3315 u120 120),Z6737⟩,⟨(R u82 Z1134 82),(R u82 Z2580 82),Z3750,(R Z7112 u110 110)⟩⟩,⟨⟨⟨(R (R Z348 u69 69) u103 103),(R (R Z7830 u44 44) u108 108),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,(R u27 Z1400 27),Z2860,Z5048⟩,⟨Z660,Z1786,Z3166,Z6060⟩,⟨(R u82 (R (R Z932 u66 66) u81 81) 82),(R u37 Z2285 37),Z3384,(R (R Z6864 u44 44) u108 108)⟩,⟨(R u85 Z1178 85),Z2645,Z3830,Z7169⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R (R Z7363 u44 44) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1227 u8 8),Z2666,(R Z4765 u8 8)⟩,⟨Z455,Z1524,(R u121 Z2940 121),(R Z5294 u120 120)⟩,⟨(R u16 Z686 16),(R u104 Z1863 104),Z3258,(R Z6512 u110 110)⟩,⟨(R u82 Z1028 82),Z2418,Z3563,Z6923⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z7712 u44 44) u108 108) u110 110),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1307,(R u101 (R u85 Z2742 85) 101),(R Z4888 u8 8)⟩,⟨(R u27 Z518 27),(R u91 Z1585 91),(R u121 Z2981 121),(R Z5634 u120 120)⟩,⟨(R u16 Z728 16),(R (R u104 (R (R Z2060 u102 102) u103 103) 104) u120 120),Z3279,(R (R Z6646 u44 44) u108 108)⟩,⟨Z1115,(R u121 Z2516 121),Z3661,(R (R Z7021 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R (R Z7818 u44 44) u108 108) u110 110),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u91 Z1384 91),Z2819,(R Z4948 u120 120)⟩,⟨Z593,(R Z1656 u80 80),(R u57 Z3106 57),(R Z5848 u120 120)⟩,⟨(R u16 Z783 16),(R u98 Z2163 98),Z3341,Z6761⟩,⟨(R u82 Z1138 82),(R u82 Z2585 82),Z3775,(R (R Z7138 u44 44) u108 108)⟩⟩,⟨⟨Z382,(R u91 Z1423 91),Z2866,Z5066⟩,⟨(R Z670 u69 69),Z1799,Z3175,(R (R Z6142 u44 44) u108 108)⟩,⟨(R u91 Z967 91),(R u101 Z2317 101),Z3390,(R (R Z6868 u44 44) u108 108)⟩,⟨(R u85 Z1186 85),Z2650,Z3854,(R (R Z7231 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16058 ok16058)
