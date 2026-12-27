import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s28720 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 99517413499013) (lf 7895981166252251250712) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862567457) (lf 7305550241306580729868) (lf 70922862567457) (lf 70922862567457)) (lf 136904835899561)) (node (node (lf 106507) (lf 1638595) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 1035937876733116456) (lf 33538393350157) (lf 33538393350157)) (node (lf 1941709) (lf 8117360104038119899150) (lf 1941709) (lf 1941709)) (lf 1728691)) (node (node (lf 32437673631771) (lf 138551888470140) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532083) (lf 1135043458961997944) (lf 1532083) (lf 1532083)) (node (lf 1549304248956272664) (lf 8117459193125526880288) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 141304224768189)) (node (node (lf 105014166282383) (lf 13423181868) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738222026797) (lf 2023534) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510338141) (lf 14899069022) (lf 6510338141) (lf 6510338141)) (lf 1157564758855778496))) (node (node (node (lf 1335443) (lf 3195229) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 8265096191712208519192) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695649) (lf 90169349013516) (lf 141300197695649) (lf 141300197695649)) (lf 8389501029)) (node (node (lf 9961593105864873598986) (lf 1135014318682636312) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 15906218125) (lf 8264952087519248678956) (lf 15906218125) (lf 15906218125)) (node (lf 13893165199) (lf 6936696432321592819738) (lf 13893165199) (lf 13893165199)) (lf 16980549813)) (node (node (lf 1286173) (lf 85772107743256) (lf 1286173) (lf 1286173)) (node (lf 1515687) (lf 9127223304) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 8707709969688055742500) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513900345000124)) (node (node (lf 35736342732825) (lf 136351925076026) (lf 35736342732825) (lf 35736342732825)) (node (lf 95509714830349899919622172) (lf 8559919828922833928200) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15101304993) (lf 9445795936206219739228) (lf 15101304993) (lf 15101304993)) (lf 3293453))) (node (node (node (lf 1543577607) (lf 3309935) (lf 1543577607) (lf 1543577607)) (node (lf 128104984289447) (lf 6862963500321660567580) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736546106338197510) (lf 108861046964236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7449927727)) (node (node (lf 5704687645) (lf 1116999921246863400) (lf 5704687645) (lf 5704687645)) (node (lf 11879702695) (lf 7896017207143898185774) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 120956614574106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141303956185273)) (node (node (lf 51131384602653) (lf 92369446043676) (lf 51131384602653) (lf 51131384602653)) (node (lf 3825639449) (lf 1112511164086730778) (lf 3825639449) (lf 3825639449)) (node (lf 123709890928797) (lf 127555160834096) (lf 123709890928797) (lf 123709890928797)) (lf 70927023841377)) (node (node (lf 123705863938201) (lf 125358553464916) (lf 123705863938201) (lf 123705863938201)) (node (lf 139101174472861) (lf 8707583853505326350344) (lf 139101174472861) (lf 139101174472861)) (lf 134705812644005) (lf 3326235))) (node (node (node (lf 1188963496369373188) (lf 3416479) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8560118009301034107016) (lf 8265105201110486532124) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 647179) (lf 999876090472939532) (lf 647179) (lf 647179)) (lf 1007733)) (node (node (lf 14429642887) (lf 1135014320561684532) (lf 14429642887) (lf 14429642887)) (node (lf 4362477613) (lf 9371900858127027437632) (lf 4362477613) (lf 4362477613)) (node (lf 1108007568553951382) (lf 96767761055776) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17114816699)) (node (node (lf 990895282853224602) (lf 123155906297886) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 16711622825) (lf 12617932860) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664121374) (lf 12617367612) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926620958785)) (node (node (lf 55528357437477) (lf 5829873772398985314328) (lf 55528357437477) (lf 55528357437477)) (node (lf 8523341883) (lf 9127706632) (lf 8523341883) (lf 8523341883)) (lf 1908841) (lf 3424565)))) (node (node (node (node (lf 548871) (lf 3293511) (lf 548871) (lf 548871)) (node (lf 8412526040113757855906) (lf 8412526029114077249560) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 96718788228421268288241696) (lf 5903651734897633214476) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1117020816129425576)) (node (node (lf 1206980094170578948) (lf 15302418532) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 59927477723173) (lf 9150539916047970631720) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480269) (lf 120955809267726) (lf 15906480269) (lf 15906480269)) (lf 8121131109)) (node (node (lf 85232590957988797898440714) (lf 1026943873429831776) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094074917) (lf 9150548947436481200212) (lf 4094074917) (lf 4094074917)) (node (lf 6241869851) (lf 990879886334459936) (lf 6241869851) (lf 6241869851)) (lf 141304224719085)) (node (node (lf 105014032031887) (lf 136350985551916) (lf 105014032031887) (lf 105014032031887)) (node (lf 33539064504349) (lf 1044956071842349148) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510338081) (lf 140753058660456) (lf 6510338081) (lf 6510338081)) (lf 3547567))) (node (node (node (lf 1089541) (lf 3162463) (lf 1089541) (lf 1089541)) (node (lf 8486285992611741450374) (lf 9371900836136794882072) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545760) (lf 8707601870102859120652) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 13429788191944845590572)) (node (node (lf 113261375774854) (lf 954870333855924252) (lf 113261375774854) (lf 113261375774854)) (node (lf 103915728511117) (lf 9297996777246626889772) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159128408264) (lf 90170288537626) (lf 123159128408264) (lf 123159128408264)) (lf 9298276040562678857908)) (node (node (lf 51129505521691) (lf 98966247473176) (lf 51129505521691) (lf 51129505521691)) (node (lf 1466535) (lf 806222408020246540) (lf 1466535) (lf 1466535)) (node (lf 68725987057693) (lf 127554355527716) (lf 68725987057693) (lf 68725987057693)) (lf 70927023726687)) (node (node (lf 10625756950164884652056) (lf 123158187999296) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139101174472891) (lf 5903597689503081414664) (lf 139101174472891) (lf 139101174472891)) (node (lf 6913040483) (lf 9445795942803289505896) (lf 6913040483) (lf 6913040483)) (lf 3244303))) (node (node (node (lf 2617368583) (lf 3539315) (lf 2617368583) (lf 2617368583)) (node (lf 128104984289445) (lf 9297933718055750565916) (lf 128104984289445) (lf 128104984289445)) (node (lf 127008023044231) (lf 129751768203276) (lf 127008023044231) (lf 127008023044231)) (lf 7449976937)) (node (node (lf 10182981059645284696068) (lf 878307491996762156) (lf 10182981059645284696068) (lf 10182981059645284696068)) (node (lf 105015240155279) (lf 9297996781644673400884) (lf 105015240155279) (lf 105015240155279)) (node (lf 761941) (lf 10335666202) (lf 761941) (lf 761941)) (lf 1121531563521933496)) (node (node (lf 51131384569869) (lf 105563585773596) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120705081) (lf 10738393120) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 8560181059691454447664) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023808577)) (node (node (lf 1008894837821505688) (lf 139652204838996) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 139100905906333) (lf 8117306057544056471560) (lf 139100905906333) (lf 139100905906333)) (lf 1099005867797004452) (lf 3277089))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772115117) (lf 9298275991627431346204) (lf 15772115117) (lf 15772115117)) (node (lf 1695949) (lf 9445795892225754628108) (lf 1695949) (lf 1695949)) (lf 2056437)) (node (node (lf 270361) (lf 1008913531397734458) (lf 270361) (lf 270361)) (node (lf 106114751783085) (lf 9298276011418640646208) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272597) (lf 8707655924293503942688) (lf 6510272597) (lf 6510272597)) (lf 68727732019293)) (node (node (lf 1302559) (lf 138549069316126) (lf 1302559) (lf 1302559)) (node (lf 11585104751533025091634) (lf 16577691740) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140202833862871) (lf 122059079008326) (lf 140202833862871) (lf 140202833862871)) (lf 141304359002305)) (node (node (lf 88255274414894044227608610) (lf 7822122132363240767512) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575599) (lf 8707854069482969071624) (lf 12953575599) (lf 12953575599)) (lf 8121032807) (lf 3522871)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 8265006119719660945432) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557171377) (lf 693631315811188748) (lf 106115557171377) (lf 106115557171377)) (lf 1925227)) (node (node (lf 94568470126724) (lf 17047249022) (lf 94568470126724) (lf 94568470126724)) (node (lf 12685025453) (lf 9298167911833444024360) (lf 12685025453) (lf 12685025453)) (node (lf 5302181903) (lf 9530359822) (lf 5302181903) (lf 5302181903)) (lf 8389566549)) (node (node (lf 120409073885339) (lf 1117018065000661092) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571364) (lf 9371954913417183887446) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14832853203) (lf 6936768495413189017636) (lf 14832853203) (lf 14832853203)) (lf 141304224653501)) (node (node (lf 7010483411371519295630) (lf 13423198254) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723570860061) (lf 1153057309192093790) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313249) (lf 8560280150977884684358) (lf 70925010313249) (lf 70925010313249)) (lf 3227913))) (node (node (node (lf 106501) (lf 3318163) (lf 106501) (lf 106501)) (node (lf 57727649128485) (lf 9150593950447406153752) (lf 57727649128485) (lf 57727649128485)) (node (lf 581699) (lf 8117360102938608271372) (lf 581699) (lf 581699)) (lf 1135037413930598604)) (node (node (lf 188435) (lf 1116999920441557020) (lf 188435) (lf 188435)) (node (lf 130304812884133) (lf 1144024268058640428) (lf 130304812884133) (lf 130304812884133)) (node (lf 15034073288) (lf 8117360110635189665818) (lf 15034073288) (lf 15034073288)) (lf 2040055)) (node (node (lf 33537051025421) (lf 116558433779736) (lf 33537051025421) (lf 33537051025421)) (node (lf 2023615) (lf 12013633548) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861148) (lf 8191345250811324891172) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 1153061709118619870)) (node (node (lf 10625756967207516209176) (lf 14228717652) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103916399599773) (lf 8191047997842755108872) (lf 103916399599773) (lf 103916399599773)) (lf 8634112179769926238370) (lf 3195157))) (node (node (node (lf 11208302727) (lf 3424633) (lf 11208302727) (lf 11208302727)) (node (lf 101716705222793) (lf 7084387479601361141788) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486466154191170060422) (lf 8707754992490189996044) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449944113)) (node (node (lf 10268893331) (lf 1135014320024813612) (lf 10268893331) (lf 10268893331)) (node (lf 1450033) (lf 9298023806540972556346) (lf 1450033) (lf 1450033)) (node (lf 16376307922) (lf 8707863086577828479002) (lf 16376307922) (lf 16376307922)) (lf 8389615675)) (node (node (lf 103914386186381) (lf 123155772080156) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526453) (lf 135800424349728) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 990888682427482160) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8658067577)) (node (node (lf 1335331) (lf 136354475212896) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401632412) (lf 103363220307976) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 61029942616135) (lf 3260709))) (node (node (node (lf 110511187370117) (lf 13087506460) (lf 110511187370117) (lf 110511187370117)) (node (lf 128654538801314) (lf 8264898036627138740254) (lf 128654538801314) (lf 128654538801314)) (node (lf 1695939) (lf 8707556835206096961550) (lf 1695939) (lf 1695939)) (lf 2056439)) (node (node (lf 101715631349897) (lf 963877535526600768) (lf 101715631349897) (lf 101715631349897)) (node (lf 864788446912544936) (lf 1117009269243183188) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6510272537) (lf 846764698258341920) (lf 6510272537) (lf 6510272537)) (lf 70926889361469)) (node (node (lf 52229017165839) (lf 123156577386536) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685107355) (lf 16577708126) (lf 12685107355) (lf 12685107355)) (node (lf 122610245099679) (lf 140750776959046) (lf 122610245099679) (lf 122610245099679)) (lf 141304224751841)) (node (node (lf 99517145063587) (lf 9371648634557661675544) (lf 99517145063587) (lf 99517145063587)) (node (lf 12819325087) (lf 999873891449683976) (lf 12819325087) (lf 12819325087)) (lf 66527500738601) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3211609) (lf 1597573) (lf 1597573)) (node (lf 11342766243) (lf 1008916277895102488) (lf 11342766243) (lf 11342766243)) (node (lf 141300197728433) (lf 8117288045344570212364) (lf 141300197728433) (lf 141300197728433)) (lf 1941739)) (node (node (lf 918828892453707908) (lf 954846689523949592) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11611185293) (lf 9298275998224501112872) (lf 11611185293) (lf 11611185293)) (node (lf 1695943) (lf 990869990729809934) (lf 1695943) (lf 1695943)) (lf 16712114389)) (node (node (lf 981871590655615122) (lf 1135033563021803622) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1098981675319574692) (lf 806221308240166920) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16846151899) (lf 8191147092427720228900) (lf 16846151899) (lf 16846151899)) (lf 139104664395965)) (node (node (lf 8191210140627843072142) (lf 105565599039546) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221912093) (lf 6493884492663606050824) (lf 35738221912093) (lf 35738221912093)) (node (lf 17248821471) (lf 999920070938050652) (lf 17248821471) (lf 17248821471)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3359079) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 9150620972045170425880) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1728707) (lf 103363488743436) (lf 1728707) (lf 1728707)) (lf 9298226494919463764140)) (node (node (lf 945853788618670227) (lf 954870334661230632) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1433647) (lf 9298113870836938735660) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 8117414153830718210074) (lf 14295916691) (lf 14295916691)) (lf 8658034793)) (node (node (lf 4093911069) (lf 136349643374616) (lf 4093911069) (lf 4093911069)) (node (lf 9076653869361316282518) (lf 1044933529236733964) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218715) (lf 8707709976285125509168) (lf 139103322218715) (lf 139103322218715)) (lf 1148555360443547838)) (node (node (lf 106113677910169) (lf 16644636792) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138589) (lf 87970057289736) (lf 106115557138589) (lf 106115557138589)) (lf 130307766132963) (lf 3162395))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (node (lf 6789194545579406164104) (lf 9298023790048298139676) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595147913) (lf 990868891218182156) (lf 128106595147913) (lf 128106595147913)) (lf 8657936433)) (node (node (lf 10671546515) (lf 1008913530995081268) (lf 10671546515) (lf 10671546515)) (node (lf 3288719401) (lf 954873085050912832) (lf 3288719401) (lf 3288719401)) (node (lf 6376054855) (lf 90170691190816) (lf 6376054855) (lf 6376054855)) (lf 16980599003)) (node (node (lf 121506840682637) (lf 138548935098396) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526441) (lf 12013928496) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 120958896275516) (lf 69825498701855) (lf 69825498701855)) (lf 8658067521)) (node (node (lf 1368227) (lf 136354877866086) (lf 1368227) (lf 1368227)) (node (lf 4362592315) (lf 120955406614536) (lf 4362592315) (lf 4362592315)) (lf 1108013067185963174) (lf 3457321))) (node (node (node (lf 900803497552822404) (lf 13087653934) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1417261) (lf 7822257249148155150376) (lf 1417261) (lf 1417261)) (node (lf 1925315) (lf 8560009904213916385294) (lf 1925315) (lf 1925315)) (lf 2056403)) (node (node (lf 101165338640520) (lf 1116999922857476160) (lf 101165338640520) (lf 101165338640520)) (node (lf 105564995944616) (lf 1117015866312949856) (lf 105564995944616) (lf 105564995944616)) (node (lf 8120868889) (lf 127554087092256) (lf 8120868889) (lf 8120868889)) (lf 114852675792889672658419772)) (node (node (lf 88521357615247) (lf 138549740404776) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 16577790056) (lf 16845856923) (lf 16845856923)) (node (lf 9371954918371161129118) (lf 14764851292) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 1157564759124410592)) (node (node (lf 95119098552453) (lf 7895963151853741735960) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325151) (lf 9445795890026731372552) (lf 17114325151) (lf 17114325151)) (lf 136904835915977) (lf 3408193))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 125906229502117) (lf 8264916047727113371672) (lf 125906229502117) (lf 125906229502117)) (node (lf 35737953509409) (lf 8190993956846249820172) (lf 35737953509409) (lf 35737953509409)) (lf 128108474212521)) (node (node (lf 122891) (lf 14228676692) (lf 122891) (lf 122891)) (node (lf 59927477755949) (lf 1117002670025932840) (lf 59927477755949) (lf 59927477755949)) (node (lf 1679501) (lf 103363622961166) (lf 1679501) (lf 1679501)) (lf 9224480056518695862450)) (node (node (lf 85231410240267290920763402) (lf 1117009268907638868) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 1144050658216755320) (lf 1466531) (lf 1466531)) (node (lf 1549304248956256280) (lf 8560181050895361425440) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 139105067180253)) (node (node (lf 122606352326799) (lf 116559775957036) (lf 122606352326799) (lf 122606352326799)) (node (lf 35738222026781) (lf 17181335680) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010329693) (lf 140752387571806) (lf 70925010329693) (lf 70925010329693)) (lf 1157563659344150720))) (node (node (node (lf 1597587) (lf 3244381) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 8412670144302153367576) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 7305649320498383061004) (lf 141300197630113) (lf 141300197630113)) (lf 7315693613)) (node (node (lf 81605370723245044522893318) (lf 1144021517937393688) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 103915728511141) (lf 8486313016404165951532) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972559) (lf 87971265249306) (lf 14966972559) (lf 14966972559)) (lf 16443547861)) (node (node (lf 2214830107) (lf 86871619387416) (lf 2214830107) (lf 2214830107)) (node (lf 1515671) (lf 12013600776) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 108862657576996) (lf 1810525) (lf 1810525)) (lf 9445872513899808129212)) (node (node (lf 53328528777241) (lf 138550948364346) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187765) (lf 8707493781512778776584) (lf 106115557187765) (lf 106115557187765)) (node (lf 141302345474209) (lf 8707908159957497610334) (lf 141302345474209) (lf 141302345474209)) (lf 3326221))) (node (node (node (lf 2617319431) (lf 3441009) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402121) (lf 7084324429206577840156) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821735768159698950) (lf 120955675049996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8523735087)) (node (node (lf 10182836931263069306884) (lf 1135014319756378152) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 12819243183) (lf 954873083842953262) (lf 12819243183) (lf 12819243183)) (node (lf 1744981) (lf 122056126218266) (lf 1744981) (lf 1744981)) (lf 1153058410315284712)) (node (node (lf 4093878285) (lf 94568469331996) (lf 4093878285) (lf 4093878285)) (node (lf 8120639541) (lf 1112479278651703328) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218701) (lf 129754184122416) (lf 139103322218701) (lf 139103322218701)) (lf 70927023841345)) (node (node (lf 123708011454621) (lf 126458065109076) (lf 123708011454621) (lf 123708011454621)) (node (lf 103915996946589) (lf 6493992579054663139336) (lf 103915996946589) (lf 103915996946589)) (lf 134706081079461) (lf 3178785))) (node (node (node (lf 1188972292462395396) (lf 3441021) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11745468579) (lf 9150593952646429409308) (lf 11745468579) (lf 11745468579)) (node (lf 745539) (lf 9445732841830971326476) (lf 745539) (lf 745539)) (lf 1007715)) (node (node (lf 7895918115861830975622) (lf 1144021519816441908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362477609) (lf 9150593972437638709312) (lf 4362477609) (lf 4362477609)) (node (lf 1108003719927611542) (lf 7305703374689027883040) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16846119099)) (node (node (lf 8117414157133615939724) (lf 125354929586206) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16711622809) (lf 16577429564) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424395685918) (lf 140750105870396) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 8657838145)) (node (node (lf 55528894308389) (lf 6420169582758764707864) (lf 55528894308389) (lf 55528894308389)) (node (lf 4228243487) (lf 140746616209416) (lf 4228243487) (lf 4228243487)) (lf 7047274597) (lf 3473717)))) (node (node (node (node (lf 155659) (lf 3342663) (lf 155659) (lf 155659)) (node (lf 8412490009117514285188) (lf 9150395792063801491480) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691421857) (lf 6936669403027247153164) (lf 106115691421857) (lf 106115691421857)) (lf 1049465172316979368)) (node (node (lf 1206988890263601156) (lf 15436636262) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 59926403915789) (lf 8265105207707556298792) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695823) (lf 122055320911886) (lf 1695823) (lf 1695823)) (lf 8121131093)) (node (node (lf 87421711769747) (lf 1117015865977405536) (lf 87421711769747) (lf 87421711769747)) (node (lf 93091568025198314593337380) (lf 9150593983432754987092) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6376087579) (lf 8560289137286418513952) (lf 6376087579) (lf 6376087579)) (lf 141304224719069)) (node (node (lf 122606218076303) (lf 138550008840236) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570860085) (lf 1112516666074136668) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329633) (lf 15838593132) (lf 70925010329633) (lf 70925010329633)) (lf 3383707))) (node (node (node (lf 872488965) (lf 3211615) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 8265105198911463276568) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595480224) (lf 6936768482219049484300) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 139104127639781)) (node (node (lf 113261375897743) (lf 1008913529384468508) (lf 113261375897743) (lf 113261375897743)) (node (lf 130304812916909) (lf 9150449846254446313516) (lf 130304812916909) (lf 130304812916909)) (node (lf 123159128408264) (lf 8117306067439661121562) (lf 123159128408264) (lf 123159128408264)) (lf 991351)) (node (node (lf 1946378253) (lf 102264782405656) (lf 1946378253) (lf 1946378253)) (node (lf 1466519) (lf 806229005090111500) (lf 1466519) (lf 1466519)) (node (lf 68725718556701) (lf 129753378816036) (lf 68725718556701) (lf 68725718556701)) (lf 115457138711704186634747966)) (node (node (lf 87046201075363972919820312) (lf 136352327729216) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 103916399665325) (lf 78074452492296) (lf 103916399665325) (lf 103916399665325)) (lf 15504023779) (lf 3260687))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 6862999529118679597084) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486466157489772093634) (lf 9396142092) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 8657952877)) (node (node (lf 10182981059645553131524) (lf 109962706051116) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 11745419407) (lf 9298023803242437673012) (lf 11745419407) (lf 11745419407)) (node (lf 134155184283858) (lf 140747824168986) (lf 134155184283858) (lf 134155184283858)) (lf 1153058410315186360)) (node (node (lf 88521223397517) (lf 13423050780) (lf 88521223397517) (lf 88521223397517)) (node (lf 3825541145) (lf 16577200160) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 8191345257408394657840) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8658083937)) (node (node (lf 1008911880453079196) (lf 123159664394326) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7084401006900703232156) (lf 96766150443016) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1099008066820260004) (lf 3326241))) (node (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772016803) (lf 9372062967922403770396) (lf 15772016803) (lf 15772016803)) (node (lf 1679555) (lf 1152998479011627020) (lf 1679555) (lf 1679555)) (lf 2007267)) (node (node (lf 204809) (lf 1144021520219095098) (lf 204809) (lf 204809)) (node (lf 106114751783081) (lf 9372062987713613070400) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120885333) (lf 103364830920736) (lf 8120885333) (lf 8120885333)) (lf 68727731888189)) (node (node (lf 18144022454287) (lf 139648580960286) (lf 18144022454287) (lf 18144022454287)) (node (lf 94905178124558541550665754) (lf 14898937907) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025162911) (lf 127556637229126) (lf 123710025162911) (lf 123710025162911)) (lf 141304358969569)) (node (node (lf 88255274414894044026257412) (lf 7895909108658213191704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 990866692194926600) (lf 12953575583) (lf 12953575583)) (lf 7047274537) (lf 3359035)))) (node (node (node (node (lf 1106053) (lf 3260747) (lf 1106053) (lf 1106053)) (node (lf 3154452519) (lf 9150449835259330035736) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171361) (lf 9445426597056309575692) (lf 106115557171361) (lf 106115557171361)) (lf 7449976939)) (node (node (lf 112160656171140) (lf 878287699444989976) (lf 112160656171140) (lf 112160656171140)) (node (lf 11879686285) (lf 8486529186987256873000) (lf 11879686285) (lf 11879686285)) (node (lf 7449862223) (lf 140747018862606) (lf 7449862223) (lf 7449862223)) (lf 8389566517)) (node (node (lf 102815008776339) (lf 1135032463510175844) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002857885867424759972) (lf 9372063005305799114848) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16846135515) (lf 96768029491236) (lf 16846135515) (lf 16846135515)) (lf 141304224522429)) (node (node (lf 8191075032088930599054) (lf 116559910174766) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738221977645) (lf 135805256188008) (lf 35738221977645) (lf 35738221977645)) (node (lf 8657838113) (lf 8707908146763358076998) (lf 8657838113) (lf 8657838113)) (lf 3260681))) (node (node (node (lf 2483134469) (lf 3342687) (lf 2483134469) (lf 2483134469)) (node (lf 57727112224777) (lf 9371954879332323426328) (lf 57727112224777) (lf 57727112224777)) (node (lf 680003) (lf 8191147079233580695564) (lf 680003) (lf 680003)) (lf 1135037413930598572)) (node (node (lf 221203) (lf 1135014318951071772) (lf 221203) (lf 221203)) (node (lf 130303739076749) (lf 7896161321232462676012) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034056904) (lf 8560081968405024210970) (lf 15034056904) (lf 15034056904)) (lf 2089207)) (node (node (lf 51129237069837) (lf 117657945423896) (lf 51129237069837) (lf 51129237069837)) (node (lf 1368215) (lf 9396215820) (lf 1368215) (lf 1368215)) (node (lf 12839492372788973043740) (lf 8707854084876131860516) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 1153061709118619838)) (node (node (lf 88521357631641) (lf 14362935382) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021037) (lf 8559982879317617229832) (lf 139100906021037) (lf 139100906021037)) (lf 1876069) (lf 3227925))) (node (node (node (lf 13355786375) (lf 3449251) (lf 13355786375) (lf 13355786375)) (node (lf 128105521225897) (lf 9297996768450533867548) (lf 128105521225897) (lf 128105521225897)) (node (lf 8486466157489704943750) (lf 9445624755439914237964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8657952817)) (node (node (lf 10671562903) (lf 1144021519279570988) (lf 10671562903) (lf 10671562903)) (node (lf 35737416622125) (lf 1117002671233892410) (lf 35737416622125) (lf 35737416622125)) (node (lf 134155184283858) (lf 999883787054333978) (lf 134155184283858) (lf 134155184283858)) (lf 8523833403)) (node (node (lf 121506572230797) (lf 125354795368476) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416622761) (lf 12013830180) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 8560289146082511536176) (lf 1826911) (lf 1826911)) (lf 70926889590881)) (node (node (lf 11208532131) (lf 138553498501216) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 8560136001704948105224) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 108203214782563847118798886) (lf 3309861))) (node (node (node (lf 110512261111941) (lf 13087522846) (lf 110512261111941) (lf 110512261111941)) (node (lf 128655344124076) (lf 7896161313535881281566) (lf 128655344124076) (lf 128655344124076)) (node (lf 1794255) (lf 87970459942926) (lf 1794255) (lf 1794255)) (lf 2023651)) (node (node (lf 828750302635278472) (lf 1008913531800387648) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97318457409704) (lf 1144030867007455316) (lf 97318457409704) (lf 97318457409704)) (node (lf 8120885273) (lf 108862389141536) (lf 8120885273) (lf 8120885273)) (lf 68727329366109)) (node (node (lf 52231030448159) (lf 125355600674856) (lf 52231030448159) (lf 52231030448159)) (node (lf 16845873339) (lf 15570108467) (lf 16845873339) (lf 16845873339)) (node (lf 9371954918371161194702) (lf 122060555403356) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224751809)) (node (node (lf 125905424130211) (lf 6198817661073102192664) (lf 125905424130211) (lf 125905424130211)) (node (lf 17114325179) (lf 9445732839631948070920) (lf 17114325179) (lf 17114325179)) (lf 8121032745) (lf 3309885)))) (node (node (node (node (lf 1204359) (lf 3227993) (lf 1204359) (lf 1204359)) (node (lf 11745435815) (lf 1026930676404617240) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728417) (lf 8560009903114404757516) (lf 141300197728417) (lf 141300197728417)) (lf 1925347)) (node (node (lf 1171471) (lf 954870333587488792) (lf 1171471) (lf 1171471)) (node (lf 15906218149) (lf 9372080988917983051816) (lf 15906218149) (lf 15906218149)) (node (lf 1827023) (lf 9445723835731228196878) (lf 1827023) (lf 1827023)) (lf 16712114357)) (node (node (lf 981886983952629915) (lf 1144040762276560998) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93696104730989123072213014) (lf 1112466082901360648) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 8707655926492527198244) (lf 14967070875) (lf 14967070875)) (lf 139104127525053)) (node (node (lf 8191210140077751713934) (lf 116560715481146) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311917) (lf 76974940848136) (lf 68723839311917) (lf 68723839311917)) (node (lf 15101321377) (lf 8707908158857985982556) (lf 15101321377) (lf 15101321377)) (lf 3195149))) (node (node (node (lf 11074117765) (lf 3424615) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824421) (lf 9372062965723380514840) (lf 97318121824421) (lf 97318121824421)) (node (lf 1859779) (lf 7305757406889440149516) (lf 1859779) (lf 1859779)) (lf 1135037413527748780)) (node (node (lf 3557007385) (lf 1008913530189774888) (lf 3557007385) (lf 3557007385)) (node (lf 61026184060943) (lf 9150548925446248644652) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698602707) (lf 8560136011600552755226) (lf 14698602707) (lf 14698602707)) (lf 113643749955258445950943288)) (node (node (lf 6241394717) (lf 138548666662936) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 1112516660705427468) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 108863462883376) (lf 123709890977949) (lf 123709890977949)) (lf 2105473)) (node (node (lf 123705863954585) (lf 16913072252) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472885) (lf 7305631303900850290696) (lf 139101174472885) (lf 139101174472885)) (lf 130307497681061) (lf 3195163))) (node (node (node (lf 13355901063) (lf 3219847) (lf 13355901063) (lf 13355901063)) (node (lf 8560118009301034123428) (lf 954873082634993692) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15638012041) (lf 9445723834631716569100) (lf 15638012041) (lf 15638012041)) (lf 8657903665)) (node (node (lf 14429642899) (lf 1026927929504596020) (lf 14429642899) (lf 14429642899)) (node (lf 4362477615) (lf 1117002671636545600) (lf 4362477615) (lf 4362477615)) (node (lf 122609976631495) (lf 8117306070738196004896) (lf 122609976631495) (lf 122609976631495)) (lf 16980598971)) (node (node (lf 121508719763613) (lf 139648446742556) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953526425) (lf 11812134960) (lf 12953526425) (lf 12953526425)) (node (lf 69825364418591) (lf 122058407919676) (lf 69825364418591) (lf 69825364418591)) (lf 70926889394241)) (node (node (lf 1859747) (lf 138555109113976) (lf 1859747) (lf 1859747)) (node (lf 4362592303) (lf 122054918258696) (lf 4362592303) (lf 4362592303)) (lf 9076843046387410583718) (lf 3211569))) (node (node (node (lf 900812293645844612) (lf 13087703092) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350181) (lf 8412580081105698816040) (lf 33538393350181) (lf 33538393350181)) (node (lf 1925339) (lf 6493992582353198022670) (lf 1925339) (lf 1925339)) (lf 2056371)) (node (node (lf 828750302635278472) (lf 1135014321366990912) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 434227) (lf 1035953272043389028) (lf 434227) (lf 434227)) (node (lf 8120967193) (lf 129753110380576) (lf 8120967193) (lf 8120967193)) (lf 114852675792889672658288700)) (node (node (lf 122606352326811) (lf 139649252048936) (lf 122606352326811) (lf 122606352326811)) (node (lf 9224227824150620029082) (lf 15839158380) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918370892693662) (lf 140752253354076) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 1157564759124410560)) (node (node (lf 125905692598437) (lf 8264898033328603856920) (lf 125905692598437) (lf 125905692598437)) (node (lf 1581121) (lf 6051171644292049518604) (lf 1581121) (lf 1581121)) (lf 136904835915945) (lf 3440961))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 9150359763266782461976) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862469153) (lf 8559928838321111941132) (lf 70922862469153) (lf 70922862469153)) (lf 136904835670185)) (node (node (lf 221195) (lf 14362894422) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 7896161319033439420456) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611405) (lf 8560136005003482988558) (lf 15906611405) (lf 15906611405)) (lf 2007157)) (node (node (lf 85232590831888008332066826) (lf 1135023667417153620) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 1144052857240010876) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 8560280130087163756576) (lf 1794139) (lf 1794139)) (lf 139105067180221)) (node (node (lf 122608365609119) (lf 123156845821996) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723839311931) (lf 17181892736) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051105) (lf 129757942218856) (lf 53332690051105) (lf 53332690051105)) (lf 3227907))) (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (node (lf 15503581351) (lf 9150539907251877609496) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 8117306059743079727116) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 8389500973)) (node (node (lf 96217938911367) (lf 878296495806578716) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318390243469) (lf 9297969755648862617644) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101190345) (lf 8117288053041151606810) (lf 15101190345) (lf 15101190345)) (lf 16443547829)) (node (node (lf 18143888236557) (lf 92369177608216) (lf 18143888236557) (lf 18143888236557)) (node (lf 2023609) (lf 9127780360) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 120957285662756) (lf 68725987057749) (lf 68725987057749)) (lf 9445872510601273245884)) (node (node (lf 53330676293657) (lf 116561118134336) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115557187757) (lf 630578722004631560) (lf 106115557187757) (lf 106115557187757)) (node (lf 17248821409) (lf 1062971565232980062) (lf 17248821409) (lf 17248821409)) (lf 3162383))) (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (node (lf 101716705222821) (lf 7822194192156302082076) (lf 101716705222821) (lf 101716705222821)) (node (lf 127008023060679) (lf 122055186694156) (lf 127008023060679) (lf 127008023060679)) (lf 69826438291503)) (node (node (lf 10182981046451145162756) (lf 1144021519011135528) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 11879702671) (lf 7084387492795500675124) (lf 11879702671) (lf 11879702671)) (node (lf 6241820755) (lf 127553684439066) (lf 6241820755) (lf 6241820755)) (lf 9445854497302812360888)) (node (node (lf 6241361933) (lf 98966515908636) (lf 6241361933) (lf 6241361933)) (node (lf 4362543145) (lf 10737836064) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 11812061232) (lf 139103322218653) (lf 139103322218653)) (lf 8658083961)) (node (node (lf 123708011454617) (lf 136353669906516) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905971885) (lf 6936714436824497684488) (lf 139100905971885) (lf 139100905971885)) (lf 1099008067021611234) (lf 3211553))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12550791341) (lf 9298167905236374257692) (lf 12550791341) (lf 12550791341)) (node (lf 876635) (lf 9445777877827245113356) (lf 876635) (lf 876635)) (lf 111830139851395718072385586)) (node (node (lf 1253401) (lf 878307492936286266) (lf 1253401) (lf 1253401)) (node (lf 11215908654132681343016) (lf 9371954901322555981888) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1108007568553853078) (lf 8117360113933724549152) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9372081034554964132026)) (node (node (lf 990895282651873420) (lf 126454441230366) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1531963) (lf 13289021510) (lf 1531963) (lf 1531963)) (node (lf 123710025195735) (lf 990895279497248828) (lf 123710025195735) (lf 123710025195735)) (lf 141304359002361)) (node (node (lf 55528894341157) (lf 6641530511643681980440) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341871) (lf 8560181037701221892104) (lf 8523341871) (lf 8523341871)) (lf 66527500755045) (lf 3359031)))) (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (node (lf 8412526037914533249156) (lf 7822257240352062128152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744817) (lf 84671790792716) (lf 141300197744817) (lf 141300197744817)) (lf 1117020816129196200)) (node (node (lf 1206988891270258698) (lf 16644595832) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 59927477723149) (lf 9150548923247225389096) (lf 59927477723149) (lf 59927477723149)) (node (lf 6375989319) (lf 127552879132686) (lf 6375989319) (lf 6375989319)) (lf 8121131061)) (node (node (lf 102815008792731) (lf 1144037463741677664) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447589) (lf 9372081013107238862932) (lf 103916265447589) (lf 103916265447589)) (node (lf 8255135771) (lf 8707908125872637149216) (lf 8255135771) (lf 8255135771)) (lf 141304224719037)) (node (node (lf 122606218043535) (lf 139649520484396) (lf 122606218043535) (lf 122606218043535)) (node (lf 33539064438813) (lf 1062970465587003443) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657838173) (lf 140753327095916) (lf 8657838173) (lf 8657838173)) (lf 3178761))) (node (node (node (lf 73733) (lf 3244383) (lf 73733) (lf 73733)) (node (lf 26940786663433) (lf 9150548914451132366872) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933327044768) (lf 96766418878476) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 139104127590605)) (node (node (lf 927837191354310790) (lf 1026927927893983260) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 130304007577741) (lf 9298023798844391161900) (lf 130304007577741) (lf 130304007577741)) (node (lf 13826097352) (lf 8191093043734633545754) (lf 13826097352) (lf 13826097352)) (lf 1040503)) (node (node (lf 4093878299) (lf 105563317338136) (lf 4093878299) (lf 4093878299)) (node (lf 1564839) (lf 1112485874379390988) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 11006754852) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358985951)) (node (node (lf 10625756967207516225564) (lf 138551351017536) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 103916399665309) (lf 6936669400828223897608) (lf 103916399665309) (lf 103916399665309)) (lf 15772475619) (lf 3326223))) (node (node (node (lf 9597689991) (lf 3375481) (lf 9597689991) (lf 9597689991)) (node (lf 128105521160357) (lf 7084360458003596869660) (lf 128105521160357) (lf 128105521160357)) (node (lf 7896134315035445444742) (lf 140746884644876) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7449976881)) (node (node (lf 10182981059645553180676) (lf 1026927928967725100) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 12819226767) (lf 8412670159695316156468) (lf 12819226767) (lf 12819226767)) (node (lf 14765695186) (lf 8707854079378573721626) (lf 14765695186) (lf 14765695186)) (lf 2056315)) (node (node (lf 103914654638235) (lf 116558702215196) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639529) (lf 1062947929088426016) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 8560280138883256778800) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8658083905)) (node (node (lf 1008911880453079192) (lf 136353804124246) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298023808194401697964) (lf 8560081958509419560968) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1099008067021611172) (lf 3195173))) (node (node (node (lf 110512261111943) (lf 3473791) (lf 110512261111943) (lf 110512261111943)) (node (lf 15772115119) (lf 9372080982320913285148) (lf 15772115119) (lf 15772115119)) (node (lf 1794253) (lf 84671925010446) (lf 1794253) (lf 1794253)) (lf 2007251)) (node (node (lf 2214797321) (lf 109964250579008) (lf 2214797321) (lf 2214797321)) (node (lf 106114751766697) (lf 1008922878186094676) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167513) (lf 8117414157129253093408) (lf 5839167513) (lf 5839167513)) (lf 70926889492573)) (node (node (lf 52229017165851) (lf 105564391079976) (lf 52229017165851) (lf 52229017165851)) (node (lf 11585104751532957909018) (lf 14899634270) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025097375) (lf 129755660517446) (lf 123710025097375) (lf 123710025097375)) (lf 141304358969537)) (node (node (lf 88255274414894044227608580) (lf 8264843990133075312664) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114341567) (lf 8560289124092278980616) (lf 17114341567) (lf 17114341567)) (lf 8121032805) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3342667) (lf 1204357) (lf 1204357)) (node (lf 6912548903) (lf 9371810764144247308312) (lf 6912548903) (lf 6912548903)) (node (lf 141300197728441) (lf 6936696424625011425292) (lf 141300197728441) (lf 141300197728441)) (lf 15906726115)) (node (node (lf 112161729912964) (lf 878294296514854936) (lf 112161729912964) (lf 112161729912964)) (node (lf 15906250925) (lf 9150611973642008690728) (lf 15906250925) (lf 15906250925)) (node (lf 6375989263) (lf 8707754993589701623822) (lf 6375989263) (lf 6375989263)) (lf 16980582645)) (node (node (lf 120407194820755) (lf 1144039662764933220) (lf 120407194820755) (lf 120407194820755)) (node (lf 1098981675520925874) (lf 9150621013826612281444) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14832853147) (lf 7305703376888051138596) (lf 14832853147) (lf 14832853147)) (lf 139104664527069)) (node (node (lf 8191210140627843104918) (lf 123156980039726) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221977629) (lf 5239505895649074839560) (lf 35738221977629) (lf 35738221977629)) (node (lf 15101321437) (lf 9445777909713082318918) (lf 15101321437) (lf 15101321437)) (lf 3293449))) (node (node (node (lf 303109) (lf 3391845) (lf 303109) (lf 303109)) (node (lf 57727649128457) (lf 8486529178191163850776) (lf 57727649128457) (lf 57727649128457)) (node (lf 811075) (lf 8560081960708442816524) (lf 811075) (lf 811075)) (lf 1067481769849749676)) (node (node (lf 10403111059) (lf 878300894658461736) (lf 10403111059) (lf 10403111059)) (node (lf 130304812884109) (lf 8265096202707324796972) (lf 130304812884109) (lf 130304812884109)) (node (lf 14430150867) (lf 8707655920994969059354) (lf 14430150867) (lf 14430150867)) (lf 2023655)) (node (node (lf 51131384569883) (lf 123155503644696) (lf 51131384569883) (lf 51131384569883)) (node (lf 2023591) (lf 16577036300) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441811996) (lf 8707863092075386617892) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 9445881521099733975230)) (node (node (lf 106113677910173) (lf 15034024032) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021021) (lf 8707556831907562078216) (lf 139100906021021) (lf 139100906021021)) (lf 59930430971941) (lf 3277077))) (node (node (node (lf 10134610055) (lf 3473785) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289417) (lf 8265006121918684200988) (lf 128104984289417) (lf 128104984289417)) (node (lf 15638012103) (lf 8560280119092047478796) (lf 15638012103) (lf 15638012103)) (lf 8657936489)) (node (node (lf 10268893319) (lf 878307492533633076) (lf 10268893319) (lf 10268893319)) (node (lf 3288719405) (lf 1144024268998164538) (lf 3288719405) (lf 3288719405)) (node (lf 16376365269) (lf 8707908122574102265882) (lf 16376365269) (lf 16376365269)) (lf 17114833147)) (node (node (lf 121508719730843) (lf 126454307012636) (lf 121508719730843) (lf 121508719730843)) (node (lf 12416622745) (lf 16577232932) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701911) (lf 8707908134668730171440) (lf 69825498701911) (lf 69825498701911)) (lf 70926889590849)) (node (node (lf 1351843) (lf 139653010145376) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 846751504118808584) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 128108608643271) (lf 3375401))) (node (node (node (lf 110512261243017) (lf 13087604776) (lf 110512261243017) (lf 110512261243017)) (node (lf 128655344107682) (lf 9150539910550412492830) (lf 128655344107682) (lf 128655344107682)) (node (lf 1925327) (lf 7305631307199385174030) (lf 1925327) (lf 1925327)) (lf 2023635)) (node (node (lf 87971199107208) (lf 1026927930309902400) (lf 87971199107208) (lf 87971199107208)) (node (lf 105564995961004) (lf 1008923977697722454) (lf 105564995961004) (lf 105564995961004)) (node (lf 8120967253) (lf 120957017227296) (lf 8120967253) (lf 8120967253)) (lf 68726792364093)) (node (node (lf 52228882915343) (lf 126455112319016) (lf 52228882915343) (lf 52228882915343)) (node (lf 138001394393243) (lf 15570722920) (lf 138001394393243) (lf 138001394393243)) (node (lf 8265145767599913156766) (lf 127558113624156) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224555201)) (node (node (lf 125906229436579) (lf 6346391613663047041048) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819226783) (lf 8707908112678497615880) (lf 12819226783) (lf 12819226783)) (lf 128108608659657) (lf 3350935)))) (node (node (node (node (lf 1335431) (lf 3277145) (lf 1335431) (lf 1335431)) (node (lf 15503532199) (lf 1117002668952191000) (lf 15503532199) (lf 15503532199)) (node (lf 106115288670369) (lf 6493992581253686394892) (lf 106115288670369) (lf 106115288670369)) (lf 2056427)) (node (node (lf 9961593097067773902854) (lf 963877532842246168) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12684992653) (lf 6862999537914772619308) (lf 12684992653) (lf 12684992653)) (node (lf 1695887) (lf 8707863079980758712334) (lf 1695887) (lf 1695887)) (lf 16980549861)) (node (node (lf 981886983818403986) (lf 1135043458626453624) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1515699) (lf 806229004821676040) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 103365099356196) (lf 14698569883) (lf 14698569883)) (lf 9445872513900345131228)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (node (lf 33538661785629) (lf 7305541231908302716936) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345490593) (lf 1044956067211837532) (lf 141302345490593) (lf 141302345490593)) (lf 3244301))) (node (node (node (lf 1105927) (lf 3260781) (lf 1105927) (lf 1105927)) (node (lf 92919941079177) (lf 9372080980121890029592) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504854511682) (lf 8117414146134136815628) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8523735147)) (node (node (lf 5704491033) (lf 1026927928699289640) (lf 5704491033) (lf 5704491033)) (node (lf 61026049777679) (lf 9150593961442522431532) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 846761399723458586) (lf 14430134419) (lf 14430134419)) (lf 141303956283625)) (node (node (lf 33537319477261) (lf 139648178307096) (lf 33537319477261) (lf 33537319477261)) (node (lf 4362543157) (lf 12013748250) (lf 4362543157) (lf 4362543157)) (node (lf 139103053766869) (lf 120958090969136) (lf 139103053766869) (lf 139103053766869)) (lf 70927023841401)) (node (node (lf 123708011454623) (lf 117661971955796) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557073053) (lf 8117288043145546956808) (lf 106115557073053) (lf 106115557073053)) (lf 134706081112293) (lf 3244315))) (node (node (node (lf 1122313) (lf 3375485) (lf 1122313) (lf 1122313)) (node (lf 8560081976655523119240) (lf 7896161312436369653788) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127556839325832) (lf 8560289126291302236172) (lf 127556839325832) (lf 127556839325832)) (lf 1657395038999347248)) (node (node (lf 10671546503) (lf 1035935128759353396) (lf 10671546503) (lf 10671546503)) (node (lf 35737416605737) (lf 1144024269400817728) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976533143) (lf 8191093047033168429088) (lf 122609976533143) (lf 122609976533143)) (lf 17114816747)) (node (node (lf 121508719730829) (lf 105563719991326) (lf 121508719730829) (lf 121508719730829)) (node (lf 16711688377) (lf 16577331248) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664186958) (lf 127555966140476) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 8658034785)) (node (node (lf 1351717) (lf 139654620758136) (lf 1351717) (lf 1351717)) (node (lf 8523358271) (lf 127552476479496) (lf 8523358271) (lf 8523358271)) (lf 1108013067185733798) (lf 3309873))) (node (node (node (lf 900812294652502150) (lf 13087752250) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941055082509) (lf 1008916278968844328) (lf 26941055082509) (lf 26941055082509)) (node (lf 1053962173398220994) (lf 90169483231246) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 1859795)) (node (node (lf 101165808427144) (lf 1144021520621748288) (lf 101165808427144) (lf 101165808427144)) (node (lf 483379) (lf 1117018065336205412) (lf 483379) (lf 483379)) (node (lf 1549304248956272724) (lf 10738319392) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 141304224768237)) (node (node (lf 88521357582479) (lf 98967589650476) (lf 88521357582479) (lf 88521357582479)) (node (lf 1548349) (lf 16577822828) (lf 1548349) (lf 1548349)) (node (lf 9371950412022486253726) (lf 127558247841886) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9482770506747171569856)) (node (node (lf 125906229469349) (lf 8412471985918548705304) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738221944865) (lf 6493893502061884063756) (lf 35738221944865) (lf 35738221944865)) (lf 128108608430249) (lf 3522881))))) (node (node (node (node (node (lf 155655) (lf 3260743) (lf 155655) (lf 155655)) (node (lf 6641602578041397330052) (lf 7822230218754297856024) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 96718788228421268288241712) (lf 9445372553860781031436) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1117020816129425608)) (node (node (lf 1155085) (lf 15033983072) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 8265096200508301541416) (lf 33538124849165) (lf 33538124849165)) (node (lf 14832738445) (lf 108861181181966) (lf 14832738445) (lf 14832738445)) (lf 8389599349)) (node (node (lf 85232590957989897477251082) (lf 1144030866671910996) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1482805) (lf 8265105231896812109908) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 8707854082677108604960) (lf 6376104027) (lf 6376104027)) (lf 139105067049149)) (node (node (lf 87421577519247) (lf 125355869110316) (lf 87421577519247) (lf 87421577519247)) (node (lf 33539064504365) (lf 135802974486598) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838175) (lf 15570157672) (lf 8657838175) (lf 8657838175)) (lf 3416479))) (node (node (node (lf 873787397950718084) (lf 3342685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15503515783) (lf 9298113859841822457880) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 8191093036038052151308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68726792429613)) (node (node (lf 113260302033030) (lf 878300893853155356) (lf 113260302033030) (lf 113260302033030)) (node (lf 130304007577765) (lf 7084387488397454164012) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101173961) (lf 6493992588950267789338) (lf 15101173961) (lf 15101173961)) (lf 16443416757)) (node (node (lf 33537319477275) (lf 94568200896536) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564851) (lf 16577003528) (lf 1564851) (lf 1564851)) (node (lf 53332555767837) (lf 122056797306916) (lf 53332555767837) (lf 53332555767837)) (lf 2089087)) (node (node (lf 10625612834976808796184) (lf 117660629778496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557187741) (lf 9445363544462503018504) (lf 106115557187741) (lf 106115557187741)) (node (lf 1153045214564941984) (lf 1153043558988365918) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3211535))) (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (node (lf 97318121808009) (lf 8264916049926136627228) (lf 97318121808009) (lf 97318121808009)) (node (lf 127007083520135) (lf 127552744914956) (lf 127007083520135) (lf 127007083520135)) (lf 110621361574202983892762670)) (node (node (lf 10182981059645553180690) (lf 878300894926897196) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 97318524477583) (lf 8412553066105004310580) (lf 97318524477583) (lf 97318524477583)) (node (lf 7852499029) (lf 129752707727386) (lf 7852499029) (lf 7852499029)) (lf 1153058410315284664)) (node (node (lf 6241624093) (lf 102265050841116) (lf 6241624093) (lf 6241624093)) (node (lf 4362543129) (lf 12013797408) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 140749300564016) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023808609)) (node (node (lf 864779649745649816) (lf 138552693194836) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 139100905971869) (lf 90169080578056) (lf 139100905971869) (lf 139100905971869)) (lf 1062977070778040484) (lf 3244321))) (node (node (node (lf 1188972293469052932) (lf 3359103) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 15772016813) (lf 9371954881531346681884) (lf 15772016813) (lf 15772016813)) (node (lf 12175328519692063621130) (lf 1062926485256241164) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2023669)) (node (node (lf 2214797321) (lf 109963645575226) (lf 2214797321) (lf 2214797321)) (node (lf 97318524526761) (lf 9150620994035402981440) (lf 97318524526761) (lf 97318524526761)) (node (lf 9076798001593970114710) (lf 8191147090228696973344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 990895282853224588) (lf 136350046027806) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 11584834534455804051482) (lf 14765416540) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123710025195679) (lf 120959567364166) (lf 123710025195679) (lf 123710025195679)) (lf 141304359002337)) (node (node (lf 88253503491431971867082756) (lf 7084252369413516525592) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12953575611) (lf 8707754990291166740488) (lf 12953575611) (lf 12953575611)) (lf 57731273498665) (lf 3408183)))) (node (node (node (node (lf 548883) (lf 3195211) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 900825488791437336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744801) (lf 8117261023746805940236) (lf 141300197744801) (lf 141300197744801)) (lf 1117020815994978472)) (node (node (lf 9887652997285959254020) (lf 16913031292) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879686309) (lf 9150593959243499175976) (lf 11879686309) (lf 11879686309)) (node (lf 7449731143) (lf 129751902421006) (lf 7449731143) (lf 7449731143)) (lf 8389566565)) (node (node (lf 120407194837147) (lf 1035953271707844708) (lf 120407194837147) (lf 120407194837147)) (node (lf 134702591025317) (lf 9150593984532266614870) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967087323) (lf 9445777888822361391136) (lf 14967087323) (lf 14967087323)) (lf 141304224653533)) (node (node (lf 122608365592719) (lf 105564793733166) (lf 122608365592719) (lf 122608365592719)) (node (lf 68723570860077) (lf 1062970466325332060) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510321697) (lf 17180917870) (lf 6510321697) (lf 6510321697)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (node (lf 26940786647049) (lf 9371909843336049639448) (lf 26940786647049) (lf 26940786647049)) (node (lf 9445602263833815416992) (lf 7305703363693911605260) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 139104127590573)) (node (node (lf 1204243) (lf 1035935127148740636) (lf 1204243) (lf 1204243)) (node (lf 103915460010125) (lf 9371810775139363586092) (lf 103915460010125) (lf 103915460010125)) (node (lf 15034073292) (lf 96767358402586) (lf 15034073292) (lf 15034073292)) (lf 974951)) (node (node (lf 6241361947) (lf 13423018008) (lf 6241361947) (lf 6241361947)) (node (lf 1564823) (lf 9395658764) (lf 1564823) (lf 1564823)) (node (lf 12839366271999406669852) (lf 140748495257636) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358756543)) (node (node (lf 10625756967207516225560) (lf 139650862661696) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 139100906021045) (lf 84671522357256) (lf 139100906021045) (lf 139100906021045)) (lf 15504007331) (lf 3178773))) (node (node (node (lf 10134560903) (lf 3408249) (lf 10134560903) (lf 10134560903)) (node (lf 128104447385737) (lf 7896017197248293535772) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 8191246158425383026700) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8657952873)) (node (node (lf 2080579607) (lf 1116999921515298860) (lf 2080579607) (lf 2080579607)) (node (lf 855780697969049742) (lf 9371909858729212428340) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 134155184283858) (lf 990876587799576602) (lf 134155184283858) (lf 134155184283858)) (lf 8523849851)) (node (node (lf 121506840682651) (lf 117658213859356) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120639513) (lf 1112518861070893088) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 8707854091473201627184) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023611969)) (node (node (lf 1008911880453062808) (lf 139652339056726) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808194401697948) (lf 8707655911099364409352) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 1892455) (lf 3227941))) (node (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (node (lf 102266259734690) (lf 7822176178857304195102) (lf 102266259734690) (lf 102266259734690)) (node (lf 1925325) (lf 8559982882616152113166) (lf 1925325) (lf 1925325)) (lf 2007219)) (node (node (lf 88520954929289) (lf 954870336271843392) (lf 88520954929289) (lf 88520954929289)) (node (lf 864788446912544936) (lf 1026937276695609428) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8120967255) (lf 8560136014899087638560) (lf 8120967255) (lf 8120967255)) (lf 70926889492541)) (node (node (lf 18144022421519) (lf 116559507521576) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819341499) (lf 14899142750) (lf 12819341499) (lf 12819341499)) (node (lf 140202833862815) (lf 13288456262) (lf 140202833862815) (lf 140202833862815)) (lf 141304358772929)) (node (node (lf 95119098552483) (lf 9150287705672744402968) (lf 95119098552483) (lf 95119098552483)) (node (lf 12819325103) (lf 8707863076682223829000) (lf 12819325103) (lf 12819325103)) (lf 7047258153) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3178841) (lf 1335429) (lf 1335429)) (node (lf 6912598055) (lf 963880281621315608) (lf 6912598055) (lf 6912598055)) (node (lf 106115557105825) (lf 87970325725196) (lf 106115557105825) (lf 106115557105825)) (lf 16846266603)) (node (node (lf 112161730035853) (lf 878307490654584856) (lf 112161730035853) (lf 112161730035853)) (node (lf 12684992677) (lf 9150620980841263448104) (lf 12684992677) (lf 12684992677)) (node (lf 7449731087) (lf 8707854072781503954958) (lf 7449731087) (lf 7449731087)) (lf 16712114405)) (node (node (lf 837756402579759250) (lf 1117019164512288870) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1098979476296319140) (lf 9372081032898448162936) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14967070931) (lf 8117360116132747804708) (lf 14967070931) (lf 14967070931)) (lf 139104664527037)) (node (node (lf 8191210140627843104910) (lf 116560312827956) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723839311925) (lf 5903588682303826657288) (lf 68723839311925) (lf 68723839311925)) (node (lf 123710025212065) (lf 8560289170271767347292) (lf 123710025212065) (lf 123710025212065)) (lf 3326217))) (node (node (node (lf 9463472261) (lf 3457381) (lf 9463472261) (lf 9463472261)) (node (lf 89464347826477860678582308) (lf 9150611964845915668504) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1630403) (lf 8707655913298387664908) (lf 1630403) (lf 1630403)) (lf 1135037413930401964)) (node (node (lf 14161240211) (lf 878307491728326696) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488437388) (lf 9150539918246993887276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14698586323) (lf 103364428267546) (lf 14698586323) (lf 14698586323)) (lf 2023639)) (node (node (lf 2214830093) (lf 125354526933016) (lf 2214830093) (lf 2214830093)) (node (lf 2023575) (lf 999897532962947084) (lf 2023575) (lf 2023575)) (node (lf 123709890978005) (lf 103365904662576) (lf 123709890978005) (lf 123709890978005)) (lf 1153061708849987774)) (node (node (lf 123705863954589) (lf 15436677222) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557138605) (lf 6493974564656153624584) (lf 106115557138605) (lf 106115557138605)) (lf 107598678076773038304280612) (lf 3326229))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160329) (lf 9150449837458353291292) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512009) (lf 8707854071681992327180) (lf 13490512009) (lf 13490512009)) (lf 7315726385)) (node (node (lf 14429659287) (lf 954870335466537012) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622121) (lf 9150539925943575281722) (lf 35737416622121) (lf 35737416622121)) (node (lf 1761367) (lf 6936714450018637217824) (lf 1761367) (lf 1761367)) (lf 16980599019)) (node (node (lf 103914654638221) (lf 136349911810076) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 11811577904) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001951) (lf 108864268189756) (lf 53332690001951) (lf 53332690001951)) (lf 8658067553)) (node (node (lf 15235063971) (lf 136354743648356) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 108860778528776) (lf 1564735) (lf 1564735)) (lf 1108013067185963206) (lf 3424553))) (node (node (node (lf 756688309476966532) (lf 13087637548) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 128655344124066) (lf 8412724190796216795166) (lf 128655344124066) (lf 128655344124066)) (node (lf 1794243) (lf 8117288046444081840142) (lf 1794243) (lf 1794243)) (lf 2056419)) (node (node (lf 101165808427158) (lf 1035935129564659776) (lf 101165808427158) (lf 101165808427158)) (node (lf 105564995961000) (lf 1117010368754810966) (lf 105564995961000) (lf 105564995961000)) (node (lf 6510256153) (lf 122056528871456) (lf 6510256153) (lf 6510256153)) (lf 114852675792889672658419804)) (node (node (lf 88521357615255) (lf 136350717116456) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 15570231400) (lf 12819325083) (lf 12819325083)) (node (lf 9371954918371161194654) (lf 129757136912476) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141303956119745)) (node (node (lf 99517413531813) (lf 7822176175558769311768) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 1062924286232985608) (lf 17114325167) (lf 17114325167)) (lf 128108608659625) (lf 3375425)))) (node (node (node (node (lf 1597575) (lf 3178845) (lf 1597575) (lf 1597575)) (node (lf 11745419427) (lf 7896161310237346398232) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695665) (lf 6936714439023520940044) (lf 141300197695665) (lf 141300197695665)) (lf 1941613)) (node (node (lf 9961593105863866925062) (lf 1116999920173121560) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 15906349229) (lf 7084360466799689891884) (lf 15906349229) (lf 15906349229)) (node (lf 14966972615) (lf 8707908115977032499214) (lf 14966972615) (lf 14966972615)) (lf 16980549845)) (node (node (lf 981886983952621714) (lf 1144050657881211000) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564857) (lf 1112473779482869768) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 8117414159328276348964) (lf 16846119067) (lf 16846119067)) (lf 9445872513900345131196)) (node (node (lf 35736342749213) (lf 125356808634426) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570810925) (lf 8190984947447971807240) (lf 68723570810925) (lf 68723570810925)) (node (lf 17248821469) (lf 1062970465721352284) (lf 17248821469) (lf 17248821469)) (lf 3260685))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (node (lf 97318121824393) (lf 6641602571436743295004) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027664488512300269574) (lf 846753703142064140) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8523735143)) (node (node (lf 5704687641) (lf 1035935127954047016) (lf 5704687641) (lf 5704687641)) (node (lf 61027123585039) (lf 9298167914032467279916) (lf 61027123585039) (lf 61027123585039)) (node (lf 14698569875) (lf 108861986488346) (lf 14698569875) (lf 14698569875)) (lf 136905641238713)) (node (node (lf 51129505521677) (lf 86871887822876) (lf 51129505521677) (lf 51129505521677)) (node (lf 3825639465) (lf 16577151002) (lf 3825639465) (lf 3825639465)) (node (lf 139103322218709) (lf 122057602613296) (lf 139103322218709) (lf 139103322218709)) (lf 8658083965)) (node (node (lf 106113677893785) (lf 123159530176596) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472877) (lf 8560009900915381501960) (lf 139101174472877) (lf 139101174472877)) (lf 130307766132901) (lf 3277083))) (node (node (node (lf 9740061028098481635332) (lf 3391869) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8560118009301034123400) (lf 8265096193911231774748) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 745551) (lf 8707863078881247084556) (lf 745551) (lf 745551)) (lf 1657395038865129520)) (node (node (lf 14429708439) (lf 1116999922052169780) (lf 14429708439) (lf 14429708439)) (node (lf 3288703017) (lf 9298113881832055013440) (lf 3288703017) (lf 3288703017)) (node (lf 1108007568553951430) (lf 9445471644047699640352) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 17114816731)) (node (node (lf 990879889489084556) (lf 117658348077086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12416524441) (lf 135801498091568) (lf 12416524441) (lf 12416524441)) (node (lf 105784551419033653416149022) (lf 129754989428796) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 8658034753)) (node (node (lf 29140078370853) (lf 139654889193596) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341791) (lf 129751499767816) (lf 4228341791) (lf 4228341791)) (lf 1108012517094375590) (lf 3391797))) (node (node (node (lf 900812294652502148) (lf 13087801408) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 59926672416805) (lf 1026930677478359080) (lf 59926672416805) (lf 59926672416805)) (node (lf 1810637) (lf 96766553096206) (lf 1810637) (lf 1810637)) (lf 1859763)) (node (node (lf 1269787) (lf 123158725681248) (lf 1269787) (lf 1269787)) (node (lf 1482931) (lf 1117019164847833190) (lf 1482931) (lf 1482931)) (node (lf 1549291054145634328) (lf 140748226822176) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 141304224768221)) (node (node (lf 122606352326807) (lf 105564659515436) (lf 122606352326807) (lf 122606352326807)) (node (lf 35738222026805) (lf 1466478) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 129757271130206) (lf 1843297) (lf 1843297)) (lf 1157564759124213952)) (node (node (lf 125905424130181) (lf 7822194189957278826520) (lf 125905424130181) (lf 125905424130181)) (node (lf 70922862567473) (lf 78074720927756) (lf 70922862567473) (lf 70922862567473)) (lf 136904835899593) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p28720 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x146c0c58efe9943328460a8c0b025230f2650cca1024a04fc65c4ca199da04cc6504f11846a019a787c78f1e1b216c3cd4f0b880a1bb44d64f09887211f2783c02d1bc13c160168eea9e0735643768d629b770c046dd4f018a1e152277fc1191537006c0534a998dbe1cd2031c02b00c52a4654c8a910e8e2a6a77ec2cd06713bee3c780609df31adc02a84e49de30fac778819886f70c041f8837a9813302409e81270282303a604cef9029204d46044ef9983204c46524ef78dea26b277ac5910a613bce180837a9de30c8c21244e38d6e138a777c7c9034d3bb63cd885b0f1e3bae07680609dd309a423e4ee78532214e0ea82749077214c41d4ee5839607241ad84269d7b004c75e4ee38d820ce2770c0ad0036047a76fc01d04153af600e82068f731ee475e81aa9dbb3b143414edb81a639a276cc0ed00cd3b5e092816d0b12373a76ac0c51da71e3c3d8c85b0f611e46425879100cd3b4619784249d9f1e7c3e481b09d9b03a406247b390961eca765c2351d9303ac033c02d00cd3b1e0ea820c9d8b10ec30d847c9d87186c3414ec181ce11840d38ebf8f723af642c87c29caf143c72b47cb8fea1f2a721c6b71c853aee01e80609d730ff40d64eb782f63a1275ac0e7005a3ace05980c29d6311fc2d084aa9d5f008c23e4ead8a36046a755c03901e2092c03f4e9380763a4a754c43b0d053a9e0ea826e9d4b162407681b09d4707541034e9d82963a740494ea186b6109274fc5830a613a7623681189d37005408e4e9988f609da74bc2991c053a562cc84ae8f471fd43d14e49803a02a2230c46108be3922749c29901311f2641f87c89d23216c4104e8f8026029a746c50f0af13a2e15c80aa9d131a7c38f4e87809a029a742c51b02313a0e015808a9d0311b42348e7f8d6e1acc2b94e7d83aa009a031c0890f321e6c42c885b0f721e3c082800700c539ee0ad81ce9cf300ac0314e7786e2046a3dfc1251cd602cc723470d907e1efa380c7010e1a1a0a73ac3730dc939ce0c180a69ce30a5c0ea820a85df0a8c177440f881e108419c4e6f88d636f61828303004d1f7641887dc843310dc6de8339089e114410c849f004e12f42704e6d890a37a2735c081006204dc0444e6980f601e41af80f69ccf05f40c083389ccb0854505457b86be03ea2bbc57b08e615da731c47508f615d2730c0db09c11cd635987349cbf1b3c356873f0c861caa72ec2ff06aa0c5272dc0610f4b1e9442c878c9cb30c8c18f819a9caf165c2a64815902a119a72ac3ed084d28b63588a2c9ca7018c719c84b0f211b2e35886ca90cf38cc4334ddf8d62377a728c3631bbd0dae17e810106d5393e17e836a90d321a44334e4d8a1605d40824e4b865e10b2724c0b30209391e0828e459b861e62516c6051459390e25a84e283230ccc0c84e41900a212c3d447fd8ffa1ffc43247e190a61f823f5c8690fd538fe10e85da9c7b16e434146c58d6218043624e3b87d610b26e9c6790e411f5611b831b1ba61f5271cc147181d38de35986d50e6138d617f83bb06a21a8418a4e3390d221323c3c7870fda0da23ecc8470fb138c63fd885190a62142717c69d0e410c6617f83189c5b1b5438f4e2b8fb2211c42a47df85fe0d4418a41978fbe213a0c9c193065e065a714c12f1811389e0d48e258f36388e42d87c49c431a8439047898f121ff270fc6b10d360d5c36247e58b56176a3efc8610fbd1e2e3c587e506351f5e42987d6907321a441c4e1d844a1772422c8471089386e33d83389c331a9418b4e178d660fdc39b4e1586021acc370868286270bfc189431785fe0c5a709c6d106d30bf41b44e11907221a43ea4e0f8daa1cca706c6191c1707541384e0981a203e2703ca0509ea27fa546c1d304511ed641f87b48e4b12d426847238a2a0462188c2ff0621173639286690e45171e3588697145516be3588a8c885f1ad411085af0bb103f62e3866b0b9903d607e832301e910ae217831f0855381635185c49c0700ec6df440d883e103419c4e018566122401d80949bff0cb42134dfd86ba1b2a227c437089d37ee3588a2d86c21b2a26aca2d065e1cda266c4cd0cda13526fcc6690cf2132a6fbc2a5012928b635984e10cf21cc2130c21d0bb9097612e832104c128ae1b086c8944b28ac5128a2d09d228c2547c3630d952a361b186c8951337dc5468a8f09d22a226fbcdf7151613ac5434df789de13d45424a2b9bea28ac2758a209beb13bc27a8a1e945328ec51784eb145137ce11285ab0bb137c634b86c28fb71e6c42d87da9bdf0d442144ded8f3e209641f88249bd700bc11980629bd3186423e47d390621f4a6f3c04b1bcb0aec04f4de3893a12b2045c0810115378602280629bbf1a54363409f8106027a6eec49d1bb1376e1498dbe9bb30b140544dd7803a005c6eac25500f5200642c88009ba721a43f24dd1848e01ea6e7c0e703513736025809e9b97093c03d4dc98f32371e42c87a49b8b03bc19c4dc390b21ee26e0c7bb10b61e9a6dfc48301291f3e3ce884b0f9d12ce24e80a8896312c423484b29b7b1ad410e83389b770fcc370837a9b7307cc0ff80269b6f1acc6dac2250bbd2a5e2f185ef152d36ce10e85d89b63178c2d485b69b5f035c2704dad84a6090419c405b80b6114a6d5c33d06fe101a505c5a90ba507be0f781f9004d0d1e19e83471415) (ReplayFast.packedGroup 6 0x4127dec1371f7a3baa7a8c05500ae0ce278bc48f1ea138460c48f168d5f085470886aea03f14240b581051d7e06a2776c03f1dd94076284816b1ef60412787cf0f04213b362648ecca03705c42c49019a01e405e0d490158f921eaa807c495201d404e07a892088c305ac230809ca02302cc062500f82e202726e4c09d1b9202227a1c1d51e8540361198de0a01703b473250098f1e3c34735500784e209d410d83ef059d401624482b300760262801c08920031ed43cf4fff8f661ef27fec27d01153fee0ed85b09faf1a6c7eb4ff982ea20c27fbc69b06293fb626c8fec85830b041384ff5892a05d40504ff38306128c7434ff189b207447f08fec9fdf168c2a64fed891e174421e4feb890a18d27f1ce0d03aa09d41f782cf0642086c7f14fe98d4a0c627f3c0b302561caa7f2c1db0b913f8e103820b0b860c52183c70f0c6d032601080af040e0c1c0644fe1900a208a7efce230d06185c23e4fdd892a39327edc2950c693f667b387a500bd3eee24a8fba9faf0d5c3634fd58042082a7e9cf8f013d3f467208dcc9f9f0a6c1054fcd8a2614547794e799e1e39e2792cf251d053f2e30c829504e13f263ce8e331d913f1e01f879a9f8b14743414fc3890a18c4784c7150e06388c78486829f8304ac7b94fbf808a1e6e015814501d61e6c0444fbd9e1e02227ddc17501393ee614d86349f6f122401b8fb5854202527d9c82b0abd3ec626c89b29f5f200c7d6cf0d011d3eae242870f0c613ea61178f1a9f4f1e0c3c08fa58daa1ce27d1c3f30dc21ce271ec5bd1c793e862d585d89f3f11a423a86349f3b029c02a83389f3712d42704f67892e3d9a729ce530f513e6638684669f2f141c2974dc581e237120e8c50703a13e563d180889f27163435c8b0a9f2316fc31a4f8f857238327c6c3ef1de53e2e2af8f89905e201a7c3c8031e1a02227c2c4c301893e0e400878c9f03014c03c4f7f816604bc08240dd81b203740134f7d9b8e02727bdc70d0f5602727bcc67d0b953dde01f80eb00bd07462c0852e82133704051401184e209cc0e8836500221ef40844f758f4e1eec7b9c0b302093dc626c878d100210fa7b7c81110453da601d8f689edb207c2974f6b9e5e01da7b4c29901213d9e01f8de49ecb108c0e64f6385860ce27b0c25505ed1fb63f687f89ebf0b1405541078a12041a7aec01704e13d5e6e185091eae04127adc14501193d666e1850902123d5e00787849eab132429a4f538a1202cc0844f518ba20c2a7a7c02b01113d3628588309e970b1417b4f2d807e027277fc2851d053b061428a0a9ccb00fc0304e4d807e027a723c47504e137d62508059015936ae7868a0b8062022a430c04b10bf136421f485b8576373242cc1750e56001c04e4251847e094419c484b809610fa424c4a100b2029a423c03f0f32371c04f483f80a610dc79f483780563cb23dfc0850f7d20d60918ec0906300c4723472b810a3932357c6af1cc9135635984d48d7713ec6fa46ad8d5e282a2e9c6af0ba50db617e836c86cf0bf41b346ab8d561aea221c6ad0e5511062188442820702140814109810a0422083c085020d10f6218843c861710c42204105810a0412050c08301410bee17d830a8147020c051409d8106027221fc431087d1ffe1ec8daa81130204044408d81020232047c081011d1fd62518efe8fe31ffc3f847c18fea1f023dbc7f50f6d1eb63fa87ac8fcf216c3f347cd90b61f32414c847106d2076430885e9037218441a47ed90c21fb23f9c8310fe5204e41f881c8023212c00848119096206a402c84b10091e1642c8784901f2164414466590921992233c81308cd203640884668fcf203c2334785901a119a18dc7e7063500463c280109b9b12440418dcc9ca31ac47284e5f87ca397a71fc6b51c7d398625e8e609c1f1acc70746c586c21b1270ec6b51c391f9635a87e4951f1ac45474df18d6237c26fec6b11bf928ae3588a2a9be71ad46f942618d6a0982229c43708a5112e21b844a80b710dc02d47318d661cc21a3c349068d1ce635987388e671acc39944c188721302364c6b10d911b0e35886c28e6f1acc39b40b9860a02e2363c6b10d8d0c5617f83148bb71ad42ed4db58d6a36d22efc6b50bbd175e35a85d69b671ad46d945d98d6a17622eec6b50bb9114621b8450889b10dc22645b1887616c26d7c6b71b5d137e35b84de89cf1adc27344e18d6e1382272c6b709c93d2624e8e869c1b0a6c70645c78c02171a7a3c05909423762417c83f105d391e040812b0166391c0474f45851e382a7a1c28f04153d0610386a50fbd3bee045879b8f36216c77d4e238a26388a79fc0391cf93cf626c8467087e203c42d88029e7711a42398548858f0b1c19c48419062210279cc28f04113cde2438f309e6b1b6c13a4f3381061e3c3d38061013a03940b481c89e5f013c7974f318526025a797c05106713cb673c806106961f52791c02d1e45384670882369e57121c0ac8f29806e024a3cbc7f50f2d3c9e0a787229e4b1e6c42d878f1e4703ac030407f84aa01f603e801300fd3c8634e871e9e3f11fc2cf84ae9e3b1bd42984f1b808a39e278cc0ed0b1e06c2108c0451dd50826108801704113c5e0c383389c471444341425784ae0ce23f4c31b0ffe1fa23ddc85b0f75208671188209e2b183c30685ab0bbd3c4e35e87829dff)) (q (ReplayFast.packedGroup 6 0x2328abc24705f1455615886192281454e2e185bb0d0545460db8848a12311b484847e98932117217ec2fd07be1fa28a7c35501f13abe1b8827286eb147c1ba8eae90971244425506b890212b27aec29b10a5391e1628f5d012a004c00b8e4701513d76162846908de3d74835514d89120ad404b514b809a3b6c7a4506590c2012c832880a9bef120c6fb51498a1204a40825147828216142838f1ca28b00dc14e8dbea28704f4047484b9002371c025884b013a438626b90e0a28307541b88274a27f1654255408b850a022a89ec405224140a6015813f205144ee05381cd00aa015c2075139896a44de06f84e0a26b16fc319513389064312898c079089a035c734512f8a623e567ca8826a25b19f433584d2a25702dc26051298902166425451278306212286dd0db011944962418f28a11b054c84644e78932126c273478b82622162021c0430f152af655e84f91569448e76382b6a243164c0d8511f807e3c8a4f2c30913c9447602c84a10899446e1ad8428a233035c271481b9036213a757ceaf0239445e4ab894d09d6253a88ac03f1df5444e4ab84f512a144460748930a21f1244425510d9242251405f894ca2171e443ce510982ea3cb2883c299012944160a190f5850e023a553c49d014d2a7e2438159012d2a7629f869f0e39290e2b78a4187f21cda51fcc7d191e16d4646439d89c228921ccc1d308ee00e40288026871b0e641ce838d15890e265208383147e0dfc521438394820e0c1c48a9e950743d454185e9150129065208a9d072a2a9a87ec30105fe43f2881caf5186d3c4e3858f129553056c1e84aa5a2062ab4552837f1551440e8818aa707162a7a881c385072e2a7277dc02b1df544060968cae81a3035406880269cb700fc72d809ea1ff056c389854aa1fb056c20d8713079d25f64c18927017e25f2875c983124e13e44c44f3f88ee3cfa42ccdc31b8e125442c4d3984620c240f64d218b72388a688cff516161e9c0018fac985743ac0598cc6985300fc0258b9c983b1a9c18b4af9983a30aa57bc28d0516344257acaf51a720a1c68d4af5850209f46904a1d84f630a250cc70b0d46152a50bca1715ea28642778a1c95eb13cc2788af8942f2bd450b84fb15ed07e60fc825aa1f7012c24880a2983f0a1413f8283183d416e346905aa1f3214442150f78fd6217287ac5f30bd62bfa879c47b08da026400b8274a1e304c40464c1d85123072877c51109a143ae6638d5f1afe43ac64750ed816643ae0968b0a961f371c6e64b0b9fea2c266e0872a944b289435d8b07960e13c42768b0a960f2c2427b8b0e8d7713e435d84f3160d43a687485ef0be62bf2874ca830bda29fa873c4c921b943960a690bca1c7062c7a450e182d215d286fc1330a12041286ec145216a436e6f6852e8aa3012c185454b8a9611b42a850d98906024a823c123208d0de61bb83790e65435e24184aca1ab00dc31d50d3893a12aa868c7290ac1433e0ae82a9012d433600a8092a197146c0bd85749eff14247bf50c98c3209d2863c4c903a1431622b84aaa1871ca453350c182f2029a85fc1791e9142f6237846d06e242ee08e90b9804209d285bcf0d216b00c40a28088a167011421f446181ce048c05980c50f5e371c6e18460a09f0dc408e463b8912413a319c63308de18ea858c2250bb1087e0138dbd043e0ce236bc6d70db211f21f2c3e5088542be009801d041d42b60c080aaa15711fc2d084aea1530f9c77950a780b2128405450a58d9e110a851c6a10db63bcc18f83ef1c1a0c4a850c6670cea13421bdc10d06f5427e36a8734a13b12042544e9f8a0e3a7a84dc0330516022a83ac43120e942661fc8738a12f054c04b4df7807637da84ac4752127398c2b983f90e65424623d8634a11f053c846c5150a91422e3558e31080d42260159087827e0222842c51502393df67be878ca107119c412852ca1031ac4304507f887e411427880c49ce7128c739507d83a2141c825507b88f618c283cc42305f141de0b5809ca0eb3c5c309880c9f7b00ac7de5073894615d2838c5090fcd418e3529062a0df1b6c779506d805e3dc27dac4891f6941ae149906a831b0634053506b858a0254054846f003a09c2824c519209141a6025849101392036402880ca0cf1fac1b450658f5a403a831c203062541060769040a0c30aec0504de5892e379282fc48702a6024a82ec6ed0b2214d282dc3430d5540fe01b903ea0af415c06250598a9a152434f86d70d05415e0038060a0ab02cc81050538dc20fcc3995051903a1be2827c2ad012941364098806899f12d4267501982e2161480c504b904a119a824c61d08f9118601f8460a08f00b401f8eeb0f1e1e343dd8dc708c13ece3dd8fb29db73b6c03c504589d210fa821c16b1e59410601f901aa07f0a4c04a503d900a1ef281dc0df09c9095e0268dd88487090c12b4f6d8a1240842c28dc31ed940e62878e6ca06f124c3c25035824a142c0b6855f105620b43dd8805020a001c21f42c7814e0b1c05450338f6e209a7e7c1d51f9d3bf61658efca06313b40d4502f831a063c19c42c787ea0b1a816c4bd09c53e5e2c28f96a05340a41084f71842201142468f70a057143c2a350298f1e3c347a750098056402410850258a0e4092813c1f5004d4096249855e8ccb1fc43325023863e0652810c16d0a16) (ReplayFast.packedGroup 6 0x36d422a85d8a52b37b4047418d80aa0632949c509026614c2948c41707a90b1e02b82c6a51f0b24055528d8d6a1adc945c05908a54a260bc811a99db05140a18cec99e333c40a48d08a50f36bc3408dc4a50b107412982f89fb718647ed5283828a3412940c2ab23753f7e2428fde9f2f04fc7cb525788d2495a93fc50b0f0909ce30c82c504e549f617f830107a549ee1828301023949e630c8630a4ef053c0bc8a9b0e4549d61258076a4e71a8c2684fc58a3e3f127c6c2751f1a09c2938c12b011148ce30c9232a4df11b423d8638a4db1ae4281526b8946060c05552698cd219dc2e44f9d9cce3e72933c6b701be0ce2932c3cd021a0f52840c6b52101498e30c82751eba3f9272bc4850e36056c72b52618256040a92fc69d0b91497624e925b88b641aa12bc49d04ad47ce06980f6a117123c8f94d39806a34e280ec1292039407e094901ea06b123481a4f59810a3d627abc0851ead4196171908a871b12448324383871a0e0a7fcc50b1ff13db60948f6c9bab116c6ea41978686065a8f4c48323d106162ce8184a3b71d448ed4861892221828a1c02b228511860168460a1e30a348784af7850a2bda35dc0e50d753e461538f90a4330a6c90c4dd788b6375a90fc489243d1ab62f186aca3b30d0c8ec455189221542899c499226544a624d9128a2830a5c8a050ff8b4643fa867c487219d49662418096a1470ebc8514f53825e3d4a8cfc487233d1f7e1dc87de9ebb18647ae4ffb8c363fea60ec3551839398635b8e608d8b1a5c362525788ea18da92ac9dd135e1d544ef51bb890a46ea929c41705f1494618a8208a49f10dc23e4dd180a6115c6e8524d88aa492a8fac515086e47d2925c49920d5492624d920ca48f126c2cd920ca48b126422b84aca487127c21b9038a48314540a7854ca47f0fa4167523d8cda1b1a91dc4850e3648e630c8636a46f093c03e52358a0e157a6f4c437093212046f4523386e242e408b5231901e1582917c417039548b635285c4a3af00e48eb51d388b601fc12a91d3096148ae24c84571d6117de2d585f71b6548a628785970a91489e0158f24a44b1dc472852238a2a05542a7522187520ed40e3521f856a025290ec0070f8a1ec4062521b8b121364246855ea35f16542574de7809612448d78de69ba300e46e852198072093c0ea85bf0415485e0b389428c171b1c33586970bbe182a90ac3630d8d484e24c844c96170aec5855131806e014c24c84572261484624f847ca41f046423980a6a41b12042574f33807e3cca905c4850a91482629c847c9fd718647f55207807e403a902c5070a61480e24082a70c323e42754c4391d513ba60a985150906127486c8097002a0064774811ca0ab048c82a520181ce40460919010a3ff1a6436151fd9e2e47ee40587971e4547e6022885ea327464c3ce51f78c3209c28fac4991cd9465601f8fbca11b121c8464f3189063cc2322c49b095d119e01f91951bc9110626c804b0862184c24b80830a0e160440a84670fce1eb441788030aba1104322809ea3e7020c0259074a3e312d426f51ef837601e281bc507206d47b613e808ea307126c8c1472b85761caa8f5c49f0bad065e8ec819720b53a3e86c849d1d1d217e246885ea3d3169425751e781ae03da8f2c6d10df5478e34786d10c421be2650c12b025e315a604cc09194147863538e5c8d5b085c32086ac8be31a242f891df869a1aaa8eec7eb1c25422e1a285f30d1a1d7c84551db8d0e17cc35551d98d1a0bea189c6a106251dce3b9835d1bbd475e123820aa3ab1a5436151d3838a0be28e8c81d109d1f3e3e781eaa39f0fdc84f51cd8e2615328e5c6a70e4947261a986a503fa0c5a8e3c2b905e1470e34d91c2a38b0fac21451c386ae1b228e0c3570d360c4a8dfc2b905ed1f7e35387dea37b1c4431b51bb8e3618da8dcc43708724462443c887004d39561ae876d1ca93a760bc814b1d3a024c00d8469014d46de1ad80f6a36b05546af51b38d3216ba8d8c225059d061639781850af146be7208f16a35b2a3c6fd807ca3571eb4419472b82ea1cac6e090faa35328b45478076a34f0ef421551a5827e02328d1c16b024a02843d38f0d0f7602240018102a2bb00dc8ae51a19abe0a04624519f82ba46228cec14901193ff60198ffca337145482751998e321a0a729ce531ecd3b2e287849b233139de28a81551ced0dbe19c8efd06de09ba021c79d1c663b2a020c041008546662ca8578a32f050c04751958f52464e7198f22906b04b40b583fd01ce20d2884c4952211464614e8096a31300ec8c44835906a069c80a8f2ca31f0a7404c518d80760abc04a518b87fa3c628c4c2af0131461e09d8dcea30b128402c8849089a05a426b855ea307166c25551819aee3dfc663517f86aa0c428bec0e9035145ee029807a86ef0ddc137517980963c5a81fc487207d45de23782749c8f13644e5416f8526391a023c04702de02728bac69b1cb93df67be8060a2e705ac6634edf80263b7a8b8c01d085e113a806c02f201945be01c8f42a2db00dc6ed516b8932115c029844ea2d316ac2eb4ed380ca3b4c0614f839f0601928b3c0210239459601b8dbe9bc301146f08f831e2d458e2848830a16f42dc3d34e7b882e39ea8b0c48702a63ca20bbc0b502ee04628afc353062145760ab8090a2b7050475c51599bda))) (q (q (ReplayFast.packedGroup 6 0x4f26000808e9a4316f4690426184c245a4217820a9dd700bc77552d786aa4b5a839c51b031641ca99cc2a326714e0e2429382a78f1c3c319456182da415428585609e1f3c3c8a153c5894640e2724c3711d5e09bc23a8e48a78705b47a653c19cc21c8a9dfcc4d0e5231129dec48f09b247e43948807105e15726f0c02f1bc13bd628481291de941d6022848f20e94eee3258d829bc308cc6f053b98862141c406c80d23f14ede0c58f5e9d370aa474d4f83808a08cc7c18f16a76b0dc40b34237869a08da9d9c14727631bd429a53af899a4eb62648930a75705bc5cd533ba6760a9c95c53a3a74641527d9c50b1f663f029d4c1451eb64e9e6f690c6a74b123c394858709b2158a139c29504e543d601990f4a747157c3e0c7c110654e867ab881e9f5f3ebc7f6539f88ea11a418348c7918e078c466539d8cf21c7a9cdc03502720c24061539981ae13929cbc2c526f94e56146828b1a3907ae18481ea8f9f050c18487cf011d4db626c816d0abe142c093882b105a1eec402936d02090636251818ca7270b147e5525f887611ac23c863724be18d29c8c039267515863dd882b0ac14dfe9bf816702314e3e3da87d0a71b45fc03e4cb9825632e29c5c0e509fd4dee9bd8f3b0cf219a4268532782f24c9a6e9c66d1ba54e2621185a3039d2d3e39489d4969b2d345a78338a70f38641e6538581a60652930c0b324c14e0e38d92f6a70315ac27051998e264bda383c70723314dfe08f8119074e0ec417c52a782aa4a9a9bec29104e1386e3388e1aa6f711cc2348f3b1d1215329bcc59924914dde1af8e59038d2eb60a1812b17593816702867d09a13d06123803903aa3d048b7537588464c8498582f9058608ea9b9c58d24d94dc624b8f7c8477091411d833886ef0b0c1bb5257874e047a872d0e526a218d2925c457249548962a2872912b5484e029845724253e7e199832101ed18361798f9f24ae16e49128db50c194dbe05b811ca6db001c42f421f843e088c19c4ec386e2047a554c51502b60dc4554811d0e0e1c6401080b71d8609d29a8c61926a14dae0998858a6d33cd47c6524f8fd2493c22e53118936165498853678d2a1c829b2c2950c6d4d8e12a82ab24a54d8685585a126bf1fa4258535d8de23a7a7edc4811fb54d6e2ca9248a6b31364588c5870e522c429abc9b909f224ba305c4b1267e167c3058f14a6ab177c3045353892a3df29a8c3710c6e1c5c9314f018b2a3c029a7d0910a3a38f29a6c4851fb54d2e38d84850c714d2633a84caa1a3125c285817521a14d1e0b89068a68b0d8c07b53439fae1b1c34b820ca6831664258533f8d6a1ac4306533d866e0c9407b533b85fe0c0c103533988324c8a8bdc45722f515062a084cca33705548cd53379b9a19042a8516786e23abc137847b22cd4cd622e84aca66710ec2d6847ca663377c36386990a9d4cbe22a849909594cb622a849925e946be23f91aea41f0bfc907532b88aa12a2994c8010f31065e39e8196a64f05340e3532586020c0c13b532384920be2990c42305e90bbe20b82eea63f0b149354f998102142c7cc8fe6a63b006c226531b8d3a1c7298cc3af04e945be123916ea62f168423f854c9efb00fc7be531588e611b42565313851e09d2988c50f10954c2e2cd930aa61f166c25852ff882e4bfa1f1c6b10d661e0204ec17b029a0dc47564061892e00fc3cc879d1b8e38cc04e809f07c60182986c1cf01a6072a985c49b02fe12bc0e6846d01ae15d2984cfc5023d4c1e2d284b0a60b11a42ba530388b612c2980c7a9100a218297fc2a305f120de307860d0b56172a1f1c0cf07c60af441b52fd88e211ac25752fb88460a3c17c52f9827e3bd2952c12502da4a9277ac6ed1de94bde28a81550a994bd623f859f095140ae23f8595205540c62749030a5e704940d452058b0a4812978c04d1b951dfe20d877ea53f053c94f52ef891a49fa976c2351bc14bae20281b08617001c185463d8c7a1572974c69d0b95219e4338442a5cf056c2a552e582f24b82907c3510671372e01c8dca9d3b483c74e52e381d604bc06252e1a2820dc40a6847b02354b7e0b48848a41f004c00a81790296483a96ec6b70d6615da09ac6f5026a14c296dc7691c1d4b661ea8265079d4b5e8f083150d42152a93ac03901e249d296ac3e9084d3ace09380e706123aca969c613206d4abe37a92ae8f0f1eec810431b8f0e0c6a968c613091e1e12967c613091e1f9a966c0e921e516c60b6850b0ac1075e0eb85b0a5971c2c2a343a186ca0e82964c1d5052e0c3410752c78a0e486a962c3eb077a1092961c67d0b894b061cb8196a57f02d401352bd863e03da8a4c00322910c460fb835307860c4295dc2e312e1441e24391069edb000c7b652b985fe0c0c337867f0b8a083295bc24b047a0ce295ac4d90abd4ace0698338a56305b475cc1271d714a36250928c9537128c0c58a9b023d3dce0918f72a553142495452af8362208429a52ad801a032a955c1531d254aa6094852ea54f034c05a8722a54b10142c581aca54702d408f52a182a614542a750f3827206c22afc16d0a16157a85ec29d1d370dc40a890bd21e63a6c04c529f8a2a046a93fc08524fd4a761b883d087e30fc40ca483f9cc220fa94dc13d03594a66026805908b932960958137028a3292813c205204d3f5600a8fd4a52f) (ReplayFast.packedGroup 6 0x34ea064cd710caa35aa036c1ef00da12c422d8add1ad619246b7406d95ba2b54258845b090211fc24180c91fe642fc7a4825702d201b469e8d73141e3302036c4cd02d2095c7f984c9028a2bdc03694111eb64ea43cc8cc31b86437a036c257009a11bc236846b08d201b493a81c895ef06cc4a64af5829243d2064c0c90962116c56e8c8d0c923242064c2b9161e2b7456a847f0f3203240188af51ab20a348cb4af5941609e4142828b1a7a349420b915681931e6456e8ad50962116c23f846b15ee2bd4072806b00ea01c40648f5b04f2494ca0840c98f5e1e6497f8f5b04f20a145638031019239f257ac2b915ea07340e781690242053487d87a70f7631947ad8279050a455c7bf8cae98cb00c4047828b21be32a257ac4cd0572106c6fe8af514492bde57b8b179aba19246b04af7851a467257ac4d71b9a39048874add88fe12046bb81ef1ada2b5456e8c8f1fe642fc7a48d7f198e05a42c0848d09b23eca577c29105f12b766bb82b9216e373256dc84b0f312b56258845b0902120c6238c490c92312a121c46d08d243ec870910e83932b540e4406d807239bc03692b88393090c01c8f6b1e5e086c0e492b695ab0cdc33a86b1149639fc1ce41c98646096c0ea802701b202d40e681c902ca0ef4569c3a704e92b1e2648d3c956332bc69f817518fd2aae1fb873294a3005400d807a94372bdc57a4a17803a005c03d4a0f850a3d3226ac27d050a34ca204c4e5142d0f462648c4286d31a04271424387d20fd40e641ef88ae07bc258421987de09d20f7c1ef048645ac11286b508ae11a4029844d090211fc2d2859b04320f440e183e906d10f468b5845708d2014c22685a50b361354241847f09021ad411281ef043201e401c807d04860f44a0d80fd235a283c2048a51099a17b457784f9143529462668afd15e2188c9fc4a0f941e2c0c3a68ada941f1d7c3a28adc881334a4632828b1b510f46029845700f200e40f78279065e0c7c1fa83ef27de071a10cc27901e2070452892871b5e0fdc1f7866d0cf21b1c38e83d1062a0e0c6b181f9a4aa1d143a6873f15d107be8b586b508ae11a4029844d090211fc23581f91b9600e4755807900f639bc077821907d20fd41fb83ef081216940e0859b235a39846d781ef004e19b433c81f10e3a0f541c18ab11556358a204c46d08d215e485883d78cfa36ba0fcc4570962504c241848108ae507403e82e7056e090c8b5822508d2014c226847f08da166c0fc840b03860da60de941683f3506403e82e7056e0df4132805300f200542668225033a499c1e483c323620c7c1eb83f703f217dc2f085fb141e0d1c56383690e9a1d6458b436988121fdc3f58ad327fa0da43688b16958f1d7c56a84090ff61fdc42887eb20b61aac9fe8689158d283e56d84cd141e13e456c4ad595aa0f6420487f70fd60da43688a3d09f22c32933c1c7023a4ddc1fa9266a83b504c8b582250d6a115c2348053089a120423f848301e2507425885a50b3629449438daf07de19b433c83170e3a0f3c16182b6a83b070425853ef88ae11a4029844d090211fc241846d00f2073400a85a50b36047c27081650cda19e418b93eea837089412a82cea8330cac34084e0a82f01f40e382eb059d5056175835925a92aae3a2874d1555504e22b8980848745ac11286b508ae11a4029844d1fe63d2462a817d09c219f43408dc500fa090c2ec541185160a14689517d8b1245f280cc13b2031503e0ba8f7f1b8241a29d3d0b5028a4e9aa06c58b0e52258452089d4a3f701148fd91f8a817141c873521b844a4f4a7c4c85f1f12486a88fce33223d3fbe3878fee9e53052c79454079e1a501aa04c1671d59484628d84372421501e3d38803266d01863cc8dc71ece018286fc0b321bd50160ab9190a27f126c89f4f2782f63c9aa01c18b0af15006266894ca5832124869856b223909ce7798272a563162495851e78056023a7c5c49509b23e2c8874aeb8be6416a572c35d0d2e1ddc3634ae38eaa4b02528c1c506b6479a526ca4d050209f468e4a4d9a6e0a1c6894a4b8cce4d223a5c6810cde132a1c4c4c91ab10e0e1c483830e96292c1c08a4c8e970e4c1c38a5081ab03543a58ae30e9a2c4a3a5c74b0ec62baa06ac75f0eba1d1457240d381a603540534c0b987a04bc60553ff86660c8407c5283893a3c7a62ac0a907ea029a60dcc552506306a62ac13b026e31529fec6d306d14fee01c820b06a64adc79792bea7f313246bb53f7826602229fac4830c894bae2c892ea897b12f406d80b89e6f054c79b53f3893a12ba9f8c6990d8d4fbe38e83cca7db032c27b80c2a7d70164250844ea7d30c244cb53e78e364b9a594c2b116514f960ab914ca7c7053c9ec404180821fda4bac5e90be625d2594c30105fe1c6c0ad83d2860b2ca40b58304a7c301bc0348026a1930a7c181c30306024322773c3fd10fd2cde04a846f1dcd2cae194832706060c04167826e83d700d40f5430582d20c041828b29165605c408f851b166d4f7e1818301052a43229c8c28f048e4e429eec03101121e7c3e4917c9537146c54d4a5994b20e2c52853db82aa4f6628a927aa7af0a8c38d91349fbf16f47ef42f185e20c841968428a7ab1f0c0d453b182824ec29e9c5ad0bb14f468298578a79f04ec621430f861e170410453cd86fe069a9e5cded0a69)) (q (ReplayFast.packedGroup 6 0x71407b41d383a6082a58ac66706292a4e5498b15028a32e258aca9318152bfe8e886f68ab727544e5855b12c12bf61478ea695f71ac435987788c1f16fc30746ef8dde3c0c6af46ef8de21bbc6bb4aa78d660fb490749d98bd6276254bc5e30bda2bfa54ac35501ed2a4e0a1812d1c712a3657e85e915f503ce079917e95032a4c54b8a95162929fe2958529137d08061008a7f0bd62bea53fca7f0403178c2f78a8081e70d541f38201084a075414780f287331364442422980ae2a9a100c1bf037207141aa83e703aa0c543338669241e42a41cc81f704020a3c1328ee5151a11b41148118a3af29244a88525129929264ac89c70a4e274a114c355062a19ac00d8a49045146860a281431ab12a360dc83e706aa0c54333920f0cd20e6413281c5037e0a3c772820103ee42a43358a49151a006c08c8473095601ac07c4a4981f245ec56a85d687330f9c1aa83150cd2199c85486a503aa0bfc1cc802327f603e2523d1a105060a1461c4399837206fc1aa831507ce199c9078669215204641cc80f8948b291c5248525148903ce1aa831501e61a948eb5255a1ee4952971c02d09924b8a943d0b108a52d3e2c38b4e90b305ac42c93d4a43b370c3e1917c9ddb00ac776506782e216142838f8a9cc711ec2be8e6307ee16643994ecf8b1a1bb49494e09a3f6356a6dcc171203648748be4aeb893a42aa4aac17126a5254e988878c929f186414d8f5d03aa18d431b85c30b764da436d8ea90d06147423e49458a2a504a361c6c31be21a5431847e5893a48322d5d089027e3b3a267c1711619111e0fb9286888b255c222942312a511164ab8445128240b457585f312b2251435586a10cc21a2c4a68447183a133a223c44706aa248427d89510a7e1332223c2031282250c16f86a11c6a0c544a4837d075e251c1ec840720ce1fda222c95710e247244a2905b0bc217a44a58955043a1f942d58445088e253c88b84f30d4624842e4835f00ea38246dc44cf924213ec2798951129e14fc26754238d1217b43554b3785322cdaa10c6dd0e61507e26c858709f950761848004a6db086c167472f8e5e0fd42bc4ef990923be4053505186ba4cc2346c545078217320f6c68d20b6414442741e9805e017a002c1ed000a07a295ac5b51ae93346246936c98e333440b88c708f0f1624285816d091a4ad47c4882b000e1e1aa0dc43708b9505ea0b8cf8a57317bc95c46778cfa19dc29053b9891a4ee253dc5eb0bc629ea54ac5eb1529504e21b9412a1f343e43554a938be617a42f68a92a82f21b467d5413893211f2436c5b519b117ee2fd8e3e889318fc43640e19cc2009c22480e109c921b6221865d108a21b295cc1e31a513e1e2cc93f49557126c2cd8183031a02ac95c8aab09c515460158f870aa1502e0158f709f6705d47d94dc19fce370488453fd9fc2431a82bd0890f3a1ecc71980e7026e132482b4ec382d23b0a9f7c29d02c14efe2648a20a6ef05c48be53138d3e1c92978c48323054bbe010811ea5a312e425b811ca58b38cc3d99056955719e428b8aab0af14ae62ba85770a322aaa8f1c83b108543e687c865c8ffb1d641c284070ffa478a94bd0f71c9d4a1e1a983129f4b0bfc1a98338958b0fdc7d2439f873e0e3c5624e31880e38c482d4ac987020e6c1c98ac8a4ef08bc11a8d289fdf12147f75271806249c293ac43125dd499e0da92c4a4670a7c9194b07844a4a5a35dc6bb160d49561f093fca3df11fc89f430f849a0c3a8d7c49b235d476e0ea9312a35b116c978519d854e44d2816c34d23b52b7606f8adc81b7036c8164011810a0042031c08500c53b4e0168ed2a0af00b482b505988f641628cbc6dd08f9290e5218e17015544860a590d8a1b7163c86d510f893237f62418dfc9f0700bc7c14eed9dda422287ac179109143862368574a1bf115425850618b364fd2807c4950106371c3c28009201d407621892d09fbf04cc24b816b1eae1e64843800100064072777c295060f186424283069d9b001c73ec13b1d9939be0298dca9c8316e47ef4dfd88b612b26d7c29922c936a62028d629a6711d43184c6580961e6a587cf670f4a3c42586c49720c12bde20280ed22412bc677787aa95c3037c08f4adf893a49da56ec56b1f352b5622d930694e729cc5708759161929ce39f874d15bd214e14b88528a5b3d2402691ee8193262c310898680db01b425385a5019246b4240847f14e613342964a739b121e8e6c2864b1b0d14b62968d8d0c92363a296c6550d724fe457841ef83de36146c6865b1a8507be0e48d410caa351a0e4c6590cae3622064c06d0b3615fc240847f090603246248d77281635fa064c0c908fe01b42cd81c91ae613642418c43094e07bc23684cd0a5a1e8c563807f04ae09548e981c1037632245288279141f04647fc8cc08f4711fc03681c90b4a19646bd452d8b4a35ec2cd852d0cb234f2296cd7300fe095c12a81c103764e646448a51023229cc0ba8cc08393032403684a70b3616942bf848308de13240e481450a5a360c3768535104e1e8c7ad8279050a474c69f452d828a132424684d92752074413c828505160a3440f91d31a2634dc40792f122822ac491a41c9989a31143768507091a1364296881f101e15749df8c4a819301b42cd85a503de120423f84831882359c6b68d6901924ea413c828523a6) (ReplayFast.packedGroup 6 0x51455c8ca306e209d401081db03b24c241fa80890f3e209474f8cdd03160b3a55cc145006214242c6912e956b09e41408aa719d645546518f5d06ca33d47a98e4524e12a9e30c934b19d52a5662a8194951347e47f081d0950300fc7294a7981a203da53bc28b1d0529d601f8dea94e30a543064a6fa7260b1400e84b294db1c143414a6b9282297e1718948948b0f9c3ba83a90851150e2a19208837306e48f949cf86ba1ddc9f8411b885247141f3811a938f0fd495949c18d3248524ddc69b06ae0c5a4d1c0d100d51f8e41487e293430ed4837499fa84238dc31b468182ba45322aac0150231139e2c393bc89a719ec19386810656134c2d093e321562bac8d784e70e72066c2aa8b6c89a72d9c0e98b230cde0c74340832b09a603e426480eb12612676373912e92f70c2450349758a7e132a41bc0b3203d205630984971029074e5ac939116b2074c9ef8b7a83a72dfc30f81d30c922dd20e9c66f16b20c74195845b04aa20dc258807d03a6169407b49698a12439a4a5c59b0c89218e3ce87b3108f02cc97147f18a0e3e2239ec7290ac11bee22d930e8a4f0ae4102c8471d0507d6261920083a719bc18e86c68203120c8c640f3a4aa1bea038c9d113a61cf44ea406ba29e29b403880f307720e8c1dd8355152a06e4205841b1c32472410281d303ea01ac08041f58a961a9426884390972409a0e9c4cd05fe0d5407983a307722a540dc840b00e238640fa820503a629b420b841b076e45744b483bb12ea218c6a387f11862149c4a5897a8a4f04ac6588ead02362a64293497b94be29842758a6292eb0bfc1aa80f307460ee454a81b9081601c470c81f5040a074c536896923922a224b4c6b723723cbc0138e611d5a12f2431c0f3076e29b40e9886282030bfc03d8a5100a23cbc08b8aa70201218e16f886292cf25d44bb455b887611e42ad496388b617224afc3a310a5252e3ae875714d121763728ea88ea71cf44bd455b88d618dc2e5452b87da1cd2294c3ed0eda10b21b5c4f5279e305a048cca50122303c0918c18847b30340978c4280e3453c07983b700e23074353885d06aa0bfc11e80f708164d246e2423d807208f2038c35500e203da048c13b1c5101c607983b9077607143f880f300e221741db83b90746310c048836b012d13d60a2813719e907c601881f080e329b40e980f3076e218c07983b907761fc4038436b802e45da038c1d300e221742ad80f307720eec4da894b13760dac0dc85290c4e13d44eb452990ba156c09b8d0686d70edc1dc83a306fa0dac31385290236045c23d90b88a53021c294436b93ae267c4b187530d0e1b441b590f714f114a66508ccc8a4f15546a541d38d3603cc1aa81d280e303cc1aa80710d36074e4b386c681931ad48408a81171501c603880f3076e0ee41dd83550192302c29340c980e2074c42e855b01e60edc1dd852b0192353a038d14f03a629b4294885d0ab603cc1db83b900ea01c4048852b1a9e30c41458e711a2d14ae1aa80f3082e03da27ac4f5138114a607983b907761fc20e9c35503a603e2293ca450a52149c55f45298a5614a455a41d381e62a5420581b9038a25a41db83b907460eec03a807112be3f540e98117154e0404907495f81e60edc54a915d038a21742ad83b90776218c3f884d589aa257a4b4c0f306aa259e20d80f692bf315c13f8c248a4f149c55c4863930a262427a898290bb29b407983b90776152c60e83b907760e8c42e854d08de214a42ec47b10a508f611e81d282034b740804691892a3e62080c6b10d6e15545a08b9102021a42163c335058d1fc64af91d68fd704bc0958c5a82031fac3f8810112a21d4c4ac47f193461d4c4ce47eb92c21d4c4b4469192ae268408089668ab703cc1dd83b70c6507c60a290b520020332079c0f3139e156c10d81f122fd156e71a855a8be321e416c88748ab70d547fb87f10ab603cc4d083551972273c1968425038a03cc27a899c8ab71fc41aa8cb9139e0cb421281c514d6109c39d81b90ab614ac34883910da229e4431885d10a21fac18a86a506d6271c27a8a710be229da4e3ccb906aa273c19684250372259a1b5c3df06d5156e1aa8cb9139e0cb421281c513a6156c3f8d1e1138e0d5465c89cf065a10940e291e1137e29ac1aa8cb9139e0cb4213873b084a06e407991e10a5229bc53a8ad707be04041c886d11c9e1fc443283150d0a29e2537ca6b0a520d5465c89cf065a109c39d8425037203cc8f0868714de17cc39d85290d0e477c427881d133629e61c891e494df29bc53c83df02020e44368929723c929ae8ba8cb9139e0d541968425037e07148f08a6b12a12cde456802687cb190c1f24a6b94d6253258ac05d01f52a5e4ac895b0e7a255a546c5ff2385273e4e78cb923c22a3421581c5037e25347eb911294d713d44ab426f8ea61d0453541f183e207dc1374a8d85fe2c54198840f152929fe28a854694932a5c54649cf86aa302c0908b1507d63b9407989cf022e046c0108e98939f048496b917f152625ae01d8b3692bf048453f8a488ab713d44ed455788d211b42bc45558ab6155c4b5855512bd155e2ab8559139d2c561aa8b149dcb0d541f48b15962a483a71cc3eb0329088e1f48223241d29b61aa8c0a94cf1d1c5364a6594c6299439e8a6699730d5407c8355062a1a948b7917e9817)))) (q (q (q (ReplayFast.packedGroup 6 0x424c841855102420dac799864f1e1a42d46bc45518aa2193c6bc85070b052a0e3278be08c8b18b432247038aca00ec3278c4a8acb00ec62680190c5618b42b28ab909361b5c5c18b8522a515960cc84b79b0612d69d38d7a88a31a74317862d0c5606642278451060612d435a81ff0032129423e86d70e42454c28e85a724a612dc38c8ab4896f07fc34e81990c5a006422784a50dae1c8431784510b4e494c55a81990c5a006422784a50dae18bc228862b0b7e16ec18184b50bae169c6f8847d0d6a454c28e84b70db214142bf803900521b9c88b912f22a235cc6608bd91b82322225ac44f0072006400985bf0c5618b4252847d0db2114c22e4451889e00e400c80130b7e18ac316862f06061c0c252847d08ba1594229444f83fe12d4258844f0ee21142391cced02723052227c4b503fe16fc315862d089e1b0c54144b58962066401d8019005216fc315862d0dce12d43918b8916722cec55c849b0dae454a5c4c57f0936166c23e8c1b0a0a44ba391c1990b7e35d225ac4b1033200e401d80290b7e1b9c5ee87231712365c25a91fb1b2112d6009862b0c5a504c24c84b48e4715fc6238d7d0a0e051489745519b0217442a845838b0644ba381c6b5003216ec2df862b0c5a47ac23e86d70a2e454a25ac6d9089906660ff90a920de0664228c44f15050666854862d227e0664227c5bb0b7e42c470641998b7e066401c8d7d17ba47ec6b54199833242e48548703007200ec01480130b7e0774316862f089e114423986b70606454c25a85490242311c6468b7317ba2ddc2b6cd8700c23d3a0ccc545003218ac2a1871b002e005431781990ada1c8c9b441998e36005c315862f26d214fc2a28539217242a438780150b7e04640cc81bb1be24d5c4d841998c5e18ac29c85451c1604741f781190a7e43dc0cc80df098143de2a285390e0618ac31793d9023a04648a98e0b07de0cdc0cc50b9a1520064315862d21a612742a150a98c5e18b431585bf00721c6c00b924f0a2a4da2849cd711ad6193c6b750839926193c648506f8e1e16fc315862d0d852ad601d85bf189a311c32d8c2c8db31adc36c8ab4a04f172415385c4975b0d7c5d64e078daa1a543b2871e86870d0ca114e0589a62d1a676cced182a051c60c4c3d9c0e13dc27d8ab68d471a8c7024c15982a04dc09d8c3c982b33b460a5001809e4afa7fbc51b0946500a7fac3a706f50fae1f583e901552d0e1f482eb08591f8e1758b4285f70bec3f18db09fc31d6417184069fab037c9c04f99a3ba21327c4c35f01a24f8407c4447878a111a176c35905da109a750c1bf1d413dd61a883b70849197632086ad23c619727a8c50f0a9902b67a880ac9ea71c6460b812318190bf61ae86c6819f033c17e4f3f86a20edc2134f2f8066441276ed0491db93c0e6bb92b51a493bee24d84991ad11cae059872a9dcb11cc23684aa9c3311dc70c4bad8436271a319c2b10c652c762d191cc93a3274c4e8875513511c660a287190256330238cc12b0e322c745d74b4f83964c3472c80f8963b11fc09b812b194616840908b1d08b62b548c18eb108e62d3c98b4b1d82562c745d68ead8c92331265dc47f12952eb60958cc8963b04dc0958ca30286048458e8cc7175a1c6c3878cbb197a39c63278d62975b168423f931708e612ba58fd31725ce11ec288847f24e618c258ec47f0e3204dc0958ca30242399458e8bad163e2ed438d931708ee11ec70cce190c6139962d093029c9f1ae4a0f4cb78c320a7c8dd47199c8a04dc0958ca30242050c73885a101d600c47278719197e47ec7328cc30f1a143c24d884a88971adc35a844a8e33126423f85a1196e2a9c14b8ead262e504c2a487130e321c948498b4f9c6e2d3a756c47b0a1e382c66182b9092a396a727ce45028604ac09b8ca31ce211fc2d080311d5a186477294130a2232dc38d829f1c9e4b9a772c0eb1cca1e3465f91fb2622330a756c12b1ce200fc0758cc719523a661458efa9d131ae42c385009ce3391409b812b19462bac6364b4f998633245a78cca9ca7126422a909c9c9f49cc9374e45825605146604e41890218d271ac323063e0662714c62b0c5a11f270cc51108e639026f9cad3013137161a883590419352e23c802507ce337e1f4827692bf257c1074cdd994218da666c29d012932e61d682748e131a7c26546fd8dfa1c247544cb18ba223da650c7050e2e3aa262dc22f005e2a022b8c6d71d110b662b89136846f084c16c823698630fac0cc4c258a0e124c8414c0f852a4e7c7364c0b84fe34da5c8c64d1a6d2e2e9b4863696db1864244847c96870d6410d825896830ef42144ad7a21205d42858f74957f05548424965850a259467d4aa78c3a0dcc429496584f20c0c30c8aa7050209f42408cd91c1616fc7ae85c30b760ae467c836519d62d2c8a083731946454c7548ab919ee25942398e23097e12ec67a8abf18e633f46f98ad7177200ac976928b19e52b5e0268f3e957f04cc7fa81750f4e1eec083496599ee328c67c941308fa33cc24e8c73032633f46f981750ba2259255cc49b0a2e11f2536c4810b7a29b431b4ab58976454a553c2790c322a9c2408638954f09e413e8281154e2ad466d8ceb0c321b9c3888cdf157e3abc55c8ca2957f2ad413e827905022a9c6758cdb0e22337c1818b430e2e1b9c30c82d10062) (ReplayFast.packedGroup 6 0xffe47685ff16e50e2632d82d5044a0fec1c483ff1a8218d444a48c18bfe240244ac38908f211ac318463596e617fc3ac890087ff0b8c1bc43898cb60b54112838916f22dd46a08ca107fe35721c4c2d5044a22541c482ff0d4218d44608ea90daa3a7a460cb5d07fe2d8a31ac479004a181e1e2931887130e24303871b0e2e10e42658b388c0f1c6c5b38b6919410e2616a822508f211ac21d84710c0e18d45b18f09099a0e24441463586f208ac31a82d5044a11e4235843b08e20ffc5ae8d131e1222e669e84cd117122561bc822b05aa089423c846b087610e423886b10d2a377c7eb831d0c6a328478484cb112a0ffc69e8d131173132418488d6912b0b8c69b4635804a00642df820c8c0f2d641ff8b6086f323041bc86950d6211e4235843b087211c46ef8fd71ca20c741b088951e1222d426588b886f336ec460837921ee089423c846b087610dc85c8d4b1b6e18d43048607088e1d7c21c88df0ec6242c88289751205441605f80c1113e22c403a81c101e9352e1128d4b1b2d42e66a582251b2e230431790f70b7a11e421d80250872385413a4dbb9a9622dc46082251b76420c6cb4dbb9a96230445b8379044a0fdc84f8dbb11f2420e1b08dde9b7710e43ae88f30ad223c427588ef12eb1a7c4ba48c19a9643dc11288c1222e2dca460cd4b220a08921bccd4b1b7622dc1128479004a4c9413b90b906f244dc3af88c086f308941bc9082a26f1ac423c846b087611c436d8f0926cd36ee87b847908760094238932504ee42e46dd86b10c02445c7e186db26cd36ee6a582251b2e42e423c802504ee0de61bc8dbaa2330fe4707511788f211ac30086309a970b5423c802510ea0d648588d4b053e11e423586369a9721d41ac82d508f200946a5842722270ea41df8274a20b22dc3ac88c2917302fc45c50f7844a196c16a8d410ca6361a85dc479004a42c696a90b1084d42e623c8025053e09c2858c3e704ed37fe1908dfea15310ec21b88f71c7e22da32dc65b21271784445843b086e175a841c8c30e862312837c56909bd32c648b85ed121d196e11282d50cb632c2826c6b30daa3aa273cca4d187230b413d8c20996310dc6a285d11a752cee34b85c885ab0b4416a8b3b1cf210dc21d85d7044a0c7419384d31c0a2d845b28b7516fe10a42008cb09cf311ac11282d5052a497c73c8b3b08e2253a773c0250032387c362820696770b541128b3b1cf32de43278b8096770b5415582d108f2006421b925f25022cec702933b03a62c8c5b28b670456011431d8b311cf2422216ac22505aa3b9c8648b3a9dcf11e423582ab0c6e1ac43598d9707523b9a81ec2251c42470436a8d9691ff007c23882e90151236645987511161234e47f87571201233e46c874f11c50b5611288cf27be0b52467c0190c7611e42358f910d621acc59a8b5516c60a1c14a88d30e8a233a773c479004a0a5413a4d979b2e3a7e3a6875f123d0b5614a82d49b2f23f43a288f896e72d0c47d875111f12d0e3af8759123929663af890a94a70894440c88d0ea2223a188d2950a610b5623c846b004a10e45b942258622365c1128a5319fe40245f142258876006400f8437044a351c6ea8d891102296444685f30bd221d471f888a844b0894529887705c20b5416f887f10f221d41ac8b429713009400c801f0046221a27dc439086e223427d84ef10de446444242259b1e08945c4829f1b192e265c4864d1a8d392e71e863097130a44112c27914a610ec00c801f086e358c6cb8b89062208941738db51dce33fc6c48dd51d3d08965c48d9714a6006400f903d1baa0894725503d803e12cc1888d971ac609e45298cff17c6324c6c794072285409e6e38801266d3b9e2f0843b204e22fc2f785f3121e3b9c48b4e5b8056396a813c43b0bd217ac2f188c11dce22f2787c5e90bd62302112c43b0032007c21b8e3f0bb601dc196822522360bda773c697204d2e26529842b1a8e358c7738b889d3f2f8c0158f0e9c97222c6c485d11b1d365e21b8d70843b08742ef4d91911618fc448431186223132676c3b504e9337606088ee91cb23541c588e48623006400f8cdd224a45946768d471bee18ec1548dd51a5e03f46c68d631b120c242da88db22fe0c4403b4ced99ba45948928a5319fe0b448d3887f07fa45146b14cdd97c6294c67f80e701ea21ba44dc4c9113530562358019012a0ef40494b8994a633fa5bbc87b06fe21f25b9c6350c6e3cd471e41e7801a079a59dc47908d60aac66e4b398992220a55ac23515012a0e0ab90d894b3006400f91a894a7294c6bd84c914a613344414a5388e242aa44ecfe7207a2182381c4eb09f2227236cc3231c95191682684fe8c5b29641bf839714a518ae336939c8b0718641b8829f25de09d22b6c14d02f248ca2b2c371053e42ea2a8c5bf188d122e2c48cd088a312041538636889f12042284199889e18bc315830303321c44009862d0932504c36c848a889f16fc227803908b9122e22986b5129d11462d293f2833300ec2df8451188e11440cc85bf091605146ba448b8b7e11440cc855116ea0064315862d0dce35d45bc8d89216a122c3cf849d104a11f436b8e9f22a6145c6be455188a200e42df8bdc891716fc5bb8b73005207742b68c8c88a311442b287030c8a066401c803b005216fc31686e7095e122c24e84991506)) (q (ReplayFast.packedGroup 6 0x1d1c47983c701320f142e68e5d0a7e225c27c88ee878f02fc11282ff0d42413447e874711e6008c0ef812108ee0b541d7811d087210dc11e8f53025614fc2cb889711de137c27688f086f302fc1bc88d5078e133447784f909d6225c8dc88f0878f089416a80bf03be0ffc1e388fd0e8e23cc29f8cdc87ff048423b8b7b24f62cf409186591c090f1e36a86b31d521a7c66e43798ebe089217ec2d50b9a077c090846b00320bf416a85cd03be048423b8023209d0bf68c7823c83c3241c06088e2817b077c05f822511f20de417e853f1206078411281df017e23e41bc853f1206048416a847700460ebc08e812b017a227a095c6a105fe0484235843b08720d5472e83170e0e462459f812b16690ebe35086db075e1c7a17ec4390e120b542e681df08f200941e386db05fa0f1413a43c792060b540ef871d0d42078217ec90303c3030446f41df877608943af81df07760784438822505fa15141bcc76312150bf652981df85fa0eec0f0887105aa08940ef85451c0e1d8c3a6890c83bf077c1dd837904490bf61dd822505fa077c1bcc75906f1077e0ef89bb03be0eec0f0887105aa08944468755111e08942a283c70d4238b41e941df817e08940ef8b7303be0eec0f08871044a15143b18a5887a70f4c486874912150f4e3b0874f123d077e1e981df10e207842a283bb044a420c3b188ba85fb1ac40f0843b08721c1c18e8dde83bf0f4c34a887103c2151417e85b307760b5411283ff0cf62d4c38f83c903bd0ffe34a86b1087610e43838ea91c0e1b6c46781e31a3a0dfc474874f11d50f4e17e83d311c224041ff8a2d11850ffe1dd833d05aa08940f18d2b07fe34a42fc891905c6192c35743ff8caa08921e9c5bd07750bf61dd81e110e20b5411283d30876151417e92e912121d8448842fd85fa1d8c48443d3877608941e9875912250f4e11282d507760bf45a143bb817e21fa0f0c87107a611e405f81e1077623ea0f0c0bf05aa08941ff81e101fa23d478186ed1b0a178c2f790a883c3089416a83ff0c5e1bbc05f866905fa23d434688b703c6078432d468d8c0a23b2334c2250dce02fc5b9465b91920f0c46a43ff844a1b9c05f8b73044a0b5437786e708f200941ff83c319710ffe05f82d5004a00641ff81ef05463b9c10743ff844a009400c83ff11da181410643d38b7a0f4a317cd2b0dda34922e0c439086e41ba2dec75904490f4e23c888f10e20eee16a85cd0792009467643898d4a172a17ec43b05f90de616a843b06f21a5c46085c486f3009400c8fd7041a28b448042fd8d2e172a174c6950daa1c7208dc69909a102fe08d92fd017e0b5417485a10b990ba608d92fd0386008c23b81bd023211ac00c8093017e0b5411282e90dde2a4c45942e9838611ac23b8378817f046c112847700460ba41db83bd074a0efc08e8c1508ee11ac17e81c5017e0de62a789cf110102fe17e823d11b2229c05f889285fb11dc235854d047a22cc3ab88aa85d311e40128ad308f200941c482e9023618bc20b85bd05aa089443b927d07a60dcc17e86590c4a30b445983710e310bf6012801916fa350c6248ea904fa34ac2e0820e85d311e401282fc82370de416a8479004a046c1dd865b0b9a19a417488ff25fa46bc346827708ee008c1f386db1de6291471a81188cd30b542de84790876009421b827104ea0bac6da86db1e42182232dc11b08f2009488943bb8ee6046a1bac3bb1bdd046e08d8fd714a5046e112888106ea0d7408d83790b7a11e423b846b004a1b1c9f886690a8e40ac295857f0cb618142fc87a305d20fa456984288f470de423b802305e60ef45a091c507ce047c6c884371ade33f46c08d6119a2332232dc46b08e212b21bac37506ba0b5411293f10cb633ec6bb80e91135196e3258d7919fa1bb407488a086eb0d7408d8479004a4d14197911b16822b4a0f2c6211199046e08d83790b7a006400f8dd501e9046e1d3822514a6046c7a988b3114e224c3ab88ab017f273c05f88a882370d7435883a705aa11e423b846b004a006400f8471004649ec08e811b06ea0e94754869720a20dac45988a503ca2cda1d3c46b0032024a1bcc2d5044a11dc011842b06f2469c1d283bf023a0e9c216835d11b218d432c8cfb0246331a31acce1024632ba1d3c479004a337a1bcc479004a0de421683e904e10de6215837908f200941c4437988560064012835d044a11e42358df308f2009413a83a706e20de2317c46b003202520f2c0250032083c23c8627189234ac0ef827d03ca350c45a82eb26f916f611282d50f46089416a86550c9e362a11ece4504790e261d4827485ab0b5487b42fd874609d216ac38908f211ac16a86310b7a0bf416a8a5286f33d4c46c42d585aa18d41bc82df10ed0b561c482d508f200941df862f06ba42c2317c2d507120efc6ff8379045618bc21d843726a90e261c4887e8c6b11e431a846b0c6218d416a8b5d16b20e241bc822b044a11e4235843b004a00642388f091942196c47a88951a26083471086d51fae365a44ac1dd03c640f446a41df918e077c0f088da8cb70b545ac8b5d194234dc238846b087611e478486352176009400c83511b8a22e4689463585aa2d745ac865b1a8211e401284391c7a18d43178f348c6b08941c4865b05aa35041ff863511a62b94529463585aa196c6a085ff14a5) (ReplayFast.packedGroup 6 0x357c50d8a1d2205067e35886b30ef5038e04c92fd0b4a038c07a888f033e086c2358471095a0f6c1f0843701c611742f086030c0a0cec1a081dd089207dc2d4868f01321cec17d88f711f223546d8881b06850bee34783470732245c46f839705f50e6634780990e761aac571885511ba20a46d8434183ba07940fb86210b510cee2358471095a10dc071845d0c0a22340cf821b05ce038c12c833b111e11ac23884ad013210dc22e860508f2180c31885cb07c21dec1fb85e11e3e4bf42cc873b0d560d046fc87388683213c40e819f04360b9c071825906a60c74447846b08e212b404c843708ba181423c86030c62172c1f0877b0d66178439d843b08721aa470a86830d9a222431086f911ca026439d85b681c70f8497e80990b32067c10d846b08e212b4173845b01c6096c18f83610ef60d0493487388683067c10d82e708d611c4256845b01c6096c1b083db25fa223c04c859908f218c41a78341069b18844444341886e10e426f8d930732368a071c46b08e212b403a845b07c210dc21c92fd111e02642cc84df033e086c1ed8f1f0b4a11e4012801f00463a5c27d83410ef61acc1fb834d04ea0c0437092b701c60dec3918870869b026427d81dd08ee008c13281f703f60d340b3811c869f32c42f185e912210d362fa8c0902c6224c45788a7115a18b4458834f0a810d060ee802500320d348e18a2b041e1a14391816704ca224c45788a7115a18b41a085418c420bea27dc02500320a5c27d877b069a470c10744fb88f23e8c42943e1a5fa02640cf821b08d611c42568f1f0b4a0b9c23c801f06b20fa42128c15247e029c1f0845b04b6214c8a08aa71fea024443843e188f2009400c843708ba1f8c301829712bd0f6e21d84370bb502f605e83e10da60e16433905a833f067c10e82e7111e224443c888b01321cfc72f886b107621443568889069a1dec3bc888d0d0e17a4355905b069e21ec43782ff03fa1a940e2855b017e3dd21a6c6010699067e04c819f05ab1dbc3b684fa843b10ec21b821c833f223c04c887f10f217040cf82d50ed64bf216ac87905b60f6c44683490d0e026439d8fa310fa0e143fe840711121fec2fb8851111617a4355419f85ce21fc16d8b5901321acc21d84390e5a1a0c16a876b0ade15a44468873110a067c438854109d6220a2e0c0990c46170216ac87f05b60264173847708d6009400c801f00461e0c44382d50d32222c2a388830c8214946a845c190f221fc16d809905d60b9c21b8ce319ce4bf42e083988bb717f42ed46238b324bf22fac6930d0e237a2e2c3ef1eb913ee0128019003e008c27d45b7911a21f41a486ab07b20e147cc44fb89f6221a2d4c91311ea244457188da8893026439d888f11162234444887f10ee1a1c1a486270b521aac40d85b6869b11e4235843b0cb61a5c0fd86370b8907961a681e511a10d36312862312250bae2d292fc85cf0d3444782e70bc2026439d82d108d611c425686030c0a17f4444888d1116188432e865f10f2210c175885110fe0d24a1142e788d611c421b9335086e10ec1a68e3f1116091c17385e90bc6223432d888885cf0d3421b843b1c7e223c23c846b08920b9c43b86370c4a3612224c88b10f219046c3434d85a221d44478449042722342358471086e17cc109868d00ba12b41a6845c842710ec21b8213042a21e46da888a869b40b442b878910aa21142f98687069a026439d846b08e24bf425690f90cbe166431088890bea36443b78fa310fe19a443e444981321cec168846b08e21abc2f092fd095a1ddc3b585f910fe2244224888a8d5f470c43d887508d6009400c801f08e210dc256845d00ee16bc34b8889041a4ae22e5c43b0d0a1a3c34385cb12211a361a682391c5640b2334c34507b20e147f044498d9e0f74224465b88762cea1f3c03507cd14b623d909487db14b48a540bf87da02fa2b2c6190ac919560ad8b1c8c5f10e455c42378be608da2fdc2ab2379032635880c88a5b14b4258439f87360e7a0dcc35b037114a61ae85288b7b127486044bb88fe3c0216cc4bb05b1165e1f692da8853005c7da4061805601821ffc29f26a10f9e14387ce87a74f8c55443c788de41621ddd33f1e290ebe1478f40874f00bc759437988624b3a17ec27b1a710b5621d84370bf50896462891b122a238c310833f03c60bea10bc1751945078610b887883bf2e240e18870832b0f9c1a883a3084d04ae2b5819482370d441f383a3085102fe23c847706620f9c42e40bd8e8a1cfc48e409983be048404c80bf017a04ac08d8225099a0782112c22502560eec0ef80bd0e86238416a80bb11410b5604c812b017a23840ef89c106f104ae17e80990d2a1ac40ef812108ee11ac21d80190872008c9988093063a3aa438386db023a1c6461c812d181902fe05e80bf074e04ac46a88fb0132077c09082d5044a10ec21c811b0dde0f3c70a869919b90e9e04c81df02420b5423b846b0d2a1b54826871d063a4cc2095c2250eb2077c05e809902562704470837981822412095c5bd0255046e23b846b0872046c2a7412b83be02f445080bb11c102f67eb8099817e08945b981df02420b541128477004602f41bc82ff0d420ebc08e904d01321d241e983a7047a04ac29f88a309f2241a1d3c121074d026617f86a1209a077c09080bf05aa0894235801911fa))) (q (q (ReplayFast.packedGroup 6 0x5542b243e58632293a1f0c3891a8e100469b43dd8a1e128c17343db8f1e1ec400143c3871a31721d1c0db023d07ae64782571a85003600681ea873308441c9d0270f190e466b0838b87fa4b321c4c3fd1b510e16042907087030c4c2904019803240021a7c0191c510d3600c8edc869700647c44349803215c21a3c0190a85037600c80dc843f006410f43458032268a1a1c01914f10d0600c8b6c81a3006406840e18032038219dc01927890cb600c9038862b00646de431380321b5a17dc01920910bae00c8e6c85cf006423e40278032009a16ac51b24ae3a1211cc5110a26454c9374237856244d2116d15f2719089e5848fba83230fd40c882ce820f3dec083422590461ecc00142218c322e2a10ec14919d502b681780ac842b052478e42138032303a106c7b3255903360ba849502663722063c55302e25032001c0cd0006031a101c515241507b600c8221044e009a0f2c0191532465c39a41e38862141c79e41e1803211fc24d859508fa3b1473f83c683bf1c64047419f8f32426a071c2711c163f92067c6491ab902fe20d8782813319345bf406b85063472012c2891815008e0118d9b1a9e19446cf4023804635343248d508047193432b8d9c803f0c8c768401981324bf40118019087610e439d87710ece01ac07185cf03be0d2405f82ff0d42033c0f088911b220f740cf840706fa078c37e86830d9a1b6c221887d10d60e044288877004a007a0f1c32516be2e4c18982492646080c30441e18b9e10ec2f08f0f069e07f42e4419f8fee21a43fd885100d60f740ef834901c61cec35586610c7e110a067c0bf00d60064011819e817f4bf400c87671122077c07185cf00d64bf400c87670e760f740f080bf019e1b4c43d8d910bd20e120f0c1df01c61cec0f1887b03c221ac42885e920b5078603583dd03be0d2407185cf25fa00643b3873b1b2221f42f4844320b638c4331884d072620e443b85d304ca07820f1c06b07ba077c07185cf25fa00643b8873b10f60d2421d837f0ffe38c43fd85e1069e1f8434e85c903ba47620efd2fd00321dc444640e3a5fa00643b8888d2126222c35a80e3043a01ac97e80190ece1cec21d8439112221ec43a83dd20b6419442a839316ee1f6443b83010db6099434188790d3a078c11b419f8472111c05f40e3a5fa00643b386b50d4210ec21c82ff0d061b3439d843701c62134434889107ca36d443c40e380321ad4350843b08720bfc34186ff00d60d2439d86ab0d1637e4441401f803e2222067c87d04ca0b6c43c40bf85c221da05ec28319f501ae011887e804b1a242f286aa8047006404c877525f90066012806b0032187c1a1801f84060cea00cc06b08d611c425692fd0132166417580bd004a0b9c23c843b0032338400f83c30126350c31882b10d4a258c21b8d3b179634fca058c2c803f0b9c01280bd01320bac670847908d6007c35286311a85007e04c8023086e10e497e859909be11c478f80bd004a038c1738019003e132c72e807711061c0c5e580ed113d008e035802301324bf40cf802505fe11e423b843b08720d5c34d876b0d061b941d5831480d711c4011809908d612b405e802505ce11e431b806b0ef62a340f28d4280d7026497e80bd01c61dac109402388d611e4012806b076e18dc1d1802308ee0ee408e8c15017a0b9c05f888f068221c46748c37024a32d205fc41b013101ae03582eb013101ae012835105fe038c173843b086e1094197832d017e01ac352869b0bbe182410640bd81c621d444780990e760094071823906a20b9c23c847708d6006400f85f105be0fa443b8f75076e418c318834d111209946af868f10fa0e44368887103be1f7c9338ea10386220c439807710de151c292834b17d21bdc5c7822d019e2192012c0e310ea00944468225111e21ec10a85e101321cec17d82df10ee17c411c826510fa1b440f6864d017a0b5444842fb844a038c43a82df10ee17c443d888f0716099443e4225804a038c109c8750426223a10ac02501c610ec21b8099042a038c1128239087610dc97e876f0bae36446c34225804a038c173843b086e350410ac5d71e1e22fc2f98916841b038c2358019003e11c403b941b095900960718025041a1a5c00c801f00f601dc2ff85ae841b11ac0128471095a17fca0d4025842a038c0128019041a11e4235863105ce08941a18d1a844b038c0f1421581c6009400c820d08f211ac318821506fa0b9c11c835d1caa02643bb82252246024c93382fb03c721d443d81e311110bee23c846b0c620bec1a1c34d111d0bee23b84710af2007c0128019004634d444888870ab221ca112c0e3004a0064106847908d618c4173809503ca0bea10ac88f08f211ac1a18471095a0d1c31892fd0afe1ac407182e7087610e421b80990ed61ddc11c8b591a6e0e2434186850d7a506c02e85d7044a085445e88bf0bc618846aa4215868a23dc46a8a7b04290d1636780990e760d141ee8fe10fee1fe4434881d214a1be431f8621121d0e2623c84771ce90d1e2ff865a847321d4171887e842b0d1c349833f0132243c48482150ed61ddc11c822511ea1f5c1ee87fb1fc10d1e0f186211a350d0e07180250032083434b846b003e11c41a184ad283616bc03b434381c6009400c820d08d611c42ff84ac8683189443b433b88760e2217dc87703ef) (ReplayFast.packedGroup 6 0x53620b8291029910be21782c11f41223628a8bb280cf00b476a80669117146c1734889a4360b9a21cc29b0c32121421c86390e2a4942443c4771a55221611a802d150115560a985150aaa417a441cf5d1c1a0bac1f78fcc8c7b203c31e48819b5a41e243fc15b05561c6c9488e7b183a4f9a31ec5070c7a40da43ec0a1035a0ae417ac3fb05e921ee42b8ba690f30b2485648778c320b9a208c021082121d60ad922890e7464c79747c1816605d408287c121a121c60b590172085040e9e6810290df04947a7486b9e8648b475143d3882e0f4a434cc5d1bc2309a322c4d90c89219e0bc8f5e89c3398457084e090cb29dc88f879c90bb05ec94f485982d632b21e9c29107a521568c9885490af1c3c42248558e323d3a429c0b3025a0c24769484f9cc2138428e8118909b3c343dd9149210d0f5635383d4908b18649b2414d829a4a722d1c28d0b451bce95490332021089609d822527611ba670986f30dd219921cfc169073d160e283900e8ab7186490843f5825e2b5a0edcc8d2672324a0ecc29f0c3246f2010d0c9053e18642ad837104ea00840ec81db059e48fc198831f07ea160c984846d0e2e4e1c31c42fd8b6a0bf2372c281050a357a2e2ca1921dd0f1e14b815b0a2a4b841b886e522820f4c30d81bd078d145e28b84e2897b0cb46ba44138b8a46c2205c41308160ce2226c44d22e212f2398c6f5086214241c287851006207c39847a590b61e943d3484382f620ee0a681ca907316740bd8f27029e20e406d81cb0ed215da41cc50f02f63c9c92080db260918fe01991ec887b10f431f855c8ff31fe469f48298e2208da40ecc911b023fe4664481b816604b4585481590161eb487d480d89b24e8a3fecebf230d1fee14593a88ff34e9c69e446988d211cc32a47f7a792217a37ec3fd0df91fae3268d6e8fc7050c6ab47e1990e355c3c58cbe8fbf09fc1428c208f171e2c3cc90f08fb303a449147d7891a20323e7d3a71aed1f0e3268cfc8f4b0a046d547a381d603a45e04789a0763be23bcc783158a1e023bbd1f910161e5c783476f871600c47d687c48edb08d47e491e68be317c442345a38292456410a40bf8b461c4c05f476b81da44523b3c2e72436114a3b1c8472066431a3b0c13913c917d628385f48eaf1b9c94947559c6a47ca106c14304191d4e73b871888b311646be474982d63ae222cc5b51a4d07a622c8e6e801b00349cd406b80d607a23a3c045244d1cc609a90450a651cb606590330a65010e0218efe8e131c6462c812f18211c0e285816d24621f0a37fd4210e621b7c17346fd81ce43ca37cc6db1c5d159614f86190aca4392221c2950885144e7978ded0a251bbe24b817521a246ac0514565829a1592319d109235643422b2c6330ac91a6637786988def37c40fc46a5987a1a92377ce370bdd1b960a6936e8dc7186414d86368dc3018474146d78b8a4db234bc4691a650096168802483c3143c0f0462d824a21622d4c5a919e112fe18084be8b7737c434b4329a7ca18b2163c329058d15a62dd85688dab16e453646d3890a3c22368c73b0ddd1b360418814858f0ccc16346bd88ea398a359d12715551abe0e0807c833703740cd424d9fae377c12682088d0726e42f489b6897f1b8c25f86828d5b0d4410446aba396151a354c4951f651a9655e8a02842f085c6458cf702d6330a10bc21718e605b4636469ba74e35f234cc6990eb21d7c4ed469993561d444d646979c3e37ec104468d8eae1a32312c6970ec6189234bca630ebe29521cdc7eb0e32304a1c7c38f07362662349c94912ae1d244ad45ef8bde1d7c3a689dc8d1f007c8db44bd897a009a346c75d0ec62ba2345c9790ea625da137ca6504de299c53445ef93561d144d745db8bb617cc2f789d68d1300ac344439f9f8a04621c3c68b154a0e7c565838715a11a2e1fd8ac915491a2601f84951eee1e9404f43f987f2427a342c1431f5919a6653910918f5198e075911480c704cc28480628cc314144ce465f952a029a32ec0071b91196e07484fe8c83163c0748836884b0c84212455782fe155a0f3c3090286079a208c28704fa34da1f3c2ab08220bd2106c3091e5e0f9c106879c8a5f41fc29741e783ce032a319c51f269d18b624482a108fa052c04b447d891211f22a7c54f09ca293a313c42b12b918963ae8a568a9f121418c86a70e2a153a10bc171042d188e9c187188c43371c7e94603880a16440d646018a3a147c71e45fda7fa2182083c175020d17de24684d90b0248d22fac13f21b517c67ff8f7e8bcb17cc4ec45db92e617b44bb45d786261c822e9c4bf0171045e00d81168b9f13341e8894c8b970a3450545c1851a0a1469b455984f20a04142855917bd0bbe12382ee83db07b42ef45b7a2aa35622d4c13f027a35922b8c71b0c6515be0ea80dc826b142409a44718c2e11c22b4c61503ad156e30c829f1d5d09068b38718815b128c12082530159110e2218fea8ab348ec5e845438612050c00145418166089a292c09d0e31144e0a4935c80d7001c9cd4025804a01aa27dc2571911137e264894c899700b44aa42218c76005c1568220844f012c113447d854218642148b8a88f3052c75b447784fe09ec6af44718a320b9a235c371153511260a0918a888f0e3461344439a420baa21bc515086d10ee28a82ea8873186414f934a886f)) (q (ReplayFast.packedGroup 6 0x45e440587ad014605c43278c628ce7074c223cdd1048e00e422d8dd5246e014430541d385a2074c1238039051e07544358ea305f20bcc3398351068a0fa47b543c3851e231a0d6c6ef035a215c1e1844717f62e5445a924d235e30048368c02916b2ff43288c04888f0f0c42b88ef01da23a492691af088e00bc45a48e990ae0f0c47780ed11da23a401791af116b255445a48e9a48623a2477cb9911ca49348d78b9d119a2e7a472cb990ca22e8242bcbff10ae0f0c477924311ca23a242bc3c311de126458c8b1b088611fc42b88f3974223c63278ba691df2e6c9ad8447005e0e4e076895520160e4c62748ed81da4d6c223802f12aa313c7c18c5c90f72e74614847f17423c5c403882f26b62e7c0b893a510f50f0e5ff83c30932206c22a92f511da067407a80ed08aa24ba476cba30c962e9a474c0ed0996309a1e1c3c3088e2e6c472c0ed005e238e4aa8c44888f111c61143c38786206c468c45523dd1eae3248c46878730a42ca849b0a1e30841e1884b18810f0e3c68eeb17350e8e82983a2835b1bbc1e18bff11c6116c47291ef035a1e0e24c921322d6112ca0c88ec835b238c47288e908b647bc0d692f50ca623420d6d1ef08e611d432988d123de11fc2cf870f1f5615340908c4502e2133c2c487ab0f9206b41fd82e30f06171c53e48e988b62d6459688e9093245ac476c5d511d718641758d211f8523a68f78c33071a30ba472c8e3185a239422d849925ea19343298c6891cb30b4471845b23de193462888cd18bd230e24c921322d6115c8b888c291c7311c3288c2c91bf11fc92248db985a379c62343c387862ffa3c8c5951ea10f5e1eb8db281c31264909916b08ae45c48f780e0878711fc377819d0786116c922825500fa3e7c305c3bb06c6182a1e1c3c30f2122963278c5287871bbc40d935b08fe0a547ed8619108a1c5407182b91b9a1ea440291790785206e4538c468f2311fc9228c40801b0a24006472b8f221ea2377c3b319ea22941d9872b11b6322474b881b0dde237a470cc5b17b1237e5ec8c5b1a791bbe22d92f109063ca48878ad51ae6359c0258d3d19821bbc6bd481b9a2e206c2338bc89037120c892845b1e52055c978881a8ddf0aec2c386ee9037345c6988d1f103632aa46dc8a507661cac46c8bd90eee418446d48dd82963cc246dcd6723f635ca46cd12508b6095435784b08e57310c1d9c8a50766305c3bb872a8693165425d83491ea1235e3298cfe9193193467d47778932115486b472b982e1ddc3958c728e4b12ec7a8869f0e4a22aa395c815119247bc89291610242328c6798ce10e5633da2a0c54119e5232622d881599c2119c5dc4777982e46bc40a87770c8700dc12a86431ba920568d7845b0eed15062a08cf68eef33cc67b91fb1771190e03e804f80a2013c9a283ba8767229473288c9153e0a840ac91af11723da446983b3175631fc63e822f0c8632743bb8c948c8708bc64587770fd50ece32184670c860aec0ac91af153e436400a88b91ed216845e388150aaa421442e908d207609941d9869f063219345f78be71abe13641848ac0902b2f5c5ed8baf10c205d440a4643a35e234c0ac8f69117246bc6898a9f21b200542d0829d1a6e23542aa908510ba423481d8fa304ca1a7c18c8d3f1a760c2426c8ac10c862b3a46acd3f195e44042a08d3a91a716840ac90cf21563cdc9bd815908462d3c9c448c991922292455c8ab0ae9234663188cd18a5233e2338c2c919b4c0442d48c99cca46bc5cd88b9188247ec62248b98932115475848b59866316c61345978b424c5c88c8597039522c620b815b1cf6072c9868f3b01f242841e98e58914b22944588c191a0a31dc45a8bbd119222e468048c99bce37846728df719b522d668288b52262340245acde722da3392458c8a51162310c6ba88b908ba4c1c45a48b1914a35d4458844d114a45b46b388a51192379c64448c9914a34f2458cc43114b229446484991161232646488cd1a0631e45df804b23f63c8c4a98d0a919b232460b88cf119a37dc66c8cf31bc22ee2467cc7511822ea2466c8cd1776221467148cd9bce23045db48c999f2305c898903f19c233cc6f38c72918f3b1443548c3a4860382452c8c31149231662d8bdc91873cac9b048a5914a230c4628c05186a119c5d048c597fe30b44428b9a9187311c4528bff245631046f38c2c918301148fe48bf8b0e26d2452cc47114a229a310c03f1e4618843c648bd8dfe2c4a45dc49f0a1e0b9a226c483093200dc02984571e52113245cc49919ea47a445bcd75116b193c6bd48b389064912458cf1f115f33fc3278cf8915b126485548aba23215ca454cfef08e642aa453c6491891229624288571147193c626417f8b2a11fc24d850f1d9615cc0bf8e4309c621d4315902a9143133456389be875b0eb436b8206913f4e9c693489ba74e35fa42ec4870a2a2172128c25105ed0036074800c912f13249d94895828e34a4662803511270c2428480b30e59224660f8af8911f02f413f8cd690bb054c2a6465b9ade012c64845e798fa0c24641430b851e0ebc8ab40cb8992032a112c16b25e50836264865a83cf132418480e90449032e797879d0f661e6440087a10fa6050c1848287006608340f380cb0bce0c2a41cc8391e4e05ec42e905301b615da18bc667062d04b6059812d27d9) (ReplayFast.packedGroup 6 0x396c3c782b91e1a00c4741808904f2286c0908240844f19243288bce8427089c0968213084a33e2109c227025a0f4c29183b3099e00fc6f5878f1e1a3cbc1098541996e33aa109c5a1215621fc23982131ce1133e2128bb889730a547ed91691fd22a8a113c12d07a6148c1d9822709722efc4328d0c897300cc2d084b902b6105c73d81cb01ca05a49b88bdc897311fc09886be844f0f4c29183b30ec200cc2d0822702b6105c73d81cb01ca05a49b884378c922f7a113c131115a089a1e9c3d319b210962d0935f24190f4e29183b300622f1c66c8d2b0b4203ac9b8911502d24e540ad922e83bf16840ad84171cf6072c98680f902d20d7c8e390fa825b148c1d9812d07a6077c67c865119c1077e019922b0b4210946a0827d086e35ac42d87a70bbe3c349c181de886f09f40198d6b10b6357434287a6884b1944212815b08fe16843248d430e364f9c72b938311524c5c8ff8d4708e61bfc38c826e884b19441828d3b1a6e050c184935b11aa34fc28a814f02ee13642a743d39a52133c9158cd8825b04b4212843707a620fa212c12d084a148c1d984b90a8233e4242935b248a33ac1438143006633dc7d78cf28a83053c24285150b424c5c84787150e5512e641f8131829e14542d0847f262e423c34f84d109724b443158f271f46108c9c491b30f0104b6212812d196e148c1d9883f02623614662847f05161a9a098d22b044d04b62128523076604b4651847f107e4d6c9228ceb0262150241fccf90ec3192467d412d8b4248ac3b09247241a11cc109812d1ad6331444e8d7c825b39c438c8033050e04b46618faf197d04b61848287006620fc6b48fe70f7a3f6c14a87b3025920fe1848287006645e440187b11fb60a54096c12d1fd22a823b0c47f044e1afe6c28d5d05123314353cff9129635f2113c7190c92331c6b691af0166089c6bf44258a460ecc66c86a7084a0f4e2d0847f211e42841e946a79a521afc2d0847f245639ec07280311952348c059871922f2200c35387b11f0a21d2212c5151a52053c2d0847f24564c5c84784250d3e34ac395c4d10cfa17249a646bf9a5248ac2128d2b248e1a9e6548d23113a349a212cd1d1a460fa62e5932922f10886146808e83231bbc051864303223cdc0ce80f504421094076880d07d1109679b819d01ea088485e819d01ea054c35384248d57126c43b44258d562f421f4d0bd02a61a9c35f422184420e4e2338d12844303a40a98bc3057642f45e1819d178a0ff409c89e713c648fc1f484248323190c0ce80f504421cac1c9883f033a03d45e582bb02ba03a45d7819d02d6048c4f0819113c50e4e1c98bc68e57067407a82210e561d8441fc0ed0d462036017803f045e3f623b0cbd101d22f2c0708bae8e5703a46898d1d01c232a2110c487235e433c110470b8b122032110c19d03260a4c110925902421c2c39580ed2082248c4938d5b02d60a24638472b833a03a45e8819317be085c14489f48e1703a45e3904110b2248a353c48706321a8435392a08d7f34dc355c0e90ec1190e006819d221e116c892916522c2190c8f7815d0542049c1a0c2bb0c9a30aa093c8d51a6d00361a0800c81c30ff40b5812701c11a8e8238cae868300ec88343058c92350a070caf116190036182800d191a194463f400d860a00340708d29118a3502070c25d0d561a8c35f8de7046203840ce8bd70932490c1a080f517b614540748171032627ca35fc487179603b40178de112aa34ec69f861911751aae32886a301fa09745e58d43046616d44b946a39a262f1c070c0ed24ee1cac7b3400d806e3ed401b8305224a03840ae800d1a82177e3268d84801b19442678d37001a200c8bc8d3a801b350c3e687b10b6a0032267cd131bce348a1f9c171099e40548be4305860a3cdc867847c860b0c14646903f18fa03f451f90cf033a03d45d580ed046627f48af85e714110c1681f8f37219e067407a8497060a03f41498ddb00520fcc2ef8bf5208e33522efcbdd01da249c1448d5c87e7125c1f98bdf01da45cc7be43f38b6a261c1448bd101da24da1c9d04719510c161498ddb24b200a40a98bc701da3df40b58ca885e3092401c8dd11bae116c6ea9237096201442cc83bb26861afc90a41ad8a3621da051cc430dde06b45ff830526b6028c92688a48147028c17888e501da0fca178c30508fe06741538393049216fc8ce8f9127ae4f1c12686150c1e182422a82f08727177c18280a30726126465b8882872721ec01683928bbf4d6c18242f1960e0bc42ef4305860a2ffa1a6c59324d90c160518305069a2e6a1f9cc2d161e311a1a6c03f107e371c7b38c2c860b0c1405188b5007e20fc6e3920718890c1642b88d10146215c45a803f0b2a143c24c8497107e371c796809f02d20c1415c8e8d0aea137426d85950a1e39fc23f828f1d4e0d3482983f30e1608ec81586ab0d463ce245ac0a31735215e42b88a598820e346224857814630a441f9311188120fe3c68f051735171e8e185c71d450e1e0fc83871ac519ce3248c6881472ffc33980a32426116c8f7883e814719cc22d8857014521ae2cf919890af47bc62088cd1889028e0518c2c8ce7028c45a803901c2028c46d8c4085e70754751922d0415028e1238dd10ce60a9c9ad82f3060e0ae442b80a30c9e301a42bc5511fb5028e45284970096))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135c35493a9082232ba065c581092e136406591788c8b34fc68987fb1a8501fe032812d0b3601fc32286bf0d4e0aec24b86cd0dd209f47fe82050f320ecc6e38e5310b62f5a374cbc7216e3d9a366c8e11a491afe15d849b0b361abe22d84ab00da2642322c07f00ca04b437d8c2d1796344c69e8ac701d642d40f8879d06121ecc69b8847060b0274657407f80ca04b418286450d4e01fc13e82bb092e19441028bdc80ff01fc5e346a79842199662d8b9a8c8b191424d859b0cca09f426686851ffa19443cc8dc70bbe0514264885b090218644a689831ad6484414f81648d0b19446ba46659a52379c2678d2309024312322d24710350c16032830487ff30b469e83d39f8e2f2a182d24701b508b622b930e81b70c146a040cb8a0e200c4038f0d105e2bd42ae8d370e4e1ca46a385a50e221dfa03fc02b07a5019609682d11c0a019406580db00fe0ffc11646238b4a3d921ffc62307fd08b611683ff899a4e9c5ed8c65028a13240758d69129a24c40e090de845b474c56a8279275206ee9dd8d7e80ff036c0658d731a4a06ec9268d6709b201fc8fd8bd880ff4934692845b26c6095403f91a1045a12c46ac86af27320c2452741bb9aee0a2c0dd8bd914ee1e6440091f91ace437c2d283db8c9635ea0ddc45b04aa01fc52884b1262a1abc0dd8a0e81b7032c923859b09361bec86f894b08da0f6c1ff80db1ada21945eb40db8df6491c06d8c6509732f7c0e2c64b17c5036e2cd894b1d0211b486f86fb0936491c24b8083084606149858dad11020bdc13c82b901b608140e28baf17be14241bc43ff978e319469143db9a4a2f646b38d7715b629da1cdc5a5260e1fa490640cb89720e6c1ed889f019612043228d7d1b12051428385810a261f046ae8cc507fe3f6a322c4811f8e191433292450cd3193c5f146658c9e35c2322c4c9028a3fc42fdc64f1b05032e24085a5241a11d424c85fb0195140e0a290c6819746840658d7d0bfa35aa065c4970992032c9d48ff1050e355a065cd690196356a1edc39b07b61994334864f0c890f6e98383db0a0619a66c287fb1af9140e33484570a0519a60a284c90c9235fc7f88d6c87b734a43248d2a87370f6c45b84810b4a483423a84990bf634946ba8d671ab217441cd45418c9235d225cd24709721504322864b0c9e3612322c6451b191996697864b1a5519163248d888a83126c2cd924708460f8c985894b08da061412885039f8e10dc5ee425180da094225cd24707b735d43248d7687370a1c18484b8848703ac72d41c58f4e200c1214065825a028c0e2854107a21334032839b249a311a1cdc3db0a0e0e6c6268b9b09ce31021edd247188901961e88c2107b61264906857f0b4a23c401f802f046603ac03287931026140c35c8c4c89fb47e426480eb0b0219121edd2470bc219942c083db099230a427e8b9d18a600bc11980eb0d72019428188130f2513f68bc84d9100e202c409879709fa1ae48068ba687b712042d28423241a11d42fd84c90b02141c6148669173a30ec017823301d6051c18483db00c919a68bc84d91f16201c0b4881327160732332cb9f10d2313a2a0c1c5248e04b405183d1099a15046238623852a474a2a0cc4511460e6e2c085a5137d071609680a305a2381445381c5188e0e6c22a9307074631221cdcc4907360e8e3258c4c8737184c614808317360e6c62093b918890e6e21185a507c6126c4a5930b08da06146d6888105ee036c1cd8c4081b705ec86580db04ca047a1cdcb2f1666184c24b8083047a303439883de857b10c415e433fa1960e8c2bc41c587a21334623845b15aa095437d84b1262a01fc52886af038a06ec7b081191c2e296c56c8af30e9a0e6a15ec6ed184902c6075808903e21e643ce8dc71c661ecc726805f018a0af415f833f01621f52219c619052a47dc1608f6287bf184c2648497108e14243d787b30f6e1b347ac8f57104610d421983df0dd214ca1b6c66506d90f9662d8ce087672f2c1c9c64d17bd089e0158f7c825b148c1d9847f07ca04b40758393101a21946a1935b0c3234fc6e091fb195e251469d412d8a460ecc1f28227025a2ee40188bc708fe16845e5864d17be15045eb84992655150613e885b0f4e3c34797808f0c462f421f2c227025a148c1d981770a460ecc5dc803f19b221cc6758cb710ca33ea0bbc47f0b42437c8d784af08e622c40bb803f1e461e3c78683e51e5e38246ab43e59a4647ec693417797b62f5c5e88bc7113a13640a18309175e053c0bb9241211e139434f83e4844f148c1d9812d044e116c7328cd90c1647bc670878319e6216c3d38f0d1e5e1502305c8c919c1153e69f93591a75133e689864d1a55089e096821384aa116c23f924500fa12c430585a11f3d04b629183b3025a084c1138d29099e03ac406847f0a9e18649ad8d5323f637046a489451965153e075880d007e3a646aa44cf977e2f342d082bb04fa19345fa84cf17a6395c9c18bed0e3234445d944cf8c9a2fd415d847f1e5e1e646e3861926b637345f68be521da2234a0943d3a4ee2a02113c12d0426097429183b30062089c1e9803f01d623044428f2326e21e3c3c68f0d1b8e133c1198f2f1a6e153c07a89248a9f168472b93831561133e68a849926b60bac68c85150cd10f4e0968213048319445e54227892e089c01f80eb1e46) (ReplayFast.packedGroup 6 0x3c7c5ec83e51ab1077e028809b033a019400482ef0546077c22e93071ace0bec6b841df90c2202c3d681df05790eee0158f3285f7168445f42f19e1a0a343258e8317c50bbe004845d260e0bbc3258d7085df184c0048497010610c443088030fce142c1858131057b2f644608d7480a3002404e93611ae5002604e819d0136002404384830dde3ca402882ef221e0af2177c0510012120c794809b033a021c377809d089a0af66bf8cc7281e35b2028c009224a048401b8a8309063ca404d819d010e1bbc04e84970106184c0288ad5221e236409385810c9a0af2093c0831ad2330c2198d5a80a3026c0ce8009010e1bbc8928121006e2a0c2418f29013a11348b68443024d002604e800900a2226c6244051833a026c032803900a2093c56a845b03d20eea15ec6130a4634ec56382bd1a8d01460ce809b00ca00e404e805101b7115c029921322d645ec1eb807880a30024028809d02ea141c32682ee80a3067404d806503a6091c6e8803915aa116c6ea8dd700a1002600480db1aee350c91585a126060c1206dc00901360674032809d05e20bec06d8ad508b648dc9cc864d1a7a351c2d0815b0a9e3b942cb40db8012193406d42fb833a026c03286ef05e200e417d824f15aa116c1ddcdcb142e0146755805126860eea196c64b1a8d0c2e3258cca85f7193469b8d4107d234ea178c64d08210bbe6a0908b1a7509163268d3e8013026c0ce86ef00ca02746e88247001235fc6bb8d6d088e4bfc098889d198d00260ce809b00ca1bbc24b8613048a0bc417782a30572474c0048ead05f614542a042fb8546474c177806d048e00e48a0847507850bc60ce809b06160192122c19d0136019404e8d73088e05d63248d7c8213160428384c9028e00d41848c25001e1cb2004c1750d223f9c00481088477186415084291f1908b62648847206614d204ed0610139032e2df86191f7102760ce809b04760914065822d013a0bc42df832d00562a04115908105f50cb659382fb8902126c30c829b0606253c317837685e309141168467072502760ce809b0476091415d80cb045a125c178832d05f63d9c0158ab5040a1e9c1408f0d1aba4fdc04e8cc485f7120424d8b271646186414d82fb0c5e454c720432d85e2067404d823b048a126c196802b156a12f2196c2f1093608b41968bd885e3067404d823b048a08b41c982c180562ad42ef4245a48e0912058c02b007e2d5c5ad8523092e2b1c0a280b0848b08b40ce809b019608ec26982f10bc2134c0ee82c116b62d5c5e58d430056018412285250111125614686e0845b067404d90610459110e24b80830c26195c6ae8d6b198a10ce02587308693126c1a44021a2aa0082217c4310fad031e39d80c6819b4f7c06643ffa7be10ca106c58f04190f7e9ef8442878f4f8c1e342c786420b1a1e9c51d2255078e24681e286ef1b547204107892a041a126c24d23a90bc617883d306ee3f1c5ee43779f8e0a3c29184cd0b362c9c1bb84c90b763e4c5f142f187be2f2c6a08d3d0a1e00fc24d859b092e03ac46082431e46089c69d82b90f1e05a47068f0d0aea350c26d82f104890f7e24d859b092e4d845ec80eb0486198c11382b904f205a47a28afd264211ec9e842f182b60782116c2f10576166c24d86af045a19349238304870b35d46f38d66860b36146f38d6c85e304b418283850a46166c1788ad51a8e1634450438589360bc422d8eb11a790c16096823b07be0ffc1168d41092e34ec218917910063c347ad92471a86184c2e0838506090f7e1ef812c882348ac6e88d3c87bf0ffc8d78d3c847704b411d83df08ce2e6a1efc2bb0146148c2cd849b07be116c255806d07a2133456143df966200e424d82d1166a206c24086191c1a0bec31786d722a63f3a11dc12d1c0a10442178c2d0476028a1bbc28f26e908ee0ea828f248e166c24f8b3518922e6c1ef817b0a360ddc865857909ba08ec4a5846f23b641e482943df81d600b43098b2f1666148c1e884970106303411e8509018b03141ef442f814610bc61682c18b36252c740846f04920a3c0ea8f4505860b048ed9079250a414c2ab8338885f1174623859b260e491c29183d1099a2bb42c68672882304b420882f11859104661683ffa48e074a122c5c11d0507ce0158ab481a309140f980d101f10f96075828d22290cfe26480eb01890a460bd851b067d031637a81470a66207c41187850f66003c062412d825a0194065807f19ea4e9c67b41bb8c323f6c14a842e8197019409680cb00fe06ec66c829107fe0f945dc43ff83760a4422d912911ae3382148c2d11c0a2d2c06641bb8c16336467a81bb19f60a2c5dc8a770f3a1ecc5dc80f5099a1324075854313fe0a4467541bb88b612c42cc8cfb0c9633fa066c48109363f6c30c82fb0c5e38f2065c065107e4de4457407f982e0196096806500fe032c1ff84110cca0aec24b81bb019a09f47fe82050f320ecc5ed8b271646371c9b5885b175e2f5c2b28e5317a216942898be2819b125c5e38d2716aa2d4c01f802b040a03342678a4d0aca32a20ddcad5113e3ff43cc8dc710b64e9c0dd924d1ad119963668ad50c8b194c6bd4411819630843328ad50ca631321ffc12d00ca01fc3fc8c2c8197032c1ff86850ca21a6a1ffc651188d032e1ff8c2d1a82344c69e8d3f0b0219140658d3b2426)) (q (ReplayFast.packedGroup 6 0xa404180ed001201740d680f51bee026c0c88d250526249c1448d59208e42f466040838c26002401481ad092e020c04d86ef03e6089c154925902a2328c5a28b490189089e0048cea83e7148c266805d01ea00b41be86f501d6132419f8a270a0e17347c38cf683d3148c9d740c581d600b42648613092e020c284812f018906b6624802903ae026c051858f01da0024291805d01ea0f441b584cd1442410432581ac83af002460b41d1825221c20d6cc4d0b323112027cdd1048e00e40274175a49629c492d4065893606b2030c12902d64e849544029805201846fb8b9b001200e41238dd100ca013e22d8dd5009e48da032c0091bee148c60b80e91ba20f446238065114d018604d8df7014500a600480290a46018407a84cd17720276264911080ff125c04186130c9641f45f1859917b501868b68523099a002404d812d07a20dac074806124963104032845b24b60954258849b00fa18346229399055613640b38a5c80cb3104623917920ce201c622881326f24dcc6264061813604b42c78c211892079c3258c39189a106440d825515dd00a604d80a3032245b45ec400980fe067404d8029010e019403085230012125c7c7809d005639343d38f0d0112021c04d91a1004208f204ec09d00524e9c03040db890205d204ec19d013600a4043807f00ca002404e8bdb1a7e014406d8d691bce35f20cdcf9503a1041e2fd8d7c81a319a45ee407f8012067404d8029010e0194030809d0a46026c30c848103be03447c8839a805301840f4800900fe38040eb803f0a463d741b2802906e208f40838c0c805301fc004829b0c32026c70081d7033602c40148c2d156a154472041e9801201fc700809d1889075e004807f1c0201fc5cd809b001212040cd81758072186414d8e0d03aa02c436b817483370184004809d013607a402e807f24060e6c02e852301a312047ae8e0d03aa3f6c16186e303ae06641b892ff0336034491041e980c2148c004807f1bee480c0ef839b11e5077e153824720f2494c0eb407f8012067404d832900fd075e2408f5d1fb61be4371406180c2067404d86ef010e0194004849703ae077c7c781e903e6090c5ec41f3833a026c0438065001216fc7c785a10ae2394c0f982271fba1e9c3d48f0d100a47e43f18d570502479a113cbd70f4a2f420f9cbcb23f634ea0f4c09b00120674377808700ca027403081df1f1e125c0f481f30b42089a0f9cbd903e635d2113c4810c320a6c1818f5d1c1a075480383ef08260b3c2b48333066a0c849ff84390b861b247119413249e10220f4c2431795077e90181c5073622da0ebc061033a026c377808700ca002404e8d7317b607142338d3e838b480c21240bf9f1e125c12140618012067404d86ef010e019403080bf0562120401c861903aa401c0bac2070c0e1b8a06dcad508b616fc127906b1d56183c6ef8696817f026c004819d0dde021c0328061007202c630c829b1fc50186153824722ae4bfc1d74051807207a406d4009813a067404d800900a2021c24186ef00c22f7c6bf80eb07ea331c890814b0076025c695880d0526350a030c051090600240588061280a026c0ce80870dde027409380bf0489049e3268bca80c31ddc0678df70136067404386ef0c26027424b808300c200b4093850727720cfc6ab41278c26026c0ce80870dde027424b8d5b028e237409340b180a2120c00480b1280a026c0ce80870dde02740848175017f141c05f8b9082eb35f43288d3e821309045ee40b180a200246fb80fd0162033e0ab82a924b102c66fb809b033a021c377809d010601840588507019e02fe0168613092e020c19f40b18a4613346938d5b08b213240758309144645fc56640618c262f6c5e88bc70dea0422028c051013a35fc62480090f9e2f7c9b088b923f635b2028c19d01360194004849700a217840e2817500c20ecc11381dd016101860ba81c500a2067404d80650012027424b8061076609140eb80bf03be089e15d82850409077e0ce809b00ca2d746a383c70b0e18cc65741d78c9a34f205fc5a508360f8c23f90fd08d2195405f8f1325ea11ec2fc85ff03ae388a030c175038a01442f0819d013601940ee8009092e17041d98e83040a0aec5ad8b5700c10716028819d01360194004809d092e092497f817503be071415193bb0a0e16042d182c0838b02745ed81c50b4a110486f8bd683bf05d40ce809b00ca014412492ff0bc20774004809d092e077c11382a307b6125c2d088b9057a0bc4160c64b1ac50af604d8803077647e40a787e08547108c83c82f704f2149a113c09d033a026c03281dd0bc2092497f81df17b22f4445c8bd710c2200c97d82f083bf2dbc5ed8b6b092a356a0bac19d013601443098009013a020c3778c4517364ee46208455260e0e8a028c051013a1eac9d3817480a3067404d80090dde014411382a303de056c23f800908361c4c87f86550a22077c268827907a90a8e004819d01361bbc02885c103bd089e5ec82c11a79077e33183b280a3014404d819d0dde019400481df09320af415182fb0b76150420b809d092e168423f815b1cf6072c0728169044e2f741778be285f73c7c990907917b20ae41158688857b077c24c82bd00a10bbe39485870d7222f215ec09b033a1bbc00482bd05de0c2c09883da85df1e2c6e08bd0857b) (ReplayFast.packedGroup 6 0x148c07a8ac7099a24c2029c0290032233a014c0190012125c8ca802919c100ce202804e80530aec4b28204803300a42f0803300a600640418eef01a1020e0298019086e00a60198053003200a40418bdd013e143c2ca91ef1cd6067c3cc409f97b601fe09b8e6b02e21e7c3e4917c806700a404180190066014c03f809f17be12041538b271646125c7ae8e0d0c320d9415c80c523462f5c5d781d12825027e00c803300a601fc5ee920317bd01fe0048029010600640298bd9027e03d4266810701d2132444c807e80a700a48ca8082809f03b42c785aa809302dc0f040338052020c8ca80328033017401980830012012404f85230b1e013c01c8247051e3a8c8b781d51ba209842e380531b0a18647ae845105f2428c08d8351068a00643ba937907fe24d42728a4b0d75027e0248009009e00e4123828f1d46374413080531aea36147ae8eef02360be2029c28f22de00e42e382470bca259a024c0090c3e013c0e94047827a389c11040338092014c0148083017e011c5ec813f17ba2f1c01990870f3e20945ef8481108a1b9c9028bdb164e0332023c0290106021c0048497008e04fc2c7809f0066421c3cf87c9018e095422d807d14a24c5407281a9099a038a063c033210e1e7c3e487991b8e163c09f80c71b0a0a5443e81711af9031e019858f027e126c6c28481108a19842408fdb069e211204fc58f027e34a412a845b262a01f452880e50062035c0b5865d203d011e0148083001234946ba825508b601f452884b1262a05d40728033092e2e345c781370112011c3cc8dc7013d02fe02480530052020c0048613017e031c5e3909b0c961e645f1858317b61664083419f893611544258bd6820f163c26680f501d24efa063c05300922f6405fc0290106021c0048497017e04fc2c780c704aa116c98a807d14a203942668031210e1e7c3e481a901c705a49bf815f09bd035e2c7813f010e00c4843879f0f9206a40b4937f1951031e01480830c26125c00480bf1a52426c32587990b0636246be85990962115c8138d6a817f349484d87990f3e371c3e48d7504aa116c258931500fa29442bf80e5044a027e0438cc126fe05a40dc91bf01410126024809f017e11fc22a8499095215fc22583df25ea47bc37f82130052020c00480f5018e035c071909b17f21e8c39481371e5e46d44f840e3810605c4014879f0f9204dc8be40d797de192c5f940c7810600a424b80c717de2fe439e8bb4818f426c3cf87c9018e1c649bb40c7976203a411240bf805202fc23f935b1dde0a544cf8cb704262f8c5ed8bd10e520a1c4c640bf8052020c10980bf0012031c84d87991b8e2f5c9a38bda818f2f9c3d18bef009604dc80d40bf97ae2f7c988819e813f027c029847f052a4d6c777899f108a00a40418107026e362491280c6813f00a404180530092027c46f8bdc813f36146b5813701d2426c025901b0f324c446be404980a634a41098bc6808f04dc24b87991b8e011c3cf87c90f3a1ecc6e1803302d602cc83b8f730142069c930939b0186012428682bf067a0c6a029c0bf013e014c01480830c3212049259413108a14143738bc717b200cc09f858f225d02fe029809f0bc23bbc92580d0813f014c04f8029017e00cc24085e10106186414a8fdb108a1b9c34e85c901c60ae40628d67027e163c89785050a0e3bec76240bf8902178430c82951fb6211434e80e305720314691409f80a632dc02985e126b60a547ed8481108a1a74931861901c60b0c7e682eb1dde1b0c0dd85e101061a0c08384a5071a031c6b840538bc2002407e8437013e014c22b9213017e035c73480f700de0d8c87440bf8bc200a4041809b013e115c8b59213010e002403e823f1b664f4c33e866b09a202fc324809d1aed02fe24c847f23de12aca098fd50a2a14ec7a98217127d027e05f808301d2178407e8009013e24bc7cf85dd0962080452485991bf502fe04186491ada0e346bf409f8106178407e8009013e3e7c03a85dd035a176c8d980bf0c9235dc6b684c90ba2270a05fc075017e3c7a0d6c5e101fa2a3c2ed40bf88fe178423984a50bb646cc2d792cb151d027e07485e101fa24dc04f80bf1e3e13349d68f02817f19243278d8c813f126c25289350c9216246bf40838052027c0418087013602fc096409f8052021c04d812d0012027c0148087013604b400481ad1ba22ee20d6c00919e600a4043809b025a020c70682b9018b3f448bc40838052020c015803f001233ec3cd8f2301d633d43c7866326e23c34146816901121d4c6754083810600a4043809b025a002404fcbb9009e33e2041c0090ec100a60d68df700520314076805d001203d40f48029018a06b4016800900ba03d40418399055a496409084970136064404f87771acd027e076803f00ba402c497878d0f261fa46e387c9241a027c2bf82b905ea06c20d6c0830052125c0d686211841074628e851f22a642420d6c029018a020c01781ad166a03b406688e2835b00bc04d80a3092e03b42c781d1181a120462389551bc231142ad8c40818b020c014800901361bbc0eb863b002e37dc29184cd00ba03d41569259091203ac2648cd90c323f6c7e582c3108a09d434e89a106e20c644bd8cea810700a402e8009035a37dc07a808301d607a404d81911aed020e004802900ba03d404180ed03d2))) (q (q (ReplayFast.packedGroup 6 0x3b40b480bf17d505c600481e103624a6c076817117e106be0048d651dda2f5209ac09f00a2012406b81078dca00243b58be081af027c028804900122e9461f83fd01ae46bc63040d781da16240b89207202a06ba029c00918ce31646088c3f0b1e04d2028c04900120144029872302ce02d607480b4817f1bd41d0940880a700246c580090092027c0298c4b017e164c24d8d8f020e195c6c340bf801204dc372808d0f3e1f241c84053801202fc024809f027a1b94074805280a30124004805102ce1c8c10c40bf8b123602029c137009602340b8879f1ab61f241c540518092027c004805300a247bc22b8c4b0dca04dc04680d70f3101462c482d10d1e356c6d283fd050625fc15b805103aa00e49cc8343134e0d8c27789aa80a7027c16880490d1e026c05f82250b2a014c8f789a900ea0b5c4b842258092027c004809b0eaa08940b88d5b18c236941fe92cd1c4a172a112c2d112c2167c1c486268143115c7c04069827e012a024c009009203a4037804900d202848a280f4818f04ec0918cce8143002405040b5899a05044f440a18e12057c10c4069a17a002402480e900d201be2668141126101a6004809f0092031c04d82d1017e02d405082190a3613340a080f5134a264c16982d7130625bc1d8806f00ea01a476d92a31cd102d60dc91b7016a0b5210cc4cd040305044a640c7a17a002402480a101d200240a08201018e406a100c0091b0107862c4858f1b3105062648d78814304dc09d8c58809301240ae847f0142126c287814081430284024815d224a05ae07a800901d2026c051c19303e6248a050d0bd009300246c58009014207a4074804907f6027c09e8ec10f3e1f240d3816b04090286024809f05a2074c05081d302aa145423f81e081431b6404d8c311ced01260248201013e04f473587991b8e08140b580a305b60282102c009199101fe03f8d808403012400480e903d204f4735879f0f92069c0b58cc883e705ac0b88cd283d304dc0918c10809311fc04f80090a2a0554024840503a631ac03f8da703c3126c0ebc5950e49074e23f886a809303a402441418b2a1e4438981ad115501260aa93db013624b495380f71cee466c0248e34825b05042c780e9099204b20e8c1631812252209ac13510421d220ddc51b109506b623f84bb26261e420bad14502c104b61fe92ae813f05d40968009013e40fc79b819f97c2411c66441919b02132c5f0409f813e04f2014c4d9005104b6096817580123512096c12d013e05d2071c4c9027603a40714175a2da04f60048c4a825b00246bc84cd01ea027208dc3d11261038e9b98f6f20b9027e04f80091b15038698887988147117c3df409f8146002409b8e6b00fe1e643cf8d81104a027c6bc91ef08ae035e9888d6e813f148c2c784c920ba133404f89be814700248ca8be0813f16646c7404b9c4e0232014c43f100e204c28040199bda4692004c0a30096026c00c86ef010e04b40148039013e002467a921919f2379c4618cf2803300640148fb7014502c601d900505663d7470681d5075a02c2014c04b005200245dc40198096026c09680190012075405186190536383410c9007165602fc16783350642035c04d8009003200a4025812d0146383405f80e10a460a6c2668b9712ca13244c140e19c1a075414d861904320b3c19083351656401c5db80d780723daa051c00900960064305409f801200640258ce080c31204032405380a626542cc83e080a726544c785990855012e04d804b010e014c03085231c020642030c0090052012c029809f01d20aec00c809b00c2126c051913124b6035c1c2409f80a6012c0148019013d014e02580870136014c0708523001a06448cf80e322c2116c8f7834081c700a41c9805281c3014c15d80190012026c07480d70279028e07480d717b1018607482bb009600a400c800901360184892812101ae0fcc6b9406197b203445ed4053809600a400c809b1796350c3218019009600a45e5912522ca184c24b8d3d158e163c0308caf02a234dc0f382991a25012e029811b26b6026c014805301c6028c025811b01d204dc1f9817501c219446be40e1996e48646ad8d2701c23cbc66187990a2a371c175885b1df505d69ad8bda8237012c0718053005200241b58bd907e635cc342845b22521912025c0e300a6006469e804b26b634fa025c09b01c6028c00c813701d234f402985890c5a406c657804b0a2a37a469d40e380a612042c7811b01d203440718837188a0194606411b8b1e014c2408019185a4e9c8738d3f0a0a1aaa029c0290032026c029811b0a46028c1d9813707e619346bf91ef08b6115c182411b80a6046c09ec64d1aed046e02980e30c9a3122071c031216a1e643ce8dc70f663b346f24053805200645e58d43185a00c409b80890f321e7c40087c926ee34fc24d80531a7a038c0838d4122f2237c69d410788b64bd2071c0190659014e00c81370062350c044879f0f924ddc69f88250f3a1ecc074858f00a639f444b81a90a3602bc7618d3681af148c26484cd132602fc49840d1899204ec0749019018f00040748db8818b03a471292ea817f3e7c167832f2579027e7db8bca8107126c44540539a8632bc3098fde8053017400c8009102a119c04180290136006469e819100a6120c95586a2810703b402e80190012) (ReplayFast.packedGroup 6 0x5d60048c8882e3127424184ae82d7098c013415982b20b9a0adc28928390566296814d0ae5017e30f82d1033a148c2e6842b07c23c2c02f414f82ea44920a6c5190dba0b9a0a1c50920963bd209ec48103b104e60a590cd08f104c62db8d24825b11fc2a340efa1321df2070c009193d036e2c78dce81af0a048a140bf87622a6c0af40a18dea035a04dc22f10a501be2508059224e429c424867705b24a1a036c1512249017e77b8d62809322440fb403f845e0012008c1591ed1002601f806d1f8e00fc004806d00de017c6bc8d2d1a8a08bc0088d6f1e361e34400931123f23602008c03f00be00240248d790b4234b400884991ca610ec6c38cc914ea1e346e3935b2212360202fc06f00da00440048d791f1e351402485a1007e00ac008800900be358414081430eda023c6c387991ca6371c6e68d6e80df00fc036805d00220124004809b00de35e40bb842480df0124008803f00ba00240e28d7880db004402480090652312a01fc009007e01b45f08523099a0044240800900de02840438d2d1a8a05040a2827d274e25344c18d810c320a7c0418164814300447db813c80df004492590d5027a00440249247001205146b785fd1b0101b601f800917c2012400885230136077c06d403f801235e40048be1009248ac036801100de4d6c01f406f809248ac036806f0b420044004814f040620e445491f11b02363c6b78d6109b2161c0a18a6080df01242d080110e36056c58f406d80923cac09e405f8b421c6c1588b2902b64b9c98b90a1047100fe0048d811ade22746644011809200240088d8b00da2f84075803f099a05040378e97020e34b46b0917f27d100fe00480110092362c0368be1005a03ac01f809b02b23da469680a11a8a08bc02f878f020e1f346b082fd1b0e22e48d78d6f23f63602050ccbb11a501b6004804909063cac01b80a11e5235e45418d6f19923584a078d8125e245b474b845b025a3512008c13d0022002405f819317c10046036813d017e00246c580e11ade00446a28285001235e437384cd028a050476093a701a225344c187991b0215fc1e4849b03760592008c009017e35e409e814501c235bc248809b0cb601242fe8d810b3635bc5bf8b810021038605f80091af2362c09e806d0dce01240708d45050a05c42bf80d0817f04f400480bf17c20644004803f009216846b791fb10aa20e46c040bf827a01b402480092456362c6b780ef1a8a00245bf8b8108fe01242d080bf1d82423c0a787990d3e13446e3867d016e0e7c83440ef809248ac0048d6f0136196c2d0813d00da084c0778d810936143c78f817f1156165c707815b065e18ac27140ef8012361c23f80490b42227442f8cc9100e04c4847881303a6130c7278d8e81c3115c9878138817f0a14004809b103a0384760406d82d600240cf813d1ade06bc6bc806d1f7e2f82036c16b0012362c258845b1b0e01b432b8d4480db05ac0cf813d001201246c58d6f035e35e4248809b0cb62dfc5c0814d1b0200464a5846f00da03bc6648509026610c401880bf016609e400840ef929611b424d817b05223d94211818501de09420a6c04900121604283940f10be3324401814d1d2208546b041af8012012423f9241199200248d7889d1b01067e0b5800902e204f45f081910012064e7e38d7883231264855804882e3115c258416b80921684004859b189635e49d38d80827337446258d791b1636043fd8d2c826b0c4c14f8720825b1bd426486571129028601b91250142070489941078906501206bc0350992224a068c14509924f2c7ad40c790c63bfa05fc133006213247ad80b30f321e743cf88010f66209429740b580564fdc77f8cae81472f6c2c08bd8813f19b47bc40498012012467e4065a75233da029c51505cd01461a38630809301440298049040a00240a0864108c22faa024c04926b601440b5805380a600dc7da804880a700240298051033d014e024805100ca057c9ad804900ca0484925805280cb0144004809f224a03d403280c7016901960048049013e014489280e901ea026c03280a2813f0124028809f00ca133404880090401019624d84810a1e01940eb409f80a2026c0c9800903e607a449f406589021c3c2cf854d00ca41ea046c2ad24b101fe1c082e680cb15342e2854a80a30124028848900ca01fc0748009032101fe0248fb700a30124028848100ca00246bc80d11b01014e004809b01d2360432d901a80a301440048499093601fc45240518a2a0bac024c0091b16012404f8051001204b46bc40498092014a028c09f0092023402880bf0012035c41a8cc881af00245f040bf80122f548238cbc80a3023402884830092027c28a8153017e1e441a480e901ea014c1fe80d70272279a06bc59509361da40d68572817f02340288049013e0b4404d80e901ea02fc1fe813902a6279c215801f1de2167c427885d13da27ac3b984ef13dd02fe004808d01d201245ea84cb1ab502368d7809f009201448b0805307fa0b44004809b032607cc4ae868f0fb1014e0048d6080a3014c04f804900a2041a029c08d0092027c06b8052811b027c0288049001204d409e81af07fa02346cf804f17ed023604f804900a204d409e81af07fa00242d486e5011a1e7c3e48171017e163c3b58bea817f16a4046879f0f921e843f981b12536)) (q (ReplayFast.packedGroup 6 0x2f6a080c205093a14540518bcb05d60e4a056c109014708140808129096212741638b271646028c0c6840d031e3d1c162845d015a0bda094c20502863d1c0944143840a4c7c051412997ae123c2188205014604040948baf010a2f8c9248bdf0c262ee40a191af004504a654d90531fed0406102849d0146166c9db80348147081424e8dd90146081424e84af040a4eac102805917ae00f45ed808102022f7c30981290b3e078c01141298972040600e93930409028e2408bdf17b611fc011850709062e6c040810117ae0de4415880317ae2f6c011850709261364051843c82033d1c10240358afe2ee41028baf006a2e6c0928101004616542cf8bdb17c6124c39485b1105620b441987bb100a1f2c81092a5000e2f2c42f8f4717ad040601a8b9b17720404094823b179504a62cc8be3175e04942bf8205093a04a440f819b091e2f5c02c90a7109215ac2b38453223a2c1c2539332833708145d78509010a066c5ef8613203a3d5c96f8bd68337081424e818f031a0b1c24084710335063e0c7928e833708145938b23067209cc10282c507cd04a65d7850925f24a4c5ef86e709022112080cbaf006a2e6c5dc819b17b500d65d78bb9038a008c5d78bb9025203d426684c901d227a40b08101006a2f1a0e2c5950b3e2f6c0e28be284772ebc2bf8bb90476008c2ca859f17b62f8c24992a50e521c0a11dcbaf0afe25a20cdc1250afe124c0b6884d0f8a20ac2af90311eda066a0b9cb9b177209c4011813f17b609441388023173603fc5dc808109262c9459082050afe169c09e8bd107fa0a048d285f501ce1e643cf84c7098a1bac3e481b122b613b40b48173047618f45eb843508aa37d41b688e704ca232a138c205093a10ea128cbb91ca608145eb849d02e22e6c128802304e22f6c2c484d9206a10ec5d7427184a2008c19d820484a32ee410281711736120424e8e5317ae123c5938b2304762f6c2388619090218bc725423b8b1e081424e8b271646120426c9035175e08ec30882e70c0218c211dc507010210c43c281e30f320004843422d892613642e88fed1012201c420882f0aba158c23281691d16191a041c483093a062c54d808304da02aa010c733031e00820a9c49d1485052e24e90d681cf46946f692048163160424e849b033d028610a80978c92080a046c5eb0be62b9a004c0090c2e1224002808d093a0b9c28f847c811b185c33d86790ce2122415a87050c7238041bb92688013001400486811dd208ea035d0990e7200861fb80aa801b33e467f864f19f9002630c8489001218bc006800527ca0ad424481710c6e1c442d340098912001424e82e7001200362448005093a0b9c150842904ea08ec08880968013001424e914d243e05440098521014e159c9fa40058c321224002808d0c76005c1568275108a0ed411280051bee090c18480051bee3f6c2448845011a18ec00b82ad0c3209d41da82710586268436d837b0aaa1a7418c832921aa08140ba81af01ce133407a84c9140d00161509165040a02c40bf82a10906186419481af1c8218dc2d986e7000a04f4010871b0432091c0ba858d024608b2002c243045e0894004827b00d60012005c64d02fe052c050800d00163a6c01a8246801708940508153001a052c10280e70016067c7c3829e8017451c40f882300161ecc9cd414b8c9a090c6fb817e814306bc05084830296025c14982a281433a5c1288243044a091c006812f0141094608381ae801b0034151421782d24f0410b400d801a433c0ba400d82ea021c3778f37001a1ddc8d782250326091c245819e82a70174309815300460944892916505360894157806d02ae090c1238035035d0a6e26491250242459413c84830dea18a441e8825112e14cc2c78509035e3ca41234251a2ca187c14d845b04a20a94151c64d02fd0a6e241829b093612ac2cc829f8c96086214dc15300ba008c8928121090622cc309829b0326067c0d790c71e52207c93a8246853701740a98023224a0a6c6d782428537163c01a81e7048e05441124153a24a22cc043852302a61bbc006845b23de064c0cf8247091e1c2a096c66d2585003e23f8549078204b2005c00f00164b4a14cd01d04290a469d3823e851f13240ba428d826e012a144d05502da162c3dc406b81ce1f443e987b50f2a01aa143c487212d0a0e2c2905502da1ff2130c00f08c60412004c0090bcd076e00481da83d700240f54251801228fa124c0091901091e0048c6c848b00246374243801231f2120c009193508fe0048bfe8473002464c422780123212112c009190508660048c92842b0024648420580122eaa101c0091919080614085890edd07de0fb8a01157613e455941f783ee27fc2798ab683ef13b42758a0483e70d7451241e983c226f44e684f9126507860f089c509e624c20f0c4ed09d624e20efd21d20a9076626c848d274500d62c780e9006a075e26486f2838b1ca4249858b0ac1036e844879f0f92036a0ddc471047506be0048c72833f002464541938012321a0c8c009191d05fe0048c7e8047008c69e800909f62f620bbc0e9143d008e3268bd905a205dc0ba87e52606008a0bbc00902ee05fc7db8c9682ff0b447db8023093a37f20bbc57f0ca60b440ba817718ae008c6d08f49235a2b540b484d51a0e04dc0bdc0e9009505de328925d1ae9) (ReplayFast.packedGroup 6 0x4a2002c175024600d406284570162022c057828f019e03a410c8193069a038c40c881703221ec44008005047e00c473e80071e2e0852067c49b024e033a062c0b1093612b424084b10b3204640c840af818a02c4057823f000a03847c38118815f03140748123006a0344058803103ae091428d803101d2075c122858f099242d40f8879d0f3e1ecc3e488251cfa06c40d48535015e05a41cb811f06e2089a091c0b100ba002a08cc0c50162154c0e2821901c6080a068c121027e0462062c0b102da116c0bb80d102da03140f580b102da126c92d40c58162027c0d78185047e05b409180c481a305b4058845b01a205de9a0821881a305d40c2823f006205b422d80b1013e022c2c886ed0cb205fc12a931500fa294407481d701a2091c13c937f03720be20bac1bb016105b600580b1811602c40ba41238242051408cd125047d02c6045828f042a067c2c08507030602c2036c06d02a203d44f440b1a1ba08fa050c57f016212aa04bc1230145022e04581e5033e08540508191012e126478f829e812f06bc04b91fb0325025e0c882150b4200d498180968143046404581af042a16840b6803526060284101416d811606bc2d0920d0932064c0f291fb033d046604581e5033e06bc2d08119032205b47298193260647ec01a416d82fe080c3288214823305fc32682148117022c0c88005047e079408c8035026e067ca0580a3032647d412341198322067c07485890232080c002823f026e11fc10a924b032613647f68787100e091c40984ff1d12130c10c859f0e1e29fa08cc005047e04dc10980e902fe08040518225048e1c6c0e982370432090c89e8e250c7d022e0f2819f02da080c0748119042605fc0bb823f026e00c4045820101461e7c11282470f92074c89e8218823307940b68203006a04640bb823e823300b40cf819d026e502c05180890326091c3cf849908aa14543e492f522fa3a9410c8169080208940aa8119042e4c720f2c00b0b2a4c0c101821526b619240c841d78b1e075a062c0c52169077e51a85e9146d076e0f281f883371a5436440cd8cfa19ac26840a1852a0c1c3278218801702840ba800b26b60642005c16d013e028410a80350336080c066800b047e06bc0ba91ef08aa40240c940cd840605d42ca849b0a1e39fc06681908337080c0bf8035042a066c0c8800b047e00ac04f8eff0f3a38cc0ed91ef08aa06bc108819283b702840ba419b8936028410a8127235e09043298248814308540cd86490141066e0cd819f013e06bc101819b03b6067c01a8185047e08642cc84b108aa40a40c941db8142192c10a41c5833e06ee04f81ae8083010420340db827e036a050c0a103370614148418f8afe02c484e40a18322067c0508034830b08540c1c00b000a06420b9c1791075050e4a889a90782274a09cc49d2532376200cc13f003214c2095c49d05cd049e2408e94818f115c96040a1800a08fc04f9057035d027e92380a1013e05fc063812b013e195c10140c7813e031c09c823f024e064209cc4830271049e2f0809f050a196410c8ad52682050c01a40c7818e027c12340c7813e0644093809f02e6060c063823e8307027c0bbc00b042905ce04f8657040a080c56a8659043102860b980a10b36027c98182048143491c2cd8127013e02840b9894b21be120c11f8081005606440c98225028a1bd411087990f3e20044128177048e142414c41778b36126c09390cb09ae1324859845f0a6505ce04f92470406033e0b681908143027c067823f0056049c040859b082e210c9238191048e142409980a1032605cc121828b011e0a643cc4173813e02840c981270b36105c42182470a12491c0c880cf047e020410a901d20ea207c76781da8143027c2cd92470322437c05041279976049a0b6c6490429050e10184550e8e064a095c09f032104a60118238824f05d404fc6b30306128c2ce809f0656449c9f9836921c1027e0c1859d0946449c0c6926b013e1cbc1fb85170aed027e2ce8183031a4b74251913b24d639cc009801b043e0d8c0938e73003a006c009834b031a449c0948ff309c619f40f6844f260e117404f86088253060c2ce92dd094604a48938229031a0da489d840f0396145c0c28e73003a004c00d926b031a46bc10f834b1d2e0d541038265052e2a6c0b241298306167425181278aea11b49f941098d2a1c72080c53715ba1d9a073c49d08f61af40a6857c815b0164424911d18aa037c09540a382da077a030c729045900d65f08205093a00d41be80611736120c0518083024e06ec5ef40a381462f2c1c98061173600d41be847d015a01845cd82051d3a03d45dc8bdb0202008c24e924d17ae1e2426684d9099205da030c0350202008c0518bcb040a021c0a48281024e2f7c328865317ba2f8c2278bb9234a1e7c3e4806117b6039c95886e702e62eba030c12717be08140518bcb0ca62f8c2278bb9006a0a040808023234a1e7c412865117ba163c2cc806104a21d5c5d7403597a204a4004803517b604245cd40358902081424e84af129611ac01a410982024e9c0114101840a04245cd810101fe050c01a8170820304045d7414388fe16849f9820482130424094cbdf024f028c0934109840a12741758515175e04a42278109177104a60518bcb0ca62f8a084c0a317961564102833b2786)))) (q (q (q (ReplayFast.packedGroup 6 0x6ee01482b683630b3400241af805234ea0cfc02904b5064e014825e832300a412c404d809a00120c6c02904b9062e0148d12815702ac00240a7814e00120c4c4b30009061e0c5800482f305e4002417d82fa00120c2c187000906060c0800482ef1274002405980b200120acc0ed1259038e071815902ee2a1a0c1c18309d213b449a4183939613dc499417789da2a2a0bac27924ca01220b7cefd000905b6014842b071207420adc0051c8606348f8415989ee13c45424049805201220a7c363138d04a60028057043612ca071c9f701c627ea08dc14f03bd03460148ce112ca305a02dc005094244749f590a710920b644444029800a12746ec803d04ae00d402d802910a90316002849d0b2a143c0ac40859b86098493f408192a20204490405b800a05bc0948c4900b60214002849d10f10216002805b018a12742568085083a001412b82c51e8e0bdc129845c810b001402d82d109a612741638f9d066e05bc04240c5800a016c16884d3093a0b1c24180c51f3a0cdc04240c580b6027c20e80d1018a16947d386c102d90316002805b013e2bac24180c501a2107430f85cd0e6e3d2c002825306c24a6408d8c4c81a3377400240c5800a12746ec846f003a4e5c0024085800a2cc424e82c7166a0ce202dc05b010a0314068405b80b60314622408580b603148d78c61000a016c8d7849d1e3e4eea02dc005018a127402d8f1f0746312a02dc0050052154c04288490272127402c865f01be447422a82c700b6176433586c9018a2cc4853928d138e056c89684a7144902160628c41000a05dc28580850aa6095c01a842f0c2205d20bbc0c5005230320bac005093a00a41628dd90156007402a83f104ed056e0028b070b5a19dc095414b846616d41d3938f02b504e619190228237046c58287451601046e39f8751160503ee34689d0818b05bc00240af8056023c844821c810306944a44029800a3d1c0028029093a095c062808123d203d2040c005018a00a424e817f04ae02040ce857b01f6107c7a54081800a00a494180af093a05fc094814b058e0b4470280810b7a05e42d28423015604e40b6408199fa33dc679800504ae00d40228189182e33d4309808103c503160028257006a03ac014811b018904e63bc83e31dc5046e00281790c45031600280af00524a0c12b80c508ba12743c4817f02960b1c0b784cd023600142668257006a13d409c80cf19e633dc5448cf4827300ac499808903c21e7435886c11c660ce41088b64818b24bc00282570189048e37886ed1abd00a6002849d10ce0014014825701e900a60028139029602bc39b849d02fe04a4091817515be11fc79b932f09ca05dc014864b1b0100a60028177093a12bc2bf8257006a192c67e80ed1ade011424684d900521d145174177800a095c0c4803482eb00140918175025202bc0a587370272095c01a818502ee060c2d390df031333ec6bf8d6d281631220c1c0050252107499384cd0b9a4fe45394177800a02bc09181750252052c39b864b02ee107499384cd0b9a05045394177800a095c01a85a719fa03b42c98a330e8a1d34518835d1421048e05781391b0605dc0c18455030a048c6b84185800a3a742d381708247001412b8035024635ec67f90291899060e00280af1b06127425885a702f243d477c8fb11ae105de0028adf08fe3cdc9978d71000a095c01a8cff281631320bac0050252052c0ba849d02fe0b1c19c8b85000a12740bf82c70252052c0ba833902ee219c5a6864b16a105de002849d02ee05fe0028055030e029a0bbc0050252052c0ba849d058e386c19c80050d621adc0a580af0e6e04a412b803501da164c0bb8b71000a4a343948b87008a12343a2802882ef28a451d8a330ea22a7451e417596fe2dec3258b828273001424e81391ebd05b60029299096104e6002817902da11fc09c8de282db001412b80af0b4e12c422e8f470009053e2f185ed1471052e002849d05920624055412994de0012093c14900560c42091c005093a219a08fc0050906115496040e1800a00e41f640b1813e02c40af408381c2034404f8083029d038600280d10106128c04f80e1014e004c86c93ef1b7d038601a80eb01c1038e27489f881c3027c07a84cd01c224c400280d10ad6038c0b7809f0ad6166426680f5158e046471d835d03c224ca08cc92d05c62492071c0050b32034404f80f501c624e4516814a81c7027c07a84eb12650386002817101a3027c041815f012203442e740838162020c00240d1813e034467a800501c204648718035005602243ce84c901d64b12070c00501a2027c65180e1006a095c7a4816919ea338428489651061038604f80d119ea034404f8ca5194600ac801884681a3027c04380d102be038c09f84c92801034600280e321c600d4844879d1022034407084d70419046604f84f481cf0b84171910b23cd038e07180870161038e0028087013e32940af80e901c6039c7a4818d124247cc8db835f14d634f2073c09f194a021c0af80e92025038e002825720250386002851b0256062c25190730afa039c2cc90531dc1034623f84830161033e2648cf4818b03ac01a40b1800a027c54d93b50fe902be002818b09463d7a045c0050946143c2ca8e7f08fe1c4c38384db02b1012650d80488017115c01a40058162002c002808b00ba) (ReplayFast.packedGroup 6 0x6ae01c80f1034d06a665485f11a49069e0a6806c83171f0c67d4187955a1cfc557412d92de26fc2d3841501730b8c4d24077809a05dc12e80a701521c8c0c58039029601dc763812d034e098c1338027017204540c382e7094e18947d38a6b04ed069e751818a832705dc21d41858016094a00fc01f0309064623f807a831b46bc041418b809206ec4a1418586b62c520a5c0390296049403b40a982ee0134054416d890207547ae8619004e12fc09540f980ee2eb401a405b8016016a02ec05d01f103d602e80f482b701740c9414f80ba064203cc05d031900d603c803480ef01dc01a406d80da00d203ec07d006903c60788034829b092c01a407580ea00d20a5c24f006901ce0398034824b116c01a4037806e00d201cc039006901360268034823f06740b64105879a0e1a081c73b03b501862c38060817f02fc0b34101911e33ea010c0210dfd0386358814e81b7010476c40cd8fbe000a012c0250005031e5238002818b3c4400140c380823b22056c76505d1028e23f879080ab015411140a182ee47a2044c1771e3d01ee0bb84ae80f3013403c4077809a01ea036c04d00ed011e11f8034808308d4001403b86b2074a014c17700d6187436f812a8043053401040119482385c055400383ca0044103800303d605dc78f864b04ed00460238201002206bc00181eb08fe05dc78f82b304ee1bfc01482030b420102014c277008e080401d800303d6067401482ab040a08ec15481e301d20a22023c00326b607aa01dc011035e000c0f5847f02ee00ec101809f0b420a9410082b304ee1bfc020c4d91622079201dc009040a000c0f5871b002200a4100902b08fe05dc78f815b018900a600881af000607ac0bb940b0b1200d411f8f1f038a09dc03081e48023000c0f5801104e6080c01d82010b1203a410c8169005208ec10280310a2a09ec0238de9040d004601d820103c6142c059802904f60ac400181eb02ee08640b481050f7a1c343d9879f008248ac01a802d01d6030c184818b002208141108883040d00a600181eb00521c4c38d8277040e192c0f240298076016400181eb08fe05dc10c802924464bdc0c28f9b04a61154080822c8053086401d8059000607ac23f817704ba01b42d0859f015a04e413b802908aa1b2c0ed406d843208b400181eb0076016423f81770466115402092e7019a44e4943404183c600ec10082030552028a01dc219013e080c00181eb08fe031c01a81ed03e205a40c381e30076370c0368205024a03b401580890f3e1f240d48593034e1e743d980b324c23ad41ec8103067a01047de406d830e078c00181eb08fe031c01a809f04060ad402c8177023e08b40e2921b08a606b40ae827b00123a5c103814b031500ee00181eb08fe031c01a8595007605c4102403b8f32061c0f1809f10de080a001c523010601b410282010a0e0af46e18177028a000c0f18fc102d208343b180348007000c1018201057a200410d8291006a016401d406d8006080c10082bd1002370c0bb823703c63dfc0b4820d043200d401dd1f9035d000e10082bd1002148c0ce858501420814070803501da47e40d7821901b605a4103800300760984266818b0be204ec0f381e300da09ea001c201057a2004070803523f206bc11680a1040a36fc10c90d904ca04840b480ed0b0a06742918261099a03d486385f1141a208c41381e30f661f2c036800303560dfc13d40e18142081415e880f042600dc0b48257258e0aea050c21f057a203c1098169258e06bc22b80a101c2081c13893a8857f05a410c421f806a42243cf88250a46087c10082611f2d01be926806e857b148c15e808304010af615e8205103e140a15ec81f043e0804863812f0276078c11b8202843f148c04140db81b6002410240db9b8608640b4805901b6080c1488f7f03c5028628384810142087c24981e48577115c0d7405188f612040bb8d2100a212ba0b9c4810c3204aa002c1730009054e0a98004815b02b4002406180c20012035c06b000900860108004856f11ac00240c7818e0012095c12b00090ad61ee800482e305c400242b38f120012037c06f000902fe05f8004805300a471d40b5805202d2158c02922010abe2b68004855b197c00242ab80520f8200fc029003d06560148194855300a431a42a7805239e2152c44f00090a8e01486d8853f00a479f429b87d6001214cc0290a510a560148b588527378c00242918b7a0012147cef9000908a6114800485172bac002427b805234da13bc0291a8d09ce56f800484e300a4a0841ef805207ba130c029158d034e069800484bf4fac002425d98aa001212dce4900090966993800484af0fb40024255a5ca0012129d11d00090946946800484933e7400242479c220012122d2990009090e6fa800484834a24002423fa4ba001211dcee9000908e67478004846f3a740024233a1a60012116d0a70009089e1b78004844b00a48d3421fa30a001210ed1510009086e85f80048433212400242178fea001210ace670009084e7a48004841b3a1c00240a98152001202bc0570009015602a8004840f00a46a14205805230b2101c02919c108060148d3e83e300a45ab41ed80522d6a0f5c0291a7907960148d4483c700a465741df85960012052c0a50009075e014842a83a700a421641d18052109a0e2c0291a81)) (q (ReplayFast.packedGroup 6 0x31049968c46801f0034016828b011a03d407980ed0242164c2028af714221f1400787b103e90226079800d01da0224079828b001a03d406f406782e23122028c0f3001a000c046812100a2021c015808b00ce031c8f3879d0f3e38cc3e4821101b62bdc6b68d85265a3632033c0f3001a014404580ed0056000c046812102aa331c04b80b31afe143c2ca80a31b1a1c4c81584c32402019c3da80410f263614108932d1ad9028e145800d011a03d407980ed0242164c2028af714221f1c00784c32589022e006808d01f603ac0aa80031dfe1e7c3e4879d1c661e646e1802b01e6048404c821115ee036c0818d891ae2030422a80a301b2130c045902a8207003404680eb02aa03cc09087130146130c8158103265a32fc82a8d688207331482a8d7c81f703ec001865901e6003477f879d1c6600ac10880891ae103ee046800d00063bfc3cf87c90f3a38cc079812101f62bdc06d8d63265a357207dc47f0006003477f879f0f9203cc37e857f0c9a195c11984551b0d03ce14580510316000a061ce830f3a38cc06140d98baa097a060cccb1dae360a051d2c500190236145800d01ea0364046847f02ee01440518313018224a41e286a101121c7a060c921051603041be8395125a02240eb40c181460304046800300a203cc07d8d630cb2357a07dc0fb01e6000c1df892d125e040c49c86050231040e145875f19fd03ee079828b23aa24e407d83bf125a040c3af8d0e82070034020892500f207ec2f6893681f7358c35c8cee81e70a2c3898cea81470304046893b0146022423f81770516003437f893d01e624b408181d681e70a2c3a18cfe81830234006800308fe05dc14585230112037c1be80fb126a165437f893d020624b4202816b12761b3c06083ab1fae24ac49c868701e5030623f80fb126a05ac4908929018224c429b8153025505ae145808d0112037c07d893512420f1429f8929018224c20a9c08908fe05dc07d89350b2a1bfc49e800d0516023406f810304d20f3a081c37d000600ec0a0835d076e0efc4928939125224ec020822f032d03ee23f857f00f5037e0eb82ab1259023604680d981d60032046c92700060b7c04640b785be000a046c28b124a0224001817700760b84496400d851600340c84053807215ba006c04d02ee165405480a7001a0ab406c8053006e05ac6df40538b3e16540bb804d001a0ab415180a7027209749c280df011a11fc1498177009a029c06c83370b2a0acc12e859f015211fc04c8051024a1b2c08183470a7214fc30d826704d6130406e8707007201240fb400d811a003423f859f02ee008405480510a2a014c133826d050e02dc00a8039157e047402481d7055615140c340b7809a0234054817708fe014c133826d01f6049428a8ec504d605fc2ca825d014e167c04c8027016e042c0a9806d145a060601d869882a701448f99345236e4cf41aa81030e0e0e0c58b8d5e81f711fc14940df88fe4cbc02d408d801a167c054859508fe05dc2bf8051011a014c13382870afe05dc02680a702d209dc6c68c4d01d20a14146408d9b0601340bb80a7055a037c0c28d7103b2332a006c47f001a0494149400d8b3e0032030cc471882311462580611899014665b935b090a01ec0c9818101120aac0ce81d700a205dc0e284850c3e148c36581531b060a4c12286ff031203ec00582b31c3a02344b681290dc6067a046c08d134e13646ca40fb82b626ac4d789ad12da1a1c07d902c832706040ce8051090a0c8c1498177048a064c1564181838a12140c0805103b605dc14591af01121bfc0eb86f71b0501460e281d300a21ac42dc81c08303071424280990302014435886191c3204aa0c0c1df0302154c145859f03ae071424286190d86054e0a981f883bf06042cf828b19fd076e0e281d3890a49e20e2c1c50303121403d40fb8d9e2bfa028c18102ee0264028859f0e1e2bec0e988ea80a303ec02881c58a7205ca028c0990b2a054c14581d703f205cc5c2805081f70a2c0eb809902ee06040e981c501f62e1447541c5830202640e98177038a0c9447541d38b723fea0e2c28b008e02640bb8619090a0ad436982e7066e19d429e8b150739060635a8181038305dc04c88ea83031ad433f8615090a014409541418536074a01dc29b0075041611b848302ee01340548037014e36fc0be826304ce009c2e9812a8173008c0a040b1836206040554099813211fc03d8099051619ec3378327063a0cac18082ff02ee16542cf87350d8e074c05c804d01620c5415680390a2a4f649ed81730a8a06ec08240b981320a2c2cf83270b2a19ec39a831d06562c5419381d30cde1b1c14a8b47170603b42028a150e8a284a058c04d006e0c5204cc0b103b607143a5866f063a0264240807b0172027c2d281c128321b1c0f440b9863a0cac58a893101da2d1a04ccb7b01320a52058c1db038a1d2c18e8177009a0c540538037016250644de80b923e6077c09289b083bf19bc18e86c903c102e60bb804d014e0c540ed81c50e9606dc0da84b100e60a5405c896e838b1d2c18e832b05fe076c4a681c500ba02ea0edc4c916cd07160268315038a0a4401b823c838b0c7419582ff0e9603dc0e280bb019e04ec5b340bb932e02ec49841c5863a0cac17f874b01ee44320d7c05703be06220d6c29b084209220adc12902b5) (ReplayFast.packedGroup 6 0x3b7c39d81d500ae01bc701801b00aa505459a83b904aa391454b40338e76014413c81d500ae01bc701803280df00b40288279003605dc39d806f0112005c02b81f9028200ec356408980de00b40288279003605dc39d81d500ae082c01d81f880df00b402882790e7601bc0ea8fd7041d01be39d817700e2005c001801b00a209e439d805705c202ca016c05104f2006c39d81d500ae00b403781ff0112000a03fc6b106ae0922037c05104f201bc751802d0e76075402b8fd70bdd01be016873b00a209e40ea805700361b140fc402d801a06bc02882791c0602640bb873b053600b4037803b06b2027c12481d100062cd4338867504aa0a14290817316f901be0bb829b0e76014413c81af01323a8c1a8819502823d741248b810c962df2016c73b00a209e40ea805703fe00b202bc02120a645da016c05104f2380c009802d06ba000c00d82df0d1500ce0068177014e006c14881bd036a08f4137402d801a05dc053801b0e76050414881bd036a015c11e80cd04dd006e019805104f200b400d806f1c06305a037c73b0132014413c81af005a075403f806f000501fe006832f06620c7c0d8822723ee1732037c00d080a014413c802d1c06006c39d806f0116075c2e68f5d02e601fc0888948811700340bb805104f200b400d873b22aa2a9c15b81090e3a1a743508181041101be006805104f21cec202802d1c06006c0bb811f154e057c048894900de00ec1ba8f5d2636082203fc00d22aa1c8a019c00d00a2000c140801b12ca1014142802d03ba00cc6ac8d7702623d74652806f876a0ea44a4403380a201bc001801b00662592037c05104f200b4701801b0dce05dc02680a702d2000c06880610b2204fc30187c51d223d52030c00d004635e2016c00d0036014413c81770e7601846df92590012004c01b802d0b9a029c12e8003010642f49c2806f19f609fc66c406f800610140ac4061801a006c373805102ee1cec00180d1001e0a9c202817300c209f46928593009e04fc0a1804d0b4e159c05340618006194c625401b80a205dc39d809f011601fc00d800f055e05cc28280a31896311403780611882139c023406f801a01ba051c00300a209f43298d2c80371cec028808b00fe095439d8051011601fc13c809902ee06bc0ea80a30036004c05d8f5d1c1a0ed485183a9014a3af41a581c68177003455380b1018e1c74124869d2591028e006873b00a2022c03f8aa7035e05dc05882790132028c063871d04920c3c0f740a3801a05dc39d8051011601fc5538279013e031438b81731eba19dc29083b5075219d40b68199047a0934349407f801a027c13c81770b9a0a9c24083131c4238bc857829100fd022e04f8279046e49640ab807e8113028c05d407186ba050202bc09f00210146006808b02ee1cec028809f00e20a6c2668057077a06d40df81c303a20a3c0f9405780e201440458057001a05dc14d8003013e1cec14e8483046e3a4c11c809303a20bb437f8169037a00dc1ae80cf035208bc15086d11521015e00684cd00e2014404f80d901120f444a6800d188602640bb823d028e0a440bf8c3900ae102a044c00d00a2027c06c84cd00e2022c06f8d730b0e03ac72291a1074a0222075c73b02ee0a6c14f80eb06b64432075c00d013e35cc0bb829b01321cec1248229002235e40de90c281bf0034266814509bd03660068b7116d24ea459a407180e2014424184810006027c32c80d5801a31246bf93a91aed02fe6b98f4d198102ce05189ac80e301c4028809f02ee1cec37f81f900a21cec0388003052628b405980bb92f20b8c4d640b38e76027c0bb86ff01471d6439f89ae80e30034028808b02ee1cec03886951ca2377c1b080a30166120409a40b3801a000c2e683c904b208f453540a3801a05dc14e84830bad01c6028873b02ee027c06285ee80a3022c0388051001a020c0068483053a05dc39d85a70dfe033c05d4051801a01c4045873b017e01442d380cf014602ca067c00d0b9a0306240807a80a300340288163018101460288216817f01c405f808a818f003433386710e3902fe05f873b02ee031c0288010819b37c42ff84b0818f02fc0bb873b00220306006821701220302062d1cf07f202aa060c00d099a25244a68261080a033a05fc00d0e7602cc1e480bf0106169a05fc00d0e7602fc13080cf080a03544a489a91ca2068c49640bf801a13344e489a50e9e26fa059c00d0e7602cc2d380bb817626bc4d68741135102ee05d89df0eb6275205dc7430e9e274a059c00d00a2085c04880ad92b625243a1895880e3022c0bb873b044a0a6c0eb8141053e0efc1ae835b015a063400684cd0e76169c13780710b26033c05d40ad801a020c006817702820d6c1ae82a30b4e14ac33c8df90739028e0bb873b0021025e0eb82a302a238e2046c1b7014d01fe00681770b9a374c240861900fd022e046808b1319023639d8021001a1204046897f0ebe1d644c480ad131502360468299131226043ae84a7130900860bb8020811b05dc39d809f011600444c6408b8e7e1d143a6898b13121dcc4bf408982f2045c120817908e6029a028c00d013e02fa016c3c103ad003e00180cd189209f4695400d80a203cc0068003011a03b4044815d02aa30340168097188a143c2ca800f189a1c4c81584c324021ed43c98211018a))) (q (q (ReplayFast.packedGroup 6 0x4cf45d680e50afe13340378169002a265c4c1801104ca06ec1be899b002e0f640388366802f0034002819d0259005600683d100d202e2005c00d00921334002819d0016057c048892100da2532005c00d00921334054800b04ce43aa005c005002e002c49381a11285002e0068017035e02a40bb817f0afe0124266806f031a0134053802d013200141fd826504c606ec00a800b024a129c27285dd01fa04ac01483d31ff6141408a877b004e1b9c38080730192006459a4015806a005498a811c802f00340bb8049099a063402680a7005a00140ce83fb02ce043c086812b094e00d400b827507921dec035867909c207844d94049801a01bc0bb804d014e02a40168099000a06741fd86b1137602240d780490116099c0dd80810ee24b640af810f048e04ac1b084a700f9020600680a902ee01340538005033a026404483fb011a057c0488080811b06bc3588177009a029c04c800507f6091c1b080030232069495d4049801a00b40bb804d014e01bc002819d013202a40d789bb0d6213340c68049011a1dc4258800b024a0acc2ee80fd03363fec09c83d30e0102360068049000a06741fd92d902ea057a045c00d099a25f2044cf9f01c101c63f687fe80df00340088005033a05dc0c6814b00de03fc01c804d014e02a404c84cd03aa06bc013810b022639840c285dd00e225344a3826107b2100c1fe83670fde214422286b101c2069c1234071801a00140ce83fb0e46306c0d09141052e186c1e582f303fa0c348e191f3023501be02680a700a60ab2016c011000a0aac0378071189a06340168d8280e300340088d7b010600fc0a88d830506332a037c011000a0aac01e8c4d0906464201ec00d002200b40418d82805b003400884b4800b0034008802d013e00f400284b680db13e44ab4005801a00f4043802d000602640bb809f07f60a942d28005009a02a4053829102d205f403781b30112133403880d5045601b403e8039001604941598067030608c44df8d250b02349a044c08700060a140078b7d035605ba038c00d009a0a440b284cd02ee029c0d9817d0b4a026404f80d900e204a410a8361073a1a9433c83c901dd01c60bb807d01c6002c159406f801a00b40bb8005009a029c14880a90b4a0a9401e80870132027c1fd81cf047a01bc043800312a2250402e8bad050a0362037c02d000a013401e80870b4a0fec0e780f102ee029c0be80a90006026404f82dd01b205ba02ec00d1afe16046bb4005801a00b42d2803d07f601bc0bc8005039a468402e406f801a00b42d282a5007a021c1fd823d1e9e1e646e1805d039a05a48c0800d07f600b42d2803d010e08f402e81cd02d2000c04f8285017e00340168003007a021c1fd85a5047a01740e68169013e01bc038807f8cae019a038c00d010e08f47a7879d1c664c1c22a8f1b00c632fa037c2e30005019e00182851afa3d34662405d805a00f47a7879d1c6600ac0bb80e500ba06cc75d80a680bb05dc069806712820d7c02e406780060fec52f403d805a05dc1fd8067046e01bc038810500fe07340e580ab014e03940ab8013007a36fc132896b014200440018ccb1ac6026c697407f82d200340088237020a02846bd85f1199501c6008800d02ee027c2d28d831af6332c6b882b3099a04bc27e84d9099201340468a5c80df0034008802d046e120c10c816902e2169410e8d7b1996024c2f8803680cf00440168c4d054a1694033805798961934001402d800600b467e88c900a3004409e8cfe807f120c01b8ccc805b000c67e88c9001200440068cf500a233fc2cc8cf70a0e15fc0168ceb182e03442d18127015e33ec37383970f4212043e992790dc616cc01f8cd880ab004467f4051801a00b40b88c17031633d40288cf91ca63efc67940518ca233f2016c00d07f633ac0168051004a0524043816700aa06ec5a5804d02ee029c02980a9013205bc0a68a6a80ab0034675802d00a200940a48087017a485a012c00d0049014660b803b801a120c01b809302c200ce0268177014e02a42418037012a024c133810f05cd00b60168481052500b6675802d0012305a016c00d004200960118d08804325940a48011009a05dc00580a719fe33cc0b4937919ee17dc415882d1e1a20143fb401d801a33d200dc00d1af100460068051003600b4012827902ee1cec0088dbf24b2002400980a70006020c04b801d02a204340808477055626b4091838f1a3d0076006873b00a2006c016802504f2004492c81771b7e004c0538083012e06242418161027200744dd83cd04da0dcc095923d0a410076006802d0022014413c8dbf010605dc00980a70036009439d9259012e120c01081f880230034028802d003a006c012815f01220634028801b005a00940bb873b00222a5c03880ac803b0144016803300920dc413c81af04b606c439d8177056e004400d8025003a09d4237800d0b4e01ea00ec051005a006c01281770e760074053803b00aa01c405b868a80ab014400d802d02ea26ec2f7403b82fe00ec0ba8353062e3e92019c051003609e4019402584f200940078033890248e2012c0030012041c0128886805b01bc016805104f202640bb81af016200cc358807f04920d8410440338e76014413c81d500ae006c0fc802d00a209e439d8033215e0654753800d00a209e40168033215e) (ReplayFast.packedGroup 5 0x27c2d28c450b0225c4031835902b50176020803b0016187c74b81af01fa01e400a897300ee21b201dc1c9001500d600f80590016006400880550522086401d8029016a00d40b4861309261e640998084803f002c00f87c51e1a3bfc3e38e3300ba01a474b92771db101a606d8c4680bb002c00f87c51e1a3bfc3bb802f8c9a312a00fc019027601a400c401b8c9a002a00cc0030016193400d40178fb600ba005c0170016002400c808d000600a400f8c4701b61e4c3e48449027a30e200fc029011a03b40ce9379249a31140408c4120da1364610805d126620a400f408d8012305c15280288117026407c407782ee02640d64005800a0562006c00d00ed022604c80e0810705dc0bf40118022360a040c1770565008e006802280f70034652407382ee0ab2038c099138d01be0bb80d280db05dc12e406b813205ba034c0051e31018e00289a880bb00144d3404f801a3162025c00d1aed01260088d70808b00346ba403f80222e1201dc0111b1d00d60088cca805f0014172402d802234ba015c177014d00a60088c4c803300340048c42801700440068017003200a40018d7b1ace0a9467a924d1aea036c3c78f0d01ae002a014c0170032001401480030902013c4b28cf31d061e843ee802b02d2090c15c82e5008208bc67c80cb19b100ae00880050006013c4b28e830f32203c67f802b19f21154894818f04a633f467b84d7204900ae0028003009e2594061402980220a946b88219249a05a40bc8d89199601040314019801a004400b8019013e0a9425b4019803240a40018045005625947924019801a402467a4017801a0044002809902ee00646c28041002e36345be8d77009e33ec04f85a500ba26a44b881290359006600881771b1a006467d809f0b4a4c1c6bf805d08aa35b41598e46803300340028017009e35da00bc0111892120c74b80171b1a34ac050932f1f0e00bc67d8d6d1ee235fa00bc0031b1619446c24015800a01e493b896c801704f46ac4005801a00140ce800b002a000c076801706d6039a00bc005002a002c0068c43033a133407a809c802b0034005800500060ff40d78e970106005485e819d02ee0a746df8013014e04e40a7825d270a0fec0768118802b067407a800d099a02746ac400b800a0674005803f0075002e0bb804d014e05a4002800b090201ec2bf80170032005401480e9000900a6006804b07a1005600281a1002900660068005001613340bb804d014e06741b5894d02be043c0b9401785c2000a005c06f001e01240c68177009a097401683fb1f4e0034005817701a600140ce80f706aa0634026825d014e4e1407f80990152)) (q (ReplayFast.packedGroup 4 0x743248b8080472de400e402180022df400ec011000a004c029806b031a06ac09c4009810e001e0c6800700220014009800b006e36fc13181050066037403940078002015c6244001800a002401080010046013a000c01f0036001402393790012008400e848100b6311462085f70fe220ac00080070f6239f2010c00500c2006c00e80c10afe04fc9ee401d803e00142408293054a0024001801d182e01440108cea803f00140088013007e00f401480370116049400481ee803705a400940198572004200ac00b00d9004e005802a80230014054400b809a001600580150006006c00f80051dfe1e7471980491f5200b2002c01b005200440ce801b00060064005805f053a42f40c68dbf002601cc03782a30009004600d8055013e004400d8015003213f4024401f802a007c00d80191f7e012200fc01b1d2e00a200dc0150006002c0c6801f1d2e028400d864d1a5a36048368d6e8037006c001401f803e000c017800a803f0054001800b0fd6000c0058eff0f3220048fc864d1b010056001801f002a006e00d8cfc802b00543bb8455013e4c1c01a4015803e0944005861f0076010474b81af01fa49dc03c801512e601dca0b40418082007c67c82bf00820164005809f0522019c6234041803e00ec128801900160104021805d182e) (q (ReplayFast.packedGroup 3 0x4c00b8001000a00640048003001e00e47cf807106aa06e4044808b00ea07547518027052e042c0064003803600040038003050a2df200dc009031a0362007c007001e05140028017001e009409b8006801f00a40048001031a005c003800f0042019200cc0830029005e00a800b0521005600a8013003e001400080190012001c00d8125260e4d049c2807d0456052c0188f530006003c00b808e8037008c00e801b00020024007809f01a9006e00d80070046000c04f807e8053001403040238002000c011804b0cae0112011c0090002006c003807b003a003c010916319450086003801b0b1e05ea00ec0210046) (ReplayFast.packedGroup 0 0x2800f0072000c0038001034d001e008801900d50006008800b002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28720 : (runProg 6 (evenMask 217) (s28720,get4 s28720 0) p28720).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h10 h34 h36 h38 h44 h56 h72 h74 h85 h98 h104 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28720 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z926,Z4958,Z926,Z926⟩,⟨Z1622,Z6892,Z1622,Z1622⟩,Z2688⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1109,(R Z5377 u36 36),Z1109,Z1109⟩,⟨(R u104 (R u101 Z1934 101) 104),Z7112,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,(R u121 Z2944 121)⟩,⟨⟨Z621,(R Z4584 u36 36),Z621,Z621⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5786 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 (R Z2248 u36 36) 44),Z7455,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3188⟩,⟨⟨Z758,(R (R (R Z4803 u8 8) u36 36) u72 72),Z758,Z758⟩,⟨Z1502,(R (R (R Z6564 u34 34) u98 98) u119 119),Z1502,Z1502⟩,⟨(R u44 Z2436 44),(R (R (R Z7761 u34 34) u98 98) u119 119),(R u44 Z2436 44),(R u44 Z2436 44)⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3743,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z977 91),Z5022,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1651,(R (R Z6949 u34 34) u98 98),Z1651,Z1651⟩,(R u56 Z2764 56)⟩,⟨⟨(R Z324 u8 8),Z4116,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1131 85),Z5436,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1997 101),Z7296,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2979 121)⟩,⟨⟨Z671,(R (R Z4733 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1380 91),(R (R Z5989 u34 34) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,Z7519,Z2325,Z2325⟩,Z3207⟩,⟨⟨Z789,(R (R Z4846 u8 8) u72 72),Z789,Z789⟩,⟨Z1524,Z6727,Z1524,Z1524⟩,⟨(R u104 Z2476 104),Z7841,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1022,Z5090,Z1022,Z1022⟩,⟨(R Z1788 u36 36),(R (R Z6992 u34 34) u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u56 Z2813 56)⟩,⟨⟨(R u10 Z478 10),Z4304,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1175 85),Z5513,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2112,(R (R Z7356 u34 34) u98 98),Z2112,Z2112⟩,Z3096⟩,⟨⟨Z687,(R (R Z4752 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1397 27),Z6276,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2368,(R (R Z7648 u34 34) u98 98),Z2368,Z2368⟩,Z3267⟩,⟨⟨Z816,(R (R Z4870 u8 8) u72 72),Z816,Z816⟩,⟨Z1542,Z6790,Z1542,Z1542⟩,Z2582,Z3449⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3875,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1041,Z5165,Z1041,Z1041⟩,⟨(R u37 Z1881 37),(R Z7029 u119 119),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u91 Z558 91),Z4464,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1216 56),Z5724,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2219 u108 108),(R (R Z7424 u34 34) u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z720 u74 74),(R (R Z4777 u8 8) u72 72),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u91 Z1429 91),(R (R Z6494 u34 34) u98 98),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2406,(R (R (R Z7695 u34 34) u98 98) u119 119),Z2406,Z2406⟩,Z3283⟩,⟨⟨Z896,Z4904,Z896,Z896⟩,⟨(R u27 Z1566 27),(R (R (R Z6846 u34 34) u98 98) u119 119),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2647,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z931,Z4985,Z931,Z931⟩,⟨Z1629,Z6917,Z1629,Z1629⟩,(R Z2695 u120 120)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4028 u8 8) u72 72),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1113,Z5387,Z1113,Z1113⟩,⟨(R u101 Z1941 101),(R (R Z7131 u34 34) u98 98),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z643,Z4652,Z643,Z643⟩,⟨(R u10 Z1324 10),Z5793,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨(R u37 Z2285 37),(R Z7477 u119 119),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3195⟩,⟨⟨Z764,(R (R Z4810 u8 8) u72 72),Z764,Z764⟩,⟨Z1506,Z6658,Z1506,Z1506⟩,⟨(R u44 Z2442 44),(R (R Z7765 u34 34) u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3339⟩⟩,⟨⟨⟨Z35,Z3750,Z35,Z35⟩,⟨Z985,Z5028,Z985,Z985⟩,⟨Z1655,Z6956,Z1655,Z1655⟩,(R Z2778 u38 38)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4156,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1135,Z5452,Z1135,Z1135⟩,⟨(R (R u104 Z2058 104) u120 120),(R (R Z7310 u34 34) u98 98),(R (R u104 Z2058 104) u120 120),(R (R u104 Z2058 104) u120 120)⟩,Z2998⟩,⟨⟨Z675,(R (R Z4738 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1384 91),Z6030,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2345,(R (R Z7527 u34 34) u98 98),Z2345,Z2345⟩,Z3219⟩,⟨⟨(R Z799 u8 8),(R (R Z4852 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1530,Z6733,Z1530,Z1530⟩,⟨(R u57 Z2490 57),Z7850,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3841,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1028,Z5100,Z1028,Z1028⟩,⟨Z1811,(R (R Z6998 u34 34) u98 98),Z1811,Z1811⟩,(R u56 Z2860 56)⟩,⟨⟨(R u10 Z483 10),Z4328,(R u10 Z483 10),(R u10 Z483 10)⟩,⟨Z1182,Z5596,Z1182,Z1182⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R (R Z7360 u34 34) u98 98) u119 119),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R Z3102 u108 108)⟩,⟨⟨Z691,(R (R Z4757 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1401 27),(R (R Z6311 u34 34) u98 98),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,Z7656,Z2377,Z2377⟩,Z3271⟩,⟨⟨(R Z825 u72 72),(R (R Z4875 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1546,Z6800,Z1546,Z1546⟩,(R Z2591 u98 98),Z3472⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,⟨(R u85 Z1077 85),Z5190,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1889 101),Z7035,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z4488,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨Z1229,Z5750,Z1229,Z1229⟩,⟨(R u44 Z2224 44),Z7431,(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3166⟩,⟨⟨Z724,(R (R Z4782 u8 8) u72 72),Z724,Z724⟩,⟨(R Z1469 u21 21),(R (R Z6548 u34 34) u98 98),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2414,(R (R Z7736 u34 34) u98 98),Z2414,Z2414⟩,Z3294⟩,⟨⟨Z905,Z4912,Z905,Z905⟩,⟨(R u91 Z1584 91),Z6871,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u56 Z2652 56),Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,Z5005,Z935,Z935⟩,⟨Z1643,(R Z6930 u119 119),Z1643,Z1643⟩,Z2700⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4048 u8 8) u72 72),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u85 Z1123 85),Z5401,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1971 37),(R (R (R Z7135 u34 34) u98 98) u119 119),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z2952 57)⟩,⟨⟨Z654,Z4684,Z654,Z654⟩,⟨(R Z1354 u74 74),Z5822,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u101 Z2307 101),Z7501,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3199⟩,⟨⟨Z771,(R (R (R Z4816 u8 8) u36 36) u72 72),Z771,Z771⟩,⟨Z1510,Z6688,Z1510,Z1510⟩,⟨Z2451,Z7783,Z2451,Z2451⟩,Z3353⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3756,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1002,Z5039,Z1002,Z1002⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6976,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R Z2800 u120 120)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4180,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨Z1139,(R Z5472 u36 36),Z1139,Z1139⟩,⟨(R (R u104 (R Z2062 u72 72) 104) u120 120),Z7337,(R (R u104 (R Z2062 u72 72) 104) u120 120),(R (R u104 (R Z2062 u72 72) 104) u120 120)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z679,(R (R Z4742 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1389 91),(R (R Z6062 u34 34) u98 98),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2353 u38 38),Z7552,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R Z3258 u119 119)⟩,⟨⟨(R Z803 u8 8),(R (R (R Z4859 u8 8) u36 36) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1534,Z6774,Z1534,Z1534⟩,Z2537,Z3413⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1032,Z5127,Z1032,Z1032⟩,⟨Z1815,Z7006,Z1815,Z1815⟩,(R u56 Z2866 56)⟩,⟨⟨(R u91 Z541 91),Z4364,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1201,Z5661,Z1201,Z1201⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z7389,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u57 Z3112 57)⟩,⟨⟨Z705,(R (R Z4761 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1421 91),(R Z6344 u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,(R Z7676 u119 119),Z2381,Z2381⟩,(R u56 Z3275 56)⟩,⟨⟨Z830,(R (R Z4886 u8 8) u72 72),Z830,Z830⟩,⟨Z1550,(R (R Z6829 u34 34) u98 98),Z1550,Z1550⟩,Z2600,Z3493⟩⟩,⟨⟨⟨Z182,(R (R Z3980 u8 8) u72 72),Z182,Z182⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5201,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1894 101),Z7065,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z608,Z4524,Z608,Z608⟩,⟨(R Z1249 u120 120),(R Z5758 u36 36),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u44 Z2230 44),(R Z7442 u119 119),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3174⟩,⟨⟨Z733,(R (R Z4792 u8 8) u72 72),Z733,Z733⟩,⟨(R u85 Z1481 85),(R (R Z6552 u34 34) u98 98),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2421,(R (R Z7740 u34 34) u98 98),Z2421,Z2421⟩,Z3302⟩,⟨⟨Z911,Z4920,Z911,Z911⟩,⟨(R u91 Z1591 91),(R Z6876 u119 119),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2662,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3726,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z964 91),(R Z5014 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1647,Z6940,Z1647,Z1647⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z298 u69 69),Z4087,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1127 85),Z5415,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z7161 u119 119),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,(R u121 Z2975 121)⟩,⟨⟨(R Z666 u69 69),Z4704,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1358 u74 74),Z5954,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u101 Z2316 101),Z7507,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3203⟩,⟨⟨Z775,(R (R Z4838 u8 8) u72 72),Z775,Z775⟩,⟨Z1514,Z6719,Z1514,Z1514⟩,⟨(R u104 Z2469 104),(R Z7835 u119 119),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1014,Z5048,Z1014,Z1014⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6982 u34 34) u98 98),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2804⟩,⟨⟨(R Z455 u74 74),Z4280,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1148,Z5479,Z1148,Z1148⟩,⟨(R u121 Z2100 121),Z7347,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u10 Z683 10),(R (R Z4748 u8 8) u72 72),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1393 91),Z6086,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2358,Z7640,Z2358,Z2358⟩,(R Z3263 u119 119)⟩,⟨⟨Z809,(R (R (R Z4865 u8 8) u36 36) u72 72),Z809,Z809⟩,⟨Z1538,(R (R Z6783 u34 34) u98 98),Z1538,Z1538⟩,Z2568,Z3441⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1036,Z5146,Z1036,Z1036⟩,⟨Z1854,(R Z7025 u119 119),Z1854,Z1854⟩,(R u56 Z2874 56)⟩,⟨⟨(R u91 Z550 91),Z4444,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u56 Z1208 56),(R Z5708 u36 36),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u44 Z2175 44),(R (R Z7401 u34 34) u98 98),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z712,(R (R Z4766 u8 8) u72 72),Z712,Z712⟩,⟨(R u91 Z1425 91),(R (R Z6454 u34 34) u98 98),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,(R (R Z7691 u34 34) u98 98),Z2392,Z2392⟩,(R u56 Z3279 56)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4895 u8 8) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1554 27),(R (R Z6842 u34 34) u98 98),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R Z2642 u119 119),Z3512⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z3996 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1095,Z5354,Z1095,Z1095⟩,⟨(R u101 Z1899 101),Z7078,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4544,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5771 u36 36),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u44 Z2239 44),(R (R Z7449 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3180⟩,⟨⟨Z752,(R (R Z4797 u8 8) u72 72),Z752,Z752⟩,⟨(R u85 Z1493 85),(R (R Z6556 u34 34) u98 98),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2432,(R (R (R Z7757 u34 34) u98 98) u119 119),Z2432,Z2432⟩,(R Z3311 u120 120)⟩,⟨⟨Z921,Z4944,Z921,Z921⟩,⟨(R u91 Z1598 91),Z6882,(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2681,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z927,Z4959,Z927,Z927⟩,⟨Z1623,Z6896,Z1623,Z1623⟩,Z2689⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4016 u8 8) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1110,(R Z5379 u36 36),Z1110,Z1110⟩,⟨(R u104 (R u101 Z1935 101) 104),(R (R Z7118 u34 34) u98 98),(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,(R u121 Z2945 121)⟩,⟨⟨Z639,Z4612,Z639,Z639⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5787 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z7457,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3192⟩,⟨⟨Z759,(R (R Z4804 u8 8) u72 72),Z759,Z759⟩,⟨Z1503,(R (R Z6566 u34 34) u98 98),Z1503,Z1503⟩,⟨Z2438,(R (R Z7762 u34 34) u98 98),Z2438,Z2438⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3745,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z979 91),Z5023,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1652,Z6950,Z1652,Z1652⟩,(R u56 Z2766 56)⟩,⟨⟨Z326,Z4120,Z326,Z326⟩,⟨Z1132,Z5438,Z1132,Z1132⟩,⟨(R u101 Z1999 101),(R (R Z7297 u34 34) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u10 Z672 10),(R (R Z4734 u8 8) u72 72),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1381 91),(R (R Z5990 u34 34) u98 98),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,(R (R Z7522 u34 34) u98 98),Z2329,Z2329⟩,Z3208⟩,⟨⟨Z790,(R (R Z4847 u8 8) u72 72),Z790,Z790⟩,⟨Z1527,Z6728,Z1527,Z1527⟩,⟨Z2477,Z7843,Z2477,Z2477⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3828,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1025,Z5091,Z1025,Z1025⟩,⟨Z1791,(R (R Z6995 u34 34) u98 98),Z1791,Z1791⟩,(R u56 Z2815 56)⟩,⟨⟨(R u10 Z480 10),Z4308,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨(R u85 Z1176 85),(R Z5542 u36 36),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2117,(R (R Z7357 u34 34) u98 98),Z2117,Z2117⟩,(R Z3099 u108 108)⟩,⟨⟨(R u10 Z688 10),(R (R Z4753 u8 8) u72 72),(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1398 27),Z6296,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2369,(R (R Z7649 u34 34) u98 98),Z2369,Z2369⟩,Z3268⟩,⟨⟨Z819,(R (R Z4871 u8 8) u72 72),Z819,Z819⟩,⟨Z1543,Z6794,Z1543,Z1543⟩,Z2585,Z3469⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3876,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1069 85),Z5175,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1882 37),Z7030,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u57 Z2923 57)⟩,⟨⟨Z560,Z4468,Z560,Z560⟩,⟨(R u56 Z1219 56),Z5735,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2220 u108 108),Z7425,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z721,(R (R Z4778 u8 8) u72 72),Z721,Z721⟩,⟨(R u91 Z1430 91),(R (R Z6496 u34 34) u98 98),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2407,(R (R Z7696 u34 34) u98 98),Z2407,Z2407⟩,(R u56 Z3284 56)⟩,⟨⟨Z898,Z4907,Z898,Z898⟩,⟨(R u27 Z1570 27),(R (R Z6847 u34 34) u98 98),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u56 Z2648 56),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z932,Z4988,Z932,Z932⟩,⟨Z1635,Z6921,Z1635,Z1635⟩,(R Z2696 u120 120)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z4032 u8 8) u72 72),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1114,Z5390,Z1114,Z1114⟩,⟨Z1958,(R (R Z7132 u34 34) u98 98),Z1958,Z1958⟩,(R u57 Z2949 57)⟩,⟨⟨Z645,Z4664,Z645,Z645⟩,⟨Z1329,Z5799,Z1329,Z1329⟩,⟨(R u37 Z2291 37),Z7479,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3196⟩,⟨⟨Z765,(R (R Z4811 u8 8) u72 72),Z765,Z765⟩,⟨Z1507,Z6660,Z1507,Z1507⟩,⟨Z2445,(R (R (R Z7766 u34 34) u98 98) u119 119),Z2445,Z2445⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3752,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z5029,Z989,Z989⟩,⟨Z1656,Z6971,Z1656,Z1656⟩,Z2784⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4164,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1136,Z5461,Z1136,Z1136⟩,⟨(R u104 (R Z2059 u72 72) 104),Z7314,(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u10 Z676 10),(R (R Z4739 u8 8) u72 72),(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1385 91),Z6038,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2348,(R (R Z7528 u34 34) u98 98),Z2348,Z2348⟩,Z3233⟩,⟨⟨Z800,(R (R Z4856 u8 8) u72 72),Z800,Z800⟩,⟨Z1531,(R (R Z6738 u34 34) u98 98),Z1531,Z1531⟩,(R u121 Z2516 121),Z3386⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1029,Z5115,Z1029,Z1029⟩,⟨Z1812,(R (R (R Z6999 u34 34) u98 98) u119 119),Z1812,Z1812⟩,(R u56 Z2861 56)⟩,⟨⟨(R u10 Z484 10),(R Z4331 u36 36),(R u10 Z484 10),(R u10 Z484 10)⟩,⟨(R u85 Z1186 85),Z5606,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z7361 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R Z3103 u108 108)⟩,⟨⟨Z699,(R (R (R Z4758 u8 8) u36 36) u72 72),Z699,Z699⟩,⟨(R u27 Z1402 27),(R (R Z6312 u34 34) u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,Z7673,Z2378,Z2378⟩,(R u56 Z3272 56)⟩,⟨⟨(R Z827 u72 72),(R (R Z4876 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1547,(R (R Z6819 u34 34) u98 98),Z1547,Z1547⟩,(R Z2592 u98 98),Z3475⟩⟩,⟨⟨⟨Z176,Z3883,Z176,Z176⟩,⟨(R u85 Z1081 85),Z5191,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R u101 Z1890 101),(R Z7036 u119 119),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4512,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1232,Z5751,Z1232,Z1232⟩,⟨(R u44 Z2226 44),(R (R Z7434 u34 34) u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3168⟩,⟨⟨Z726,(R (R Z4783 u8 8) u72 72),Z726,Z726⟩,⟨Z1470,(R (R Z6549 u34 34) u98 98),Z1470,Z1470⟩,⟨Z2415,(R (R Z7737 u34 34) u98 98),Z2415,Z2415⟩,Z3296⟩,⟨⟨Z908,Z4913,Z908,Z908⟩,⟨(R u91 Z1585 91),(R Z6872 u119 119),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u56 Z2654 56),Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3666,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z941 27),Z5009,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1644,Z6931,Z1644,Z1644⟩,(R u37 Z2703 37)⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4052,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u85 Z1124 85),Z5403,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1972 37),(R (R Z7136 u34 34) u98 98),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z2953 57)⟩,⟨⟨Z656,Z4688,Z656,Z656⟩,⟨Z1355,Z5851,Z1355,Z1355⟩,⟨(R u101 Z2310 101),(R (R Z7502 u34 34) u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3200⟩,⟨⟨Z772,(R (R Z4817 u8 8) u72 72),Z772,Z772⟩,⟨Z1511,(R Z6696 u119 119),Z1511,Z1511⟩,⟨(R u44 Z2454 44),Z7791,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1005,Z5041,Z1005,Z1005⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6977,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R Z2801 u120 120)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4184,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1140,Z5473,Z1140,Z1140⟩,⟨(R (R u104 (R Z2063 u72 72) 104) u120 120),Z7339,(R (R u104 (R Z2063 u72 72) 104) u120 120),(R (R u104 (R Z2063 u72 72) 104) u120 120)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z680,(R (R Z4743 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1390 91),(R (R Z6063 u34 34) u98 98),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2354 u38 38),Z7554,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R Z3259 u119 119)⟩,⟨⟨Z804,(R (R (R Z4860 u8 8) u36 36) u72 72),Z804,Z804⟩,⟨Z1535,Z6775,Z1535,Z1535⟩,Z2541,Z3415⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1033,Z5136,Z1033,Z1033⟩,⟨Z1817,Z7008,Z1817,Z1817⟩,(R u56 Z2868 56)⟩,⟨⟨(R u91 Z544 91),Z4368,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1203,(R Z5669 u36 36),Z1203,Z1203⟩,⟨(R (R Z2168 u74 74) u98 98),(R Z7390 u119 119),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z3118 57)⟩,⟨⟨Z706,(R (R Z4762 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1422 91),(R (R Z6362 u34 34) u98 98),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z7678,Z2382,Z2382⟩,Z3276⟩,⟨⟨(R u65 Z859 65),(R (R Z4887 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1551,Z6835,Z1551,Z1551⟩,Z2616,Z3495⟩⟩,⟨⟨⟨Z183,(R (R Z3984 u8 8) u72 72),Z183,Z183⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5277,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z1895 101),(R (R Z7072 u34 34) u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z612 u74 74),Z4528,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1250 u72 72) u120 120),(R Z5760 u36 36),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u44 Z2233 44),(R (R Z7444 u34 34) u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3175⟩,⟨⟨Z734,(R (R Z4793 u8 8) u72 72),Z734,Z734⟩,⟨(R u85 Z1482 85),(R (R Z6553 u34 34) u98 98),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2429,(R (R Z7754 u34 34) u98 98),Z2429,Z2429⟩,Z3303⟩,⟨⟨Z913,Z4921,Z913,Z913⟩,⟨(R u91 Z1592 91),Z6877,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u56 Z2665 56),Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3727,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z967 91),(R Z5015 u36 36),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1648,Z6942,Z1648,Z1648⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z300,Z4088,Z300,Z300⟩,⟨(R u85 Z1128 85),Z5417,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z7162,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,(R u121 Z2976 121)⟩,⟨⟨(R Z668 u69 69),Z4708,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1377 27),Z5956,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z7509,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3204⟩,⟨⟨Z776,(R (R Z4840 u8 8) u72 72),Z776,Z776⟩,⟨Z1515,(R (R Z6721 u34 34) u98 98),Z1515,Z1515⟩,⟨(R u104 Z2470 104),Z7837,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3787,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1016,Z5055,Z1016,Z1016⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6983,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2805 u120 120)⟩,⟨⟨(R u10 Z471 10),Z4288,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1158,Z5485,Z1158,Z1158⟩,⟨(R u121 Z2102 121),Z7349,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3074⟩,⟨⟨(R u10 Z684 10),(R (R Z4749 u8 8) u72 72),(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1394,Z6088,Z1394,Z1394⟩,⟨Z2359,(R (R Z7643 u34 34) u98 98),Z2359,Z2359⟩,Z3264⟩,⟨⟨Z810,(R (R (R Z4866 u8 8) u36 36) u72 72),Z810,Z810⟩,⟨Z1539,Z6784,Z1539,Z1539⟩,Z2574,Z3443⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1037,(R Z5148 u36 36),Z1037,Z1037⟩,⟨(R u104 Z1863 104),Z7026,(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u56 Z2877 56)⟩,⟨⟨(R u91 Z554 91),Z4448,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u56 Z1210 56),(R Z5714 u36 36),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2207,Z7405,Z2207,Z2207⟩,(R u121 Z3138 121)⟩,⟨⟨Z713,(R (R Z4767 u8 8) u72 72),Z713,Z713⟩,⟨(R u91 Z1426 91),(R (R Z6455 u34 34) u98 98),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2401,(R (R Z7692 u34 34) u98 98),Z2401,Z2401⟩,Z3280⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4901 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1558 27),(R (R Z6843 u34 34) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2644,Z3546⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4000 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1106,Z5367,Z1106,Z1106⟩,⟨(R u101 Z1901 101),Z7083,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2941 121)⟩,⟨⟨(R Z616 u108 108),Z4548,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5774 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2242 44),(R (R Z7450 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3181⟩,⟨⟨Z754,(R (R Z4798 u8 8) u72 72),Z754,Z754⟩,⟨Z1496,(R (R Z6558 u34 34) u98 98),Z1496,Z1496⟩,⟨Z2433,(R (R Z7758 u34 34) u98 98),Z2433,Z2433⟩,(R Z3312 u120 120)⟩,⟨⟨Z922,Z4945,Z922,Z922⟩,⟨Z1606,Z6887,Z1606,Z1606⟩,Z2682,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z929,Z4963,Z929,Z929⟩,⟨Z1626,Z6897,Z1626,Z1626⟩,Z2693⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4020 u8 8) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1111,Z5382,Z1111,Z1111⟩,⟨(R u101 Z1939 101),Z7124,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2946⟩,⟨⟨Z640,Z4616,Z640,Z640⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5788 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,Z7475,Z2276,Z2276⟩,Z3193⟩,⟨⟨Z760,(R (R Z4806 u8 8) u72 72),Z760,Z760⟩,⟨Z1504,(R (R Z6568 u34 34) u98 98),Z1504,Z1504⟩,⟨Z2439,(R (R Z7763 u34 34) u98 98),Z2439,Z2439⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z980 91),Z5026,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,Z6953,Z1653,Z1653⟩,(R u56 Z2768 56)⟩,⟨⟨Z343,Z4132,Z343,Z343⟩,⟨Z1133,Z5441,Z1133,Z1133⟩,⟨(R u104 Z2042 104),Z7301,(R u104 Z2042 104),(R u104 Z2042 104)⟩,(R u121 Z2981 121)⟩,⟨⟨Z673,(R (R Z4735 u8 8) u72 72),Z673,Z673⟩,⟨(R u91 Z1382 91),(R (R Z5991 u34 34) u98 98),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,(R (R Z7525 u34 34) u98 98),Z2341,Z2341⟩,Z3210⟩,⟨⟨Z796,(R (R Z4850 u8 8) u72 72),Z796,Z796⟩,⟨Z1528,(R Z6729 u119 119),Z1528,Z1528⟩,⟨(R u104 Z2481 104),(R Z7846 u119 119),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1026,Z5093,Z1026,Z1026⟩,⟨Z1799,(R (R Z6996 u34 34) u98 98),Z1799,Z1799⟩,Z2824⟩,⟨⟨(R u10 Z481 10),Z4312,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨(R u85 Z1177 85),Z5587,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u44 Z2118 44),(R (R Z7358 u34 34) u98 98),(R u44 Z2118 44),(R u44 Z2118 44)⟩,Z3100⟩,⟨⟨(R u10 Z689 10),(R (R Z4755 u8 8) u72 72),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1399 27),(R (R Z6309 u34 34) u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,(R (R (R Z7650 u34 34) u98 98) u119 119),Z2371,Z2371⟩,(R u56 Z3269 56)⟩,⟨⟨Z822,(R (R Z4873 u8 8) u72 72),Z822,Z822⟩,⟨Z1544,Z6795,Z1544,Z1544⟩,(R Z2588 u98 98),Z3470⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3879,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u85 Z1070 85),Z5176,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1885 37),Z7033,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u57 Z2929 57)⟩,⟨⟨Z565,Z4472,Z565,Z565⟩,⟨(R Z1222 u8 8),Z5737,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2221 u108 108),Z7428,(R Z2221 u108 108),(R Z2221 u108 108)⟩,Z3155⟩,⟨⟨(R Z722 u74 74),(R (R Z4779 u8 8) u72 72),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1447,(R (R Z6534 u34 34) u98 98),Z1447,Z1447⟩,⟨Z2409,(R Z7721 u119 119),Z2409,Z2409⟩,Z3291⟩,⟨⟨Z901,Z4908,Z901,Z901⟩,⟨(R u27 Z1571 27),Z6852,(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2649,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,Z4993,Z933,Z933⟩,⟨Z1641,(R (R Z6922 u34 34) u98 98),Z1641,Z1641⟩,(R Z2698 u120 120)⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4040 u8 8) u72 72),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1115,Z5394,Z1115,Z1115⟩,⟨(R u37 Z1969 37),(R (R Z7133 u34 34) u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2950 57)⟩,⟨⟨Z647,Z4672,Z647,Z647⟩,⟨Z1344,Z5816,Z1344,Z1344⟩,⟨(R u37 Z2296 37),Z7483,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3197⟩,⟨⟨Z768,(R (R Z4812 u8 8) u72 72),Z768,Z768⟩,⟨Z1508,Z6661,Z1508,Z1508⟩,⟨(R u44 Z2447 44),(R (R Z7767 u34 34) u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3351⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3753,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z995,Z5033,Z995,Z995⟩,⟨Z1657,(R (R Z6972 u34 34) u98 98),Z1657,Z1657⟩,Z2796⟩,⟨⟨(R Z352 u69 69),Z4168,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1137,Z5462,Z1137,Z1137⟩,⟨(R (R u104 (R Z2060 u72 72) 104) u120 120),Z7315,(R (R u104 (R Z2060 u72 72) 104) u120 120),(R (R u104 (R Z2060 u72 72) 104) u120 120)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u10 Z677 10),(R (R Z4740 u8 8) u72 72),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1387 91),Z6056,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),(R (R (R Z7529 u34 34) u98 98) u119 119),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3240⟩,⟨⟨(R Z801 u8 8),(R (R Z4857 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1532,Z6768,Z1532,Z1532⟩,(R u121 Z2525 121),Z3390⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1030,Z5116,Z1030,Z1030⟩,⟨Z1813,(R (R Z7000 u34 34) u98 98),Z1813,Z1813⟩,(R u56 Z2863 56)⟩,⟨⟨(R u10 Z485 10),Z4348,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R u85 Z1188 85),Z5619,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z7385,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,Z3105⟩,⟨⟨Z700,(R (R Z4759 u8 8) u72 72),Z700,Z700⟩,⟨(R u27 Z1403 27),Z6338,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,Z7674,Z2379,Z2379⟩,(R u56 Z3273 56)⟩,⟨⟨(R Z828 u72 72),(R (R Z4880 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1548,Z6825,Z1548,Z1548⟩,(R Z2593 u98 98),Z3489⟩⟩,⟨⟨⟨Z177,Z3884,Z177,Z177⟩,⟨(R u85 Z1083 85),Z5192,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 Z1891 101),(R (R Z7058 u34 34) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u44 Z583 44),(R Z4516 u36 36),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1238,(R Z5754 u36 36),Z1238,Z1238⟩,⟨(R u44 Z2227 44),Z7438,(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3172⟩,⟨⟨Z728,(R (R Z4788 u8 8) u72 72),Z728,Z728⟩,⟨(R Z1473 u21 21),(R (R Z6550 u34 34) u98 98),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2417,(R (R Z7738 u34 34) u98 98),Z2417,Z2417⟩,Z3297⟩,⟨⟨Z909,Z4914,Z909,Z909⟩,⟨(R u91 Z1586 91),Z6874,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u56 Z2658 56),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3670,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z945 27),Z5011,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1645,Z6935,Z1645,Z1645⟩,(R u101 Z2732 101)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4060,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u85 Z1125 85),Z5405,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1973 37),Z7142,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2973 121)⟩,⟨⟨Z657,Z4692,Z657,Z657⟩,⟨(R Z1356 u74 74),Z5854,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u101 Z2311 101),Z7503,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3201⟩,⟨⟨Z773,(R (R Z4819 u8 8) u72 72),Z773,Z773⟩,⟨Z1512,Z6713,Z1512,Z1512⟩,⟨(R u104 Z2463 104),Z7793,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3357⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3776,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1008,Z5042,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6978,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2802 u120 120)⟩,⟨⟨(R u65 Z443 65),Z4264,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1141,Z5474,Z1141,Z1141⟩,⟨(R u121 Z2093 121),Z7340,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z681,(R (R Z4744 u8 8) u72 72),Z681,Z681⟩,⟨(R u91 Z1391 91),(R (R Z6064 u34 34) u98 98),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2355 u38 38),Z7558,(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3260⟩,⟨⟨Z806,(R (R (R Z4861 u8 8) u36 36) u72 72),Z806,Z806⟩,⟨Z1536,Z6776,Z1536,Z1536⟩,Z2554,Z3417⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3862,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1034,Z5141,Z1034,Z1034⟩,⟨(R u104 Z1850 104),Z7023,(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u56 Z2870 56)⟩,⟨⟨(R u91 Z546 91),Z4428,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u56 Z1205 56),(R Z5671 u36 36),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z7392,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z3132 121)⟩,⟨⟨Z707,(R (R Z4763 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1423 91),(R (R Z6364 u34 34) u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2388,Z7682,Z2388,Z2388⟩,Z3277⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4888 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1552,(R Z6837 u119 119),Z1552,Z1552⟩,Z2623,Z3508⟩⟩,⟨⟨⟨Z187,(R (R Z3988 u8 8) u72 72),Z187,Z187⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5282,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1896 101),Z7073,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z4532,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5761 u36 36),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u44 Z2235 44),(R (R Z7447 u34 34) u98 98),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3178⟩,⟨⟨Z739,(R (R Z4794 u8 8) u72 72),Z739,Z739⟩,⟨Z1483,(R (R Z6554 u34 34) u98 98),Z1483,Z1483⟩,⟨Z2430,(R (R Z7755 u34 34) u98 98),Z2430,Z2430⟩,Z3306⟩,⟨⟨Z918,Z4922,Z918,Z918⟩,⟨(R u91 Z1596 91),Z6878,(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2676,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3729,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z971 91),(R Z5018 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1649,Z6947,Z1649,Z1649⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z322 u8 8),Z4092,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1129 85),Z5431,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z7164,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,(R u121 Z2977 121)⟩,⟨⟨(R Z669 u69 69),Z4724,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1378 91),Z5966,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),(R (R Z7512 u34 34) u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3205⟩,⟨⟨Z777,(R (R Z4842 u8 8) u72 72),Z777,Z777⟩,⟨Z1517,Z6722,Z1517,Z1517⟩,⟨Z2471,(R Z7838 u119 119),Z2471,Z2471⟩,Z3375⟩⟩,⟨⟨⟨Z88,Z3814,Z88,Z88⟩,⟨Z1018,Z5056,Z1018,Z1018⟩,⟨(R Z1786 u36 36),Z6986,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u56 Z2808 56)⟩,⟨⟨(R u10 Z472 10),Z4292,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1167,Z5491,Z1167,Z1167⟩,⟨(R u121 Z2106 121),(R Z7351 u119 119),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3089⟩,⟨⟨Z685,(R (R Z4750 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1395 27),(R (R Z6254 u34 34) u98 98),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2361,(R (R Z7646 u34 34) u98 98),Z2361,Z2361⟩,Z3265⟩,⟨⟨Z813,(R (R Z4868 u8 8) u72 72),Z813,Z813⟩,⟨Z1540,Z6787,Z1540,Z1540⟩,Z2578,Z3445⟩⟩,⟨⟨⟨Z141,Z3873,Z141,Z141⟩,⟨Z1038,Z5157,Z1038,Z1038⟩,⟨(R (R Z1868 u98 98) u108 108),Z7027,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u56 (R Z2884 u40 40) 56)⟩,⟨⟨(R u91 Z555 91),Z4452,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1212,(R Z5716 u36 36),Z1212,Z1212⟩,⟨Z2214,Z7406,Z2214,Z2214⟩,(R u121 Z3142 121)⟩,⟨⟨Z717,(R (R Z4773 u8 8) u72 72),Z717,Z717⟩,⟨(R u91 Z1427 91),(R (R Z6456 u34 34) u98 98),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2403,(R (R Z7693 u34 34) u98 98),Z2403,Z2403⟩,(R u56 Z3281 56)⟩,⟨⟨Z883,(R (R Z4902 u8 8) u72 72),Z883,Z883⟩,⟨(R u27 Z1560 27),(R (R Z6844 u34 34) u98 98),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R Z2645 u119 119),Z3550⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4004 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1107,(R Z5375 u36 36),Z1107,Z1107⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z7085 u34 34) u98 98),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z4552,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5776 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 (R Z2244 u36 36) 44),(R (R (R Z7451 u34 34) u98 98) u119 119),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3186⟩,⟨⟨Z755,(R (R Z4800 u8 8) u72 72),Z755,Z755⟩,⟨Z1500,(R (R Z6560 u34 34) u98 98),Z1500,Z1500⟩,⟨Z2434,(R (R Z7759 u34 34) u98 98),Z2434,Z2434⟩,Z3313⟩,⟨⟨Z924,Z4946,Z924,Z924⟩,⟨Z1620,Z6889,Z1620,Z1620⟩,Z2683,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z930,Z4982,Z930,Z930⟩,⟨Z1628,Z6900,Z1628,Z1628⟩,(R Z2694 u120 120)⟩,⟨⟨Z247,(R (R Z4024 u8 8) u72 72),Z247,Z247⟩,⟨Z1112,Z5383,Z1112,Z1112⟩,⟨(R u101 Z1940 101),(R (R Z7128 u34 34) u98 98),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z642,Z4620,Z642,Z642⟩,⟨Z1307,Z5789,Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z7476,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3194⟩,⟨⟨Z761,(R (R Z4807 u8 8) u72 72),Z761,Z761⟩,⟨Z1505,(R Z6596 u119 119),Z1505,Z1505⟩,⟨(R u44 Z2441 44),(R (R (R Z7764 u34 34) u98 98) u119 119),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3331⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3749,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u91 Z982 91),Z5027,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1654,Z6954,Z1654,Z1654⟩,Z2771⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4140,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1134,Z5443,Z1134,Z1134⟩,⟨(R u104 Z2048 104),Z7308,(R u104 Z2048 104),(R u104 Z2048 104)⟩,(R u121 Z2982 121)⟩,⟨⟨Z674,(R (R Z4736 u8 8) u72 72),Z674,Z674⟩,⟨(R u91 Z1383 91),(R (R Z5992 u34 34) u98 98),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2342,(R (R Z7526 u34 34) u98 98),Z2342,Z2342⟩,Z3211⟩,⟨⟨(R Z798 u8 8),(R (R Z4851 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1529,Z6730,Z1529,Z1529⟩,⟨(R Z2484 u108 108),(R Z7848 u119 119),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1027,Z5095,Z1027,Z1027⟩,⟨Z1801,(R (R Z6997 u34 34) u98 98),Z1801,Z1801⟩,Z2832⟩,⟨⟨(R u10 Z482 10),Z4320,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨Z1180,Z5592,Z1180,Z1180⟩,⟨(R u44 Z2129 44),(R (R Z7359 u34 34) u98 98),(R u44 Z2129 44),(R u44 Z2129 44)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u10 Z690 10),(R (R Z4756 u8 8) u72 72),(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1400 27),(R (R Z6310 u34 34) u98 98),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,(R (R Z7651 u34 34) u98 98),Z2376,Z2376⟩,Z3270⟩,⟨⟨(R Z824 u72 72),(R (R Z4874 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1545,(R (R Z6796 u34 34) u98 98),Z1545,Z1545⟩,(R Z2590 u98 98),Z3471⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3880,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1072 85),Z5177,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7034 u119 119),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u10 Z576 10),(R Z4475 u36 36),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨Z1228,Z5744,Z1228,Z1228⟩,⟨Z2222,Z7429,Z2222,Z2222⟩,Z3158⟩,⟨⟨(R Z723 u74 74),(R (R Z4781 u8 8) u72 72),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R Z1468 u21 21),(R (R Z6546 u34 34) u98 98),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2412,(R (R Z7735 u34 34) u98 98),Z2412,Z2412⟩,Z3293⟩,⟨⟨Z904,Z4910,Z904,Z904⟩,⟨(R u91 Z1580 91),Z6853,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2651,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3663,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z934,(R Z5002 u36 36),Z934,Z934⟩,⟨Z1642,Z6926,Z1642,Z1642⟩,(R Z2699 u120 120)⟩,⟨⟨(R Z272 u38 38),(R (R Z4044 u8 8) u72 72),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1122 85),Z5400,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1970 37),(R (R Z7134 u34 34) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2951 57)⟩,⟨⟨Z648,Z4676,Z648,Z648⟩,⟨Z1348,Z5820,Z1348,Z1348⟩,⟨(R u101 Z2304 101),Z7485,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3198⟩,⟨⟨Z770,(R (R Z4815 u8 8) u72 72),Z770,Z770⟩,⟨Z1509,Z6663,Z1509,Z1509⟩,⟨(R u44 Z2448 44),(R (R (R Z7768 u34 34) u98 98) u119 119),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1001,Z5035,Z1001,Z1001⟩,⟨Z1658,Z6973,Z1658,Z1658⟩,Z2797⟩,⟨⟨Z406,Z4172,Z406,Z406⟩,⟨Z1138,Z5463,Z1138,Z1138⟩,⟨(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R Z7333 u34 34) u98 98),(R (R u104 (R Z2061 u72 72) 104) u120 120),(R (R u104 (R Z2061 u72 72) 104) u120 120)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u10 Z678 10),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1388 91),(R (R Z6061 u34 34) u98 98),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2351 u38 38),(R (R Z7530 u34 34) u98 98),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3247⟩,⟨⟨(R Z802 u8 8),(R (R Z4858 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1533,(R (R Z6769 u34 34) u98 98),Z1533,Z1533⟩,(R u121 Z2529 121),Z3412⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1031,Z5119,Z1031,Z1031⟩,⟨Z1814,Z7004,Z1814,Z1814⟩,(R u56 Z2864 56)⟩,⟨⟨(R u27 Z518 27),Z4360,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1199 u119 119),Z5631,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z7386 u119 119),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z701,(R (R Z4760 u8 8) u72 72),Z701,Z701⟩,⟨(R u27 Z1404 27),Z6340,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,Z7675,Z2380,Z2380⟩,Z3274⟩,⟨⟨(R Z829 u72 72),(R (R Z4882 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1549,Z6826,Z1549,Z1549⟩,Z2594,Z3491⟩⟩,⟨⟨⟨Z181,(R (R Z3976 u8 8) u72 72),Z181,Z181⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5199,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1892 101),Z7064,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z596,Z4520,Z596,Z596⟩,⟨(R Z1248 u72 72),(R Z5755 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u44 Z2229 44),Z7440,(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3173⟩,⟨⟨Z729,(R (R Z4790 u8 8) u72 72),Z729,Z729⟩,⟨(R u85 Z1475 85),(R (R Z6551 u34 34) u98 98),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2418,(R (R (R Z7739 u34 34) u98 98) u119 119),Z2418,Z2418⟩,Z3300⟩,⟨⟨Z910,Z4918,Z910,Z910⟩,⟨(R u91 Z1590 91),Z6875,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u56 Z2660 56),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3725,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u27 Z954 27),(R Z5013 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1646,(R (R Z6936 u34 34) u98 98),Z1646,Z1646⟩,(R u101 Z2734 101)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4080,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u85 Z1126 85),Z5409,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1974 37),Z7160,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2974 121)⟩,⟨⟨(R Z665 u69 69),Z4700,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1357 u74 74),Z5872,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u101 Z2313 101),Z7506,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3202⟩,⟨⟨Z774,(R (R Z4829 u8 8) u72 72),Z774,Z774⟩,⟨Z1513,Z6716,Z1513,Z1513⟩,⟨Z2465,Z7833,Z2465,Z2465⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1011,Z5044,Z1011,Z1011⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6979,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2803 u120 120)⟩,⟨⟨(R u65 Z450 65),Z4272,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1147,Z5478,Z1147,Z1147⟩,⟨(R u121 Z2096 121),(R (R Z7343 u34 34) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u10 Z682 10),(R (R Z4745 u8 8) u72 72),(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1392 91),Z6082,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,(R (R Z7633 u34 34) u98 98),Z2356,Z2356⟩,(R Z3262 u119 119)⟩,⟨⟨Z807,(R (R (R Z4863 u8 8) u36 36) u72 72),Z807,Z807⟩,⟨Z1537,Z6781,Z1537,Z1537⟩,Z2563,Z3420⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1035,Z5145,Z1035,Z1035⟩,⟨(R u104 Z1851 104),Z7024,(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u56 Z2872 56)⟩,⟨⟨(R u91 Z548 91),Z4436,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1206,Z5677,Z1206,Z1206⟩,⟨Z2170,Z7400,Z2170,Z2170⟩,(R u121 Z3136 121)⟩,⟨⟨Z711,(R (R Z4765 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1424 91),(R (R Z6453 u34 34) u98 98),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2389,(R (R Z7688 u34 34) u98 98),Z2389,Z2389⟩,(R u56 Z3278 56)⟩,⟨⟨(R u65 Z866 65),(R (R Z4891 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1553,(R (R Z6839 u34 34) u98 98),Z1553,Z1553⟩,(R Z2641 u119 119),Z3510⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z3992 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5292,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1898 101),Z7076,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u121 Z2939 121)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z4536,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z1252 u72 72) u120 120),(R Z5765 u36 36),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u44 Z2236 44),(R (R Z7448 u34 34) u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3179⟩,⟨⟨Z751,(R (R Z4796 u8 8) u72 72),Z751,Z751⟩,⟨(R u85 Z1487 85),(R (R Z6555 u34 34) u98 98),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2431,(R (R Z7756 u34 34) u98 98),Z2431,Z2431⟩,Z3309⟩,⟨⟨Z920,Z4943,Z920,Z920⟩,⟨(R u91 Z1597 91),(R Z6881 u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2677,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3742,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z973 91),Z5021,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1650,Z6948,Z1650,Z1650⟩,Z2753⟩,⟨⟨(R Z323 u8 8),Z4112,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u85 Z1130 85),Z5432,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 Z1995 101),Z7167,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R Z670 u69 69),Z4728,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1379 91),Z5968,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z7516,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3206⟩,⟨⟨Z780,(R (R Z4843 u8 8) u72 72),Z780,Z780⟩,⟨Z1518,Z6726,Z1518,Z1518⟩,⟨(R u104 Z2475 104),(R Z7840 u119 119),(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1021,Z5089,Z1021,Z1021⟩,⟨(R Z1787 u36 36),(R Z6990 u119 119),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u56 Z2811 56)⟩,⟨⟨(R u10 Z475 10),Z4296,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1168,Z5492,Z1168,Z1168⟩,⟨(R u121 Z2109 121),(R (R Z7353 u34 34) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z3093⟩,⟨⟨Z686,(R (R Z4751 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1396 27),(R (R Z6256 u34 34) u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2367,(R (R Z7647 u34 34) u98 98),Z2367,Z2367⟩,(R u56 Z3266 56)⟩,⟨⟨Z815,(R (R Z4869 u8 8) u72 72),Z815,Z815⟩,⟨Z1541,Z6789,Z1541,Z1541⟩,Z2580,Z3446⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3874,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1040,Z5158,Z1040,Z1040⟩,⟨(R u37 Z1879 37),Z7028,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u56 (R Z2885 u40 40) 56)⟩,⟨⟨(R u91 Z557 91),Z4460,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1214 56),Z5723,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2217 u108 108),Z7410,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z719 u74 74),(R (R Z4776 u8 8) u72 72),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u91 Z1428 91),(R Z6488 u119 119),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2404,(R (R Z7694 u34 34) u98 98),Z2404,Z2404⟩,(R u56 Z3282 56)⟩,⟨⟨Z894,(R (R Z4903 u8 8) u72 72),Z894,Z894⟩,⟨(R u27 Z1565 27),(R (R Z6845 u34 34) u98 98),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R Z2646 u119 119),Z3564⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4008 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1108,(R Z5376 u36 36),Z1108,Z1108⟩,⟨(R u104 (R u101 Z1933 101) 104),(R (R Z7108 u34 34) u98 98),(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,(R u121 Z2943 121)⟩,⟨⟨Z618,(R Z4564 u36 36),Z618,Z618⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5780 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z7452 u34 34) u98 98),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3187⟩,⟨⟨Z757,(R (R Z4802 u8 8) u72 72),Z757,Z757⟩,⟨Z1501,(R (R (R Z6562 u34 34) u98 98) u119 119),Z1501,Z1501⟩,⟨Z2435,(R (R Z7760 u34 34) u98 98),Z2435,Z2435⟩,(R Z3314 u120 120)⟩,⟨⟨Z925,Z4957,Z925,Z925⟩,⟨Z1621,(R (R Z6891 u34 34) u98 98),Z1621,Z1621⟩,Z2687,Z3620⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28720 ok28720)
