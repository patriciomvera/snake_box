import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s12367 : Store4 := (node (node (node (node (node (lf 57349) (lf 103916399599773) (lf 141304224653501) (lf 130852622024736)) (node (lf 10182981046451145162756) (lf 14295916691) (lf 3195173) (lf 8781587015776552484896)) (node (lf 10625756967207516225560) (lf 6510321697) (lf 7822176175558769311768) (lf 10625756967207516225560)) (node (lf 130854635823246) (lf 16913375460) (lf 806222407751811080) (lf 130854635823246))) (node (node (lf 565253) (lf 141300197744829) (lf 9408965512754617893054) (lf 108864268189756)) (node (lf 3825410057) (lf 5839052823) (lf 3522871) (lf 3825410057)) (node (lf 55528088969251) (lf 1013431976714698912) (lf 7896161313535881281566) (lf 55528088969251)) (node (lf 93091568025198314593337380) (lf 1056877) (lf 15973376110) (lf 93091568025198314593337380))) (node (node (lf 1188963496369373188) (lf 125358554259588) (lf 1157564759124213952) (lf 122059079008326)) (node (lf 6241361947) (lf 1549304248956256280) (lf 3178833) (lf 6241361947)) (node (lf 2751766537) (lf 134705812644037) (lf 8265096203806836424750) (lf 2751766537)) (node (lf 2023615) (lf 16712114357) (lf 127552476479496) (lf 2023615))) (node (node (lf 14026924169) (lf 876635) (lf 3326223) (lf 129757271130206)) (node (lf 34636696870927) (lf 1826911) (lf 3408231) (lf 34636696870927)) (node (lf 4094009387) (lf 1908841) (lf 9298167925027583557696) (lf 4094009387)) (node (lf 9150449853405299277976) (lf 141303956185273) (lf 87971265249306) (lf 9150449853405299277976)))) (node (node (node (lf 286739) (lf 4362592287) (lf 139104127525053) (lf 120957285662756)) (node (lf 10182981059645553180676) (lf 6241820741) (lf 3162411) (lf 8781650087062056714310)) (node (lf 10805813401) (lf 8657838161) (lf 7896071238244798824472) (lf 10805813401)) (node (lf 368681) (lf 138554371768492) (lf 2023466) (lf 368681))) (node (node (lf 13221798021) (lf 1153027620231119008) (lf 8658083905) (lf 127555966140476)) (node (lf 101715631349897) (lf 1108007568553853078) (lf 3178821) (lf 101715631349897)) (node (lf 88255274414894044026257412) (lf 15504023779) (lf 900815594260381736) (lf 88255274414894044026257412)) (node (lf 1098981675520925874) (lf 1056849) (lf 936836688792412192) (lf 1098981675520925874))) (node (node (lf 13490135177) (lf 1035945575462789254) (lf 3318163) (lf 140750776959046)) (node (lf 6241624093) (lf 6376087579) (lf 3211609) (lf 6241624093)) (node (lf 92919941079177) (lf 130307497435301) (lf 7896071256936496496698) (lf 92919941079177)) (node (lf 4362543157) (lf 16443547829) (lf 87970459942926) (lf 4362543157))) (node (node (lf 114359947870344) (lf 1958097) (lf 3326229) (lf 130857453863016)) (node (lf 88521357615255) (lf 1144037465621446814) (lf 3285391) (lf 88521357615255)) (node (lf 130304812884133) (lf 128108608659657) (lf 1035945575461994582) (lf 130304812884133)) (node (lf 105016045559963) (lf 17114833147) (lf 127553684439066) (lf 105016045559963)))) (node (node (node (lf 1335429) (lf 12819325087) (lf 141304358985951) (lf 13153894442)) (node (lf 10671546515) (lf 121510330785989) (lf 3309867) (lf 8560289163674697580624)) (node (lf 8265006124671624773784) (lf 141302345490653) (lf 9150539907251877609496) (lf 8265006124671624773784)) (node (lf 1482931) (lf 7449976937) (lf 13960110160) (lf 1482931))) (node (node (lf 2617368583) (lf 1613893) (lf 8658034785) (lf 120959433146436)) (node (lf 85232590957989897410068490) (lf 8120967255) (lf 3293509) (lf 85232590957989897410068490)) (node (lf 8412490009117514285188) (lf 57731139018789) (lf 1035937876733116456) (lf 8412490009117514285188)) (node (lf 1564857) (lf 1859795) (lf 87970057289736) (lf 1564857))) (node (node (lf 221195) (lf 128106595147913) (lf 3211529) (lf 129756331606096)) (node (lf 121508719763613) (lf 68725718556701) (lf 3244381) (lf 121508719763613)) (node (lf 128104447385737) (lf 61029942616135) (lf 8486457142587358347328) (lf 128104447385737)) (node (lf 12953526453) (lf 974935) (lf 108861181181966) (lf 12953526453))) (node (node (lf 1204243) (lf 1630351) (lf 3293467) (lf 140753461313646)) (node (lf 8191210140627843104918) (lf 70925010329693) (lf 3449251) (lf 8191210140627843104918)) (node (lf 7449468971) (lf 1117020816129425576) (lf 9150548947436481200212) (lf 7449468971)) (node (lf 1126004372998078618) (lf 2072701) (lf 103364830920736) (lf 1126004372998078618)))) (node (node (node (lf 73733) (lf 4362575905) (lf 140204578824415) (lf 14898937898)) (node (lf 14429642887) (lf 134154714497220) (lf 3522869) (lf 9445777915210640457808)) (node (lf 2886000675) (lf 141302345474257) (lf 8264898035527627112476) (lf 2886000675)) (node (lf 1482805) (lf 8657952849) (lf 15570722920) (lf 1482805))) (node (node (lf 11208302727) (lf 125908377215173) (lf 141304358969569) (lf 130855037943876)) (node (lf 102265185853586) (lf 6510256153) (lf 3260743) (lf 102265185853586)) (node (lf 15503532199) (lf 130307497681093) (lf 7084360466799689891884) (lf 15503532199)) (node (lf 1466535) (lf 7852564565) (lf 108860778528776) (lf 1466535))) (node (node (lf 1215997189164187654) (lf 128107132035209) (lf 3162383) (lf 127558113624156)) (node (lf 18144022454287) (lf 12839492374438441811996) (lf 3277151) (lf 18144022454287)) (node (lf 90068884478223274941366282) (lf 131407277777063) (lf 9298122889031309770816) (lf 90068884478223274941366282)) (node (lf 12953526425) (lf 2023639) (lf 127552879132686) (lf 12953526425))) (node (node (lf 14161240211) (lf 1712209) (lf 3211553) (lf 8560226083593100328986)) (node (lf 10625612834976808796184) (lf 6510338081) (lf 3539325) (lf 10625612834976808796184)) (node (lf 61026049810447) (lf 7315742763) (lf 9298276029010826690656) (lf 61026049810447)) (node (lf 68723839311925) (lf 139105067180253) (lf 120957017227296) (lf 68723839311925))))) (node (node (node (node (lf 155653) (lf 139101174472885) (lf 141304224522429) (lf 107763145932836)) (node (lf 10182981059645553180690) (lf 14430134419) (lf 3227941) (lf 8560226107782356140102)) (node (lf 10625756967207516209176) (lf 70925010313297) (lf 7895963151853741735960) (lf 10625756967207516209176)) (node (lf 385069) (lf 138554371768492) (lf 16577052686) (lf 385069))) (node (node (lf 4630814725) (lf 141300197728417) (lf 2105473) (lf 114361826410556)) (node (lf 204809) (lf 1108007568553951430) (lf 3350935) (lf 204809)) (node (lf 88253503491431971867082756) (lf 9445746397716005126304) (lf 9150539910550412492830) (lf 88253503491431971867082756)) (node (lf 103916265447589) (lf 893009) (lf 17181335680) (lf 103916265447589))) (node (node (lf 1188972292462395396) (lf 1630279) (lf 1157564758855778496) (lf 127556637229126)) (node (lf 4093911069) (lf 6376104027) (lf 3211601) (lf 4093911069)) (node (lf 7046766629) (lf 128108474179749) (lf 9298113871936450363438) (lf 7046766629)) (node (lf 1368215) (lf 16980549845) (lf 129751499767816) (lf 1368215))) (node (node (lf 14027071631) (lf 1486246157188874250) (lf 3195157) (lf 130856782774366)) (node (lf 52228882915343) (lf 53332690001951) (lf 3424615) (lf 52228882915343)) (node (lf 33538124898341) (lf 8121032807) (lf 9371954901322555981888) (lf 33538124898341)) (node (lf 1531963) (lf 1153058410315284712) (lf 107762474844186) (lf 1531963)))) (node (node (node (lf 548883) (lf 12953575611) (lf 9445872513900345000124) (lf 122056797306916)) (node (lf 2080579607) (lf 761941) (lf 3195179) (lf 8781695123058330501190)) (node (lf 12953329821) (lf 6510223393) (lf 8265006119719660945432) (lf 12953329821)) (node (lf 532521) (lf 1957999) (lf 12617932860) (lf 532521))) (node (node (lf 1105927) (lf 1153027620096901280) (lf 8658067577) (lf 130854501072956)) (node (lf 101165808427158) (lf 6510272597) (lf 3195205) (lf 101165808427158)) (node (lf 88255274414894044227608580) (lf 15504007331) (lf 7896071247040891846696) (lf 88255274414894044227608580)) (node (lf 1098981675319574692) (lf 2007267) (lf 936836691409895456) (lf 1098981675319574692))) (node (node (lf 13490266249) (lf 114912455614661) (lf 3547567) (lf 120960238452816)) (node (lf 103914654638235) (lf 1810525) (lf 3227993) (lf 103914654638235)) (node (lf 128104447402149) (lf 134705543946405) (lf 1008916280176803898) (lf 128104447402149)) (node (lf 3825639449) (lf 16443416757) (lf 90169483231246) (lf 3825639449))) (node (node (lf 13959807112) (lf 1712271) (lf 3162395) (lf 140753058660456)) (node (lf 105014166282395) (lf 1843297) (lf 3482023) (lf 105014166282395)) (node (lf 12617883812) (lf 128108608659625) (lf 1117010368754810966) (lf 12617883812)) (node (lf 138001394393243) (lf 16980598971) (lf 130852219371546) (lf 138001394393243)))) (node (node (node (lf 1335431) (lf 17114325179) (lf 141304358887647) (lf 13288128554)) (node (lf 14429642899) (lf 134705007206597) (lf 3326251) (lf 8781650092559614853200)) (node (lf 2617548835) (lf 123710025212065) (lf 8265105198911463276568) (lf 2617548835)) (node (lf 1532083) (lf 7449976913) (lf 16577593424) (lf 1532083))) (node (node (lf 4764852231) (lf 1459212463387459588) (lf 8658034753) (lf 122058944790596)) (node (lf 86871888846994) (lf 6510272537) (lf 3342661) (lf 86871888846994)) (node (lf 8412526037914533249156) (lf 107598678076773038304280644) (lf 1117002670025932840) (lf 8412526037914533249156)) (node (lf 1515687) (lf 9224480056518695862450) (lf 90169080578056) (lf 1515687))) (node (node (lf 352267) (lf 128107132035269) (lf 3227913) (lf 130855843250256)) (node (lf 103364831715482) (lf 12839366271999406669852) (lf 3277149) (lf 103364831715482)) (node (lf 828755251310133384) (lf 57731273252903) (lf 8265105220901695832128) (lf 828755251310133384)) (node (lf 12416622745) (lf 2040055) (lf 114358739402766) (lf 12416622745))) (node (node (lf 221203) (lf 1958111) (lf 3359007) (lf 7674584209669826576410)) (node (lf 8191210140627843072142) (lf 53332690051105) (lf 3187075) (lf 8191210140627843072142)) (node (lf 3154436111) (lf 1049465172316979368) (lf 9150593983432754987092) (lf 3154436111)) (node (lf 1548349) (lf 70926889361469) (lf 107762877497376) (lf 1548349)))) (node (node (node (lf 2483101701) (lf 70922862567457) (lf 140204578693311) (lf 15570108458)) (node (lf 1253401) (lf 134155184283844) (lf 3359031) (lf 9445804936808404729936)) (node (lf 15235063971) (lf 141302345474209) (lf 8264916049926136627228) (lf 15235063971)) (node (lf 33538930286629) (lf 1056879) (lf 15570231400) (lf 33538930286629))) (node (node (lf 13355786375) (lf 116561655931012) (lf 141304224751809) (lf 140750642741316)) (node (lf 1286173) (lf 8120868889) (lf 3342663) (lf 1286173)) (node (lf 15503515811) (lf 130307497681061) (lf 900825490267832366) (lf 15503515811)) (node (lf 1466519) (lf 16980582645) (lf 114358336749576) (lf 1466519))) (node (node (lf 1215997190170861578) (lf 1044949476249747652) (lf 3211535) (lf 129757136912476)) (node (lf 52229017165851) (lf 138553499295956) (lf 3318163) (lf 52229017165851)) (node (lf 90068884532267570048622602) (lf 9076870068535266394310) (lf 9371909865326282195008) (lf 90068884532267570048622602)) (node (lf 16711688377) (lf 8658034793) (lf 129751902421006) (lf 16711688377))) (node (node (lf 945853788618670227) (lf 22549364817) (lf 3244321) (lf 7674737335355692335136)) (node (lf 10625756950164884652056) (lf 70925010329633) (lf 3383707) (lf 10625756950164884652056)) (node (lf 104465350049934) (lf 7449960491) (lf 9372063005305799114848) (lf 104465350049934)) (node (lf 139101174472891) (lf 139105067180221) (lf 122056528871456) (lf 139101174472891))))) (node (node (node (node (lf 286725) (lf 139100905971869) (lf 139104664527069) (lf 108862657576996)) (node (lf 10182981059645284696068) (lf 117661972979858) (lf 3260709) (lf 8781587036667273412678)) (node (lf 10805829789) (lf 53332555735073) (lf 9150341748868272947224) (lf 10805829789)) (node (lf 385065) (lf 15906668716) (lf 12013830180) (lf 385065))) (node (node (lf 11074084997) (lf 869299194305118368) (lf 8658083961) (lf 120958896275516)) (node (lf 2214797321) (lf 1108007568553951382) (lf 3440961) (lf 2214797321)) (node (lf 88255274414894044227608610) (lf 1153045214564843680) (lf 9150548917749667250206) (lf 88255274414894044227608610)) (node (lf 134702591025317) (lf 1056873) (lf 1044933529370951694) (lf 134702591025317))) (node (node (lf 1188972293469052932) (lf 1468220762288046086) (lf 1157563659344150720) (lf 129755660517446)) (node (lf 6241394717) (lf 8255152219) (lf 3244369) (lf 6241394717)) (node (lf 57727112224777) (lf 134706081079493) (lf 9298167915131978907694) (lf 57727112224777)) (node (lf 2023591) (lf 16980549813) (lf 130851011411976) (lf 2023591))) (node (node (lf 14027071625) (lf 1712327) (lf 3227925) (lf 140752387571806)) (node (lf 86441664369572614550798358) (lf 12913153249393756520478) (lf 3457383) (lf 86441664369572614550798358)) (node (lf 59926403964965) (lf 7047274537) (lf 9372062987713613070400) (lf 59926403964965)) (node (lf 33539064422427) (lf 1153058410315284664) (lf 108861986488346) (lf 33539064422427)))) (node (node (node (lf 77978150488493595035746308) (lf 12953575583) (lf 2089087) (lf 127554355527716)) (node (lf 5838725143) (lf 696389) (lf 3244331) (lf 8191345275000580702288)) (node (lf 15100813465) (lf 8657838113) (lf 7896161310237346398232) (lf 15100813465)) (node (lf 434227) (lf 8523735143) (lf 13154803780) (lf 434227))) (node (node (lf 1006706695) (lf 565315) (lf 8658067553) (lf 108864805060676)) (node (lf 85232590831888008332066826) (lf 8120885333) (lf 3227973) (lf 85232590831888008332066826)) (node (lf 6641602578041397330052) (lf 126459139874978) (lf 963880282695057448) (lf 6641602578041397330052)) (node (lf 93696104730989123072213014) (lf 2007251) (lf 936857586157355078) (lf 93696104730989123072213014))) (node (node (lf 7379454317793297612932) (lf 128106595147973) (lf 3383707) (lf 122059750096976)) (node (lf 121506840682651) (lf 53332555767837) (lf 3277145) (lf 121506840682651)) (node (lf 101716168319113) (lf 9003074085041039229124) (lf 7896161332227578953792) (lf 101716168319113)) (node (lf 8120639541) (lf 991351) (lf 9529802766) (lf 8120639541))) (node (node (lf 13959954574) (lf 1827015) (lf 3195163) (lf 130857722298476)) (node (lf 122606352326811) (lf 6510338141) (lf 3252619) (lf 122606352326811)) (node (lf 15839232173) (lf 136904835915977) (lf 1117019164847833190) (lf 15839232173)) (node (lf 1126004373065261234) (lf 17114816699) (lf 90170691190816) (lf 1126004373065261234)))) (node (node (node (lf 1335443) (lf 17114325151) (lf 141304358887615) (lf 13959299114)) (node (lf 10671546503) (lf 120960574963908) (lf 3375413) (lf 9445732879214366670928)) (node (lf 2885984291) (lf 141302345490641) (lf 9150548914451132366872) (lf 2885984291)) (node (lf 1466531) (lf 909421) (lf 14899634270) (lf 1466531))) (node (node (lf 9597689991) (lf 1459221259480481796) (lf 8657838145) (lf 127556503011396)) (node (lf 102265185861787) (lf 8120885273) (lf 3162439) (lf 102265185861787)) (node (lf 8412526040113757855876) (lf 128108474425541) (lf 8486466136592473571368) (lf 8412526040113757855876)) (node (lf 1515671) (lf 8121131061) (lf 9127149576) (lf 1515671))) (node (node (lf 1171471) (lf 114912455598217) (lf 3260681) (lf 140751448047696)) (node (lf 120958896832669) (lf 12839492374438441861148) (lf 3342685) (lf 120958896832669)) (node (lf 1044936279962468516) (lf 108203214782563847118798886) (lf 8486466149786613104704) (lf 1044936279962468516)) (node (lf 16711622837) (lf 2089207) (lf 120955809267726) (lf 16711622837))) (node (node (lf 1812127763) (lf 1826959) (lf 3440927) (lf 7674737332057157451802)) (node (lf 1318945) (lf 6510338129) (lf 3219847) (lf 1318945)) (node (lf 4228243471) (lf 1117020815994978472) (lf 9150593984532266614870) (lf 4228243471)) (node (lf 33539064504365) (lf 114852675792889672658419772) (lf 108862389141536) (lf 33539064504365)))) (node (node (node (lf 4630585349) (lf 8657575969) (lf 9445881521099733975230) (lf 15838576682)) (node (lf 2214797321) (lf 1761367) (lf 3424567) (lf 9445732885811436437596)) (node (lf 1017911383462019235) (lf 141302345375905) (lf 7822284264148849655836) (lf 1017911383462019235)) (node (lf 3825639461) (lf 909393) (lf 16577790056) (lf 3825639461))) (node (node (lf 13355835527) (lf 125357748953220) (lf 141303956119745) (lf 114362497499206)) (node (lf 2214830107) (lf 8120967193) (lf 3162443) (lf 2214830107)) (node (lf 1384489) (lf 130307766132933) (lf 954873083842953262) (lf 1384489)) (node (lf 1564839) (lf 16712114405) (lf 120955406614536) (lf 1564839))) (node (node (lf 9961448981879698046982) (lf 936859236700815496) (lf 3244303) (lf 130856648556636)) (node (lf 52229017165839) (lf 138553499295900) (lf 3342687) (lf 52229017165839)) (node (lf 90068884532267569981440010) (lf 9076870068535266394278) (lf 8486511185782886891584) (lf 90068884532267569981440010)) (node (lf 16711622825) (lf 113643749955258445950943288) (lf 130851414065166) (lf 16711622825))) (node (node (lf 5704458259) (lf 15101206729) (lf 3277089) (lf 8191291205416773091360)) (node (lf 87046201075363972919820312) (lf 6510321745) (lf 7822122132363240767512) (lf 87046201075363972919820312)) (node (lf 130854635823270) (lf 1941613) (lf 12013600776) (lf 130854635823270)) (node (lf 103916399665309) (lf 141304224719085) (lf 127554087092256) (lf 103916399665309))))) (node (node (node (node (lf 155655) (lf 9298023808194401697948) (lf 139104664395965) (lf 114360215797796)) (node (lf 10182981059645553131524) (lf 1744981) (lf 3309861) (lf 8781641079862801956934)) (node (lf 106113677910173) (lf 70925010313249) (lf 6641602569237720039448) (lf 106113677910173)) (node (lf 532527) (lf 16913375404) (lf 1466410) (lf 532527))) (node (node (lf 13221568645) (lf 1153027620231151776) (lf 8658083937) (lf 122058407919676)) (node (lf 88520954929289) (lf 1108003719927611542) (lf 3547567) (lf 88520954929289)) (node (lf 88255274378863047984037892) (lf 6913040483) (lf 6641602578033813061672) (lf 88255274378863047984037892)) (node (lf 846777897163571364) (lf 860241) (lf 1062947927880466446) (lf 846777897163571364))) (node (node (lf 11342651529) (lf 1468229558381068294) (lf 3162371) (lf 130855172161606)) (node (lf 51131384602653) (lf 6241869851) (lf 3342673) (lf 51131384602653)) (node (lf 7046766601) (lf 134706081079461) (lf 7896071253637961613364) (lf 7046766601)) (node (lf 9076653869361316282518) (lf 16443547861) (lf 140746616209416) (lf 9076653869361316282518))) (node (node (lf 10738581640) (lf 1827025) (lf 3277077) (lf 129757942218856)) (node (lf 86441664369572614550765582) (lf 12913288357932669026334) (lf 3539303) (lf 86441664369572614550765582)) (node (lf 4094009381) (lf 8121032745) (lf 1008923977697722454) (lf 4094009381)) (node (lf 34638576050203) (lf 1121531563521933496) (lf 114359544709146) (lf 34638576050203)))) (node (node (node (lf 1204357) (lf 12819325103) (lf 141304358985967) (lf 130852890460196)) (node (lf 10671562903) (lf 6241820741) (lf 3260715) (lf 9445723872015111913552)) (node (lf 15101075617) (lf 123710025212113) (lf 8265096191712208519192) (lf 15101075617)) (node (lf 417827) (lf 139654017630382) (lf 13289021510) (lf 417827))) (node (node (lf 4764803079) (lf 581699) (lf 8658067521) (lf 114362363281476)) (node (lf 85232590957988797898440714) (lf 5839167513) (lf 3260741) (lf 85232590957988797898440714)) (node (lf 8412526040113757855906) (lf 1876069) (lf 1008916278968844328) (lf 8412526040113757855906)) (node (lf 1515699) (lf 2056403) (lf 78074452492296) (lf 1515699))) (node (node (lf 122891) (lf 110514274869385) (lf 3178761) (lf 127557308317776)) (node (lf 121508719730843) (lf 68725987057693) (lf 3178845) (lf 121508719730843)) (node (lf 128105521160357) (lf 1892455) (lf 8265096213702441074752) (lf 128105521160357)) (node (lf 4362543129) (lf 974951) (lf 107761669537806) (lf 4362543129))) (node (node (lf 13959954568) (lf 1958087) (lf 3277083) (lf 140753327095916)) (node (lf 122606218076303) (lf 53332690051153) (lf 3408249) (lf 122606218076303)) (node (lf 3154468879) (lf 136904835899561) (lf 8265105231896812109908) (lf 3154468879)) (node (lf 1126003273486450842) (lf 139654890217658) (lf 10737762336) (lf 1126003273486450842)))) (node (node (node (lf 89070240841860) (lf 1581121) (lf 141304358756543) (lf 14764703786)) (node (lf 14429708439) (lf 134155184283858) (lf 3391797) (lf 8781695128555888640080)) (node (lf 6644080675) (lf 141302345490593) (lf 9150593950447406153752) (lf 6644080675)) (node (lf 1466515) (lf 909417) (lf 15570108467) (lf 1466515))) (node (node (lf 10134560903) (lf 11953940565910645915652) (lf 141304359002361) (lf 129755526299716)) (node (lf 102265051635858) (lf 8120967253) (lf 3227975) (lf 102265051635858)) (node (lf 1368103) (lf 128108474425509) (lf 9150548923247225389096) (lf 1368103)) (node (lf 1564851) (lf 8389566517) (lf 107761266884616) (lf 1564851))) (node (node (lf 1215988393071165446) (lf 128106595131529) (lf 3326217) (lf 122060555403356)) (node (lf 1302559) (lf 12839492372788973043740) (lf 3162463) (lf 1302559)) (node (lf 90067113590792198824411146) (lf 131407277777123) (lf 9150548936441364922432) (lf 90067113590792198824411146)) (node (lf 12953526441) (lf 2023655) (lf 122055320911886) (lf 12953526441))) (node (node (lf 10403111059) (lf 1958031) (lf 3178785) (lf 8191291202118238208026)) (node (lf 35736342749209) (lf 8657838175) (lf 3416479) (lf 35736342749209)) (node (lf 7449468943) (lf 7449976939) (lf 9150621006130030886998) (lf 7449468943)) (node (lf 68723570860085) (lf 141304224768237) (lf 114359947362336) (lf 68723570860085)))) (node (node (node (lf 303109) (lf 96718788228421268288241696) (lf 9445881518900173848766) (lf 15972810794)) (node (lf 270361) (lf 6376054855) (lf 3473719) (lf 9445804950002544263272)) (node (lf 1351717) (lf 1153045214564942032) (lf 8265096193911231774748) (lf 1351717)) (node (lf 4094074917) (lf 893033) (lf 15839158380) (lf 4094074917))) (node (node (lf 1122313) (lf 1026937276696404100) (lf 1157564759124410560) (lf 120959567364166)) (node (lf 4093878299) (lf 1549291054145634328) (lf 3342667) (lf 4093878299)) (node (lf 7046766631) (lf 130307766132901) (lf 1008916279371497518) (lf 7046766631)) (node (lf 1564823) (lf 16712114389) (lf 122054918258696) (lf 1564823))) (node (node (lf 10805698697) (lf 1044949476249747592) (lf 3260687) (lf 127558247841886)) (node (lf 17044242358287) (lf 138553297895580) (lf 3391845) (lf 17044242358287)) (node (lf 3020251173) (lf 9076843046387410583718) (lf 9150593972437638709312) (lf 3020251173)) (node (lf 16711622809) (lf 141303956283625) (lf 140747018862606) (lf 16711622809))) (node (node (lf 10182836931263069306884) (lf 14430150867) (lf 3326241) (lf 8560226086891635212320)) (node (lf 10625756967207516225564) (lf 8657838173) (lf 6420223625954293252120) (lf 10625756967207516225564)) (node (lf 130853629116558) (lf 139104127590573) (lf 16577003528) (lf 130853629116558)) (node (lf 139100906021045) (lf 141304224653533) (lf 129753110380576) (lf 139100906021045))))))
set_option maxRecDepth 524288 in
private def p12367 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa2c359420d841a0b5a122c02f048913ae17e828904f613ac119472b82e2056a0eec32b03ba08fa10fc209043d10761f4841c85ab0b0c16a46cd80521b3236bc2ef0dad029618580190e46029209ac30b026a1c8e391827a8e53114c36546d38da6113a393c3d306e11c2e122870b05660202392c30504f51c8e22b84c68e430ffc16d46cd86921b32093c115024d1c7e24f84c48e3b007427644898912011238dc01d06ad1abe357812689ef006c27b471989b6049a362c2890d8a08341194717858e1b1238ac03300ad1be623086f88de7095c379405b82ee016a35ac0b70d6a02ca371c0210dc51c4e0048158848f073412344d580e61352388c02109ea1c3e25784b308ce115c04080070081135601084d48e0f01cc38347018066133425d846109310bce06e82f30e011c3619c834507651c2e15582448d8b0a243624097812e0aa214dc23305360afa26ac28d0dfa143411942a788d21352141c283054d1c2617986d689ef04d4017829f09ed1c1e06d8705859202b2009c01302651a5614586948e07037417c87018df203ec37fc47d08bd1bf614686948df701cc04046f981ba015a108c21103d91bde02a806c8deb05e402d46b58422064a0a2c1450d691aae0b786aa8dcf0f0437346f3867a1452378c0e300b51bbe18d82dc8ddb0054038812d03320212375c29f048913c61bd811509e11ba609e80428dcf07541f24131802a04c2372c34909a506a60ea81a88dc7116c1e283568dc3038c02b46df87fa0eca36ec3ff0701107e01483490481084e10983ed083d1b6e02a806a8db305bc356449b886e102a0d6c49b0359144e1e585128daf0b0c16946a781521a9a359c2c30d651b5611984b9896a12a21a5c2e5069612e21e1c3c308151b3e25a844e812b1b3c03980c1015902460488095002d1b4e35480568da30a6416f46cf88d613a2360c11502b11ace17682d289f70034227804289ef113c25a824489eb008427644f382b2124c25f432d805a1af208dc11b065913c60bc815889db0a2411944e9851e08da26fc2c709af01cc05744cd86a206821abc28d04650cde14f83dc865b0cdc1ab832c89470fb410981ec893305dc35643eb81c60af4003805687bb00cc12242bd80a21262158c2bd0561055e0298156864f0f3c1934355879e0d52119c22d04650576029815c82b7014c0ad43cd80a61aca11bc22d046d08d61168234848f0f341ee40b180a202c2057c051015d06861178246815b0144056405b809e016a0c6c18d03410176027805c80af013c02b4245845e09120c9c19307d5111e27884468927128c2494469894611a2230c4a308c1120627a8480899713dc26f447389f611ca25ec4e9099912de27684ca893f13b425b426389e6098a006c4f30019127627984d684c712f413141ad893e06b2223c49d03590036223800c8d5b013c3564515804e08f20efc3d303bd1366141851486bf0f5c1af442187a61b020f8c19303e107be0c981ee883f0f5421043e787a60f9a1f1c3d307c50dbe1ea841e80f7065c03d41a9832206a21adc3d706b504760ca811c85470f6415142a587b20a92154c3d905510cae1b7832a869713a426c434180520a4c1a58240866b0cd41a083b28d9b097c11e4039806e00e21a7c34f06e500e601c81c68d97006436544578946115a365c0a3008104d601780a4825f053c0e34011826a00440974471889211c2253c19f010d12860d684a7094111b627a846c8d9300940a8813489a700a411e420d89a613a425740f3841a1b2407940a5814a0102364c1b50449138e27884e28d8f032432546c586020b4a361c08108a2118e27a84628d6306fc112469d88fa040a34ac09f01011196276846488d711ac27984a8808b006402241ed832607b207cc0f908d613cc23b447f894611fa287c21901fd0fae1f581ec8913143c244468f83b2089216ac2f105a911f6274847c8d1b09e403742a787b20a9a237c4e908dd1786013804c8a2f065c0ca80168613131c13d42f785ee0c2417a82fd0d390c2617b868f05da1a5217bc2f706120bfc346451581260a9220ec3d50839144e0c881d303511446020845988b2143e279844e89df0c4c16e44bf897e098a275c3c509850f961e983e488a713b422944ab87a61ac20efc1df0d61023e04780aa89330b2407180ac8897116c1e2c4f50955080e225849883a3064410181d1078a06a20d5c1910355125e24b84ee89cb03042f0449b89d613921afc32906bd125e27b8496889b113424d81ac8303064c1ea83ed076505fe0bf81bd03011436257846789d2119a0d3c191034d0d760c983eb03dd0cae1e983bd0a1d07761e981dc84570f4c286413b87ae04ec195835c844f08ac0d8822689930ffc22282db03bb07741df83e6895b13b4256429b895613d42644295852a0eb414d450f83ba0f9a15bc2b70a22145415585168a1b077c1f342b78562144c156850e85630ac415b850c8d830ef41f1415980a6056235fc4f30911124627484d28893112424844db8962121e26d8486891713d424546bd82ee016235dc0590d431a8424546b980461ade0a086b5805e010a359c37b02e20562358c3bb07c901660278058896b13cc25a46af890213d422846ad80660162355c05300b11aa627984588d4f029c0e346a589e611aa351c46d0d4313d422d448389da120a193c32706a9) (q (ReplayFast.packedGroup 6 0x37402d412b895212b435484b5098a1c541ee82e304f5025e04b84d9017104961168262800b04ac00281248a2715742a882ab0aa913c6017853282cb0594278451181ba109227dc22f005e13ea264c01b0d6d0a0e013824f0076013210fc1cf043d02b60af80ac8127024c14143d387a61322279c09f058101760bc805c847f009c1a18151047e004428985e0849b113c365412181c60b2417a824c808712d43bc40418986130426283c508a61cfc11a804302420102266c02f06970bd41a54435828215ba218c01b0d5e0ae2214c6b908a2113c22983c5096a13141198245055609ea1d8c32d0ee2116a1d5c3b107560a5a1dac3b50999109e146828b0c61109617c874685e7031417943bf805e1afc1dac4bb08ae1b2a1a5c4f304f50cf617a827b0e3e0cda183c3ff0ddd0a8e35486bc8533057c1da424d853e0d2c1ee421f81ee087a11ec3490e9906ee0dd823d0abe10a42bd423d884e10d42b241bb886610c42128562837317f4062865880270094009804c836f0ffc1c34103860e040a0a9c3bf07c900ae0a9802b0b19065614c82da8323050c15141538e1e1e141ce85a0805700ac2cf403d8032028c288402b805600f407cc055032100f637983a70b3100ae01585a7007a160437985a4807b00fc0c8402b82a606540cb8017007a00ac28b857d0b1e1b2c13a844f01f216520d7c33d049a08f20c8c27900d5054e0a980270af9054e2cf80290b0a06dc01381b9035e054c0a081bb0b0a06440b5858b033e149a0ddc3a7075216642d184010d9106de0dc81b7035e06ec0af85768f1309e403647878de601ba3c2c2730b291b2619e83808d4305a419f86c886f31a841bc45a5874e16923abc03f00d104a600f81288b1313043ab4517806a145a2c3c47701f50f261e483b28887110c1194517804e145a238c47109ad01fe00f80c3033e01fa094c19f025115de2c48587038d0d9e29a83670aed121623384848f07076c1584781873219aa3bfc4d50bf91bb620486ec8efb100c37641d983b202aa0ffc011026207fa25cc4b909f10b561f982d4869f0cbc1a744b989720cda3bdc3f305b10e2620483888ef30aac1ee4777846a12b426287568eeb01e41d94443895e119c0444249807609221eac3d5071d07fe0ff80b687a70f4c1ea84428ee7117424f83368ddb033c16e420b801e1bb2057c1e5015d07ee06680b48223088c065811080fb082c0fd8192808301f40204103843a040a04ac2c701291dbe25484f88ebb028c0608080829b05343b786508e7307940e946eb858e0a3c06082d289e71c7c37543d987b20f5417443b582e20dec08a84f285470cc40af82a2829b0e8c0a687390cc20bd41da4739873a09cc336414d829a0e8c2e1414d80be0532387c75d0e7103e625a86be81b7036c07c87068df70a3437d44f5803a027427a828f018a1c3a393c09f0e4d1cbe27a828f018a1cbc2574771878a1c72131c05304c51dae18882da80fb01f4006414d829a1dac3b7c2770edb0e54329429b85f20a7c04f829a873f0e7c327476b829a19423b4c077002d0a6e010828d05351d9e01184ea829b0e8c36085fe829305340a481c68d830c2c3ae827a86f30de40b286c08ecb09bc3b1c39d0cd91d861d386668ebf0054096475d8986052e1e284f8825f052c097475b80ee02e2393c0c302051c26062828f0e1104c6007813085470454151426385860dec13144cd805e13320d1c1a300211c6e1eb872682471c6c09146fd8812034427744f9851a13e2151c023054515d600f8574812b008404a422b80421bf20e6c1cd045513a601084e889bf030426f44d987b213623acc0cd05b91d5e185827a8eab10243a5475385860b923a8c0d701711d3e12785148e9b095428a474b819e0b7a3a4c0ed019602ca395c00708f2118c040472982d60e1215bc07302ee0ada38dc48309191ace14486b289ab02f426a43b584f60ed42614707817a1c1a37dc0bd0df50f8e1df83e28e33094c269c34309a51afe01786ea8d47009c127823a892f12a425986a908ae01640c28042876b0f1438d42a38e3208d2130c02d0e521af2123c27f054508ae1158497048d08ae1da818c82b70ef411540af8d7e1a940ad815704c2002405744dd88060b720eac3c103aa0f9a230c409070d0f3621b84aa857b118426e405d81c60af4351805c815b04541e6407580ea022c05647298e5211720e9c37b0e55069e0e981a68e8f027c07d4145803605121adc32906b51d1603b80e901651d0e1a3833b07651d06013823e8df30cdc01986f909751cfe00e8232834300bc0d0430d843a0c3239ec33f07051cee03c82848e4710041c1456d86221c82186c30d020514ce3918040842302dc10880b2826700540994407804e090209ec13d00890d36204840706990a9615282b08a6315b429983630a611b4e01686d300851ce617a827a8a2300b4288805887d71a9435483ea8aeb050c0cf812a89b708d426d812a8ae700b401985b88ae3024c00b405d8066017227cc0210465091e1da82468407080c27c456d86ce0d942b644a780e6129a2b7c01b057300b402142b78de20ace35182bc85630adc15882b905660abc2b942b98ae20ae42ba42b185760ac415a856e807300e402647358e6a1c9239bc7310e6b130c1e284f48e6700cc0d0473185fa09ea397c49105b11cb606680b285af) (ReplayFast.packedGroup 6 0x13142298231005e00743748198839709cc305400d891600320e4c39d0cb906e630486b90b7906b62098320832f05a439e4157832e09e413b806c81c70acc37040b182de079416480e30de2116c236848b016200240ab41ab87ae0f52020c01b0081051622b81448333007401f8279098613041e284b5046a068412e834e832b006417e8194832f0e743004195814613c209cc2a3095102261df863c810704e41b5835e800702240018082815307e4054418d836a1ac20c0c33f092d02a61db80a904060fd2096c3e90776126a08cc1610e71041606883e28193027c06440fd84aa1082029c0530531039e010844281b7095c11f40d7818a1a52064c0210df5030605e80da816f059c2ba40a983920f02053c1ad06a902760cf84da812b0f2c0d54093874e195203dc14109f501d61d3839d0d3d01761678616808f179c060864a802b04340cb80a70152009c13682730a2a08ec00a809305260a0403d80cd01da07ec27783d905d20fb40c083cd066a1c3419480470a6219a41ca8666802b009c28a823b078e0a0414b400d815a186a003c32f067e0d241a385990c6a167400380150e86003432f805d0cb213a416184a9095e127424882950d660bb405d80c10bd21374059828501ae0a74172405d867e0d2419d800702d20d341c3400d867e001c00685e900ba19643768273061e0c4433487810c9d017619f834904ce12f2018c2950509003600681e3000e0cfc1a48635065e02741f585fd0dfa1962006c2e1000e07cc1a4833f0c6a0084116859b0b2e047c197861b00a601742f48073013a17f437e8659051e13a41f58095058e030425484af03ce083435284670102021c03a81cb076e063424a8473089a039c01881190019027619f834909aa18d202ec33f0c3616741978349068e001c00a863509ba02dc05c80cf01ae03bc32c84e909521aa40e982730cd100560b48635004216742cc83fb0c3601740648659051e13a425484af0d52119c24880fd0cbe0fbc2088419083619ac08285e9032a17f40dc81ed01721d6c007801500e20204043809d033217040a4812c83db19a406b80ef03a71bd42ec4195819603b405a410585fe1baa07ec49d024a19a41f782c3051e1034207866b05e21bac16985e9017602d406b82e6819305a4230405d8c6a078c0f585e907d619643bf80d103dd001e19f83490c6a0cbc314800700ba196414784e9019212a425784b50922086c2f481050946186c07e865f05860494169866905de09a432740fd81da03f4175831705b20fcc33540fd84ea0ba42ec829d04da03f2082c33f065e0d2431a862900ba196408284e9095e1244064828f032a197c0e983ef082219ac17d82670c9d074e1f883f705b2099c33583030c9d065619f861b065e0d2431a862900ba196408284e9095e124425480c9024a0b5410886690cd60dfc20783ee820b0cfc2ce832f069218d4314805d0cb2086c2f484dd09d212bc24884b1089203241478007032a041432781d3017203b436b865e83a70cfc30d81e303da128c0de820f03a619a41c7826f06bd074e197833f069218d402e865909d212c422481d30c51041630d81050172078c13481d30cd1086e10d83ea85f70c0c3bd421181920a3c161820d07e20e1a02ec007067e16741a4834700ba03340ca81ef875e0fe4368419589ba084207ec3dd0c85017602e83f9075e0cfc31485e9043602fc1a38007069218d427c84a90d4a135c164865f0626065202ec33f0c5217a410d80bf00e6001c1a4861b03de03f4133865f04ca190c13582690bb2017433440fd80e603f425484af0d4a12d423384d70592197c18982fb04ea176217dc635004209b4321825b00661c2c2a5421b83ca186a07ec4f90c69001e19f834901fa001c25e865907fe19ac19f864f0692086c13983988437193c31a870f0cbd001e19f84df0bb203f431485fd018611e432c83ff0cd6086c133865f05f6001a23cc3f1067e030c1a48635065e0a3c10682c308f1137e07e833f069209ac32784bd0cb20ffc335827707330e6433440fd81fa137a272c2750cbd137e19f864f069217f431a8021065e1dda25ec64f0e6e18d207ec33f0bfa0d2431a832f01fa196427484af09221c2423cc2670cbd03f619f86290bfa0d2431a8021065e12f417583190cd60a3410d8237095e11f43934007867e027c1a4863501ba03f423c84630456001c38144bd84ce0cfc16d85fd097a197a02bc03301ba015c37f850e897b0a1c04f82f9067e0d2431a8021065e08dc25784bd057e0a7c132864289bb065c03c874281d303a43ad436989ba030c1b4420d841a13a219ac257066913761b480c90bf10da62f880c50c4900de01b876886b70da41ad449787ee0e02093c023024d1086013823a87c70c6c26e410f821e0b72120c42107c60902103c14100360ae20f8c1f1040d04d600d813488d700ec128804c88b300b400e8496866b009c28a872d04760a0419a43eb89be11ac27442b9805a0ae422c86bc83b7095c269415383b610f40a943c1876e07e40c641a9878206a204cc0990ae1074e0b081d286f301cc1f542d188a21b2a151c03305450b3e0b783790db10186030814c859b0314272424984921514166854284930b44167854082770924137813a89b30cfc1ba43eb80320a2c3ae40d981b20fac2c3442581ba1c0c395842480b7))) (q (ReplayFast.packedGroup 6 0xf600e80f500c100761d1804100d2007419e80e4803b010400e833d02561dba00ec041003a00f403480a702ad01061d1801d007a01a413c8085008200bc04d827306960e9c32f409b800a0cfc028c6dd04ee0972020c06902ae026c020827300a101060ab801d0e1e010204dc069003a16dc139870f0b7d007604d801d077e00cc095824c803b0e8c01e80690486001413c802b013a076c3b0803d000a1b940ab83a7003a0ea4335409d868215fc2e18121013a046c1d983f90d91026e1d1803d000a0d04034824304f200ac04d803f01be0274366811b01c5037e06f85da813701a41218157000a09e407c809a81c71b241fc83b304ee160a028c05f0bad00f60288069067a079c028873109821aa426183c5007a13e408b4051807a01a4071805081c30e9c31a405182ae038417e827b09860f1427c8041808216da01ec11300a204cc01e861682671cc419e84c102571aa436c806904e61862089c05100d2038e0ca82770ba901461d1811301c601442de86f30cb5014639884c10d521b6402885b48227038c03483a301f309dc07c40e381c6090c0028279007e097c37283a30ec1038e0718113074e04d2090c25f0dca170a071c3a30486055c00282790137026c372825f074e038a04dc09b0bb5045e36c8610810b021431b4113874e1962070c5d500be16f2034c069073a0e8c33640df8b860efc13a86608137017c2e1406980d20e7404d85dc813b0a4420f409b8136027431c86e3042102761b0837d0462078c01e861e81370e9c334406980d20e7426682750cc501ee007813280d3055c02f839d0b89010e14584f28083017c2e7401d87fe1b7418d823905b500161d38005073a183c13b85cb067a072a002c005004601ec00e84290b810076002839d075201ec0218069003a01042e28273011b0cf42df401d803a008c046845108a60f14262823304f613ac2de82ab0141023601180e0803b090c09085dd0b8a19c418384c90142007405d80cd08a209ec2f5846d04ea01cc33182e30e09010e1d182790486199c2e18085003a010a03dc39d000a008c1d180690226008c06f807b011a0cf413984eb0cad01ee1d480df0046026c04e8235065e01ea04ec3a9004612a409582730d52199435686dd03060614082832f013a189a04dc0230ce20c1c05d80cd0bd601cc04d86630ada0a1c27c850d022d037e06f812184ee09cc38785d6822f19c418380bb019a03442f584a70c55044e00282790cda02141ab812b01cb09cc33040e189d606e2046c4eb0cb901ee1c2807b070102160a685da80bb0fdc21f400581c20214034805d073a03d41d181e30cda00bc26480a1089e0a7c15086a9096a198c0d086fd04ea18ac2ee816700b21c54002808d02e605d4072832709c611d2070c05d03a60214034805d03920bf413d84c30982131424586a908a613241d181e3093202b407080e30b81038607080f98b5e1bcc2ed40e380be1762070c05f0b69037e02f85dc801b1264006845a810b083c02ec05d03de01a404285d90c1a139414f80a100be1702042c2770b96021413985d6810b0a7c04280a189921b3c12240858b5e1bcc1d185da80bb0214306805d00d2037c33381f902420ea42f480a10cd5037e167861a810b03e402e8069010a0e8c31b80a783da04841d485e30c7602860668306810b01a401f86f3004e095c11d83a3010a09cc0fd408584860b8414f82f5048e0ea42b3831b0cdd01ee204816a80bb03e403d86310cb21824379805d0cb501ee07c83a3026a0cf439884c10d521b640f680518de61872020c033009e08bc0208042800b006403980510992050403d820708a2113c369818f022e044c2318481096a038406f8733079e0d5427084e7099612840ce80a1000a02141dc8332807b05bc01e409b8066038a046c207003610d40a0843108a2113c369818f022e044c24086a9096a001435682450342066c0ba83d1011a029a021c27b08b2010a030c3a700d2055c0cc821b0d1a018404d82770bb204d639884c10d52062204dc27900da0d0c12b8741050e054401a85e10136036c0f9811f0e4a131c23f84c5096e0c140628203020604d206dc6f302da036a030c68d02ae086c034819900c21cd431a41898db2186a030c20d07460184003818880c3176c0308636831309cc0a8830504f20a3c0b486a1032e1c8c10281ff06460b3428c81890a350a3e182827901aa0da414a8321084e147a12ec3a90bbd086e0ab821b0b121aa42ea86d90c2d086e13b819884231b6430f41fb8cbe198437985be83c719b410885c4839b05a43914199874606640f1876304f21e1a0ccc1d302ae1cd40e44135839a0b02034c15700d20e8c0fd86c104f209dc13981350eae066437985db0df219820ccc5bf0df216ba09ac6330df2173a034c06902ae0e4c185827b098a12dc360860f0cd218e409a85c5004e095c11d8287013e0afc14f866304ea1e22034c21b03321d8c1ce805504f20844034421b82ae083c10d81990ec60e74108866309ee171211fc29b0bad086e13c86c104ea17642ed85cf0de601a2108c6690de618e2107c39d0c1d083602a8788825300240944203860a0a2c04f830908d2000a021c73f0992010c22741fb84ee176437c81f984e6197a0f7c2770b9d07b6139863283cf09cc32b41e3873a19a20e9c39d0c7106663608156803b) (q (ReplayFast.packedGroup 6 0x7f405c4079872e190a03bc01500d901d600a827100d901ae1d1806a808b0064361804480d701d4002806b0c8901d613c8011000a01ac03a4061828e0182035c27904e201aa030c019057101460cf8506801f02cc05a8079001e04c40f583c8803f02d405981e900ee007a01cc0bf02320b24030402b82a204c200ac0150752005401580390752005201cc6510742005601c826d002a0014028801100eb0e743234051802a014402fc0050eca1912028c3a30029007e0a48130802b01d401c8655003e02ec18380bb062e037c2008223088211142088417002a037c20083170022194c02f85d302ee192c14a817f0491007e01c8655062e01d402886fd0ada0ffc31182870eb2179c039807f0de6193c36e832f0692007c303407f862e0ffc3ac85e70dfa0044329805f0ba605dc31786230c2a0584057876e80a300e403a805f0ba601fc02880170c79014600886530de6014203fc26d0c5e0044329805f0ba618f403dc13909f10056379801503aa07c200ac3170e9203b40888049002901d601c865104e61db2030c1e508e100e601d801100721bcc03a807b00c2005a03dc03b002201d403d803880eb00e401d80110ca61bcc1cb864e80c3018403a407b8de60e9c002839d0d150186379831b07fe0c1c085810907a60a0a00bc0270de6093c351874f068a005c14b40398076004401c81d30076004401c808d0e1e00e603f803b00221954326865300720c1c05d80cd0bce0adc03040398022193402f864b05da18bc14482c30ca608b42e98177052a008403d863d00720094043817f021a150201cc0390c0d01fe03f80e100fe00ec0088089011b0e7433140898e1e01fe01d864f00220e5c32940518e02193a01dc03b00a218dc1d1803b0c5e014603f870f00a101fe03f8650810f0544235407f829a01442e9807f097218f203dc2890daa0cda01dc087007601ec0028644810f01ec1ce803b04de19b201dc3a300f5005e01d828104fe04ec00b407b80f61942009c0eb03d2004a03dc39f00f601fe1ca807e80f701ec02880890b7501ee12b84d3072a01ec03fc26f0ca501f615e875280f718f430383950ca609dc2e982cf0c290146028866080bb04a403f40518746193201ec0c50cb900ae1cd802a80630e6c018403980a61852018c3a9005700443294013819602d2008c27704e6045c043833f002204d401e826f00a201f402e837d005600c41fe811b07ee0ecc0098079017200e404d405d826a004403e8117010e0cfc01e826f00a2089c03581510026074403d80b9020e026a01cc10701e500c60e281328023045c00886f300d50046139805104de021c08b806b00220cfc0a8871b02360df40158031011a01b2018c04100250046139805104de021c08b806b067e00440e681510e36046c1be802b00ba103c251803907fa00c41d94039810e045c035833f0022073402e84a3081e10540a8803906e20d6438d811b06fa0144137802b01ca1a9c009809701d2071c14a81e1034a04aa02ec05104de045c043833f00d6054401c8011039a1c6c08d837d005610fc02e811300a209bc018c013012e01e40184039822e021c19f806b002200e41b680a7086e0e02053c11707be01441378087067e07340a8871b02360df4015838f03020ecc05881bf014d02c60bd81c3014f0aa405340398022045c1ef83e1010e0cfc0358151039a1c6c08d837d00a209bc015837306b200e40df82a9026a0fdc05383b28027043c00940a783520a5403d82848073054401280390d4e01b2009c0b10c410046028826f010e045c0358151067e00441ba801304e60bdc18f86490376029c02483e9083a049c1e181bf075a0a92009c117010e0cfc01e4011822e021c19f8011002604b41c04013810e045c035833f026a0eec0a886e707ca077c0d981b1002605ec1b6838e826b021c08b833f0701004619f81690022065a099c1c102f606aa095c73b0765044e0c9835d037e01e408940118dce12ac0a78010822f014413781170c85049e205831f07d206ea015c02b0b5904860ab867a822f0e9c31e4113855200c2058c6410c26174405885e4821f18840b086128217042c087410381560ac207cc3a50752193a072c445035a10fa071c3e7087d003e007875e81bf1b1c31140d1831a0762053c0a70af210cc2b040a7885e10b4215855e8127024c335405d80ba1b7c21f40a582be049a043c27700d609dc036826f00a218f40528051010e18b405380d1060e0ea432440a7814e09cc32040a78c0a008c17a827b09860f1411a832f0e51029605280a6816f05ac1c140a780a218f2052c051010e18b431f87670c09021e13780510c7a014437983a70c85007e00f819f016e1214043409d82d2068a04dc6b50701023602080cd070210141fc87750d6902160b581b680c3017c2e9405180a20182034c04905610146002861500661aac22e849f000a0cdc139864c80870c0404f80c507b6040c028804280c309dc00282690ba5014625b847a807b05a41c2401d86920102003c0f500d900161d1801d000e00f4002839d0cda0d241d486dd0ce10076003806103a5001e00e8005074e0144003803304e601a40ed80a5011901a637c865e800f001c1d182770bb5014600383a300a10186360801c80a300743608636800f007407a82790dee00f400283a7000e0142020c1690711) (ReplayFast.packedGroup 6 0x354145809f00320a54014c6f30035006627e80d10a39001608980050055003e1ca8134800b001401e8135002a04a40b480190162107c1d586e50052029c09d802f019609c405c825f077e003c088402f823600cc1bc814708ce02bc22a81af0d9600bc05c401980320a2c051871d095212bc259846708ae0de408d8119024a04443a4813d041500f600a8129026a02d40a080a3023212240564005800a00ae09a8013872a04ca002c149002a004c09a811302520014051828b003200ac08c837b02e2058401e80b9005e0b44231848b0e26020201ec029026a06bc00d402b802a04a4089828b01461c44058401b872e02ba009c135016a00540948149023204540b1801b028202b40cf8122801b0cfc01540018002010401e800d04ca191c1df82670cc500060208001007a003403285c4801f03b43a28013025e003a01ec03d04ce0102019c11b0226011c01940418002025c36d403d84d2000400a812902220efc13780b880670a2c051804480030034000804f0c0100b60a284ba800300040168001006500b61328267005900ce0068134800301cc37b8267009e003400082f90cc5000600086f7009e003431586630186015c0294001808200340278055007a027c37b8265000200cc38186628003003434480010d0d00b6006802d0cc50156027800d0cda0154020804f001a016404f85eb01b2198a02cc0bd0bd5015637b804f001a015410e814b0ce1015606786f7009e003404f805502ba100c1d0867080ab1bdc027800d0cc60be406e810108ee1aa438a805384ca191a027c2690ded010602a826700d900b637c8646802f0b2c18080d501f608043a8400d80aa01640068055000d0036006823105960a541448177071601540bf802d00da0c042a0827d0a79003602a800700a600341c5805505960c0414a817705160004319817f0a820c541cd863a80030a2c062809f05e6000402d400d805a0154029804f0176001c1658041047a005c07f80790e02003202dc09f0849013e029826700aa001c027815900b6117c23e80c50a21013e029826506c20e54180826103f6191414f804e80a700b437b404f81ba01f402d404180aa019c016c0f500aa00b40038097009e0994020404f809e0ec403d85b8809f09842db404181620ec4094402d805a010402786e504961c6411e805f00d5013e38c80530e32013a029c06504ca0184321404f80ca013c3808666809f09841c885c080830054130812880170b5c26784d104c611940058080805b055c09c80070bda00b42f985fb058608b402985ee805b04e4046802d017617fa016c13901be055c04680070bda013c2d8802d008217ba027c5fb0586013c37982650bfe17d41bb822f097e124c0b285ee811b023409cc13901be0194003816d05120ec42d9802304ca15cc119844b0d7905b630182070b6d04e606f815702da04e4032800702de0bb40ba82070736171a0bac17704a60e2c18e817f0a7d05be10385be827304e40b6c60b00ca16cc196845d093e1afc132860482af099c06f4139840e019409c40df824e02d400a815680e709a4008404580e6011206cc2f901b1014604f8050800f016400381130baa099c32b805b08ba127c19b82650c7d02ee3798066808305e435d8164800f016407a80070176019c132816d0e3201042e785d104ce08fa020c0f502da096406f833f02a21364020816f071605fc0bb81738a52062c29d416f844e10ec1c040df84ca037c0b6414b86321df206fc71904ce05bc0bb86ad01be116c0a5863282db05cc132826702da01e20b7c3950c8905b638080df0cbd02ee02c80f50176019a09cc3970b8103fe30687010c0902ee003805902de096405d80ff04ca099c2eb82f90ba20a7c09c839b0bbd04e6133831907fe159c12382da81ff02ec1ca85da817709940b7817b04b21bcc1338175073605b4133831907fe1b7416d82dd065e0a1c05d813901ba016c17c845f08fa03fc10b818b088a0cac29741398c8204e43198023046d05ee1328267072a191406f866082eb181406f860a82df05bc0b9c3970bb105be0b7826500f105be380800d0c19057618782dc82b3197c1c88660800f001c02c4009815a0462001c0c3051a12c4257844908ce08ac001800902b207d40ae4157840e04a202cc0590b92049c13285f5024e099c06f85fa80b3055c02c416d8cca037c3244157812e055c2d782670bae0efc13285d082af098413385bf01be09942dc40df8ee61262002c00501bd011e0028046829f001434b4149800a188a09dc0050b2104d60028652826700143284131800a1a02096c0050b5104ae00285aa825300142dd4127800a17da08dc0050bcd04660028614822f001432a4113800a192a088c0050c99043e002867c821b0014349410b800a1a6a084c0050cf1041e002867281e7001433b40eb800a19d2074c0050d210396002867e81c3001434c40cd800a1a1205fc0050d0502e6002863c816b001430340b1800a18ba057c0050c9d029e0028592813700142e94059800a174c04b85bb005a016204bc065002902361cb85fc80d709842e0405f80d616bc02f85d080d71c04030c0610b71017e01783b480b31b2c22786a900b205e430a400580d609c41ce800504f2017c008864681130cfc0e6408782a2136202fc3a300bd017604f805c80d701ac13c807680ff)))) (q (q (ReplayFast.packedGroup 5 0x640da8077002a06fc1148027048200ac13a801506de0c940dd804301c100ae13b80768033005c0e181bf004e101c00a802b062200ec20f83ff06720b7c08e8091013200dc00c80d2805701dc390801d84ea00ea00bc07704ea007400b87210075005e013823b04ae090403b801d0d46005c13a82a903620054081401d80ee09d400a8325007a009c11d8257080e005c0d88221062201043518311055200f4201874b002e088421181f3036206f4013823b04ae101c00a803b083e0d140aa83e7015600ac024801d005d00f601e83110076107c0424041842a00ec1ff834501c500f60208044802f009c11d825701f201dc13a801700761a8c013823b04ae02fc00883970199005e35182a9008a00f402381490432009c11d8257002a005a023c0270476095c00a8047002f039401d8011002d011e013823b04ae1a8c2038015008e00ec008841f07fe0d6c027843d044a075c0578053053e012a029c36706c60d9429b404f8292013c14f855500a610e4195855b0a560e341b2814e80a7156421f82130a9201240fb81a70a8d013e074804b872e0432024c5570a120aec2a64047802a012402382f901d201a41de83e703660d7c2898351021a004401d40498d1e1e0c11240478a9e154c15682af0abe056c2854045804e08ec12b809280870e5c085403d807a010400a811708061d2c3b580f08083009c11d825701f100f603b8275007900ce0198126807b009c11d82570d460aa401e80690482100c16d403d8d460aa400cc015024e1a8c013823b04ae005419284030e960064024804b003b007404f80c10221007607980eb02120a7c04f8503028600ec00e8106806702f408d4019804e08ec024804b002a0c9421181f304ae1a8c203802b077a00ec1f38011036605f400c809f030e062c27f402b809600540158033007a149415d8520807b073c10480f7043e022c096812b024203942528447026e04fc1a9835f0a6900ce02580490316140a015c04b00920054015802f0066062c2804033856a03dc291402f82420a7c087402b855e0ab40c58504803300540728017872e04c2009c00100220012005c0010ba9001604d8113000a04d4009800b00de1bcc006c01b0269002e0938019051600bc09a80b10056046c010809f018a0464180837d001603bc00680af09f20644362872f0086039c25782c501521a72006c02b0236005c05680b502d20034350807f0165005e015811b0042027c062848d091e1194256847d01ae13a41868071065e045c05980170e45002e05881190222027c010800a805f02c427a81288057031406482a70e2d0066015812700de052410c80c7026a) (q (ReplayFast.packedGroup 4 0x7609d8077014e00d40678119072e02b405780b502a20cfc0128169009a0274047801e802b01d400b4009802e01dc138801700ee003c058814d0006052400480b5001a0014204819704b5002600b800f0162003409a8005002a007412880b9004212340044021802e01dc0a6809f002a0a1c001814908ca12dc064811b0dda0bac15f829f04ea044200ec021050e02bc1988143046e12c424380a50231003e00b800d026a003c0148132801f003c006c02b002d000e094804f00ee007405a8003016201dc01a81f301b600440064003802a0a1c0108011026a04641bd8171013e000c119404f802e07cc08f8015012a05ac0b381f301ea067c028821901a214e200bc0f500dd005603b8017002a00440a680b0800300042e4404b80021742024c0010bb9011e00085d8808b00042d7404380021732020c0010b9d00f600085da806f00042eb402f8002172a00dc0010135005608c8135003601dc00a80b5002e02c40a68005067e1b7400cc019026900560028077002e02c40a68135002a04442b68018802b057c00b80b1015a1234241848f08de119403b814d002a049c1cd811707fe00bc383811a805f047c03b80170162053400a81270eaa052405b832f00b900661cd8116800b000400240178002005c0158004802f009c11d8257002e) (ReplayFast.packedGroup 3 0x10c003800b0e32010438e84a9024a0052003c2cb000d0026004804b003e011c00b8037053e006c0068041005e050c01080fd04aa145401382470a5a0774041856b06c615a2010c01f008e00bc00b80370012012c022802d0d7d007e0068041003e0114379803d000a0e54024401f802e00dc004804b053e02840174007800e00760028048802f099c00d401584ce00da006c02f00460014024800709da12c4224800c801f0e5401e400d815a010a004c26500350016134801a8007005c03b800d000a000c0a480f5026a027c00780b1029a002400a80b9004211ec246801d006604641cb80ad061a02bc05a8089022d))) (q (ReplayFast.packedGroup 2 0x1c08b400f800e00c2006c0110031002e07a80070007002c0018126801700fc0374009800a0442000c0630001001e1358000800b09d4000c0050092003c00e8001072e011a000c38b0036001c00580090e320104021817f051205c4006804502a20964043806500020c040b9853d02a614fa006c0090036) (q (ReplayFast.packedGroup 1 0x4140014001801600240078001000a17ea004c009001f001c0078031024e0c6c08b400f800e003c0088149026a049c3ac811b00720462007c3ff001e) (ReplayFast.packedGroup 0 0x1c0028001002600ea000c007000a00ec003800d0002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12367 : (runProg 5 (evenMask 217) (s12367,get4 s12367 0) p12367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h10 h24 h36 h38 h44 h56 h70 h72 h74 h85 h103 h108
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s12367 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1534,Z3199,(R (R Z6944 u6 6) u70 70)⟩,⟨(R u10 Z481 10),(R u121 Z2100 121),Z3489,Z7466⟩,⟨(R Z802 u8 8),(R u44 Z2448 44),Z4943,(R Z802 u8 8)⟩,⟨(R (R Z1198 u85 85) u88 88),(R (R (R Z2800 u102 102) u117 117) u120 120),Z5958,(R (R Z1198 u85 85) u88 88)⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),Z1636,Z3263,(R (R Z6983 u6 6) u70 70)⟩,⟨(R u10 Z579 10),(R u44 Z2179 44),Z3579,(R u10 Z579 10)⟩,⟨Z887,(R Z2483 u108 108),Z5277,Z887⟩,⟨Z1329,(R u56 (R u24 Z2874 24) 56),(R (R Z6094 u6 6) u70 70),Z1329⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z1763 u97 97) u102 102),(R Z3314 u120 120),(R (R Z7004 u6 6) u70 70)⟩,⟨(R u10 Z678 10),(R u44 (R Z2249 u36 36) 44),Z3689,(R u10 Z678 10)⟩,⟨(R u24 Z1001 24),Z2581,Z5552,(R u24 Z1001 24)⟩,⟨(R u91 Z1389 91),(R u121 Z2976 121),(R (R Z6727 u6 6) u70 70),(R u91 Z1389 91)⟩⟩,⟨⟨(R u72 Z386 72),(R u37 Z1885 37),Z3390,(R (R Z7028 u6 6) u70 70)⟩,⟨Z738,Z2382,Z3786,Z738⟩,⟨(R u24 Z1097 24),Z2647,Z5736,(R u24 Z1097 24)⟩,⟨Z1446,Z3096,(R (R Z6917 u6 6) u70 70),Z1446⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u27 Z1559 27),Z3204,(R (R Z6953 u6 6) u70 70)⟩,⟨(R u10 Z485 10),(R u44 Z2128 44),Z3517,Z7789⟩,⟨(R u72 Z814 72),(R u44 Z2452 44),Z5004,(R u72 Z814 72)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z2804 u102 102) u117 117),(R (R (R Z6052 u6 6) u70 70) u85 85),(R u56 (R u24 Z1214 24) 56)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1657 u88 88),(R u56 Z3273 56),(R (R Z6988 u6 6) u70 70)⟩,⟨Z608,(R Z2221 u108 108),Z3632,Z608⟩,⟨Z908,(R u121 Z2516 121),(R Z5330 u36 36),Z908⟩,⟨(R Z1356 u74 74),(R u56 (R u24 Z2879 24) 56),Z6317,(R Z1356 u74 74)⟩⟩,⟨⟨(R u72 Z185 72),(R Z1815 u97 97),Z3326,(R (R Z7008 u6 6) u70 70)⟩,⟨(R u10 Z690 10),(R u37 Z2291 37),Z3726,(R u10 Z690 10)⟩,⟨Z1018,Z2586,Z5655,Z1018⟩,⟨(R u27 Z1395 27),(R u121 Z2981 121),(R (R Z6886 u6 6) u70 70),(R u27 Z1395 27)⟩⟩,⟨⟨(R u72 (R Z401 u70 70) 72),(R u103 (R u101 Z1987 101) 103),Z3420,(R (R Z7032 u6 6) u70 70)⟩,⟨Z751,(R Z2431 u109 109),Z3823,Z751⟩,⟨Z1139,Z2676,(R Z5763 u36 36),Z1139⟩,⟨Z1476,(R u121 Z3132 121),(R (R Z6928 u6 6) u70 70),Z1476⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1591 91),Z3240,(R (R (R Z6961 u6 6) u70 70) u85 85)⟩,⟨(R u91 Z550 91),Z2148,Z3524,Z7808⟩,⟨Z826,Z2464,Z5026,Z826⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u56 Z2860 56),(R (R Z6070 u6 6) u70 70),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R u1 Z100 1),Z1712,(R u56 Z3281 56),(R (R Z6995 u6 6) u70 70)⟩,⟨Z644,(R u44 Z2229 44),Z3639,Z644⟩,⟨Z932,Z2557,(R Z5377 u36 36),Z932⟩,⟨(R u91 Z1379 91),(R u121 Z2942 121),(R (R Z6716 u6 6) u70 70),(R u91 Z1379 91)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z1854,Z3352,(R (R Z7013 u6 6) u70 70)⟩,⟨Z713,Z2348,Z3745,Z713⟩,⟨Z1031,Z2600,Z5720,Z1031⟩,⟨(R u91 Z1421 91),(R u57 (R u27 Z3015 27) 57),(R (R Z6892 u6 6) u70 70),(R u91 Z1421 91)⟩⟩,⟨⟨Z406,(R u103 (R u101 Z1997 101) 103),Z3447,(R (R Z7036 u6 6) u70 70)⟩,⟨Z773,Z2438,Z3861,Z773⟩,⟨(R u24 Z1152 24),(R Z2695 u120 120),Z5793,(R u24 Z1152 24)⟩,⟨(R Z1499 u85 85),Z3158,(R (R Z6935 u6 6) u70 70),(R Z1499 u85 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u24 Z1620 24),Z3251,(R (R (R Z6966 u6 6) u70 70) u85 85)⟩,⟨(R u91 Z558 91),(R (R Z2167 u74 74) u108 108),Z3570,Z7814⟩,⟨(R u1 Z842 1),Z2475,Z5081,(R u1 Z842 1)⟩,⟨Z1307,(R u56 Z2867 56),(R (R Z6086 u6 6) u70 70),Z1307⟩⟩,⟨⟨(R u65 Z117 65),Z1752,Z3296,(R (R Z6999 u6 6) u70 70)⟩,⟨(R (R Z670 u69 69) u109 109),(R u44 Z2236 44),Z3647,(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z971 91),Z2573,Z5432,(R u91 Z971 91)⟩,⟨(R u91 Z1384 91),(R u57 Z2954 57),(R (R Z6722 u6 6) u70 70),(R u91 Z1384 91)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z1863,Z3382,(R (R Z7023 u6 6) u70 70)⟩,⟨Z726,(R Z2355 u38 38),Z3754,Z726⟩,⟨Z1065,Z2627,Z5730,Z1065⟩,⟨(R u91 Z1426 91),(R u121 (R u91 Z3041 91) 121),(R (R Z6897 u6 6) u70 70),(R u91 Z1426 91)⟩⟩,⟨⟨(R u65 Z450 65),Z2011,Z3470,Z7373⟩,⟨(R Z798 u8 8),(R u44 Z2442 44),Z3879,(R Z798 u8 8)⟩,⟨Z1164,(R u37 Z2710 37),Z5850,Z1164⟩,⟨Z1513,Z3192,(R (R Z6940 u6 6) u70 70),Z1513⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1539,Z3200,(R (R Z6949 u6 6) u70 70)⟩,⟨(R u10 Z482 10),(R u121 Z2106 121),Z3491,Z7772⟩,⟨(R Z803 u8 8),Z2449,Z4944,(R Z803 u8 8)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R (R Z2801 u117 117) u120 120),(R (R Z6032 u6 6) u70 70),(R u56 (R u24 Z1205 24) 56)⟩⟩,⟨⟨(R u1 Z45 1),Z1648,Z3264,(R (R Z6984 u6 6) u70 70)⟩,⟨(R u44 (R u10 Z580 10) 44),(R Z2217 u108 108),Z3613,(R u44 (R u10 Z580 10) 44)⟩,⟨Z904,Z2485,Z5282,Z904⟩,⟨Z1344,(R u56 (R u24 Z2875 24) 56),(R (R Z6098 u6 6) u70 70),Z1344⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z1765,(R Z3315 u120 120),(R (R Z7005 u6 6) u70 70)⟩,⟨(R u10 Z683 10),(R u37 Z2278 37),Z3690,(R u10 Z683 10)⟩,⟨(R u24 Z1002 24),Z2583,Z5557,(R u24 Z1002 24)⟩,⟨(R u91 Z1390 91),(R u121 Z2978 121),(R (R Z6728 u6 6) u70 70),(R u91 Z1390 91)⟩⟩,⟨⟨(R u72 Z388 72),(R (R (R u37 Z1888 37) u38 38) u39 39),Z3413,(R (R Z7029 u6 6) u70 70)⟩,⟨Z739,Z2389,Z3787,Z739⟩,⟨Z1100,(R u56 Z2652 56),Z5737,Z1100⟩,⟨Z1447,(R Z3099 u108 108),(R (R Z6922 u6 6) u70 70),Z1447⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u91 Z1580 91),Z3207,(R (R Z6954 u6 6) u70 70)⟩,⟨(R u27 Z518 27),(R u44 (R u10 Z2130 10) 44),Z3519,Z7792⟩,⟨(R u72 Z817 72),(R u44 Z2453 44),Z5005,(R u72 Z817 72)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z2806,(R (R Z6058 u6 6) u70 70),(R u56 (R u24 Z1219 24) 56)⟩⟩,⟨⟨Z88,(R Z1658 u88 88),(R u56 Z3275 56),(R (R Z6990 u6 6) u70 70)⟩,⟨(R (R Z614 u74 74) u108 108),(R u44 Z2224 44),Z3633,(R (R Z614 u74 74) u108 108)⟩,⟨Z909,(R u121 Z2529 121),Z5365,Z909⟩,⟨(R Z1358 u74 74),(R u121 Z2932 121),Z6319,(R Z1358 u74 74)⟩⟩,⟨⟨(R u72 Z186 72),Z1845,Z3339,(R (R Z7010 u6 6) u70 70)⟩,⟨Z700,Z2329,Z3727,Z700⟩,⟨Z1019,Z2587,(R Z5665 u36 36),Z1019⟩,⟨(R u27 Z1397 27),(R u121 Z2982 121),(R (R Z6887 u6 6) u70 70),(R u27 Z1397 27)⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u88 88),(R u103 (R u101 Z1988 101) 103),Z3441,(R (R Z7033 u6 6) u70 70)⟩,⟨Z753,Z2435,Z3830,Z753⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),Z2677,(R Z5765 u36 36),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨Z1483,(R u121 Z3138 121),(R (R Z6930 u6 6) u70 70),Z1483⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1592 91),Z3245,(R (R (R Z6962 u6 6) u70 70) u85 85)⟩,⟨(R u91 Z554 91),Z2160,Z3525,Z7810⟩,⟨(R u1 Z833 1),Z2465,Z5029,(R u1 Z833 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u56 Z2862 56),(R (R Z6072 u6 6) u70 70),(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1734 u36 36) u38 38),(R u56 Z3282 56),(R (R Z6996 u6 6) u70 70)⟩,⟨(R (R Z666 u69 69) u109 109),(R u44 Z2230 44),Z3641,(R (R Z666 u69 69) u109 109)⟩,⟨Z933,Z2562,(R Z5379 u36 36),Z933⟩,⟨(R u91 Z1380 91),(R u121 Z2945 121),(R (R Z6717 u6 6) u70 70),(R u91 Z1380 91)⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z1856,Z3353,(R (R Z7014 u6 6) u70 70)⟩,⟨(R (R Z718 u70 70) u74 74),(R Z2351 u38 38),Z3746,(R (R Z718 u70 70) u74 74)⟩,⟨(R Z1036 u88 88),Z2604,Z5725,(R Z1036 u88 88)⟩,⟨(R u91 Z1423 91),(R u121 (R u91 Z3029 91) 121),(R (R Z6893 u6 6) u70 70),(R u91 Z1423 91)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R u103 (R u101 Z1998 101) 103),Z3460,Z7312⟩,⟨Z775,Z2439,Z3866,Z775⟩,⟨(R u24 Z1154 24),(R Z2696 u120 120),Z5799,(R u24 Z1154 24)⟩,⟨Z1500,Z3174,(R (R Z6936 u6 6) u70 70),Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1622,Z3253,(R (R (R Z6967 u6 6) u70 70) u85 85)⟩,⟨Z565,(R (R Z2169 u74 74) u108 108),Z3572,Z7817⟩,⟨(R u65 Z866 65),Z2477,Z5095,(R u65 Z866 65)⟩,⟨Z1318,(R u56 (R u24 Z2868 24) 56),(R (R Z6087 u6 6) u70 70),Z1318⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1760 u97 97) u102 102),Z3303,(R (R Z7000 u6 6) u70 70)⟩,⟨Z671,(R u44 Z2239 44),Z3651,Z671⟩,⟨(R u91 Z977 91),Z2574,(R Z5532 u36 36),(R u91 Z977 91)⟩,⟨(R u91 Z1385 91),(R u121 Z2973 121),(R (R Z6723 u6 6) u70 70),(R u91 Z1385 91)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z1865 u108 108),Z3384,(R (R Z7024 u6 6) u70 70)⟩,⟨Z728,(R (R Z2376 u102 102) u109 109),Z3756,Z728⟩,⟨Z1066,Z2641,Z5731,Z1066⟩,⟨(R u91 Z1427 91),(R u44 Z3069 44),(R (R Z6898 u6 6) u70 70),(R u91 Z1427 91)⟩⟩,⟨⟨(R Z455 u74 74),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z3471,Z7453⟩,⟨(R Z799 u8 8),Z2445,Z3881,(R Z799 u8 8)⟩,⟨(R (R Z1195 u85 85) u88 88),(R u37 Z2716 37),Z5851,(R (R Z1195 u85 85) u88 88)⟩,⟨Z1530,Z3193,(R (R Z6941 u6 6) u70 70),Z1530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1545,Z3201,(R (R Z6950 u6 6) u70 70)⟩,⟨(R u10 Z483 10),(R (R Z2112 u97 97) u109 109),Z3493,Z7774⟩,⟨(R u72 Z805 72),Z2450,Z4949,(R u72 Z805 72)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R (R Z2802 u102 102) u117 117) u120 120),(R (R Z6046 u6 6) u70 70),(R u56 (R u24 Z1208 24) 56)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1653 u88 88),(R u56 Z3269 56),(R (R Z6986 u6 6) u70 70)⟩,⟨(R u44 Z583 44),(R Z2219 u108 108),Z3616,(R u44 Z583 44)⟩,⟨Z905,(R Z2486 u108 108),Z5289,Z905⟩,⟨Z1348,(R u56 (R u24 Z2877 24) 56),Z6154,Z1348⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z1787 u36 36) u39 39),(R Z3316 u120 120),(R (R Z7006 u6 6) u70 70)⟩,⟨(R u10 Z684 10),(R u37 Z2284 37),Z3691,(R u10 Z684 10)⟩,⟨Z1005,Z2584,Z5570,Z1005⟩,⟨(R u91 Z1391 91),(R u121 Z2979 121),(R (R Z6729 u6 6) u70 70),(R u91 Z1391 91)⟩⟩,⟨⟨(R u72 Z397 72),(R u103 (R u101 Z1985 101) 103),Z3415,(R (R Z7030 u6 6) u70 70)⟩,⟨Z747,(R Z2404 u39 39),Z3789,Z747⟩,⟨Z1102,(R u56 Z2654 56),Z5751,Z1102⟩,⟨Z1455,(R Z3101 u108 108),(R (R Z6923 u6 6) u70 70),Z1455⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u91 Z1585 91),Z3211,(R (R Z6955 u6 6) u70 70)⟩,⟨(R u27 Z531 27),(R u44 (R u10 Z2132 10) 44),Z3521,Z7803⟩,⟨(R u72 Z821 72),(R u44 Z2454 44),Z5021,(R u72 Z821 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u56 Z2811 56),(R (R Z6062 u6 6) u70 70),(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R u1 Z89 1),(R u37 (R u1 Z1666 1) 37),(R u56 Z3278 56),(R (R Z6992 u6 6) u70 70)⟩,⟨Z640,(R u44 Z2226 44),Z3635,Z640⟩,⟨Z930,(R (R Z2537 u97 97) u117 117),(R Z5374 u36 36),Z930⟩,⟨(R u27 Z1377 27),(R u121 Z2933 121),Z6570,(R u27 Z1377 27)⟩⟩,⟨⟨Z191,Z1847,Z3341,(R (R Z7011 u6 6) u70 70)⟩,⟨Z701,Z2342,Z3729,Z701⟩,⟨Z1029,Z2588,Z5717,Z1029⟩,⟨(R u27 Z1398 27),(R u57 (R u27 Z3003 27) 57),(R (R (R Z6888 u6 6) u70 70) u85 85),(R u27 Z1398 27)⟩⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u88 88),(R u103 (R u101 Z1995 101) 103),Z3443,(R (R Z7034 u6 6) u70 70)⟩,⟨Z754,(R u44 Z2436 44),Z3854,Z754⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),Z2681,(R Z5780 u36 36),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R Z1495 u85 85),(R u121 Z3144 121),(R (R Z6932 u6 6) u70 70),(R Z1495 u85 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1598 91),Z3246,(R (R (R Z6963 u6 6) u70 70) u85 85)⟩,⟨(R u91 Z555 91),(R (R Z2165 u74 74) u108 108),Z3563,Z7811⟩,⟨(R u1 Z836 1),Z2469,Z5033,(R u1 Z836 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R u56 (R u24 Z2863 24) 56),(R (R Z6082 u6 6) u70 70),(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1735 u36 36) u38 38),(R u56 Z3284 56),(R (R Z6997 u6 6) u70 70)⟩,⟨(R (R Z668 u69 69) u109 109),(R u44 Z2233 44),Z3642,(R (R Z668 u69 69) u109 109)⟩,⟨Z935,Z2570,Z5392,Z935⟩,⟨(R u91 Z1381 91),(R u57 Z2950 57),(R (R (R Z6718 u6 6) u70 70) u85 85),(R u91 Z1381 91)⟩⟩,⟨⟨Z300,Z1857,Z3355,(R (R Z7015 u6 6) u70 70)⟩,⟨(R (R Z723 u70 70) u74 74),(R Z2353 u38 38),Z3749,(R (R Z723 u70 70) u74 74)⟩,⟨(R Z1037 u88 88),Z2616,Z5727,(R Z1037 u88 88)⟩,⟨(R u91 Z1424 91),(R u121 (R u91 Z3038 91) 121),(R (R Z6895 u6 6) u70 70),(R u91 Z1424 91)⟩⟩,⟨⟨(R u1 Z417 1),(R u103 (R u101 Z1999 101) 103),Z3463,Z7362⟩,⟨Z777,(R u44 Z2440 44),Z3868,Z777⟩,⟨(R u24 Z1156 24),(R Z2699 u120 120),Z5820,(R u24 Z1156 24)⟩,⟨Z1505,Z3180,(R (R Z6937 u6 6) u70 70),Z1505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u24 Z1626 24),Z3260,(R (R (R Z6968 u6 6) u70 70) u85 85)⟩,⟨(R u10 Z576 10),Z2170,Z3575,Z7836⟩,⟨(R Z878 u85 85),Z2481,Z5139,(R Z878 u85 85)⟩,⟨(R u10 Z1321 10),(R u56 (R u24 Z2869 24) 56),(R (R Z6088 u6 6) u70 70),(R u10 Z1321 10)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1761 u97 97) u102 102),Z3309,(R (R Z7001 u6 6) u70 70)⟩,⟨(R u10 Z672 10),(R u44 Z2242 44),Z3661,(R u10 Z672 10)⟩,⟨Z989,Z2579,(R Z5542 u36 36),Z989⟩,⟨(R u91 Z1387 91),(R u121 Z2974 121),(R (R Z6725 u6 6) u70 70),(R u91 Z1387 91)⟩⟩,⟨⟨(R Z326 u39 39),(R Z1866 u108 108),Z3385,(R (R Z7025 u6 6) u70 70)⟩,⟨Z733,(R (R Z2379 u102 102) u109 109),Z3757,Z733⟩,⟨Z1068,Z2642,Z5733,Z1068⟩,⟨(R u91 Z1429 91),Z3074,(R (R Z6899 u6 6) u70 70),(R u91 Z1429 91)⟩⟩,⟨⟨(R u10 Z463 10),(R u72 Z2055 72),Z3472,Z7463⟩,⟨Z800,(R u44 Z2446 44),Z4912,Z800⟩,⟨(R (R Z1196 u85 85) u88 88),Z2753,(R (R Z5954 u6 6) u70 70),(R (R Z1196 u85 85) u88 88)⟩,⟨Z1532,Z3195,(R (R Z6942 u6 6) u70 70),Z1532⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1549,Z3203,(R (R Z6951 u6 6) u70 70)⟩,⟨(R u10 Z484 10),Z2117,Z3495,Z7785⟩,⟨Z806,Z2451,Z4953,Z806⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R (R Z2803 u102 102) u117 117) u120 120),(R (R (R Z6050 u6 6) u70 70) u85 85),(R u56 (R u24 Z1210 24) 56)⟩⟩,⟨⟨(R u65 Z65 65),(R Z1656 u88 88),(R u56 Z3272 56),(R (R Z6987 u6 6) u70 70)⟩,⟨Z596,(R Z2220 u108 108),Z3620,Z596⟩,⟨Z906,(R u57 Z2490 57),Z5314,Z906⟩,⟨(R Z1354 u74 74),(R u56 (R u24 Z2878 24) 56),Z6158,(R Z1354 u74 74)⟩⟩,⟨⟨(R u72 Z184 72),(R (R Z1788 u36 36) u39 39),Z3317,(R (R Z7007 u6 6) u70 70)⟩,⟨Z687,(R u37 Z2285 37),Z3696,Z687⟩,⟨(R u24 Z1008 24),Z2585,Z5600,(R u24 Z1008 24)⟩,⟨(R u91 Z1393 91),(R u121 Z2980 121),(R (R Z6730 u6 6) u70 70),(R u91 Z1393 91)⟩⟩,⟨⟨(R (R u72 (R Z400 u70 70) 72) u88 88),(R u103 (R u101 Z1986 101) 103),Z3417,(R (R Z7031 u6 6) u70 70)⟩,⟨Z749,(R Z2406 u39 39),Z3792,Z749⟩,⟨(R u24 Z1106 24),(R u56 Z2665 56),(R Z5761 u36 36),(R u24 Z1106 24)⟩,⟨Z1461,(R Z3102 u108 108),(R (R Z6924 u6 6) u70 70),Z1461⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u91 Z1590 91),Z3239,(R (R Z6957 u6 6) u70 70)⟩,⟨(R u91 Z544 91),(R u10 Z2135 10),Z3522,Z7807⟩,⟨(R u72 Z823 72),Z2463,Z5022,(R u72 Z823 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z2854 u117 117) u120 120),(R (R Z6066 u6 6) u70 70),(R u57 (R u27 Z1269 27) 57)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 (R u1 Z1672 1) 37),(R u56 Z3279 56),(R (R Z6993 u6 6) u70 70)⟩,⟨Z643,(R u44 Z2227 44),Z3637,Z643⟩,⟨Z931,Z2541,(R Z5375 u36 36),Z931⟩,⟨(R u91 Z1378 91),(R u121 Z2940 121),(R (R Z6713 u6 6) u70 70),(R u91 Z1378 91)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z1848,Z3351,(R (R Z7012 u6 6) u70 70)⟩,⟨Z707,Z2345,Z3742,Z707⟩,⟨Z1030,Z2594,Z5718,Z1030⟩,⟨(R u27 Z1400 27),(R u57 (R u27 Z3014 27) 57),(R (R Z6891 u6 6) u70 70),(R u27 Z1400 27)⟩⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u88 88),(R u103 (R u101 Z1996 101) 103),Z3446,(R (R Z7035 u6 6) u70 70)⟩,⟨Z765,Z2437,Z3859,Z765⟩,⟨(R u24 Z1151 24),Z2688,Z5789,(R u24 Z1151 24)⟩,⟨(R Z1498 u85 85),(R (R Z3155 u109 109) u117 117),(R (R (R Z6933 u6 6) u70 70) u85 85),(R Z1498 u85 85)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z1606,Z3247,(R (R (R Z6965 u6 6) u70 70) u85 85)⟩,⟨(R u91 Z557 91),(R (R Z2166 u74 74) u108 108),Z3564,Z7813⟩,⟨(R u1 Z840 1),Z2471,Z5039,(R u1 Z840 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R u56 (R u24 Z2866 24) 56),(R (R Z6085 u6 6) u70 70),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨(R u65 Z116 65),(R Z1737 u38 38),Z3291,(R (R Z6998 u6 6) u70 70)⟩,⟨(R (R Z669 u69 69) u109 109),(R u44 Z2235 44),Z3645,(R (R Z669 u69 69) u109 109)⟩,⟨Z936,Z2571,Z5394,Z936⟩,⟨(R u91 Z1383 91),(R u57 Z2953 57),(R (R Z6721 u6 6) u70 70),(R u91 Z1383 91)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z1860,Z3359,(R (R Z7022 u6 6) u70 70)⟩,⟨Z724,(R Z2354 u38 38),Z3750,Z724⟩,⟨Z1063,Z2621,Z5729,Z1063⟩,⟨(R u91 Z1425 91),(R u121 (R u91 Z3040 91) 121),(R (R Z6896 u6 6) u70 70),(R u91 Z1425 91)⟩⟩,⟨⟨(R u65 Z443 65),(R u103 (R u101 Z2000 101) 103),Z3469,Z7372⟩,⟨Z783,(R u44 Z2441 44),Z3875,Z783⟩,⟨(R u24 Z1158 24),(R u37 Z2703 37),Z5829,(R u24 Z1158 24)⟩,⟨Z1507,Z3186,(R (R Z6938 u6 6) u70 70),Z1507⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z1629,Z3262,(R (R (R Z6969 u6 6) u70 70) u85 85)⟩,⟨(R u44 (R u10 Z578 10) 44),(R u44 Z2175 44),Z3577,Z7851⟩,⟨Z883,(R Z2482 u108 108),Z5158,Z883⟩,⟨(R u10 Z1324 10),(R u56 (R u24 Z2872 24) 56),(R (R Z6090 u6 6) u70 70),(R u10 Z1324 10)⟩⟩,⟨⟨Z141,(R Z1762 u97 97),(R Z3312 u120 120),(R (R Z7003 u6 6) u70 70)⟩,⟨(R u10 Z677 10),(R u44 (R Z2245 u36 36) 44),Z3670,(R u10 Z677 10)⟩,⟨(R u24 Z996 24),Z2580,(R Z5544 u36 36),(R u24 Z996 24)⟩,⟨(R u91 Z1388 91),(R u121 Z2975 121),(R (R Z6726 u6 6) u70 70),(R u91 Z1388 91)⟩⟩,⟨⟨(R u72 Z384 72),(R Z1869 u108 108),Z3386,(R (R Z7027 u6 6) u70 70)⟩,⟨Z735,(R (R Z2380 u102 102) u109 109),Z3776,Z735⟩,⟨(R u24 Z1096 24),Z2644,Z5735,(R u24 Z1096 24)⟩,⟨(R u91 Z1430 91),Z3089,(R (R Z6900 u6 6) u70 70),(R u91 Z1430 91)⟩⟩,⟨⟨(R u10 Z480 10),(R u121 Z2093 121),Z3475,Z7464⟩,⟨(R Z801 u8 8),(R u44 Z2447 44),Z4938,(R Z801 u8 8)⟩,⟨(R (R Z1197 u85 85) u88 88),Z2797,(R (R Z5956 u6 6) u70 70),(R (R Z1197 u85 85) u88 88)⟩,⟨Z1533,Z3198,(R (R Z6943 u6 6) u70 70),Z1533⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12367 ok12367)
