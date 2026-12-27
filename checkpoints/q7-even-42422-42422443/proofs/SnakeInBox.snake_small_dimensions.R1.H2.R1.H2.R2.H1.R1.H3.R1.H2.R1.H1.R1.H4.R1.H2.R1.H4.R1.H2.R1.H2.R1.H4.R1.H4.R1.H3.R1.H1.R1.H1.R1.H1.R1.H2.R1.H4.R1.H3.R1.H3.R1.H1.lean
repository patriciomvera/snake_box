import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s35326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326221) (lf 1062958370958917646) (lf 57349)) (node (lf 125905424130211) (lf 1144019867797536832) (lf 125905424130211) (lf 125905424130211)) (node (lf 963883583378350214) (lf 7379535391378320605224) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 132506789159081) (lf 1112510066856788028) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 92919001325701) (lf 3522875) (lf 127553281785876) (lf 92919001325701)) (node (lf 129754989961356) (lf 8412526029114077249560) (lf 129754989961356) (lf 129754989961356)) (node (lf 16175079633) (lf 136355549380728) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363561) (lf 1153052358504087662) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 5838675991) (lf 3285391) (lf 8191345250811324891172) (lf 5838675991)) (node (lf 1466535) (lf 8264925057125391384604) (lf 1466535) (lf 1466535)) (node (lf 139103322218709) (lf 1080989267780206656) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023639) (lf 8191291192222633558024) (lf 2023639) (lf 2023639))) (node (node (lf 14832345243) (lf 783713205909569566) (lf 130856648556636) (lf 14832345243)) (node (lf 139101174472877) (lf 8486258965512056012830) (lf 139101174472877) (lf 139101174472877)) (node (lf 13134604255219359170596) (lf 936847138179645452) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 141304358985967) (lf 9445624755439914237964) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1204359) (lf 3162395) (lf 1044956066809085966) (lf 1204359)) (node (lf 6912548903) (lf 131956697292900) (lf 6912548903) (lf 6912548903)) (node (lf 114912455614601) (lf 9298059825442386935848) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 1112519963132674118) (lf 16846282987) (lf 16846282987))) (node (node (lf 43433863667727) (lf 3539273) (lf 8560136011600552755226) (lf 43433863667727)) (node (lf 15973466287) (lf 8412724187497681911832) (lf 15973466287) (lf 15973466287)) (node (lf 14832803989) (lf 8412616113201252728878) (lf 14832803989) (lf 14832803989)) (node (lf 811091) (lf 990866690986328072) (lf 811091) (lf 811091))) (node (node (lf 1261021641035644936) (lf 3219847) (lf 8707854098070271393852) (lf 1261021641035644936)) (node (lf 3825541145) (lf 7822257242551085383708) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664121374) (lf 9150621011627589025888) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8255266875) (lf 8560289124092278980616) (lf 8255266875) (lf 8255266875))) (node (node (lf 8117414155484147122316) (lf 864783491928686632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4228341791) (lf 8486340030305348829214) (lf 4228341791) (lf 4228341791)) (node (lf 16443547813) (lf 108863664209934) (lf 16443547813) (lf 16443547813)) (node (lf 70927023808577) (lf 8707854071681992327180) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 10000375941) (lf 3227941) (lf 84672327663636) (lf 10000375941)) (node (lf 3825541157) (lf 6641530511643681980440) (lf 3825541157) (lf 3825541157)) (node (lf 1794187) (lf 9372080988917983051816) (lf 1794187) (lf 1794187)) (node (lf 139104396091565) (lf 1112519963803762768) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403094675) (lf 3490135) (lf 129752707727386) (lf 10403094675)) (node (lf 1466531) (lf 8264852999531353325596) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 8486340042399976734772) (lf 1794139) (lf 1794139)) (node (lf 1728691) (lf 7305604282303086018568) (lf 1728691) (lf 1728691))) (node (node (lf 32437539397651) (lf 711652313336627224) (lf 8707854103567829532742) (lf 32437539397651)) (node (lf 105016045559963) (lf 1080973872201269276) (lf 105016045559963) (lf 105016045559963)) (node (lf 9371950412022486253726) (lf 135803645329459) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70926889361469) (lf 5682263784414951669772) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1302681) (lf 123156846174304) (lf 1302681) (lf 1302681)) (node (lf 4362592317) (lf 9298194927933650157598) (lf 4362592317) (lf 4362592317)) (node (lf 9076870068535266394310) (lf 806234503185203220) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304224751857) (lf 1062930883167813646) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13355786375) (lf 3375413) (lf 7674737328758622568468) (lf 13355786375)) (node (lf 1044936279962468488) (lf 8264852997332330070040) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16040730831) (lf 131953878990906) (lf 16040730831) (lf 16040730831)) (node (lf 132507192058031) (lf 15972884590) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980840616371454885892) (lf 3391845) (lf 8707755005684329529380) (lf 83418980840616371454885892)) (node (lf 6936804533563976614036) (lf 9150341751067296202780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029675162) (lf 8412670162993851039802) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114357) (lf 8781388844198808289288) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025429) (lf 783712106397941788) (lf 8191345275000580702288) (lf 33537051025429)) (node (lf 68723839311901) (lf 8486529180390187106332) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305041) (lf 16577003528) (lf 15101305041) (lf 15101305041)) (node (lf 141304224653501) (lf 8707556834106585333772) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6644080675) (lf 1135002772938129454) (lf 6644080675) (lf 6644080675)) (node (lf 15302557896) (lf 8412499016312405999656) (lf 15302557896) (lf 15302557896)) (node (lf 13282196222757233557544) (lf 1112497970618089508) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3227907) (lf 936838887815544846) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155655) (lf 3260687) (lf 990906273405468686) (lf 155655)) (node (lf 125905692598437) (lf 1026937272601968724) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 1080966176425066536) (lf 1646665) (lf 1646665)) (node (lf 9150634525732254580904) (lf 936857586157355078) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7379454317793297612932) (lf 3350935) (lf 8560280123490093989908) (lf 7379454317793297612932)) (node (lf 516143) (lf 7822257240352062128152) (lf 516143) (lf 516143)) (node (lf 14698586323) (lf 1144052855360962684) (lf 14698586323) (lf 14698586323)) (node (lf 132507057856721) (lf 7305541231908302716936) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10671562903) (lf 3391859) (lf 9445795905419894161444) (lf 10671562903)) (node (lf 2023615) (lf 6862999529118679597084) (lf 2023615) (lf 2023615)) (node (lf 1008927827197329564) (lf 9298276011418640646208) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 13872496543863466164280) (lf 9445669789237164769288) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506572230797) (lf 963857191004717086) (lf 130856782774366) (lf 121506572230797)) (node (lf 139100905906333) (lf 1008900885134966814) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676963) (lf 16577036300) (lf 15906676963) (lf 15906676963)) (node (lf 140204578824415) (lf 8560226075896518934540) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1335443) (lf 3293467) (lf 1044957166320730126) (lf 1335443)) (node (lf 11342766243) (lf 131956831510630) (lf 11342766243) (lf 11342766243)) (node (lf 15638012041) (lf 9150593959243499175976) (lf 15638012041) (lf 15638012041)) (node (lf 200118431989860) (lf 13959618640) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 1216014783430770703) (lf 3293515) (lf 8191246166121964421146) (lf 1216014783430770703)) (node (lf 167130062766120) (lf 8486529178191163850776) (lf 167130062766120) (lf 167130062766120)) (node (lf 1761367) (lf 1080981569990737966) (lf 1761367) (lf 1761367)) (node (lf 2007267) (lf 1071931485486956552) (lf 2007267) (lf 2007267))) (node (node (lf 10268893333) (lf 3441021) (lf 8191291226307494019142) (lf 10268893333)) (node (lf 12416622745) (lf 1080966175619760156) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 9298276029010826690656) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980598971) (lf 8781695088973470040072) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882915343) (lf 1035920282600914984) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 9298059819944828796958) (lf 8523341855) (lf 8523341855)) (node (lf 57731273252903) (lf 417806) (lf 57731273252903) (lf 57731273252903)) (node (lf 70926889394241) (lf 8707908114877520871436) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1220741) (lf 3457321) (lf 8781343814799604269076) (lf 1220741)) (node (lf 7046766601) (lf 8264843990133075312664) (lf 7046766601) (lf 7046766601)) (node (lf 5436465223) (lf 1008901985586118702) (lf 5436465223) (lf 5436465223)) (node (lf 1135039063399415980) (lf 14764925020) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 14161240211) (lf 3277149) (lf 8707854079378573721626) (lf 14161240211)) (node (lf 33538661720085) (lf 9297870667660967264284) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376087579) (lf 8265006135112823734324) (lf 6376087579) (lf 6376087579)) (node (lf 8121131109) (lf 8191047997842755108872) (lf 8121131109) (lf 8121131109))) (node (node (lf 10404224882845128286226) (lf 783709907374686232) (lf 8707863110767084290118) (lf 10404224882845128286226)) (node (lf 9224227824150620029082) (lf 8265105201110486532124) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010329681) (lf 806225706286743560) (lf 70925010329681) (lf 70925010329681)) (node (lf 114852675792889672658419772) (lf 81373255860236) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15101075615) (lf 138550008963196) (lf 15101075615) (lf 15101075615)) (node (lf 11806492703664705601592) (lf 810742502201393192) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 990890334245060628) (lf 1908841) (lf 1908841)) (node (lf 141303956250849) (lf 846761396367736846) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1122313) (lf 3506485) (lf 8707754996888236507156) (lf 1122313)) (node (lf 7181131823) (lf 9297870665461944008728) (lf 7181131823) (lf 7181131823)) (node (lf 1071978771065200838) (lf 1135012670757371968) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 140203773485287) (lf 17181892736) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 117108525703317) (lf 3424615) (lf 8117504231320823922724) (lf 117108525703317)) (node (lf 9002857884217955877012) (lf 864785696924631068) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 68725718605853) (lf 9298167921729048674362) (lf 68725718605853) (lf 68725718605853)) (node (lf 16443547861) (lf 8117414143935113560072) (lf 16443547861) (lf 16443547861))) (node (node (lf 51131384569883) (lf 864776899690758172) (lf 9445723872015111913552) (lf 51131384569883)) (node (lf 11658900736126696767516) (lf 9150620974244193681436) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 6913040483) (lf 1062947927477813256) (lf 6913040483) (lf 6913040483)) (node (lf 139104664395965) (lf 90169349013516) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 15235063971) (lf 864793392365174842) (lf 15235063971) (lf 15235063971)) (node (lf 15302557828) (lf 9297942731852075089960) (lf 15302557828) (lf 15302557828)) (node (lf 136905372803303) (lf 12013830180) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 1062939679260966926) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548883) (lf 3227925) (lf 1071971067906097166) (lf 548883)) (node (lf 6641602578041397330052) (lf 1026943869671735392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729796874249) (lf 7379562412976084877352) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 16577511494) (lf 7449976939) (lf 7449976939))) (node (node (lf 147336437276676) (lf 3506497) (lf 7305649328194964455450) (lf 147336437276676)) (node (lf 7449468943) (lf 8486340027006813945880) (lf 7449468943) (lf 7449468943)) (node (lf 14698569875) (lf 1080962878292787246) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587536) (lf 8781280757807751200776) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429642899) (lf 3375481) (lf 8781541995173441486908) (lf 14429642899)) (node (lf 1515577) (lf 8264952078723155656732) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1117024662405972040) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284664) (lf 129751499767816) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14832345237) (lf 1116979578335592478) (lf 140753058660456) (lf 14832345237)) (node (lf 9298023808194401632412) (lf 8264952079822667284510) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15906709733) (lf 1044933529236733964) (lf 15906709733) (lf 15906709733)) (node (lf 9445881521099733975230) (lf 120955675049996) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1409359877) (lf 3440925) (lf 1071984262045827086) (lf 1409359877)) (node (lf 11745419427) (lf 139654083993726) (lf 11745419427) (lf 11745419427)) (node (lf 745539) (lf 1080989266169593896) (lf 745539) (lf 745539)) (node (lf 132507057873125) (lf 990906275217506384) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 1712269) (lf 3244369) (lf 114359544709146) (lf 1712269)) (node (lf 20401618984) (lf 9298194924635115274264) (lf 20401618984) (lf 20401618984)) (node (lf 122609976631495) (lf 8486529190285791756334) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023651) (lf 7674512142180183867400) (lf 2023651) (lf 2023651))) (node (node (lf 12416393365) (lf 3441023) (lf 9445669823322025230406) (lf 12416393365)) (node (lf 12416524441) (lf 1080969474154692636) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 9150621013826612281444) (lf 122610245099679) (lf 122610245099679)) (node (lf 16846250171) (lf 891789696731037708) (lf 16846250171) (lf 16846250171))) (node (node (lf 10671579287) (lf 1134999473396146216) (lf 10671579287) (lf 10671579287)) (node (lf 12819325103) (lf 9298122870339612098590) (lf 12819325103) (lf 12819325103)) (node (lf 108203214782563297027211302) (lf 127555362160654) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 141304359002361) (lf 738671705165299726) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1543577607) (lf 3309867) (lf 7674584206371291693076) (lf 1543577607)) (node (lf 128104447402121) (lf 9150287705672744402968) (lf 128104447402121) (lf 128104447402121)) (node (lf 6375989319) (lf 1135002775152721966) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538450182222) (lf 14899142750) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 29139004497941) (lf 3277151) (lf 9445777885523826507802) (lf 29139004497941)) (node (lf 93091568007182266614972436) (lf 6641584557038233780252) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14832853203) (lf 9150593965840568942644) (lf 14832853203) (lf 14832853203)) (node (lf 8389566549) (lf 9445426594857286320136) (lf 8389566549) (lf 8389566549))) (node (node (lf 10404369013426501148690) (lf 131951597019160) (lf 8781713137456840015942) (lf 10404369013426501148690)) (node (lf 35738222026805) (lf 9298122869240100470812) (lf 35738222026805) (lf 35738222026805)) (node (lf 1585337444088922192) (lf 1112497968739041288) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 141304224768189) (lf 9445399575458545303564) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 15101075613) (lf 837765197531136046) (lf 15101075613) (lf 15101075613)) (node (lf 17248559293) (lf 1026915284315570216) (lf 17248559293) (lf 17248559293)) (node (lf 66527500755017) (lf 936847139119169562) (lf 66527500755017) (lf 66527500755017)) (node (lf 9482770506747171700928) (lf 990876586591076366) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 9740205143286557491204) (lf 3424567) (lf 8117504222524730900500) (lf 9740205143286557491204)) (node (lf 163834346553378) (lf 8486258962213521129496) (lf 163834346553378) (lf 163834346553378)) (node (lf 1513262256791076936) (lf 1135023665873649748) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762366017710) (lf 1044957171353976926) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7822122132367603810436) (lf 3178861) (lf 8781587017975575740452) (lf 7822122132367603810436)) (node (lf 319511) (lf 131952939335708) (lf 319511) (lf 319511)) (node (lf 68725718556701) (lf 9298194943326812946490) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023543) (lf 8117459179931387346952) (lf 2023543) (lf 2023543))) (node (node (lf 51131384569869) (lf 1026906486276390940) (lf 8781695128555888640080) (lf 51131384569869)) (node (lf 103916399665325) (lf 1144046257217454108) (lf 103916399665325) (lf 103916399665325)) (node (lf 15772475619) (lf 1153019920025387016) (lf 15772475619) (lf 15772475619)) (node (lf 9445872513900345000124) (lf 8117414146134136815628) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 55528894308389) (lf 1116994971498381370) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 8264952085320225423400) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 1044933530847346724) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227913) (lf 990895278289027086) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138821) (lf 3424537) (lf 15570108430) (lf 1138821)) (node (lf 8412526040113556504708) (lf 1135030260728823904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 9298023796645367906344) (lf 14027399367) (lf 14027399367)) (node (lf 16040960235) (lf 1044943977214443590) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537246853) (lf 3227975) (lf 8707601877799440515098) (lf 10537246853)) (node (lf 7449468943) (lf 8265042148516679974936) (lf 7449468943) (lf 7449468943)) (node (lf 14832804051) (lf 8486340039101441851438) (lf 14832804051) (lf 14832804051)) (node (lf 958547) (lf 846751500762988552) (lf 958547) (lf 958547))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 127555966140476) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 9150395794262824747036) (lf 8120639541) (lf 8120639541)) (node (lf 69825364451359) (lf 1135039061855010902) (lf 69825364451359) (lf 69825364451359)) (node (lf 8523849851) (lf 8560280116893024223240) (lf 8523849851) (lf 8523849851))) (node (node (lf 103914386137229) (lf 783718703467708456) (lf 8707908158857985982556) (lf 103914386137229)) (node (lf 4362592303) (lf 9297969747952281223198) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 98416222961678) (lf 15638241445) (lf 15638241445)) (node (lf 70927023841401) (lf 130851279847436) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483200005) (lf 3440927) (lf 6051225691885624573972) (lf 2483200005)) (node (lf 15503515783) (lf 5829873772398985314328) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 1117024660258488360) (lf 1794255) (lf 1794255)) (node (lf 130307900350637) (lf 1112516665268830288) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 1543675923) (lf 3490133) (lf 9445669799132769419290) (lf 1543675923)) (node (lf 417827) (lf 6641539521041959993372) (lf 417827) (lf 417827)) (node (lf 1108007568553951430) (lf 7379535397975390371892) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056403) (lf 8781316786604770230280) (lf 2056403) (lf 2056403))) (node (node (lf 1269787) (lf 11543863363) (lf 129755660517446) (lf 1269787)) (node (lf 4094124059) (lf 7822320292945868685340) (lf 4094124059) (lf 4094124059)) (node (lf 8265145767599913156766) (lf 9298276032309361573990) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 68727732019293) (lf 999876089398542348) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14966841503) (lf 105564660129856) (lf 14966841503) (lf 14966841503)) (node (lf 17114325167) (lf 9298167906335885885470) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777063) (lf 130853897093134) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358969585) (lf 9932275726) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 2617368583) (lf 3244337) (lf 8781388850795878055956) (lf 2617368583)) (node (lf 128105521160329) (lf 6641539518842936737816) (lf 128105521160329) (lf 128105521160329)) (node (lf 6375989263) (lf 131953476337716) (lf 6375989263) (lf 6375989263)) (node (lf 132507192090855) (lf 15838666860) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46732801187861) (lf 3440993) (lf 7674737337554715590692) (lf 46732801187861)) (node (lf 101716973625493) (lf 8264898035527627112476) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846151899) (lf 9298276004821570879540) (lf 16846151899) (lf 16846151899)) (node (lf 7852433461) (lf 90169080578056) (lf 7852433461) (lf 7852433461))) (node (node (lf 8043618171440365453450) (lf 711654512359882780) (lf 127557308317776) (lf 8043618171440365453450)) (node (lf 68723570860085) (lf 1080987066340999196) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345490641) (lf 1112503466297262088) (lf 141302345490641) (lf 141302345490641)) (node (lf 141304224719085) (lf 84671790792716) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008911880251736216) (lf 1008901983371526190) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 680003) (lf 6862972514117985091624) (lf 680003) (lf 680003)) (node (lf 66527500738601) (lf 16577151002) (lf 66527500738601) (lf 66527500738601)) (node (lf 9482761497348356702400) (lf 1071941381091704846) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 11342520455) (lf 3359035) (lf 8781587009179482718228) (lf 11342520455)) (node (lf 130304812884109) (lf 9297942723055982067736) (lf 130304812884109) (lf 130304812884109)) (node (lf 16174948559) (lf 1035951071141085280) (lf 16174948559) (lf 16174948559)) (node (lf 9372022478413690945710) (lf 1153049059969204328) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230220957885309060) (lf 3342701) (lf 127554355527716) (lf 7822230220957885309060)) (node (lf 1515687) (lf 6641611578635998052380) (lf 1515687) (lf 1515687)) (node (lf 12839492372788973043740) (lf 1080987068756918336) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974935) (lf 8781541966586139164680) (lf 974935) (lf 974935))) (node (node (lf 10478164998020038557708) (lf 1134992877333479452) (lf 9445804936808404729936) (lf 10478164998020038557708)) (node (lf 106115557138605) (lf 6641584558137745408030) (lf 106115557138605) (lf 106115557138605)) (node (lf 1876069) (lf 806234502648332300) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 8191246158425383026700) (lf 2089087) (lf 2089087))) (node (node (lf 10773348927598900822020) (lf 1026926277485690944) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 118210990497927) (lf 9150395800859894513704) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899561) (lf 12617932860) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195149) (lf 13288128526) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 1071965570347876366) (lf 155653)) (node (lf 99517413499043) (lf 1035937874786959432) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177416278150) (lf 8264979106917989695528) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835670185) (lf 1044938479656304700) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 11342651529) (lf 3178813) (lf 129752305074196) (lf 11342651529)) (node (lf 1062952877763625100) (lf 8486313005409049673752) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1080987069898670280) (lf 138554572636284) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507192074449) (lf 5460866824533992112136) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080563207) (lf 3309935) (lf 8707854084876131860516) (lf 2080563207)) (node (lf 1466519) (lf 8486285986010308657180) (lf 1466519) (lf 1466519)) (node (lf 123709890928797) (lf 1117024661869101120) (lf 123709890928797) (lf 123709890928797)) (node (lf 2039929) (lf 8560226073697495678984) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 810734803673841694) (lf 140752253354076) (lf 86322065875085)) (node (lf 103915996946589) (lf 9150341752166807830558) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307766132963) (lf 9395658764) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304358887647) (lf 114358605185036) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335431) (lf 3195163) (lf 1062970465587003406) (lf 1335431)) (node (lf 6912532515) (lf 1117018061242564708) (lf 6912532515) (lf 6912532515)) (node (lf 128106595147913) (lf 1080980470076440616) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764565946594) (lf 1153057307581481030) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1215997190170861574) (lf 3162443) (lf 8781496940485470027802) (lf 1215997190170861574)) (node (lf 130854635823270) (lf 8486511163792654336024) (lf 130854635823270) (lf 130854635823270)) (node (lf 134705007206549) (lf 8486403089496225153070) (lf 134705007206549) (lf 134705007206549)) (node (lf 111830139851395718072385586) (lf 999873890375286792) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1261038683667218452) (lf 3375485) (lf 8781641074365243818044) (lf 1261038683667218452)) (node (lf 8120639513) (lf 8264979100320919928860) (lf 8120639513) (lf 8120639513)) (node (lf 123710025195735) (lf 1117024664016584800) (lf 123710025195735) (lf 123710025195735)) (node (lf 17114833147) (lf 8781650052977196253192) (lf 17114833147) (lf 17114833147))) (node (node (lf 1302559) (lf 900812293779554344) (lf 1302559) (lf 1302559)) (node (lf 8523341883) (lf 9150422816960100646942) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229092) (lf 135802974158862) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70927023611969) (lf 8781641047976964751372) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074117765) (lf 3260709) (lf 8117261028144852451348) (lf 11074117765)) (node (lf 2751766537) (lf 6862891440528599253016) (lf 2751766537) (lf 2751766537)) (node (lf 1925259) (lf 810743601981456430) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 1153035865829670992) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161191059) (lf 3539287) (lf 130852219371546) (lf 14161191059)) (node (lf 1466515) (lf 8412426952121298173980) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 1080966177230372916) (lf 6376104027) (lf 6376104027)) (node (lf 9224480056518695862450) (lf 7674539163777948139528) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738724379) (lf 711652308504789016) (lf 8781641079862801956934) (lf 50031738724379)) (node (lf 138001394393243) (lf 9150485866255372320796) (lf 138001394393243) (lf 138001394393243)) (node (lf 1843297) (lf 806221308240166920) (lf 1843297) (lf 1843297)) (node (lf 68727329366109) (lf 6936642381429482881036) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15100797081) (lf 125355869429860) (lf 15100797081) (lf 15100797081)) (node (lf 4362575929) (lf 1135039058096914462) (lf 4362575929) (lf 4362575929)) (node (lf 9076870068535266394278) (lf 846775146168942612) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751809) (lf 1071938082556772366) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 108861583835156) (lf 13355901063)) (node (lf 1044936279962452104) (lf 8412426949922274918424) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14966972615) (lf 1135009372222488634) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735759) (lf 16577839214) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 117108525670547) (lf 3539301) (lf 8781541981979301953572) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 9297915703657241051164) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1810525) (lf 8486457139288823463994) (lf 1810525) (lf 1810525)) (node (lf 16980549861) (lf 9445471630853560107016) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237069845) (lf 783712101566103580) (lf 8560280156475442823248) (lf 51129237069845)) (node (lf 68723570810909) (lf 1080989265364287516) (lf 68723570810909) (lf 68723570810909)) (node (lf 17248821469) (lf 990890333439754248) (lf 17248821469) (lf 17248821469)) (node (lf 141304224522429) (lf 9445426597056309575692) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 319523) (lf 1144009972192886830) (lf 319523) (lf 319523)) (node (lf 14228717700) (lf 8486285992607378423848) (lf 14228717700) (lf 14228717700)) (node (lf 132506789404901) (lf 936847139790258212) (lf 132506789404901) (lf 132506789404901)) (node (lf 3260675) (lf 11006148622) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 286727) (lf 3293455) (lf 999913472794427406) (lf 286727)) (node (lf 125905424130181) (lf 1135023663659057236) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729796874311) (lf 9150422822457658785832) (lf 57729796874311) (lf 57729796874311)) (node (lf 9150666052579047833768) (lf 936857582130823238) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155211) (lf 3375425) (lf 8707854076080038838292) (lf 1155211)) (node (lf 385039) (lf 7896044216647034552344) (lf 385039) (lf 385039)) (node (lf 14295916691) (lf 6862999539014284247086) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347153) (lf 76974940848136) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893319) (lf 3424627) (lf 108864268189756) (lf 10268893319)) (node (lf 1368215) (lf 7084360458003596869660) (lf 1368215) (lf 1368215)) (node (lf 1135030266232520860) (lf 9372081002112122585152) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 13872528070710259417144) (lf 120955406614536) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 121508719730843) (lf 1008893187278503966) (lf 140752387571806) (lf 121508719730843)) (node (lf 7084401006900703232156) (lf 1144008873956327454) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 130307497681061) (lf 990890333708189708) (lf 130307497681061) (lf 130307497681061)) (node (lf 140203773386943) (lf 8707800028486463782924) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 729663413244969092) (lf 3326235) (lf 1062971565098647566) (lf 729663413244969092)) (node (lf 11745435815) (lf 1135033559263707238) (lf 11745435815) (lf 11745435815)) (node (lf 1044949476249747592) (lf 9298167911833444024360) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 200119438647402) (lf 16577593424) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 9961593105864873598982) (lf 3342667) (lf 8560181047596826542106) (lf 9961593105864873598982)) (node (lf 167130062766120) (lf 9150611964845915668504) (lf 167130062766120) (lf 167130062766120)) (node (lf 52232641470535) (lf 8486511175887282241582) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007251) (lf 1152996279987585032) (lf 2007251) (lf 2007251))) (node (node (lf 84122774184073) (lf 3539325) (lf 8560226107782356140102) (lf 84122774184073)) (node (lf 16711622837) (lf 9150422815860589019164) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862863) (lf 9372063005305799114848) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114816747) (lf 8781713103371979554824) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551816850382935736334) (lf 131952670171176) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953575611) (lf 8265096195010743402526) (lf 12953575611) (lf 12953575611)) (node (lf 108203214782563847118798886) (lf 1466382) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 70926620958785) (lf 8781695091172493295628) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1351813) (lf 3162411) (lf 9445426601454356086804) (lf 1351813)) (node (lf 89464347826474012186542088) (lf 8412417942723020161048) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6376005711) (lf 1035923583350390830) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598572) (lf 16577691740) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 7748434236364146507923) (lf 3293533) (lf 9445723842328297963546) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 9371657643955939688476) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6107586587) (lf 1080973873811882036) (lf 6107586587) (lf 6107586587)) (node (lf 8121131093) (lf 8559982879317617229832) (lf 8121131093) (lf 8121131093))) (node (node (lf 10404368998033204142098) (lf 837753102903230488) (lf 8781650087062056714310) (lf 10404368998033204142098)) (node (lf 1126003273486450842) (lf 8412679153700431380508) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010313297) (lf 1112473779482869768) (lf 70925010313297) (lf 70925010313297)) (node (lf 114852675792889672658288700) (lf 8117234002149041668108) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1286297) (lf 138550008840259) (lf 1286297) (lf 1286297)) (node (lf 12953575613) (lf 837764099965665320) (lf 12953575613) (lf 12953575613)) (node (lf 66527500755045) (lf 1071955127537877012) (lf 66527500755045) (lf 66527500755045)) (node (lf 141303956250817) (lf 891797393312530446) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 22541666164741) (lf 3522869) (lf 8781541973183208931348) (lf 22541666164741)) (node (lf 163831125229602) (lf 6641584554839210524696) (lf 163831125229602) (lf 163831125229602)) (node (lf 1712209) (lf 1144019870012129344) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 1044956071842349148) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117110136316053) (lf 3457383) (lf 8191291207615796346916) (lf 117110136316053)) (node (lf 516153) (lf 900814493943660572) (lf 516153) (lf 516153)) (node (lf 68725987057749) (lf 8486529196882861523002) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547829) (lf 8560136001704948105224) (lf 16443547829) (lf 16443547829))) (node (node (lf 33537050976269) (lf 900805696709787676) (lf 8560289163674697580624) (lf 33537050976269)) (node (lf 11658900734477227950108) (lf 9298194926834138529820) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15504023779) (lf 1112518859460280328) (lf 15504023779) (lf 15504023779)) (node (lf 139104127525053) (lf 8707601870102859120652) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15235080355) (lf 1008908580441292858) (lf 15235080355) (lf 15235080355)) (node (lf 1630279) (lf 9371729708147047514152) (lf 1630279) (lf 1630279)) (node (lf 132506789404873) (lf 11006828580) (lf 132506789404873) (lf 132506789404873)) (node (lf 3383707) (lf 1153011673150554126) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548899) (lf 3277077) (lf 1153035862406725646) (lf 548899)) (node (lf 8412526040113757855906) (lf 131956428857440) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1477224663142154248) (lf 8265006128515753967656) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 893035) (lf 990900775847247923) (lf 893035) (lf 893035))) (node (node (lf 17985282052) (lf 3522881) (lf 7674584209669826576410) (lf 17985282052)) (node (lf 3154436111) (lf 9150422813661565763608) (lf 3154436111) (lf 3154436111)) (node (lf 981902380739747986) (lf 7822257252446690033710) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1153054011731837136) (lf 666607512983814152) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10671546503) (lf 3408249) (lf 114361826410556) (lf 10671546503)) (node (lf 4362543157) (lf 8412526031313100505116) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 1135039060915486792) (lf 69825498701911) (lf 69825498701911)) (node (lf 1121531563521933496) (lf 130851011411976) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684861581) (lf 1134993976845107230) (lf 130857722298476) (lf 12684861581)) (node (lf 9298010295745849426076) (lf 8412526032412612132894) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 130307766132901) (lf 1062947927746248716) (lf 130307766132901) (lf 130307766132901)) (node (lf 9445881518900173848766) (lf 122055186694156) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 1153049056546455566) (lf 2483101701)) (node (lf 15503515811) (lf 1135043454868357240) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 9298185926231953539112) (lf 876611) (lf 876611)) (node (lf 139104396091627) (lf 1112510068198965328) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1712265) (lf 3260753) (lf 8117504225823265783834) (lf 1712265)) (node (lf 1466419) (lf 1135039057694261272) (lf 1466419) (lf 1466419)) (node (lf 122609976631447) (lf 9150611976940543574062) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023635) (lf 81372987424776) (lf 2023635) (lf 2023635))) (node (node (lf 101715094446217) (lf 3277185) (lf 120959567364166) (lf 101715094446217)) (node (lf 16711622825) (lf 9150449837458353291292) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579599) (lf 1117024664285020260) (lf 140202699579599) (lf 140202699579599)) (node (lf 16846119099) (lf 936825693675831308) (lf 16846119099) (lf 16846119099))) (node (node (lf 12819095707) (lf 95669055479854) (lf 12819095707) (lf 12819095707)) (node (lf 12819325087) (lf 8412724190796216795166) (lf 12819325087) (lf 12819325087)) (node (lf 131407277777123) (lf 129749620252686) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002353) (lf 846758097832804366) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 90169885884436) (lf 2617319431)) (node (lf 101716168319113) (lf 9297861658262689251352) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449731143) (lf 1144009974407479342) (lf 7449731143) (lf 7449731143)) (node (lf 13503516619794991923246) (lf 16577708126) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 46731190542357) (lf 3318163) (lf 7305757420083579682852) (lf 46731190542357)) (node (lf 93091568025196665124454420) (lf 6862945485923151052828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 16846135515) (lf 9298167918430513791028) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 6936714436824497684488) (lf 8389566517) (lf 8389566517))) (node (node (lf 6862900449933387776138) (lf 1116976279800709144) (lf 9445795924111591833670) (lf 6862900449933387776138)) (node (lf 35738222026781) (lf 9371909845535072895004) (lf 35738222026781) (lf 35738222026781)) (node (lf 123710025212113) (lf 936823494652878856) (lf 123710025212113) (lf 123710025212113)) (node (lf 139105067180253) (lf 6936669403027247153164) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1581209) (lf 864786795295408174) (lf 1581209) (lf 1581209)) (node (lf 17248559289) (lf 131952939434024) (lf 17248559289) (lf 17248559289)) (node (lf 66527500754985) (lf 10335182874) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506747171569856) (lf 999883785980035086) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9740205152082650513412) (lf 3473719) (lf 8191291198819703324692) (lf 9740205152082650513412)) (node (lf 103915460010125) (lf 1080956279746527256) (lf 103915460010125) (lf 103915460010125)) (node (lf 184723389923400) (lf 1008923975818674262) (lf 184723389923400) (lf 184723389923400)) (node (lf 8855513644349823500462) (lf 1071978769118249054) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7822230220957885309074) (lf 3195245) (lf 9445669804630327558180) (lf 7822230220957885309074)) (node (lf 93696104730989123072213014) (lf 1116987276057837596) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 12839492374438441861204) (lf 1135039059975962682) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 991351) (lf 8191246156226359771144) (lf 991351) (lf 991351))) (node (node (lf 10478020865789331144716) (lf 1035913685531148316) (lf 9445777915210640457808) (lf 10478020865789331144716)) (node (lf 103916399665309) (lf 9298275991627431346204) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504007331) (lf 98415686041612) (lf 15504007331) (lf 15504007331)) (node (lf 9445872513899808129212) (lf 7674737324360576057356) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10773132748219717271556) (lf 1135009370007896122) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 98531217785703672605851654) (lf 8412526037910170271784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388489) (lf 1062947929356861476) (lf 132506789388489) (lf 132506789388489)) (node (lf 3293449) (lf 1044938474622779406) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204357) (lf 3473689) (lf 15838576654) (lf 1204357)) (node (lf 8412526040113757855876) (lf 1135030259721961539) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15638012103) (lf 9371810772940340330536) (lf 15638012103) (lf 15638012103)) (node (lf 15906726115) (lf 1112516664597741638) (lf 15906726115) (lf 15906726115))) (node (node (lf 11611119757) (lf 3293511) (lf 7305757414586021543962) (lf 11611119757)) (node (lf 12752117926) (lf 9298059816646293913624) (lf 12752117926) (lf 12752117926)) (node (lf 121510330785941) (lf 1080966176827719726) (lf 121510330785941) (lf 121510330785941)) (node (lf 1007715) (lf 891787497707782152) (lf 1007715) (lf 1007715))) (node (node (lf 1253401) (lf 3506553) (lf 129754989428796) (lf 1253401)) (node (lf 4362543145) (lf 9297969746852769595420) (lf 4362543145) (lf 4362543145)) (node (lf 69825364418591) (lf 1080989269927690336) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615675) (lf 8707854069482969071624) (lf 8389615675) (lf 8389615675))) (node (node (lf 121506572181645) (lf 783718698635870248) (lf 9445777921807710224476) (lf 121506572181645)) (node (lf 4362592287) (lf 7379535385880762466334) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 98417296834574) (lf 16443613413) (lf 16443613413)) (node (lf 70927023841377) (lf 140746884644876) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 6936669407425293664276) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 6198808653873847435288) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 1135039058768003112) (lf 1925327) (lf 1925327)) (node (lf 139104127639725) (lf 1062963873282097232) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1812111379) (lf 3359063) (lf 120956614574106) (lf 1812111379)) (node (lf 417811) (lf 6862900449926877265948) (lf 417811) (lf 417811)) (node (lf 1108007568553951382) (lf 7822257255745224917044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 9445399573259522048008) (lf 2056371) (lf 2056371))) (node (node (lf 17044376608787) (lf 105562444947520) (lf 130855172161606) (lf 17044376608787)) (node (lf 4228341787) (lf 7896107269240841109532) (lf 4228341787) (lf 4228341787)) (node (lf 9371954918371161194654) (lf 1135043461646352504) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 68727732019261) (lf 1044912086343335948) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 999903581552459926) (lf 109962706640968) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325151) (lf 8486529181489698734110) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 140749501890574) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969537) (lf 990873288056143886) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 4764852231) (lf 3260721) (lf 103364025614356) (lf 4764852231)) (node (lf 828755251310133384) (lf 6862900447727854010392) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 7449731087) (lf 1135006073687605300) (lf 7449731087) (lf 7449731087)) (node (lf 140203907735787) (lf 16577822828) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83417800140907063963435012) (lf 3490145) (lf 108862657576996) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 8412471988117571960860) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967070875) (lf 8265006138411358617658) (lf 14967070875) (lf 14967070875)) (node (lf 16980582645) (lf 8117306057544056471560) (lf 16980582645) (lf 16980582645))) (node (node (lf 8043618172539877081226) (lf 711654507528044572) (lf 129756331606096) (lf 8043618172539877081226)) (node (lf 68723570860061) (lf 9150593952646429409308) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101321425) (lf 9127223304) (lf 15101321425) (lf 15101321425)) (node (lf 141304224719069) (lf 8117261023746805940236) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1335331) (lf 1026916381881040942) (lf 1335331) (lf 1335331)) (node (lf 811075) (lf 7084333443002902364200) (lf 811075) (lf 811075)) (node (lf 66527500509225) (lf 1044933530176258074) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162371) (lf 1153006175592333326) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13490004103) (lf 3391803) (lf 9445669795834234535956) (lf 13490004103)) (node (lf 103365704188044) (lf 6862999526919656341528) (lf 103365704188044) (lf 103365704188044)) (node (lf 132506252353737) (lf 1117015864433901664) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192107241) (lf 1071986465699643500) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237015) (lf 3162479) (lf 129753378816036) (lf 1237015)) (node (lf 1515671) (lf 6862972507520915324956) (lf 1515671) (lf 1515671)) (node (lf 123709890978005) (lf 9150593972437638709312) (lf 123709890978005) (lf 123709890978005)) (node (lf 2040055) (lf 9445624753240890982408) (lf 2040055) (lf 2040055))) (node (node (lf 10537361557) (lf 1144000076588236828) (lf 122060555403356) (lf 10537361557)) (node (lf 106115557138589) (lf 6862945487022662680606) (lf 106115557138589) (lf 106115557138589)) (node (lf 59930430971941) (lf 846775145632071692) (lf 59930430971941) (lf 59930430971941)) (node (lf 115457138711704186634747966) (lf 8560181039900245147660) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10773348927599102173188) (lf 131954281373760) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 127007083520135) (lf 9297969753449839362088) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108474212521) (lf 12617441340) (lf 128108474212521) (lf 128108474212521)) (node (lf 3244301) (lf 990900775847247886) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 286725) (lf 3211535) (lf 1153030364848504846) (lf 286725)) (node (lf 99517413531813) (lf 131954818244680) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575462789254) (lf 8412553059507934543912) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 9150666052579048063144) (lf 1071960077420576828) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13490135177) (lf 3277117) (lf 130851816718356) (lf 13490135177)) (node (lf 1433647) (lf 9297969744653746339864) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1135043457082949752) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363537) (lf 5682227753418909384712) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 5838725143) (lf 3342703) (lf 8707863092075386617892) (lf 5838725143)) (node (lf 1564839) (lf 1080959578549895196) (lf 1564839) (lf 1564839)) (node (lf 139103053717661) (lf 1135039060378615872) (lf 139103053717661) (lf 139103053717661)) (node (lf 113643749955258445950943288) (lf 8707800026287440527368) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 103914386186389) (lf 837756401438113822) (lf 127558247841886) (lf 103914386186389)) (node (lf 139100905971885) (lf 9297915704756752678942) (lf 139100905971885) (lf 139100905971885)) (node (lf 15638241507) (lf 12013633548) (lf 15638241507) (lf 15638241507)) (node (lf 141304358887615) (lf 8117504218126684389388) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1204363) (lf 3244315) (lf 1071977664975962126) (lf 1204363)) (node (lf 6912598055) (lf 1135032459752079460) (lf 6912598055) (lf 6912598055)) (node (lf 15638077641) (lf 8486511172588747358248) (lf 15638077641) (lf 15638077641)) (node (lf 1941613) (lf 13959299123) (lf 1941613) (lf 1941613))) (node (node (lf 1216014782356905990) (lf 3195211) (lf 7674737332057157451802) (lf 1216014782356905990)) (node (lf 130854635823270) (lf 9150593950447406153752) (lf 130854635823270) (lf 130854635823270)) (node (lf 16443416725) (lf 1080973873409228846) (lf 16443416725) (lf 16443416725)) (node (lf 2023669) (lf 1044909887320080392) (lf 2023669) (lf 2023669))) (node (node (lf 1261038683667218440) (lf 3391869) (lf 114362497499206) (lf 1261038683667218440)) (node (lf 12953526453) (lf 8412553052910864777244) (lf 12953526453) (lf 12953526453)) (node (lf 140202833862875) (lf 1135039062526099552) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599019) (lf 9445732839631948070920) (lf 16980599019) (lf 16980599019))) (node (node (lf 17044242358287) (lf 1008898684836642856) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228243487) (lf 9297996769550045495326) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 114361222430734) (lf 1892455) (lf 1892455)) (node (lf 70926889590881) (lf 9445723834631716569100) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1155205) (lf 3309861) (lf 8559982885914686996500) (lf 1155205)) (node (lf 7046766629) (lf 7379400274593406222360) (lf 7046766629) (lf 7046766629)) (node (lf 128657491869834) (lf 837765199745728558) (lf 128657491869834) (lf 128657491869834)) (node (lf 1135039063399416036) (lf 14764703795) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10403111059) (lf 3178845) (lf 140747824168986) (lf 10403111059)) (node (lf 1482805) (lf 8486213928416270598172) (lf 1482805) (lf 1482805)) (node (lf 6241869851) (lf 9150422829054728552500) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 84671522357256) (lf 2007157) (lf 2007157))) (node (node (lf 32437673615379) (lf 756688309610414104) (lf 9445723866517553774662) (lf 32437673615379)) (node (lf 855787295844221082) (lf 9298059818845317169180) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690051153) (lf 98415417606152) (lf 53332690051153) (lf 53332690051153)) (node (lf 68727329366077) (lf 7305577262904345001996) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1581215) (lf 16107536523) (lf 1581215) (lf 1581215)) (node (lf 8657575997) (lf 9298275992726942973982) (lf 8657575997) (lf 8657575997)) (node (lf 9076843046387410583718) (lf 936847138716516372) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304224686305) (lf 1153002877057400846) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 8117459186528457113620) (lf 13356032135)) (node (lf 3959808035) (lf 8486213926217247342616) (lf 3959808035) (lf 3959808035)) (node (lf 16040714439) (lf 1008911881190768704) (lf 16040714439) (lf 16040714439)) (node (lf 140203907735727) (lf 17180917811) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 117110136283283) (lf 3359079) (lf 9445624768634053771300) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 810742501396086812) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057755) (lf 8486511182484352008250) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549845) (lf 7305757404690416893960) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537051025421) (lf 810733704162213916) (lf 8707854109065387671632) (lf 33537051025421)) (node (lf 11658630518499585720348) (lf 9150611967044938924060) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 17248821457) (lf 1044933528968298504) (lf 17248821457) (lf 17248821457)) (node (lf 139104664527069) (lf 7305649320498383061004) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 811043) (lf 1008905281906409524) (lf 811043) (lf 811043)) (node (lf 15302459524) (lf 1080959579355201576) (lf 15302459524) (lf 15302459524)) (node (lf 136904835916005) (lf 1112503468176310308) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 990882084149297166) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3326223) (lf 1044949469739221006) (lf 548871)) (node (lf 99517413499013) (lf 1008923973604081750) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120453641) (lf 9297996775047603634216) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052578913616040) (lf 1112503470458011718) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 1269899) (lf 3408193) (lf 9445723839029763080212) (lf 1269899)) (node (lf 909359) (lf 8264979098121896673304) (lf 909359) (lf 909359)) (node (lf 14698602707) (lf 8264952088618760306734) (lf 14698602707) (lf 14698602707)) (node (lf 141303419314385) (lf 8117197971152999383048) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14429659287) (lf 3473779) (lf 8117459208518689669180) (lf 14429659287)) (node (lf 2023591) (lf 7379508363183486566428) (lf 2023591) (lf 2023591)) (node (lf 1135028616763703452) (lf 1080987069293789256) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058410315284712) (lf 122054918258696) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10537312397) (lf 1026907585788018718) (lf 129757942218856) (lf 10537312397)) (node (lf 9298023808194401697964) (lf 7895990176750040891422) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789605) (lf 1112510063635562508) (lf 15369789605) (lf 15369789605)) (node (lf 9445881521099734106334) (lf 8781587004781436207116) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3375389) (lf 1071978764487606286) (lf 1089541)) (node (lf 11342766215) (lf 136355549110392) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 9371954888128416448552) (lf 745551) (lf 745551)) (node (lf 1639378441399517284) (lf 990906273405468723) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1155209) (lf 3178833) (lf 8707755000186771390490) (lf 1155209)) (node (lf 20401471528) (lf 9298185917435860516888) (lf 20401471528) (lf 20401471528)) (node (lf 12618104422856248672278) (lf 1080987067548958766) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007219) (lf 6051198663690790535176) (lf 2007219) (lf 2007219))) (node (node (lf 10268893321) (lf 3359103) (lf 8707800060372300988486) (lf 10268893321)) (node (lf 12953526441) (lf 9297996768450533867548) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 9372081019704308629600) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816731) (lf 9445795890026731372552) (lf 17114816731) (lf 17114816731))) (node (node (lf 10551960982613777399830) (lf 1116985074618228776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575599) (lf 8265105202209998159902) (lf 12953575599) (lf 12953575599)) (node (lf 108203214755541699262988326) (lf 974862) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 14167680482238421467200) (lf 8781713105571002810380) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 1105927) (lf 3195179) (lf 6936714443421567451156) (lf 1105927)) (node (lf 92919941079177) (lf 8486204919017992585240) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449747535) (lf 131953073684526) (lf 7449747535) (lf 7449747535)) (node (lf 1135039063399366828) (lf 14898937907) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 1220629) (lf 3342685) (lf 8707863086577828479002) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 774711505353768988) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8255135771) (lf 9298122882434240004148) (lf 8255135771) (lf 8255135771)) (node (lf 8121131061) (lf 8707556831907562078216) (lf 8121131061) (lf 8121131061))) (node (node (lf 10404369013426501156891) (lf 864774700667502616) (lf 9445732873716808532038) (lf 10404369013426501156891)) (node (lf 1126004372998078618) (lf 8486466129995403804700) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585320401457348688) (lf 806234502379896840) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 114852565098911132447113276) (lf 8559955859918876213260) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1581213) (lf 139649520590974) (lf 1581213) (lf 1581213)) (node (lf 17248559295) (lf 864785697729937448) (lf 17248559295) (lf 17248559295)) (node (lf 57731273498697) (lf 846775146571595802) (lf 57731273498697) (lf 57731273498697)) (node (lf 141303419248833) (lf 936833390257324046) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 40134926082057) (lf 3359031) (lf 9445624759837960749076) (lf 40134926082057)) (node (lf 163834346455074) (lf 6862945483724127797272) (lf 163834346455074) (lf 163834346455074)) (node (lf 53331750412361) (lf 131954818515016) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452463) (lf 1112518865097424988) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136348821) (lf 3539303) (lf 8560226089090658467876) (lf 117110136348821)) (node (lf 466967) (lf 954857689472204828) (lf 466967) (lf 466967)) (node (lf 53332555767837) (lf 9150611983537613340730) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443416757) (lf 7674737322161552801800) (lf 16443416757) (lf 16443416757))) (node (node (lf 51129237020685) (lf 954848892238331932) (lf 8707863116264642429008) (lf 51129237020685)) (node (lf 106115557187765) (lf 1117024659453181980) (lf 106115557187765) (lf 106115557187765)) (node (lf 15772459235) (lf 1071955126732570632) (lf 15772459235) (lf 15772459235)) (node (lf 9445872513900345131228) (lf 7305757406889440149516) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1017911383462019235) (lf 1026922978950807610) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 56630687899719) (lf 6862999535715749363752) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404841) (lf 990890335318802468) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178761) (lf 891816085010481166) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 9518817198302440767492) (lf 3375385) (lf 14764703758) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 131956428505155) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12101532530700077023240) (lf 1080969474959999016) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 909419) (lf 990900777659367494) (lf 909419) (lf 909419))) (node (node (lf 17985404941) (lf 3547567) (lf 90170288537626) (lf 17985404941)) (node (lf 7449468967) (lf 9297996766251510611992) (lf 7449468967) (lf 7449468967)) (node (lf 1744981) (lf 8264979110216524578862) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804368) (lf 693629111150690312) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14429708439) (lf 3424633) (lf 120958896275516) (lf 14429708439)) (node (lf 3825639465) (lf 8486313007608072929308) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 1144046260170244168) (lf 53332690001951) (lf 53332690001951)) (node (lf 1153058410315186360) (lf 140746616209416) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14832345229) (lf 1144001176099864606) (lf 140753327095916) (lf 14832345229)) (node (lf 9298023808193998979228) (lf 8486313008707584557086) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443580645) (lf 1071955127001006092) (lf 16443580645) (lf 16443580645)) (node (lf 9408965512754617893054) (lf 127552744914956) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1071986461069115406) (lf 1409392645)) (node (lf 11745419399) (lf 1144050654123114616) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 1080990365681238056) (lf 876635) (lf 876635)) (node (lf 132507057873069) (lf 999913478498795600) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13959790728) (lf 3293521) (lf 8707800036183045177370) (lf 13959790728)) (node (lf 434227) (lf 6198817663272125448220) (lf 434227) (lf 434227)) (node (lf 118211661586583) (lf 9150620984139798331438) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 8117233999950018412552) (lf 2023603) (lf 2023603))) (node (node (lf 12416393353) (lf 3342721) (lf 122059079008326) (lf 12416393353)) (node (lf 16711622809) (lf 9298023790048298139676) (lf 16711622809) (lf 16711622809)) (node (lf 140202699579551) (lf 9298276031209849946212) (lf 140202699579551) (lf 140202699579551)) (node (lf 9372081034554964132026) (lf 9395355660) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 14966579355) (lf 98967590363188) (lf 14966579355) (lf 14966579355)) (node (lf 17114325179) (lf 8486511167091189219358) (lf 17114325179) (lf 17114325179)) (node (lf 128108608643271) (lf 129754385448974) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002337) (lf 891794094777597966) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 8191093040436098662420) (lf 4764803079)) (node (lf 128105521160357) (lf 6198817661073102192664) (lf 128105521160357) (lf 128105521160357)) (node (lf 5302181903) (lf 837768498280611892) (lf 5302181903) (lf 5302181903)) (node (lf 13503584176538449985582) (lf 15570108467) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 29138736029701) (lf 3342687) (lf 103365099356196) (lf 29138736029701)) (node (lf 103916265447589) (lf 7084306414808068325404) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832853147) (lf 9150620987438333214772) (lf 14832853147) (lf 14832853147)) (node (lf 7852564565) (lf 7305649318299359805448) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043492070650799079562) (lf 1134990678310223896) (lf 120960238452816) (lf 8043492070650799079562)) (node (lf 68723839311931) (lf 8412724189696705167388) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490653) (lf 936847137911209992) (lf 141302345490653) (lf 141302345490653)) (node (lf 139105067180221) (lf 7305604284502109274124) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1843353) (lf 900815592314437678) (lf 1843353) (lf 1843353)) (node (lf 1153027620231151800) (lf 1144008874627416104) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273269289) (lf 12013748250) (lf 57731273269289) (lf 57731273269289)) (node (lf 9482770506746634698944) (lf 1044919782924828686) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740205152083657170950) (lf 3506487) (lf 8560226080294565445652) (lf 9740205152083657170950)) (node (lf 130304812884133) (lf 9150341748868272947224) (lf 130304812884133) (lf 130304812884133)) (node (lf 184724396580942) (lf 1144031964640034902) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372026984762365821102) (lf 1062977067421630568) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 7822230218758660702340) (lf 3260781) (lf 120957285662756) (lf 7822230218758660702340)) (node (lf 1515699) (lf 1135001674567352348) (lf 1515699) (lf 1515699)) (node (lf 12839366271999406669852) (lf 9298276008120105762874) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1040503) (lf 8560181037701221892104) (lf 1040503) (lf 1040503))) (node (node (lf 10478164998020038606868) (lf 131951865454620) (lf 8781713142954398154832) (lf 10478164998020038606868)) (node (lf 139100906021045) (lf 9372062967922403770396) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772442787) (lf 806225706555179020) (lf 15772442787) (lf 15772442787)) (node (lf 9335178535360133824700) (lf 108861046964236) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10773348927599102173218) (lf 900825487919087680) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 98531217821735768159698950) (lf 8486313014205142695976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789388457) (lf 1071955128611618852) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326217) (lf 1071960072789655566) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 15972810766) (lf 1335429)) (node (lf 1368103) (lf 1144037459983581280) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 8265042157312772997160) (lf 13490512009) (lf 13490512009)) (node (lf 16846266603) (lf 1062958375723958342) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907278172292) (lf 3342663) (lf 103364428267546) (lf 774704907278172292)) (node (lf 130854635823270) (lf 8265105198911463276568) (lf 130854635823270) (lf 130854635823270)) (node (lf 14295916693) (lf 9150422825756193669166) (lf 14295916693) (lf 14295916693)) (node (lf 1007699) (lf 936823494652575752) (lf 1007699) (lf 1007699))) (node (node (lf 31337759285257) (lf 3539321) (lf 130854501072956) (lf 31337759285257)) (node (lf 4362543129) (lf 7084387479601361141788) (lf 4362543129) (lf 4362543129)) (node (lf 105785658228184424664186958) (lf 9150612004428334268512) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833435) (lf 8781641045777941495816) (lf 8523833435) (lf 8523833435))) (node (node (lf 121508719730837) (lf 810740296400142376) (lf 8781713149551467921500) (lf 121508719730837)) (node (lf 8523358271) (lf 8264979101420431556638) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 103366105989134) (lf 134706081079461) (lf 134706081079461)) (node (lf 70927023841345) (lf 8191345237617185357836) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 11074084997) (lf 3178789) (lf 7305604288900155785236) (lf 11074084997)) (node (lf 1384489) (lf 774704908015468568) (lf 1384489) (lf 1384489)) (node (lf 1695883) (lf 9298275998224501112872) (lf 1695883) (lf 1695883)) (node (lf 139104396091621) (lf 1112518864292118608) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1812127763) (lf 3408215) (lf 122056126218266) (lf 1812127763)) (node (lf 1482931) (lf 7379409283991684235292) (lf 1482931) (lf 1482931)) (node (lf 1108003719927611542) (lf 8264979113515059462196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 6051225685288554807304) (lf 1859795) (lf 1859795))) (node (node (lf 32437673631771) (lf 702645114081869848) (lf 140750776959046) (lf 32437673631771)) (node (lf 8254873627) (lf 8265042150715703230492) (lf 8254873627) (lf 8254873627)) (node (lf 9371954918371161129118) (lf 1144050660901109880) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70926889492573) (lf 1062926485121253388) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1302685) (lf 116559776407636) (lf 1302685) (lf 1302685)) (node (lf 9371810785588751483038) (lf 9150611968144450551838) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 131407143526599) (lf 806229005626982420) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358904033) (lf 999880487445102606) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 10134560903) (lf 3309873) (lf 8117414150532183326740) (lf 10134560903)) (node (lf 1044936279962468516) (lf 7379409281792660979736) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14027448519) (lf 864793394579767354) (lf 14027448519) (lf 14027448519)) (node (lf 140203907735783) (lf 15972810803) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980732527781374738436) (lf 3514795) (lf 8117459195324550135844) (lf 83418980732527781374738436)) (node (lf 134702859460773) (lf 8486258964412544385052) (lf 134702859460773) (lf 134702859460773)) (node (lf 14698569883) (lf 1080969476167958586) (lf 14698569883) (lf 14698569883)) (node (lf 16712114405) (lf 8191093033839028895752) (lf 16712114405) (lf 16712114405))) (node (node (lf 1286173) (lf 756690508633669660) (lf 130855843250256) (lf 1286173)) (node (lf 35738221977629) (lf 9298167905236374257692) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821471) (lf 12013600776) (lf 17248821471) (lf 17248821471)) (node (lf 141304224719037) (lf 8191048000041778364428) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2617548835) (lf 131953073414190) (lf 2617548835) (lf 2617548835)) (node (lf 15369674953) (lf 7379481348182792060968) (lf 15369674953) (lf 15369674953)) (node (lf 13282196222757368004648) (lf 846775147242684452) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3187075) (lf 846766893925957646) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001325703) (lf 3440955) (lf 120956211920916) (lf 92919001325703)) (node (lf 129754989961380) (lf 7896017195049270280216) (lf 129754989961380) (lf 129754989961380)) (node (lf 15101206729) (lf 1135030262943416416) (lf 15101206729) (lf 15101206729)) (node (lf 141303419363565) (lf 1112519965682810988) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080579607) (lf 3211631) (lf 130852890460196) (lf 2080579607)) (node (lf 2023609) (lf 7379481341585722294300) (lf 2023609) (lf 2023609)) (node (lf 139103053766869) (lf 9298167925027583557696) (lf 139103053766869) (lf 139103053766869)) (node (lf 2089207) (lf 114358336749576) (lf 2089207) (lf 2089207))) (node (node (lf 10537361549) (lf 756691608145297438) (lf 127558113624156) (lf 10537361549)) (node (lf 139101174472885) (lf 8264898036627138740254) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418583777378) (lf 891789696731340812) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 115457138711704186634616894) (lf 8707754992490189996044) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 95119098552483) (lf 1116998270033264704) (lf 95119098552483) (lf 95119098552483)) (node (lf 127008023044231) (lf 9371756729744811786280) (lf 127008023044231) (lf 127008023044231)) (node (lf 136905372803273) (lf 16577429564) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260685) (lf 999907975236206606) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 548869) (lf 3244303) (lf 13959299086) (lf 548869)) (node (lf 95119098552453) (lf 1008922874092453972) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035945575865442438) (lf 8486340035802906968104) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 8855486620552901755048) (lf 936857579513495603) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13490266249) (lf 3309885) (lf 140747421515796) (lf 13490266249)) (node (lf 385063) (lf 7379535382582227583000) (lf 385063) (lf 385063)) (node (lf 14430150867) (lf 1144050656337707128) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 6051162634893771505672) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10268893331) (lf 3482023) (lf 8781713118765142343716) (lf 10268893331)) (node (lf 1564823) (lf 9297942725255005323292) (lf 1564823) (lf 1564823)) (node (lf 1135030266232520916) (lf 1144046259633373248) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 13872528070710259515448) (lf 8781587002582412951560) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506572230805) (lf 864777999202385950) (lf 129757271130206) (lf 121506572230805)) (node (lf 139100905971869) (lf 963864888861179934) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108474425509) (lf 9396215820) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358756543) (lf 8191291194421656813580) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1335435) (lf 3277083) (lf 1153042459476590606) (lf 1335435)) (node (lf 6912532487) (lf 1144039659006836836) (lf 6912532487) (lf 6912532487)) (node (lf 14027399305) (lf 1080987067146305576) (lf 14027399305) (lf 14027399305)) (node (lf 1639378441399517284) (lf 13960110160) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1216014783430647814) (lf 3260747) (lf 108861986488346) (lf 1216014783430647814)) (node (lf 4362461225) (lf 9298167903037351002136) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269653364884) (lf 9150485876150976970798) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2056437) (lf 1062924286097997832) (lf 2056437) (lf 2056437))) (node (node (lf 1261038683667202056) (lf 3416479) (lf 8117504250012521594950) (lf 1261038683667202056)) (node (lf 12416622761) (lf 8486340029205837201436) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 1144046261780856928) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980599003) (lf 8707908112678497615880) (lf 16980599003) (lf 16980599003))) (node (node (lf 34636696870927) (lf 1026913083346157608) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 8265042151815214858270) (lf 8523341871) (lf 8523341871)) (node (lf 61029942616135) (lf 135803645329422) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889590849) (lf 8781650055176219508748) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 11074183301) (lf 3326245) (lf 8707556838504631844884) (lf 11074183301)) (node (lf 57727112224777) (lf 7895909108658213191704) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695823) (lf 900815594529030190) (lf 1695823) (lf 1695823)) (node (lf 1080994218402152620) (lf 14765416540) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14161207443) (lf 3195229) (lf 8191345245313766752282) (lf 14161207443)) (node (lf 31339638464533) (lf 9150296715071022415900) (lf 31339638464533) (lf 31339638464533)) (node (lf 8255168603) (lf 9297996781644673400884) (lf 8255168603) (lf 8255168603)) (node (lf 8389599349) (lf 8117261021547782684680) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738740763) (lf 94568201674776) (lf 8560289158177139441734) (lf 50031738740763)) (node (lf 1126004373065261234) (lf 8265096193911231774748) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329693) (lf 135798812950536) (lf 70925010329693) (lf 70925010329693)) (node (lf 68726792364093) (lf 7674512144379207122956) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1843359) (lf 136350985707640) (lf 1843359) (lf 1843359)) (node (lf 8657575993) (lf 783720904437121064) (lf 8657575993) (lf 8657575993)) (node (lf 9076870067985174806694) (lf 12013699092) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224686273) (lf 738675003700232206) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 891803995751907463) (lf 3473717) (lf 8560181044298291658772) (lf 891803995751907463)) (node (lf 7181033507) (lf 9150296712871999160344) (lf 7181033507) (lf 7181033507)) (node (lf 16040845519) (lf 1116998272247857216) (lf 16040845519) (lf 16040845519)) (node (lf 132507191861423) (lf 17180917879) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 99516339658901) (lf 3408231) (lf 114360215797796) (lf 99516339658901)) (node (lf 9002839869819446395028) (lf 837764099160358940) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332555816989) (lf 9150593969139103825978) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980549813) (lf 103363220307976) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069837) (lf 837755301926486044) (lf 8781641085360360095824) (lf 51129237069837)) (node (lf 11658900736126696767540) (lf 9298185919634883772444) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1153045214564942032) (lf 1112516660436992008) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 139104664527037) (lf 7674584201973245181964) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 11208532131) (lf 1026919680415924276) (lf 11208532131) (lf 11208532131)) (node (lf 125358554284164) (lf 9150368779262130241576) (lf 125358554284164) (lf 125358554284164)) (node (lf 128108608659625) (lf 11006271524) (lf 128108608659625) (lf 128108608659625)) (node (lf 3514795) (lf 999889283538255886) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286739) (lf 3195157) (lf 1062963868517138446) (lf 286739)) (node (lf 125906229502117) (lf 1144031962425442390) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 9371783751342576058408) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925227) (lf 13289021510) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3440961) (lf 8707908119275567382548) (lf 1155085)) (node (lf 3154436111) (lf 8412553050711841521688) (lf 3154436111) (lf 3154436111)) (node (lf 14430134419) (lf 8486313017503677579310) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 8190984947447971807240) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671546515) (lf 3252619) (lf 8560181066288524214332) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 7896017197248293535772) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232471708) (lf 1080990367828721736) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9445854497302812360888) (lf 127552476479496) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12684861589) (lf 131951999672350) (lf 130857453863016) (lf 12684861589)) (node (lf 9298023808194401697948) (lf 6862999530218191224862) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081112293) (lf 1044912086343639052) (lf 134706081112293) (lf 134706081112293)) (node (lf 9445881521099734106302) (lf 9445669791436188024844) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 872488965) (lf 3391773) (lf 1062977062656868366) (lf 872488965)) (node (lf 15503532199) (lf 138554572365948) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 8486529186987256873000) (lf 876623) (lf 876623)) (node (lf 200119438647396) (lf 990906279244038224) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 14026907785) (lf 3211601) (lf 9445624763136495632410) (lf 14026907785)) (node (lf 20401618990) (lf 9150620972045170425880) (lf 20401618990) (lf 20401618990)) (node (lf 12618104422856248573974) (lf 9150593962542034059310) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056439) (lf 7305577260705321746440) (lf 2056439) (lf 2056439))) (node (node (lf 10268876937) (lf 3383707) (lf 8781587036667273412678) (lf 10268876937)) (node (lf 16711688377) (lf 9371783744745506291740) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 1080990369707769956) (lf 140202699612375) (lf 140202699612375)) (node (lf 17114816699) (lf 693631310173945868) (lf 17114816699) (lf 17114816699))) (node (node (lf 10551960982613777367054) (lf 1134999474403246120) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114341567) (lf 9150548917749667250206) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118569510) (lf 2023438) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 14167680482238421270592) (lf 693635708220506126) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 7305649324896429572116) (lf 1006706695)) (node (lf 128104447402149) (lf 1080949682676662296) (lf 128104447402149) (lf 128104447402149)) (node (lf 5436465167) (lf 1116988376643207214) (lf 5436465167) (lf 5436465167)) (node (lf 1957999) (lf 14899634270) (lf 1957999) (lf 1957999))) (node (node (lf 29138736029715) (lf 3162463) (lf 8707908122574102265882) (lf 29138736029715)) (node (lf 93091568025198314593337364) (lf 6420223628153316507676) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967087323) (lf 8486511179185817124916) (lf 14967087323) (lf 14967087323)) (node (lf 8389566565) (lf 8781343808202534502408) (lf 8389566565) (lf 8389566565))) (node (node (lf 10404369013426366930962) (lf 1008889888743620632) (lf 9445777909713082318918) (lf 10404369013426366930962)) (node (lf 1548349) (lf 1080981568782778396) (lf 1548349) (lf 1548349)) (node (lf 1585337444088922204) (lf 846775145363636232) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224768221) (lf 8707529812508821061644) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1843357) (lf 810743599766863918) (lf 1843357) (lf 1843357)) (node (lf 12953559225) (lf 1008900885806055464) (lf 12953559225) (lf 12953559225)) (node (lf 57731273498665) (lf 846761400327438362) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171700960) (lf 10334978062) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 9740061028098481635332) (lf 3408183) (lf 114359142055956) (lf 9740061028098481635332)) (node (lf 163834346553390) (lf 8264898033328603856920) (lf 163834346553390) (lf 163834346553390)) (node (lf 1513262256791076936) (lf 1008922876307046484) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 9372026984762366017742) (lf 1071977669606621276) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6641530511650192507012) (lf 3309929) (lf 8707800041680603316260) (lf 6641530511650192507012)) (node (lf 516119) (lf 1008900885000749084) (lf 516119) (lf 516119)) (node (lf 68725987057693) (lf 9150620990736868098106) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298276040562678857908) (lf 108860778528776) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 51131384569877) (lf 1008892087766876188) (lf 8781650092559614853200) (lf 51131384569877)) (node (lf 106115557187757) (lf 1135039057962696732) (lf 106115557187757) (lf 106115557187757)) (node (lf 15369789603) (lf 1112519958971924488) (lf 15369789603) (lf 15369789603)) (node (lf 9445872513900345131196) (lf 103363488743436) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1351717) (lf 131953878720570) (lf 1351717) (lf 1351717)) (node (lf 56630687883271) (lf 7084360464600666636328) (lf 56630687883271) (lf 56630687883271)) (node (lf 136904835915977) (lf 1112510065246175268) (lf 136904835915977) (lf 136904835915977)) (node (lf 3211529) (lf 12616957966) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1106053) (lf 3408153) (lf 14898937870) (lf 1106053)) (node (lf 8412526037914533249156) (lf 1117015862219309152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1477237857281687560) (lf 9150449844055423057960) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 876643) (lf 1112510067527876678) (lf 876643) (lf 876643))) (node (node (lf 147336437276676) (lf 3162439) (lf 8117306067439661121562) (lf 147336437276676)) (node (lf 4228243471) (lf 7896107267041817853976) (lf 4228243471) (lf 4228243471)) (node (lf 12544308438262509879316) (lf 8412553062806469427246) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153054011597586640) (lf 738665108095483912) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 14429642887) (lf 3449251) (lf 122058407919676) (lf 14429642887)) (node (lf 3825639449) (lf 1080962877084827676) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701855) (lf 9150621006130030886998) (lf 69825498701855) (lf 69825498701855)) (node (lf 2056315) (lf 8191345235418162102280) (lf 2056315) (lf 2056315))) (node (node (lf 14832607389) (lf 94569275416616) (lf 140753461313646) (lf 14832607389)) (node (lf 4362592315) (lf 9150395795362336374814) (lf 4362592315) (lf 4362592315)) (node (lf 134705812644005) (lf 1153019920293822476) (lf 134705812644005) (lf 134705812644005)) (node (lf 2105473) (lf 129751768203276) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 1153052355081388046) (lf 2483134469)) (node (lf 15503581351) (lf 1144052853146370172) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972610) (lf 9150620980841263448104) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 139104127639781) (lf 1044949474772582480) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1204243) (lf 3342673) (lf 8781587012478017601562) (lf 1204243)) (node (lf 483379) (lf 6420178592157042720796) (lf 483379) (lf 483379)) (node (lf 122609976533143) (lf 9298194936729743179822) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 8707529810309797806088) (lf 2056419) (lf 2056419))) (node (node (lf 828746454143238280) (lf 85771235647516) (lf 127556637229126) (lf 828746454143238280)) (node (lf 1531963) (lf 9371810766343270563868) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194702) (lf 1117024664419237990) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 2072701) (lf 990868890009583628) (lf 2072701) (lf 2072701))) (node (node (lf 14966579351) (lf 102266125246522) (lf 14966579351) (lf 14966579351)) (node (lf 12819226783) (lf 9150593953745941037086) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777095) (lf 129750358917134) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002305) (lf 936830091722391566) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 8707601874500905631764) (lf 1543626759)) (node (lf 128104447385737) (lf 6420178589958019465240) (lf 128104447385737) (lf 128104447385737)) (node (lf 7449862223) (lf 864790096044884020) (lf 7449862223) (lf 7449862223)) (node (lf 13503584176538181550126) (lf 15839158380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46732801155093) (lf 3375457) (lf 8117414159328276348964) (lf 46732801155093)) (node (lf 103916265447573) (lf 7379454319987958022172) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070931) (lf 1135039059573309492) (lf 14967070931) (lf 14967070931)) (node (lf 7852564533) (lf 7674584199774221926408) (lf 7852564533) (lf 7852564533))) (node (node (lf 8043618172539944263818) (lf 1143997877564981272) (lf 122059750096976) (lf 8043618172539944263818)) (node (lf 33539064504349) (lf 8486511165991677591580) (lf 33539064504349) (lf 33539064504349)) (node (lf 15101321437) (lf 936823497270362120) (lf 15101321437) (lf 15101321437)) (node (lf 139105067049149) (lf 7674539165976971395084) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1843393) (lf 963865987097739310) (lf 1843393) (lf 1843393)) (node (lf 581699) (lf 6641611585233067819048) (lf 581699) (lf 581699)) (node (lf 66527500738633) (lf 10335739930) (lf 66527500738633) (lf 66527500738633)) (node (lf 9482770504547611443392) (lf 1062934181702746126) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9740205152083657170948) (lf 3522871) (lf 8707800032884510294036) (lf 9740205152083657170948)) (node (lf 130303739076749) (lf 6862972505321892069400) (lf 130303739076749) (lf 130303739076749)) (node (lf 184724396580936) (lf 1026943871886327904) (lf 184724396580936) (lf 184724396580936)) (node (lf 9372026984762097385646) (lf 1071984266676387944) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 7822230220957683957892) (lf 3309933) (lf 122056797306916) (lf 7822230220957683957892)) (node (lf 1564857) (lf 1144008873822109724) (lf 1564857) (lf 1564857)) (node (lf 12839492374438441861148) (lf 1080973874617188416) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974951) (lf 8707754990291166740488) (lf 974951) (lf 974951))) (node (node (lf 10478164998020038606860) (lf 1116978478823964700) (lf 9445795929609149972560) (lf 10478164998020038606860)) (node (lf 139100906021037) (lf 9372080982320913285148) (lf 139100906021037) (lf 139100906021037)) (node (lf 1053968771944571042) (lf 806229005090111500) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 9445872510601273245884) (lf 8117459182130410602508) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10773348921001831055364) (lf 1008911878976176192) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127008023060679) (lf 1080962877890134056) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835899593) (lf 891816092325429308) (lf 136904835899593) (lf 136904835899593)) (node (lf 3178765) (lf 936857579513495566) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138823) (lf 3522841) (lf 17180917774) (lf 1138823)) (node (lf 3154452519) (lf 1035953267949748324) (lf 3154452519) (lf 3154452519)) (node (lf 128107132035271) (lf 1080973873006575656) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943843) (lf 1112518863621029958) (lf 16040943843) (lf 16040943843))) (node (node (lf 25840603750407) (lf 3490121) (lf 8117414153830718210074) (lf 25840603750407)) (node (lf 15973343398) (lf 9298122867041077215256) (lf 15973343398) (lf 15973343398)) (node (lf 16443482325) (lf 9150449847353957941294) (lf 16443482325) (lf 16443482325)) (node (lf 1007667) (lf 9126920200) (lf 1007667) (lf 1007667))) (node (node (lf 10330428896601853558792) (lf 3187075) (lf 140750105870396) (lf 10330428896601853558792)) (node (lf 8120705081) (lf 7379535384781250838556) (lf 8120705081) (lf 8120705081)) (node (lf 105784551419033653416149022) (lf 9298185957018279116896) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523833403) (lf 9445723832432693313544) (lf 8523833403) (lf 8523833403))) (node (node (lf 121508719730829) (lf 864783496760524840) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228341807) (lf 8412553054010376405022) (lf 4228341807) (lf 4228341807)) (node (lf 15906676901) (lf 135802302988302) (lf 15906676901) (lf 15906676901)) (node (lf 70927023808609) (lf 8560280119092047478796) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1122437) (lf 3195173) (lf 7674539170375017906196) (lf 1122437)) (node (lf 2751782921) (lf 6420169582758764707864) (lf 2751782921) (lf 2751782921)) (node (lf 1925339) (lf 9372062974519473537064) (lf 1925339) (lf 1925339)) (node (lf 132507057823917) (lf 1071971072536854608) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10134659219) (lf 3424599) (lf 127553684439066) (lf 10134659219)) (node (lf 1532083) (lf 7895918118056491204636) (lf 1532083) (lf 1532083)) (node (lf 1108007568553853078) (lf 8412553066105004310580) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859763) (lf 6936669400828223897608) (lf 1859763) (lf 1859763))) (node (node (lf 50029859676187) (lf 702645109250031640) (lf 8560280150977884684358) (lf 50029859676187)) (node (lf 94905178124558541550665754) (lf 8486403079600620503068) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9371954918370892693662) (lf 1144052859924365436) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70926889492541) (lf 1152998479010840588) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 12953313437) (lf 117659288035414) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 9150620975343705309214) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 693635714461679636) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358904001) (lf 1044916484389896206) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208302727) (lf 3326257) (lf 8707709960891962720276) (lf 11208302727)) (node (lf 1044928033423917192) (lf 7895918115857467949080) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14966989007) (lf 1008908582655885370) (lf 14966989007) (lf 14966989007)) (node (lf 132507192058063) (lf 15973376110) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 83418980840614172431630340) (lf 3539297) (lf 8191246171619522560036) (lf 83418980840614172431630340)) (node (lf 134702322458773) (lf 1080956280014962716) (lf 134702322458773) (lf 134702322458773)) (node (lf 16846119067) (lf 9150485882748046737466) (lf 16846119067) (lf 16846119067)) (node (lf 16712114389) (lf 8707601867903835865096) (lf 16712114389) (lf 16712114389))) (node (node (lf 15944730714125) (lf 94568470110236) (lf 140751448047696) (lf 15944730714125)) (node (lf 68723839311925) (lf 9371954881531346681884) (lf 68723839311925) (lf 68723839311925)) (node (lf 141302345474257) (lf 9127780360) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224653533) (lf 8559982881516640485388) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 303139) (lf 1116988374428614702) (lf 303139) (lf 303139)) (node (lf 14295834757) (lf 8264925063722461151272) (lf 14295834757) (lf 14295834757)) (node (lf 13282128667113555558440) (lf 891811143516471332) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195139) (lf 891802890870751246) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13490004101) (lf 3506491) (lf 122055723565076) (lf 13490004101)) (node (lf 129753983254668) (lf 8264952076524132401176) (lf 129753983254668) (lf 129753983254668)) (node (lf 16174948553) (lf 1144037462198173792) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 1153051258992459884) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677910023) (lf 3244399) (lf 140748495257636) (lf 1677910023)) (node (lf 1564851) (lf 7895990175650529263644) (lf 1564851) (lf 1564851)) (node (lf 121510733455517) (lf 9371954901322555981888) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023655) (lf 8117504215927661133832) (lf 2023655) (lf 2023655))) (node (node (lf 12684861595) (lf 94568604327966) (lf 129757136912476) (lf 12684861595)) (node (lf 106115557073053) (lf 8412471989217083588638) (lf 106115557073053) (lf 106115557073053)) (node (lf 107598678076773038304280612) (lf 891811141905858572) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 115457101795695841518534718) (lf 8781541968785162420236) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517145063587) (lf 1135012668542779456) (lf 99517145063587) (lf 99517145063587)) (node (lf 1035945575865450695) (lf 7084387486198430908456) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 136905372803241) (lf 990895284127760444) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293453) (lf 1044943972181000206) (lf 3293453) (lf 3293453)))))))
set_option maxRecDepth 524288 in
private def p35326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91490152f383de09fa978d2e701254bbe3a3817125db18ac8d98094a5d74b4446543cd879a0f4c18752e985860b0401552e7a36618aa972c44b22694b7e01792dea5c716dc20d8402a5c31f6433287d2a5bf092490052dd91a6217296dc2590266022296cc04909420f8a96bc221233d4b5601a8097236618a2968c8d311ed14fe02583e68a7714fc21c853aa4b310ec21f8538a477198c32d8444946f044425d486d8dfa0ed443647918dfa1e421a2c08d057e0d1251ac197031e129a500c9f30f4e27c24ffca35146e27fc3cc8a00946f1e843d38a36920f241c51651b183be46c2401c803123e1fb250bd2d113fb27f492c923b142d17ee2fd8644a5a70bec17b81baa5a3071c967c98713261e9c4c852cd8aae142a455c8ab086d4b2e4008889116d0d161d983448e231bec38852c9936e04f44bf52c7867205944b347f1921e1fc2941d28312ed4b1633f829e8e2b1bec38a527d853608dc337492da4fa24b2961c62b2583201495fc92111e5475e37d91d6a57b1b7c959c5ff2565482e0138019003e10f4086920aa577167c325433f856e04f419f52b9856e0cfa95bc397073a26144358994a56b24bc49649fda4b227f2959c6fb06661c3a958c4c90352052a957c0bb02954ab60e381cf12b14aae3b5850aa55346e43fb52a7822a4a9624384bca54722644878806a04f0a2c81348939126225449552a1811611fc04380b490cb245c432529f81ae0b3a43cc92f10f14a76115829b05ee097294dc3b705354a5e94b89cca53302341ba9230a52f26e43d089c6a52b491c167528d875a4a32949c5830d854a4692d82cea51f034492682cea42b0adc1d0813d0de60c8c07e9214a51b08ac14d525d8de60c6492e42a58772199411582a4a5170ee43395289942628b43d589fa8c7b1b8c31e526581164992943c32d24d70ebc1ea5211a4d6484293bca130f3e28c291cd239146148560d682f3242a20e2935d26b24ed4a160b78f5aa50725bc3d28978a4f71e9c4f0486b876a49ea3f4c7e910d50b3e15a82cea5031bf4391878ca4ff0af41be83250dce0b9293ec92f1221241e51787a713f521264838848a4f7023415f872f069949e604582810116009c00c863f042e09ea93bca010f56287293ac88f122b245c48a5273820203f4506905d131549c63718770a4df0494936c7e712350ba615e82e8a4d71e7c3d089f68be717cc934c47f0d2d499e332829ea4a3023415f9250a4c30af419282e4a4af498492b52658c820a02931c63f042d49863cf87ab140226e44fd87230c821dba31ec63d0edd497e1be838513721eac4e0525d8e120b3492dc8631225496692b8a190f4e27da92bc7a50f5627fa91fc9c10f4a272282ec3bb247d40ee81d816720b949563738770a4a71fa44494819922e2062928c3ab068948fe0468115247d23ae48388eaa49f1bec370832b0e1d49369238122a4972054091524991762052923c863102d49162b585c490c7249c431486d8e5e1e423f5c7eb10da0bca472c92f11c9473617991cd1029490e40c8917111d490637582e6903b046418747e78fce207291fc5350375082e15f820aa47b0afc37e872f0d850b8e15e82e285cf0af417349af8116009c00c8217042a0e1414049a5935e267c3d489a4946b28cc51a879d13f9082e397820aa4771ea451952398f4627ea91bc6130c5522ee49788ba85431c8c3c7429f853e0c141505235821a04da919c1e70475204e48088128eef13540aa42e1857a0b823b9c7770d4e1dca56acad517de0d5c5ff5231857e1ca41a5522f8e02043424384baa45b1bec36e920ca4570afc1a252218df64882914c6e50ee9481637d9204a44f1bfc11985730b85489635386b9094d304e60d8c130f3e305a911c75f0fb2141c910c3330dbe1c4a69dcd031a761e7469e521f83223196250850891df31943d08c7e8fcb1f94477521d865a098490dc30507a912be37c84aea4330cbc38a5217808a0f9290ac91710e1484e37d83330e29484651a8a170f4627f2131c263060e1e4a907c7010cb61114246852f0e5a12ec183879084c71bf425d86b90f19097e12f82f904c548361998712a41704240838539241311040155207866a1c52902c3350e2526a62e885db1351280e36e870c9347268c2e98a02a40700dc900c09323ff0ab48fec7f91242215a8fdc40f23b547e648f884aa3ef1ff4464c901119147d61248072a3e700cc123807290a31f9442851f1825e03ba422c8d3108947be26b86c2a3db19fc8f5c6190c8d47a605391e7a36a09b2426c9211099479602d91e38522029a8f0d1bd1079477e05391b5a36a21328eec4db088946c601b91b10125476e02a80728fbb1fdc3ee884b23b31854146826ca3af1b6c38848bd895a1a8c45e89271211225e48f8896a3ab20fc49087eea3a71f74425826ca3a3184c31451cf85e621848e6c92f10d9472e425891f0fed472602d80a6a38f201405351a987761c8c8d451c5814e470e217826ca383029c8dfc7f7237b247c40151bb825a0c3a8dcc91f104146de41191b5924220128d9c8f711a61ffa8d8c1f7235f1fec420c90f108146b62bd862885df0bb417783c8a357224446dc8dd11b5121624284aca3531bf429687b50f21469e37f822f061d082e1da834c84030804105802aa34b34dc2e78c38a34708bc2e151a1821a12ea8cfc5690b55) (ReplayFast.packedGroup 6 0x234c44348cf920224ca3f0c90f0fc12266487889890e7247c43947db923e1f6a454c91f11f5229e48f88ce8d47242c35148a5921a1a8a21bc8a7086d228e452843690eb22a421b4873914610da179c87505e521c643982f290df21c417947e390de0bca00ac7e300291f7e3ef80148fc31f8400a47db8fb600528e4c45523914ade01f83e4946f123c51b42a18dfa0a82922c6ff24894a1e3df92868eef02343bb52078df6481a501c6fb1405486637d9218a41b1bec9064157811a055a0a9c08d02a50566046815882b702340ad478d8dfa1e321a6c2bf06990d2e15f834a8f2b1bf43ca478f8dfa1e3a0aac08d02a90276045809c8e271bec389470f8df61c3a386c6fb0e191e4e37e879281970b0c06542e5857a0b922e2c6ff0b89171e37f85c68b831bfc2e051a38dfe468a2e1c6ff0b8507b616081eca3431c048d044b98e0212e225dc701097512fe38084be8d6b1ad4981522d87364ada2fcc5f92459234648088d085b30c3c09882d901dd4e66025849f272f16841f4539588ca11129bac4d326e94e4e0d8830ea72310e4284490391a6240a9c7c5850b2a1b0a9c6c42b07c94e2e30992d4a713017402f830ea70f184432a53858e6e4e0e2bc862ea703119c26785570a711fd644487f4a6ff102c239537d881a11ca9bdc6e30edd4de63a384f684370154980421384aa0c3a00ec21b003a084a9bbc48909c14dd626886c2a5db4bb4228845322dd096612c830ea6e72144414487785e6225443b533d8faa4cf43eb48239242208a700c7ef0ff324843fc4dff9bfe380418753718412097a9b7c04b07c9431e01793589fa33f440b4816f1f5d3f467dd81611fa13e7626785089ebb431c7ce81691eb9431e0b28171218d4db63968790a6d71d1c31551fd805e092404991fd05614da661e8c2b0f3e31029b3c77326cb0a0464153638af2085a1a4c2bf07660d2247ac42f085a1d1c47a53618e8245fa9afc6b70c42171433c480f901e11542249006a63b4c8498e48e9922e23a242fc88910bd4d760a7800f04e14d6e24386c291eb23d43155359849247ea484c9090d454d5e0208183018203da9aac3391d854d4e01182149077237441d534f88524b629a5c5790c514d1627a88f3918e22ba410c8f3124222ba407c821221501de490880e80eb01dc000807491ef10949a34821a27223dc9a28821269547d602791f4a69744d422c8ff8a54f4a9c2835313893e126499f52a7893e3be624c934090434c4c47b88210aa61cdc26781950a15217638092a6904323dc39b93130aa6133c28384950a164d2c8008f7d02ba02543fb891f10421ffc469885d0322060483490ad006a02ec8a8934f1df14d463418482897b14dc380811509794d2e2a98737099e142c0de934aa69f0d541af934f01c220464878810a69f10b43fd8825012a3d549a6c0bb029d4d2e39f913d088e133c77b8ff908b644ea9a4c91511b122fe48b88be868f0afc1a353478d1a120a989d12511ee4c4c89c93458e8e44ca989c44b089e4c4c47b8737032a3ff4966c4cf25994bfe490882325fd4d0699f8444a54b1c04952533f8c42187c361531391ee4c4c9a0844f267d4d068968747224d4cfe80087471ff54c4e47b9313266f4b9489484591fed4cd60c884a10a1d4c4e39b842d099e155c285850702ba06440c08495266a3dcc830931321494cd62678447089e11348008f3120063f2c7da873f012a40143fb8ef7123e068c99a5313812a00d405d87f70ff6247c48788211022053c1ac80e0a5fb0d5413752ed9df644bc22b91289df71134225914a91ef442c77d80b111ed3bee98f91249df302841574ef78aba4bf2779c78b0a7923de98f92ed01663bdc490885711ee0abc145931291ef4c7c97680b3262623dc22c8ef30ab6116c77c8447077e0f141a98efb0d0a4cfc0dc81b5050248ac63048f7a63e4bb40598ef71242215c47b9341266d4d0e3c18674a6834c7c976931308b63be41e28efb0d0a0a0457848f7a63e4bb405981cd037a23da99fc6850f064c8499f87d491ef4c7c976931308b23bcc2ad845b1df23bdc4908857088e0a0447b82af078a3bec34287832642320c99fc53d0fae1c9c99ec6db0ee94c4e8008f3126263a6a976c42f225a3dcc9768ff725de05940b58459224e4294830912909aa155c90f533b8e520d1a99cc28b055d4cde15788f7885e4cdc31588f711a61ffc04a828b1e614cde1459000a66b20848a85333981a0d445fd5331894203c2994c32d07a94c9e2179326a55f47e44785151885a4aba8a4c85905593bee9948efa9de745247bc93131de53be68a88ef8a5db10bc89692ed1ee54cbe24a84f8910b2404442480191122002996c1650129212e425891f10a9231e49088c6a6571c0425e5329a2a64c4c7c05151a2a24c4c7bf48f591ea232427b5327867209ba992c4cf0a794c86267878326414c8e26793218aaa14f298ec55726394c7e2278ff8a63b0654267853d0a12142c3c4931b8dca1dba98cc045262f16641f25315811a03043bb5313805e4c2277bc7f911e610bc3158ef71efa4c460178092a61f11dc986c2b126174b7445a5309885e4bc2983c7010dfa1502982c7010dfa14da981c3010d7e170a980c02f00e5209e4808826a5ff0ce40a652fd8f0614f297dc03f01111d463a8875d0d854be6030841d08054bde14d8678a5eb)) (q (ReplayFast.packedGroup 6 0x22de40688b6aa0b184c2bd862929fe211e42388f8aa0700cca37892f0feb1fd445b55018b3e4e32a7fc1df03ed53f644c88b0a9f74afc31454f9916a11caa7bc02f29eb18a48d98092a9e74b2c04954f1898a228aa77c035012553b615680a929d746f442a54e98ade15ac01584050806118c51b54e7851646f48fc91e329cb002ca5a54e38b760c3aa70c4630805537e8de94c2a9bb008404454db841e03caa6cc45525c5535e30c8674a7ab01149ea54d5801601caa69c41b263153462159216a99f47540fb54cd8af2485aa59c613115620ac42994b30295532e26c84d7294553269688874a98f21dc48e4231846207b2a62c61310e5530e02d845501494f56060935727aa0272a60c6131145517e214945ea97f1e0c33754bd88ca4d02a5dc291015152e6145826aa96f0a2ca5ac61304d924060ac890102a952ce007826ca3c7116c8f154b186321c12a57c50b0a121b9439286c2a95b1cbc1da878ea95723843a454a9890e129aa53d2250c45529626f84dd294716242cd86c2a9434afc12c549fa78a46d48e4549d8b32085aa4dc8270029526620e92d884b31844314425184a20962371c6e30b45525e22b8872a92b0ca41725493891e4caaa48c0c102b1523e2678506a91b1fbc3fc93a0a917030c2588492a9132184166548783ce0c3aa42c61504d94ea622993a8a907515c2225481a76e4adaa3fc023042d51f6309827123960252a3dd1b5015151e6032830ea2a345440525477a8360292a3ac765094614329f3c619011a4f9aa39c50d02b224061d98900a88f511c36154718b3e4e7aa37c24723f53bee2328efaa8db151c279546b8b22485aa34c28b03be4712067c1df03e6033c3f0546784ee010c04e54658c324e52a31c09110261ff2a30c6e12891517e2c892b6a8bb11640d480a883ff023406080ef03fe00aaa2dc0ef0dda03c2a2cc5630a15515e30e861b0d85515607780f10dda0b8aa29c0bb02be4ac2a28c3f3050a1694339544f8e6e13ca9e2c61503be4f12a26c6152622512e40088aaa6ff1864232867b26fd50de22c9436a8930cac38854478186124aa22c59f26dd50e61219439043503e61f992a3239103ce07c801b01e5510e1219441a622380498046378b12166c1ee93750a1a18dc222543f89ba1b0aa1ece01012550ee3b293750889431e86394399c024c42a1bc1a9014950d63fb9433a37a504aa18c7f9012d50be00583f2a85b1d64361542b8ebe1912779c7ff0fee21448de8ef2a85310742cf92b6a84f00dc0ef87dd012d5096a099423900a1fe404a5421802e0f92a0fc7f7012d5076025859f07d1506e8df8096a8331f643eb87230f29505e1da872f0f294a4e2c79292a82b15ac2e15413851647228e1d1c3267550463d88770a81f10ec323540d91d621c2a05c73709f1502624384baa79b116c9e654078c3219ec3235405898a053a8ddc1352375500e4008090a803166c32586e507d14ffe3728770a7fb225c3f653fb8812100a9fcc00b01454fde02080f6a7971a0448b878327954fd63c18536822702ec0b1814a821f043c089802aa7e746f405253f1904e202405253ef8e6e18b28f3d1e701554fb639e862ea7d7077c13653e98b6e0ffa9f3c46723b94f96204857907c94f8e1f193e18dd2168a9efc57927bb12541f453db80c200aa9ecc73d0c55471e14591c727af2134309828b1146004c13653d581e21bac10793d386520b8a971c28b23be4b8a98ec46726394f463f38124a79f09b442988aaa79b013c8f153cb887e19ba2c3c1e90b0d4f2644a841b002e0f9a9e3c17b27454f1614c826ca787223c1e453c18fee02529dfc6790a76169425483f4829b13140a653bd893a1b0a9ddc16d006a025a9dcc04907d14c860bd9320a76f16342d086c2a76b136c48b53b383964bea9d8c7830fa90b6602382d8a75746e426293ab02954ebe4378930a75b46e4262814f2757004443953a98b4e0fca9d3c653274b240c44d53a3818205529d0c02f01214e7e02484a107d14e7620d92d8a73711949bfc5b70ce504c602780a4825304a4098830ea6fb119420045878b0e4d7e2d98576a677013c0535321818203c2981c4d109a6163436152ed8126000405352e38c264b6e145826ea5af1cbc1da8346a4bb0a448e4525783524ac400480a4a41f00a407751c18c220a4432a519f8aae133c233853c9df716dc2014ef7809e4702779c0a7001609b24d4c663241d268e357935e92671e5c92b492f88924dfa493c44926f92496366925c92431e5c388491f80764b6a48bc4671ded243e2338ef2921b1bdc96b42638dfa098a485c9a91345242637b919e8b5b1bdc2d645af8dee16ba2d8c6f70b6116ae37b85aa895b1be425644858df21212383c6f30e0d1c2e379870a8e0b1bcc38247098de61c223bec6f50ef91dfe37a877e8ef71bd43bd43f587ae0fd21f9c3d707e50b4e15a82d285970ad416542cd856a0b32168c2b505a10fc61eb83f092030afc99d48dda5da112477d489588ca4b8a444c4672641220644a8880903f225440f46a3922e1a8a437c91710dd214e4448852908f2224423482b911220aa406c8891019228e49088a28fbf24843ef483f924220fa460c8dd118122e646e88b8913f237444f483391ba20ca47dc92712112386493892491a7249c470487b924e21ea417c927105d20d64978834910f) (q (ReplayFast.packedGroup 6 0x5a2e2a9853cad034f341489680ad13003c1a9835101c15a1eb2995e7a37a579ab05c4592c155a161459683aca65a06a7582acacfb010cb3e567f85160ab2b3ec27301390da61e28368aae71854ab9567b8fea11dab30c055081a598449342e186520b82b3bd677014d59e602d93a891e723cc27b5353802e4d4ab3bc80b12061952b3ac023244e100aa37c03328dd59ce22983f2a74f114c9d383f2ace3194cb37c853120959b622e84212cd7018420156698ad61702b33c8d52ccb20340525663889e013c23996618fea01ca9fec4730fea4c028fdc055081e47ec9fe93a890530a44218d1ff01290da63a08368802310c400884332cbe0ce4414885104e1597e19c8169029d031606281b102a9597619382e0acb7063c1e88394acb309340f38210acaf02fc09580f4acab059c0a551f7a3ee0252b29c28b014d16762ce858b0d855946ac493baac9f15142258474ac9b0f4434a564b807e0f9ab24c31905a1591e3a3861125cd591615b83a110ed590e19480eb026d5906110963f8ad216b2b1ec3810ee558ee226847487e311541f85639883e120c29493e8ac6f1864aa5936d08895146498877ca80f164c13b940690eb016c8de889728a2029a21bc613067210dc43a882710a2053c0079584ac6b184c23a9633904218a2b18c429256d567620c83e087e3225c8de805b07e20294254959caa6f54dc48443f380aa0fcab17c28b25bd58b62c4859b2c574dd42835629822a12eaa01c41907c5233627b94031199124e0648492ab2f15643458482aab31b942534485ab2e0252176c3172ab1049e08284848243049c1768120ac4f0c64383547980c651e2b12d2cb2b8d54c60c49530ac47495c3fb5621a79a464ab0fc2c915c958760b29256ac3701141f4561980a61faa459c8b308e14fa623293e8ac2f4b7499c5615802e51fab09c029042d5846300825eac1f00fc1f4560d88aa0fc2b05c1a9026106760ce80f28d971b2c38356098a021b943b656078a5a0eec3c95605833e0272a70d32b29c212eab01c6f3064603f443755ffa76e57f602583e898ab3154afe8ae506a22ba2afecc5506a60d5c62b5521809e54840394c5b857a57f4aff8c5b06b62b92b00c5b7053619ca62acae718aa0d7462e55ffabfa0d641ab8af4abfb0afc15e8c6318aa0d8c57355eb857e0af4af555fb832e0e42afcd5f918d2316c1a88c62abf357e462e835918ad57e61aa835f18a957de15a83571249575e07595d682173ffc0d490aa820f042c083802aabeb0644250804901ed57ce22780a6abe3366c0278d4ca7ef0af416193f6abdf554c6a255ed832e1d8c28755eb832e0f443b1838eabd3091461855e7915a11ca92bd1b9237a116492b55e58ff2578e4578472abc3091416481faabbf19f4aa845838b064dd2a18d45d2b52201400194309d13013c02d8e88abbb044401555db8b7a101aaecc6ff0dfa19e2aebc6ed05cd1d6e3ad86e90a1d575602780a2a487490c1e455d3a56a235aae8c03b008202d2ae7c05b08aa02aa592cb6716260d6459255cd889e11caae5c249048a3b7aa58c6cd296157263f4892aab8f112423955c5887e10e4ae1c6ff0dfa19baae0c0332b7f013c03955bd80c6100aaddc4112b73013caa955b7808e03baadac441060656ce03392e8a9f30abc40792dd29f156c62068f0eab5f56bcad8840f1df956c689295af8816104477745ef8bde1c4aad6cac915720d6455d55ab81760584ad4d45d2b4f46dc95855a5a7120222ad1c2570169568623086850905567e308844d10e54fce02793f30fed56760d18538ab370f440ec559982da4eecacbd1f709e95656261844b1145564e2278130ab23016c1f953f985160abc42b8855109a46f49fc94b4ab1f0abc42b88550ff246f4049800101454b9e97380968eef06043bb43f180b60fc2ac6c45f2b17136c0da8538822713140895589a59611d2099c13305ae03baac3c7ff1016024c00080a4ab0b184c138558380aa0fc2ac0c2210b9e092aabfc603241955f60928551103e237a34cc101062e048c40a88171176218c2568699059d55ee26d8156aaf303f409255778e4a1c9c22243a7874e1deaabac01700460862ab9c28d04dd55c621180611df555be0ca8508aadb17e491083e6aad71f5c3ea86db241953d601b857b29e955a63668708aacf1c7c95c55658e321deaab1c79d2ac30e741e4555f8cba1e4aaaed23b0f1d556e07e955981ae048aaabc39b2aab1e9c18f870724ea0f22aa9c44f08e622dc05355518c321922aa7c7230f2155363448482aa97133caa4c467088954060259500aa8f00dc0495545885e18a2aa1c44d08e5550645b91c89137151423745df8bbe1f9444d54fda9fa249aa9fc7370a0d54f643988f10c5554ee2d586a1095954e621d92590a6e0eec3c7553783c6089413648679092219aa9ad47302a954ce0c0953189aa1422a97c43f0a1154b62aa93f4aa5701040cd809caa5312949de552783064e8aa92c4d502b1548e26294c48c2f0bcc438883b11d606b42d584c50c2e21ca9fac46727e954869f987ecaa3f21343fc8613114602540498143000a09c2a8ec437119213caa8dc17b036a4e8aa8cc6fb0c09545e2c8939eaa2b1f843fd55138b22501aa88c75f0ac6142c21f8644aa1f42740af905aaa1b187430d849f2a1712643615509a37e4f32a83c1df0fbd) (ReplayFast.packedGroup 6 0x9fc102820f05b6257430b829f054e258230bc96912e225d44b38397056e1ffc42887fb0fee185c15387ff10a252d230bc64f126e20448de8441011a430472c908324ae0a2c05d80e104da25843f08495085e198402b80590a1a02a44b9917f0b9e185a95dc0970ffe2114162808b03de07e42bc92bb28c64f7413f837107060de41a7873b287a0a7cb5b543d8886191433e867b249e5a9a9eec2c5012e1ffc42281f92576257ca3189c906f626e41b98397069e50f44e382c5012e1ffc42281f92576257ca3189c927ba15e40f7801906565aa4173547d911a0f22a1ec6cf2aa94f761bd89b906e60e5c367834f0dc255544e352bb812e1ffc42282c503f215e400c92bb12be4f7437683e8a7bb15e40f780192d520ba29c5c32b0dc20b8a95dc1ef011609ea43ac45510e9490e28080f08e770b140468fcf0e763f8c0ef803724863fbc0b28339012e1ffc4228851110e07cc13582a706c9490e0468fcf01b60064012924302ba057c0b38fb926624052921c34f0e763f8c01b81df011a3f3c06d82c5012e518c3ff87f70ff61ff442291b9119207cc0fc857925763ee49c5849501da24f44af897906420de41b8896912ce0cec9cf9015098a13d4b4687a92486048a9c5c57900320fa295dc579102202347e782c5003202ec9ee80e08e7702347e784430e763fbc16d8fb902be518c9c592bb20354e2e0468fcf0e763fbc16d8fb902be0b1405d943d012e1fec40880e1092a00641f485792715518e1c3838512bd1d161c2850c86e70e0c1b989b68e7736b40468fcf1b520b1421e81650672518c80d932d28fa1fdc002800f03ca46e4442814f02921cec3a387450e7e132426581a3202a407c80b86a30aaa4c8c46c886b0a9e27aaa31c08d1f9e0ce40b282c50032167ca318737253222144b380351f725aa607683e8a8c7167c221864b011a3f3c19c8165058a110c1078645012a1ffc42888872ae60d9480e83c50cfa407a91fd23f138d22160b28339012e0dac44287fca87b00d401b8fb905b63f8a91ac0fd2d1a286621680a4940f022c102827a93af1bb4076926085bf0db492840e7941628642788a0681b7039c04580db025e02d2084c4410ac21422073c0db025e039c075811b0882022c0ea850902120b7c79a89d720290b7e08d80db025e110407380eb03aa142408482c501160a2c16f8e8b1f22013c91a82db1ed2077c121803303e647540375235811a022c7b7833902d2259c4b08efb876248aa16fc11b01b604bc22080e701d60754284810903a60ca421e89d71e1600bc027943d00de01c41248243081245f487a84830d1a553416d82df0e22460c3b989fc93af059c4b796ab14160e14932897482130234045801f1f9e3d64762802f009e0a2c04987f70ff646f43f891c923c601bc03890a7218609242048efb217d036e194808d01b604247e781c10166075491a813724160c1c18590bd05160a6c4eb89810a2a2762084d6a902360b14a3180db0652042418396ba8213036c19481092d755ab60af816720f904260e596a901b60c2c14d96b70212057c0b3907d05165ab44c081a920fd518ea318fb8ad6f0a2c4b056ad8aa6482ab54d6a9011602347ac8f4901b60ca422096ad02ba058c7c885610a1649fc1c2876323ae3e6c90896b724165aee0598136ad6f022c0468f591e6a3e4caa781a9077625fab56c08b011a3d6479a80db03965ab42ad81c31f2606a44ac56ad8396022c0468f591e6a036c1948441087a02cc0e0923512b214e4b5656a9811602347ac8f4906525ada06dc329011a022c06d8f491eb25aa4b5bc2e51ede1a9c19c81610696072c4b356a98116023406d8f591e921104b54815d02c63e44b5b81d50a155ade04580db1e9202347ac96a902c63e4419487631f36475c1c289c703aa497ab54c08b011a036c7ac8f4901763e0c162811b2d520a2cad48f9303965adc1c296aaad6f11040458961259a07040ea829f1f2225bc48b854b1f355ab60d48f9281b70b1408d96a9011a5ab482090b1006a113cb5b80910fee1fec8de881101b65ae600496528c931dac32456b7865202340ae816d02d642ec84e81d5011a110428586e7070a1d8c86287112d5f497c4e356ad858a046cb54946320de113cb5696af2d6b1ffc3fb8851237a5ace14596b1aca602a4005813d04d55abe0b3907d02ca416c22784430516024caa392ed000e414c402951f21061dac95dc27525755ab604a82c502365aa4a3187f724ae41fc3fc88af237a1ffc428906f089e1104a09828b2ca6418cb5580a92676002c0d18eb323b209ac84283392ae2245c82d9087249e0de41c289fd0a8611d2b55c1cb12bd4aae2208557032e4aaab54c08d01163ee479a8fcf28c700d405d815f28c6036ab53c97712e21b244b4897912ce0e5caaa56a582c63d62505d6a509da13bc50556a592da13ac4bc49898a26145c4c456a38f62475a3ddc32f0f7649aab50c89d101a504ab4fc6df2409599e11b82a28f0f1e1c0dc853ca5474a8c9d455cf860e12ea28fd6670a3d4ac60d492b1236e573a9b9c4c50672597c9b99572ad3b02a4a7582aead37208c0a75541aa8224bab4cc2ad06360abab4bc19f2cf95a560b88094ad27077c8ec53fd889e013c124841127f91da63b486c2ad17133c22f968aad23090c158568f84860ab2b46c0bd01fa052ab0cc0512c31)))) (q (q (ReplayFast.packedGroup 6 0x16c42fd895d037a07344cf922d12fa036c05189448bf7110c0458205140e09fc1c2838312d6021c95085fb04bd16c62d881e5132d16c615289bb2542271219ec02f009e523403942a58b62257c36585b1054a02340e6818f067a3b14759803510e10cf6365818f032e07342d8833d03ca1cec046802f009e247485d904127761fec3f8806f109225fc05189b8923b00bc43848dba88a43d2365c5b112be16c4152833d039e0734365487181b6251c05c89b88d9726e44bf80db128e1cec220808d087a48b436580a31d8a06a419c8f0d136e21ac29e40a3863a03f439d808d005e013c04b80a301721fdc15c81e31bae46f4179883b035a1164b2946cb811a3b9c438909c8b630a940f285b1140e25740e786ca90e300bc05c46cb940e102439d808b087a0a2c05a828113324b1424145b1854a079439d838312ba0c9c102825b04565ada152c33d08121cec06d8019003e01a404485b1140e0d3ca318379070625e44b4893d12b20c7407e81250fce2244ab1828b12f6258415289748b6316c40e7895e8b630c9c03480db12be07344a38849137225fc4e08421063a55e440a881f0fce4ad448e889107920d3c2d889b706aa272437382e505c603b412b89bd126e1b2c4e345b1811a21ac1a589cd0e2e16c219ec1e5037a071c19e895d12de21c446d806912be036c49e831d140e0d3ca31837112f2259c38d87a90792223c445881910f2048495c80350171236e0f281bd12ba071c204808b087a236c102827f04be553405a48db837a257a438d22d072e0e740de897b10d6259a424c95f039a06f491689b890370c8418d894c8eff1e5ca30928883cb1cec145823d10361dfc46d884901661cec06d808d011610f40f2942510e20a7c4d9894912c203fc1c1806d05023c347739597078a3c52438c08b10e219fc0e6895f06f20a0246dc43d12ea073c24148718116120433f86850d06493c43889b312c20e0c1404871803e10f433286612422100c89e4849811625ac50281cd13ea0a9c4ea89bb053e0e0c33f82808eff08f440d873b01b6023423f897512a207344fd82a7284a277414f877f005e092405c90a7083e42fa40dc73b284a006400f80db011602d40448409011602d439d80950ff222bcae6841d22491dfe221808b138a25d44a88383039e07340de832104f60a0450989fb131e07bc1079579054e48b43228a21102a206c4ee9299256a21244f79581145219b451892390c2f1c7c2d8c5170ef90cf60de81c512d10796a1884591d8a00bca0d933a81ff274c0e689608173028c0f1873b0146025c3fb91bd2372002c00780b9034e286418e80ff0346495c15c844103ca594c22d833d10de223c46d433d9ca224e473341e58e76028c04b87f7237a46e4005800f0172069c30b8a19066e0efc3cb81e503be0ce46f58dfb041e0b5416e946307061c44b5341e581460ae439d80970fee46f48dc800b001e02e407f81a70c2e286418e83bf0346495c045886f0fd621c4498881511d6049403481e504ca0cf49e691c90efe16c405a93dd070625ec4b98961077208dc14d53dd86721cec220808b087a4f7488e910b0502156c33f853d251258e495dc6e1126d286604b87f7237a46e4005800f029e10b4b294939922e398230bc0a3012e1fdc39d92572372003c0f1831d01fe0ae430b89b7029e21ac94c84cd139a272437a879d10de514230bc95f063a1cec04b87f7237a028c92b81cf1382108430b88db86720f2230bc00b1122236c2a882652be510863cb87a90f5627244e386e7289102e650c814a8147025c3fd87f7237a1ffc428873b01b64aec21089471272257c30b834f28c60dec1b989c913720adc1cb871b063a02e407f80a3009e0164b5482d505ba26e418e8125102a1f9c3f588910de60f2449089c6ad5303fc18e8deb2d755a3640a812481470dcc49c873b0fc2051414580a281730adc1a7873b011a375c95c909510fa0b6c82095df0fc202e443782932389577e02b805910dd03fe8dc91bd01fd55f614b833b04d5185e210895f01b6251c04b87f7237246f439d81cd039e06f44dc89c112fe48b418e80fd0c2e1ea4aef925729720494abe881f0fce113c46f88910a9e0f2426296b92cbd577e39b831d0fee46f43ff8851011a374c84e8885218a0d549e695852186577c860461781b6251c07e831d12721fdc8de87fb0e760b1404689c9253226dc15b8617110a52e614591c38fee46f43ff8851238522166eb8ec5024a02cc40a90b10fd6113c02c96528c2f0adc07e8885028a37ec3f0804f2d55108606d873b012e185c1bc8a070841185e30b92bb012e1fdc8dc91bd0ffe214439d80db011a5aa449e8969063a52e41b8827512ce42546f58de706760a2c136842f086a594c99d968d2d555aee8e68124a973281c06d873b012e108621094b8ad53025c39d80db0706281cb5494b8ad57049402c91ccad530e0c503873b01b610863fc88af0fee46f43ff88510032007c145942504d609b419c842f22164cec7738089084210242399112a9731fe445787f7237a1ffc428808d0032007c145942504da429c217933b1d8a0224210840908e642c2a1ec7ff10a20ce4a5c46178116185c14053dda4ae0ce488b523586560b9272cc1bd039e14f249bc32b0e2503fe07f92348c2f025c39d80db058a022ca31837907060dc449e8969063a) (ReplayFast.packedGroup 6 0x28428f879728c20b5c073808d1eb227fc43585fb140204f496787790a86022c0468f591e6a007c21e81a32c0e14b482e865d1f26101c22c84c90a423dd446a805b2cc917ee3cb946113fe21ac045808d01423d644f4813d142d147e16b80e70a86022c04680a11eb23cd46c18d8701b63e6c40d87bd0f9217ec2b1855d1f223e4c0b184c50352147c4aa894d12ae254c1ce829685af039c045808d01423d6479a80db05ae3e6c2fd881b0ac615747c88f9302c606a442481c71281212604580a11e6a02347ac82d71f3615747c981a90ac63e4426285431b06361c28fc1c708b2261c916831d0792223c40c95df0246040428f481b811602840468f591f3617ec1e88f6e8ea31c1c365c74b11c2244a2fdc1690ac63e4216bc08b011a02847ac879728c2241c16f89c506f23dbc138c33913dd039e045808d01423d64220850b1f22058c0b480e71e923dbc37682d705b609c42fd8f9b28c222443bf45fb811602840468f590882142c7c881691ede039c37681631e920b5c16d82711e6a036c1e887d503b20a2c0d183bb0ef2022c050808d1eb2058c7a481691ede0b6c7b484c51e6a1cec7cc87831f2606ec22c945d06162024468852109de0a6c4f042718142022c7b48f3501b609c42fd8f9b07a207640d186cb1f321cee22d947b27891b2e045867d0d0209fc49b92e1136517ee490889113f909c604580a105163cd2133c45b2ced028e8d781f88143028c0ae8441011a099c05085630a161d8c13882efaa1e0bae0b2816b208109c6220815d18c904fe04987ff25a248da050c2670142028c0ae946104e2059409f84410a16071c0eb8993130e264491682978d8e555209fc0a304e205940af826702ba1cdc14b82eb246e028c0ae826704e2057c0b2946109c6028439d80db00320094968958708b204fc998905a827f0e141be897f138e071c92f813e852f1b9c051827102ca057ca3082670142057406d8019004a1dac14b911f20b603c4280877f0d9602e2175d46101b60064012911b232a420c1c2875701e2271cb04925e852f1dac320911f12fe271c0e381c512662702138d46104ce0284051815d0e761104046801f087a212486281c7038a142c3bf92110e6e41741dd87230f1e1974aa78407214e016c22a80a5100a4afc91b90c1255642741e2828b2b1d099e05080a3011a099ca308271109242ec86281c7038a05c450b909d070a5aba138c26728c20284051816502ce44548c1891d142e0e144bf89c7038e497a133c0a30e76099c138816502ce5ab488a917b05b6116487a80372d6a024a138c2670142028c39d80db058a02346e990bb217a05b40b88459208242741e882db2b0e4254422803703be07cc049881b0fee46f405280a9009e015c14b82a7110a2532133c0a302ba1cec06d82c5057a110c220808d004e006400f843d004a15743c382671bb242ec0b6817120824274a2d80f107a20b5c16d81d9212a06dc01b81df061e024c3ff884510a207e49e2857921864fd43c18487265622542df89370aee1d443e94267887a157422087870a221e5c051815d0e76036c15e815f02ca059cb5691151c96391472483d105ae0b6c0ec90f5036e00dc0ef830f027e099c1b88271129a24ec4fb89e90a9e050446c88190242013ca8a809284e30874175854f13d6253c19d831d04e2223c445886f256a49cc0f28a1c85d7236446f881924a60bbc13882eb072e048c4a5427187920c74120828b129208ac4a24267811a27044dc83910a9e21ac1a688d7139a1c5c95a839d0ef904fe94c83851382251c4dc89b70a9e0c741cb91ab07910286051815d0e76036c0d185fb02ca059c0d480a1027e45ec88a855d2b3504fe220843d0ac6076428583d10f6e4c8c88b40a1a8c21cec2fd81a9014605940af81a302ba036c05096ad20b6421c133907e8277155c0ec40a18e76028c2fd813f027604f40b3816502ba21c488a82db21ea00dc0ef80930ffe1fdc428826b04e210cc050491d83ae2242438c0250032036c99842678aae2472050c09f01421f6c13388728bf7068c2fd88499092518404690c50e760a2c438893912a20e144d992970772553a4a8c90713fe499c4e9927b13bd24e604680a302ba036c00c8025213a05ac0b89041266242ea438c08d0e760a2ca3090c501460574220832503ae224484e83d502e20ebc1d690bb017226cc932850a9093518404690c50146057439d80db10920a2c438891d83b222461bc837d247d21c62a1855b2162113c23a88af115a1fe48de92ec90930234051815d01b6110421e909d02e242ec2ab81d90a7a1b2e192926a8bf702340d180a302ba1cec06d8441087a0a2c2fd90bd0aba245c0ec853d053e0b7c1e887b713a242741ad89e08bf7023439d80a30346057406d8441011611642fd909d02e242ec2b181d90a161d7c3db8281139a145c4e045fb811a028c0ae80db058a022c00c801f07a207642a185650ac602d485890bb02da410416d9095006e077c04987ff0ff2211445781f308e208f420480888b631314b2a92a901290a963b1850a83cb1c7c3be40b9a4ee28b2051c1e5054a16c42fd895d039e07341c180a30efe49944d240a383ca16c415285fb12ba07344cf81bd245a036c4a2831d12fa03f439d80a3024a1f9c44883c90d9602e4002943d01291b2e0468dd328462212051c1e5054a)) (q (ReplayFast.packedGroup 6 0x245438340e78116039c2fd827e81cf039c2fdc6411441039e51082dd05be27e41d88a230bf608141c1831f03de279c40d8863111a039c4f6839701160f243d58a110902568c34b45fb8116288432089af04fd0ec616f89f905ba518404580270032288442489a7042e09fc1d8871505f20bdc14d87b88763269c33d829f0f710b7e16e84430116009c00c82df0762288c3de832f24321c4436f85fb050209ec32285ff042d17ee5048a2513ce11040468019004a0dbc1bf89ed12e203dc28684f101b2410c0e2813d13190ec616f89e707060b742fd838106de0dfc51289ed0e36075c4b88a250d9a0c64220808d0116284428587a509de3e94865874b02be0ec449445fb85be0b740458027003209ec928821703ae27b499483af11090b7e16e82df064a0de44f683d5075e075c4424383869e0e0c4fc81cd24a225c44f683570efd0e0e1a785fb13ce281c1c189a68bf70d442fd438381160d3c1408a210c8228941aa89ed07061ee615389da85bb1e5c3dc82dd13da270c06dc86b144e039c512808b050209fc1a7836f06e207bc4fc89e7073a0c4c36980da85bb0b744fc87b90116270c1e8828085bb0b744e1431b8dbe55fa16ec3970f721e5c0458a21050209fc1a782dd111e0f24189831b11210b7604587b904fe07bc140834f0f2e219448a82dd14460c7c40d89e7070a081451289a70d8e0a9c38289db0ba60a7c3308a1e85bb022c3dc827f03de0a041a787c1144a0b744d3820511a90b7604587b904fe0a040138019047a085c15382dd13b624dc340829e923b4bcc16648d593ce0c4c36982cc91a31b4c167429781420a5a3dcc7b9144122464d3820513cd22165138a110882023421e81cd038a25c44c6853d027a145c85e47b98f2e110421e867d053e276c3dc8a23110a22444f688d113f2075c0e681c50f8e1efc5088971131a14f45128a2706b6145c88b48d1873e18944498a250c82270a449c31f0d8e0d5438d83c911261d22448ca23011a21ac928834524621f4c4fc898d144a073c363897106c2555a442c67d053e276c343868b0c4a1e5c1a787612c9a28944fc86c7063e0e641e4888d11c21d2438d871913da21ac51347b98cfa0a7c4ed86870c4a1e5c22187cb0f921ee43e089f9144e289432583990e3222141a788910d8a1b843a489e712560c4c92983c89123483415389a6910b28940458027003209ec43889ed06aa221449b920d042d22165128a1108821b7c504850709d64452438c08d24560d2c17b86a70e2521262ff921290371b3416647c58dce0b8a3dec7c3065e475a3bfc0a113cd17ee1af89ed01ce2892296c1970549148636696268a3f1b6c3864421811a022c7ed8f3f02be3f121d8c865059d0e0e0468efa86e71c6c95c43678e321df21b2c6cd01b7036c16642978116009c00c82810431051e050808d011600947cc90c3028e057c0b390852bea46020a3d01d028e3c4c14b808b1f32000404b87ff011a430c3fb80b322ba113c00588512afa46f402c80571cc23974050829f0516273c4b080ff039602a4189894905e61f9cabc4297828e3c4c0458f99278246f480e9653089e02cc8ae4147828e398472e808d218640740458f99014200bc02780970ffe1fdc42891bd053e0a2cb2989cf12c257548e189b3264e069c0d281e3223a03fc1c4831313c221bc3d493c283934fcc9d041478392407404690c3035246240458f99014200640128147039e07542ab80ef12ca24f48c09085098a0a5a0a3d01d011a430c0d491890346022c7cc80a1088210f44b7853d13ca072c435894f13d60ce40a3911d031e065c8429181052f035cacc41c9a55a25bc0de898a81cf02341bb923081b7218ca3e40a18886023404582c501423cd47ac80e702ba036c1a783390516053c441836506d60efc1e287371f36072414b832b0dc21c4c9c582e503223e443a38f970d0e0b5e2c98644852f1f4c3ec886b24ce27420e4c1cf01cd053e8fc91b904de09ac21a800f029d036e06d80e7011602847b78383128e0dec4dc831d06e60e5c0ae946313920a5c4e386e106561c443cb83c911164ad40468f59031e3d2405d8f35051626cc14f864f2aca27343c195a91f25039e073895f0116028479a808d1eb207244bc82d71ede0de44b4837112ce0e5c14b897706561b8438987110516258414f868112e90b5e046834f0672259c91583b12d6d0726073808b011a02847ac929928c6259c19c8f6e81cf022c04680a11eb23cd416280e70e6e07241df837d1ede0ce41b38883237a47e414593272d6107260e480e72532022c04680a11eb20b5c1a7816906723e444db842124ca1dfa210d299136e02840458f9b0ebe0a0216bd299011602340508f5901b63dbc1c28947138226e44db831d084204f41cb8f9b079225fc3b1888f11163e4440c92b502c613b409189bd01f604044df905d090e273425d851103c9072607381c905ae039c045808d01423d6406d8019004a05840b48f4924863e4216bd299011602340508f591ede0e144db813d12fe46a416b8f9b0f8a271216bc79728c24a5a0e4c0e7011602340508f5901b60064012837d24fe3dbc07881690a023e42073c08b011a02847ac8f3501ce147c3cb946105ae05a419c8f91259a3e4c0d48a1705be07244c242d7811602847b780e7011a3d6416b82df06f2072496442d78116) (q (ReplayFast.packedGroup 6 0x55ac90686a70f295a9e2708444acef171435b8790871b1cdc1c65665aab6240c45a954288df1524237544b8c22512a9eed3dd0ffd597e46484f8acb301842024d679ace35941875657a8f212dc20356558ac2142ab24c6fd0ce1591e26184f2a46748ccaa15641857a0afc1c55639886a13cab19d3111db14b9e39f816b25cd589e0b58096ac1310bc31556078df61bf43eb55ed889e4a82af0cea102e23a62aedc2991de73bcc04949bd81261ffc3fb8851237a26f2aebc1712c8d157e2af95a0aba71bd437b8650a91f13540c5850aa62b0b6c98a53478abe4d1a79fc553291d04ae25c86ab090e04ac79f818f05c556d60af9569283d43b6876957121b156c699887fe829f0ce40a755a9889a4a82992c55726494bb60c092ecab470f440bf81d8ab370644287559782da1cf49735591870207628fdc24923f54d5e9ab87feab1f07a401542d585aa0c3a5b1c5d916c5561e3be95d30a9d556e226955aa9e753ccae3558186aa0abaabfc1970a1d55f6af294eeaad3115c93e55678aae133c4875565867255caab1c18d01dd19b6332866d0c09556e3088652a5d74bac31755578c264a2aaaac7010dfa14eaa93c7470c5d4f3e146861503be4f3aa8dc54b08ed13de3a3816909ed546613f8394aa1f0eb41ea47b98c221ee2a74c487234203baa72c0292b6d538e308845310e553661d78792a9ab5304457549789865302a4ac2850ce152462df8406a90b53540f9547d83d215daa3dc5a5080551ce3a394698c2218aaa31c7890e69512614682aea87f060ca48491991d6246247dc8fb11ce2432a1ec8e528472444384541b8eea1f42a02c7790cf14fce262959ea7bb4b4431753d591e200149e5d1f929694f0e15e82c1042d4ebe307862a81bb204c06e530b88e64c2c156412b807604ac05f80f08ef74ebc3bd53c184a609341874185830a05629dac2db05014ea62bc91d0a71b04ac05f8118a717184c9f5535792064b3a9a8c4c502d210da48fc423123e538c20152cf8c2a4b3a0cec2db03394cc696891d0934f1844a9e4745a6ae060c26a952b0e8a269a993d3270c5d4ca600780e0a467567c4564213849e084a2dcc5b924654c9e1589323a57e215a98ac0c1030a56da979c18925db13540ab52e1a95e1112967c28d0ca54b260c18748a58b00f413f52ad91522152955c2bd05820862954c4c502ce13da951c4c509863b22792c5450a963c92950d4f308e54a6637f8406a52f077ca4252958c8a10fc283528b889649f62648872a4f7130c30a9496a4ef0b0c15f8158a4e703040c2804705b603da935c4df287d497e21f864aa4b722bcb275253ab120242921c2d500391bae37582e2a47f1d84aa7522d8dfe5462909c76b032e4b32908c2db0039479601c95e08d631ac4a744617a502185a8eac44f25d91cee14c873a8b63059c2d848938f4e224a8e2c3172ab5470e9ea961aa35f016ca6c51ab88ce4f2a3bfc3190efd46a6262965e8f0f15743c3401180260042865c40b2b6104ce01d8132a0b70c04ada4925856a249279fc03b2cad206e18c881a9df700f4b2c4e6788aa56420f2c3a303c939462e796409baf1b34b244dd388be565a6c3c4652bb517be36f85ee98cb158caf64a37863255a2518c3a32acd275e0da93b4921b173c486437b86f6275a516c04507c50ca619495d6821b043495245878c3e161a514c701146d289e3ed87ed00e5289626a9394944713540c0850a94431f844034a1f82ce287a0ffc03b018204bc0bd808901de0c9c0ff825c943f0aec15b940494334a2c3374a178ad6179c8d14a11899e28262ab8508940f152c23a4a058e6e18ba29fc5990a7d2806022809c93ff106c90b49f9830e4c524fbc41d256d27d621392b686d70adc15a81710e8e0daa4f6c4d329450fce224840d07e5279e0bf83410366054a4efc1b509b605fc0aa49db80b6115495191e493ab0a449014335866a1c424e4c4630889270e45691bd115e213414589bda9ca594a4ddc841109d226e225889a935f11849a849a78336030426a94732a4d269613b864a933f001c0068072933358cc4934969806625a24cbc033048659824c6d1e129fd261e36f870c930b21d43f6497d851a53fc156884110b113ee24c84fb268125ee21289718b324dba4b5c3d7098611444394969848e54124aec0492719255e076801c92a7136ca8d4951a7fe19124a6c4252a99252621289458b220f92459c4f508962324459493b807e10741f14939848e10440199662926f47540f949338486013c0198921912201ca485c45901492356020809c91231fb48de87ef109a51a2442c28b23891ef624384b88f73130ca4b4677881e4ea2338c677087619c23bfc81b24b652c23a4c0c102a5185e3c9886d075e0e422fdc71b0e950ec636b82ce824f145409340eb8dda03aca4a43838746185a1b2c443087a49f414f42df822a06ea16ec28b1f750a9e080812281cf034494a811e81b7270c1c182df13f20ec4511831f01ce28943d385fb01b627b41cb93c307060b7c4fc83b11446039c51287a705ba022c2fd827f01b627b41cb82a713b60a7c0f786c7063e219448a881b0e0a28844f385c90cc2081434b847f12150a9e0f7831f054e269c102836513cd17ee1d88a2305be27e40738a250f4e1b1c18f83830c4a1d24513886b13da1c6c2fd47498d8e1c642fdc7491252) (ReplayFast.packedGroup 6 0x4ee2bc1c425135d5e06250977f8092500abbec42525b152ee22d94baaef70ffcbbcd5bd281159e6394834ca74b59e49d297778b4e18442298652877319941dc878e8217042c8a357759a765dd469fc7a11a7d5dd63cc8d049a7f1e9c69f57738f321e7c67e577186061b0425d576f865a543abb6c89f123553ae14594eb2ca51d162508744aed713540c38508830b137c0c2576993ee107403086b10ae5511e9ba9446a8b31d7ca2c57678af2586abb2d61b1402190c286544fac36191424a944eaec7528c90b576188ce19e433987830d2d26f614589bcaebf136c04689c8aebb09e4b02575ba37a478a504c4a114115d663fb935caeaf005c032941507c95d568de93ccaea706d43bb53b18aba4ec2ba8c57927714c4e989954aae9f1564ad0457393ee4f8449d4233846615cc2e2412b825612faa54c6df29515d361678175106621a26ebc7cb0be21c3a433c0d11bad092e166886704955d2e18b80d705a117a62f4870d0e2a1aa417c85c2ae9317c450148fb8dee15a447d57478b3e27d27a9c5492315011e02382db04313d0e7b88f4302c63d4aba2d745230615148af57458a8e15248aa518ba316455c2a5917aae87186c2bb57418ff2024ab9fd4a313ed217626793f510ba2222a3fd1e3116e11da295c03d28fe0222292c52b0a4a1112b9dc59f009608529aec1670121123e24781110195242e027890a90a71b7c388482b9056214c9ae5739806e57b2a7ed4fd07e5547e3fc8093000e547ab9ac1a3122d5c2e01b94f5085e4a82490c2431241026618082f52e1602642c98260ae67550c45792a1109a5cae00291d8a3e300ec8f8415b89b60afc161815a81330b0415e827728ce026410c4921809e2482ab1c2bd05860104ab1572785820af40238216ae170b0415e804304ee0842b43d543116e4f32aa0c44f009e5a1aa20c18124ed386630c954a9be30c5cb5d42a99cae36acb958e1908d602d418083032e0a019cb9782f51be207bc12d82ff05363574027844f057e0af414582432ca622445e38bd917ae202cb96827925ba380c1a882a89be33574027844f08d60c0418194412a8235e4b82965300ce46f4b9788ad2e4e37c2aa0d70b016951066ae804f2a8216441f28409288155066ae93b327fa37c29d9c30105ea0984b994e199b565cac70c93b32e6a0c0417f829b051655046ef89f727b626cc31f89dcad6753bc04a8dc102ba47c29d9d45f2e6a37c270cd45f2e7202b46c8945f2e720c0417a81ef04ba36ac227972b05fe551c3ff87f710a246f4a098e1927b60184046829b1bb60a2cb598961083a4ecab9ccdab089e5ce4204973b2e7b00dc9505739ae725cee0568d84ae7300dc04987ff108a00dc95b85792e6f0914a7f5735a88a021cb995441a88208f4b90973385820af42cf8216ae63129cb0d572f8b22106c1f2415b836a056ab96c41123e55cae01f80452e5311ac05a5727882211cab92c1df04865c8e8ec828d10960ab2b90c2431bd15c7645788ad0ff246f48ea4081851a5c7203ec08100fa00aab8fc5910c8953aea7582a8ae3b0a2c6dc571b809e594ab80c04b04ea5c02b8cc35d17d957be6a2828b2bdd5c5e22789c3124d5c568da938aacc300c41249660ae2715e4b1a5711a57e4742b87cd6d048637d2b86c28b2a81330e1af835519855c2e02282772e015c2625093f6ae0f10d427c570581160114974570383be07e601c81f8a9bf537c3fb570185820af42cf8218a93b0b0415e949cadff106ca1753db85820b0c9ed56fd831249da9fbc19b27ed2c7659a83591639062e0c592768bf71b4c2fd56fb84f2027293bc4d524ed5be615f82bd2df25bec674835119a55bee15f82bd06aa0d7c65e56f9857e0af46648cdb06b233f2b7bd1b304b15bd6208917cade7091c03a559f801a567a9f7c57927de141a1a1c579092a0f9a0c2c0c106860612b78c01b02b55bbe20d8970addb389c36156eb85ee5062b74c1f104b15b9ea3492d1116a249a2c7c5911e21160e2c78582adcb18444cc56e38b3e2572b70d2d9273e166421556738af25342a9fc3392699189e9cc804b07d215e42c6862726ea54fa4f6c4d113d919de02a8676a85f16441f045df8b4e103c123857b0bbe59ca47fc61108a6194c47e88ff109a2264a1794b4adbf0014a5a5363a6c652d2b6ec8470c515b6e01f92e8adb300dc04b567182be42c294bc6152ce24a5ab6bc40b21b5448635c876e83f30b240fc40a382d60b2405180969653208412c484386722ca2409c81310853e9e226844b1f4d417e0af909e9cfb417c0b691209cf739ec73e830ea07740ec0b2817120854d8e0ed9362adab056c0aa817f068d523e3b5948eada7184496a47698eae1da2b68d58901255b3e4778c7aad9b126c06180f09a1f344468785d3183d5b2e2a58ebaa24305ac890505fa0be05c484556c982ce495a9e9c0f727a603c2a3ac1711dcd3c969e691889e3f3c9478b85491e3d511ea3a850d0ea6511ab63c1df115e20fc0f94a09899e064450456c5889a40b27cec5531f395b0e060817b01dd5b063b5864aad7f04a40ec56bd896614e2a4ac5a529295ae61d78674ad6f113c80e56b58dfe1bec30556b1857a0b0410856af8346530ab56c0c90d855aae12394fead53475c38886df0a19052619c9585001e0522a0dc6a50d5e1bf4a0d520d82e205948594795a832))))) (q (q (q (ReplayFast.packedGroup 6 0xaa416082bd047a09146f1803d24c60842a41d1d1104224baa40c04b27854fd635686c12e614eb61548d550cfe35a29c3d77506020bfc17a83031ace09146a652a980864f0a6efc67b0d0638ec6ef80b525524e1c2048d5d2632485c2bc93491bd14eae8de95f2a70f36ac33d86831c76270e22789c308e54d260198243108d4aa63418e26a44f113c4de4ddf9bbe095ca4e4ddf815a377a8c5c82108e9377eab8867b0d0600fc9138e3b23161ffc3fb8851237a36aca098ddf250b0a2c9c552279c7635fc6bc8d73234b0a2cb8a9412a3170af416195472d6542361458da4a0bf225400b841b27d218841f183e5090e4e3a7d2c3a501fa1faa7a1c59b29053d06297936c9bf734943cc8d2698fb339c09e8bb68bb72db456f85db168131c61d7879098df1cb48f74837820a14540d68839106e22fc43d84ad0d3a0cfa359c6b3094d079e01e81e689db0a2cb4e44eb89d631bc2768c7c98df13c42778c6e89db13b463841e7849a079a6fbd0bb208205b46994d379a6e059c0b18f509a6f3e940af908c9a673d24b528f909a1f1c6428b83a92b0d0cfe1d0833e8a9f4d242a74a1f9a1e287c5b24d0f9a1e2b6c2e58adc9a1f174c2ec8b60986b4ad40f24b758f4a1e6c5ba492d925a0792618c1e90d852e2e1ad8b4296ef447c88b854922252d7eba2918a96a71e7c5bb4b4996b62d743cc8b5e968b0194232949091d323a42d54b438f4a447a0f3c1e704292b2e5658b43207605b482f4b4395963d0a597c45b0c22576a594cb3d16861e945a24b1facb2100423292268bab175468785d10bb630d2576cb1f0ba22c9a2eacd0f1a6e175461c4acb95962bb47a081691e952bb60b09284959705ac81d4a1f96d2173c570493196462cac3cf8b2e91d730c48d28d32914b0eac1a3451b914a23ac5a4851b16bd23ae28b851516a522965608abf0a262b2a39ccfef22165ea4773470d87ee4caa275caef15ea13ac576422d845a5efa1d3c71f256a0a341d346a38cca0a72328c621088916b62ac88f687b72ca4aa1423987fe10042b582390d86505426f862127290f6622a960d296612a421f93f481f3016c22a80f8852b1c3450186db0c89099e22789c308e9029613380a5089e3fba052c7f9115e1ff446487ff25a21fdc31280a5246d099e0b38094814b0294a91911a814b446c39c87430a8a152c2a18167000e10cc1eb83db001a0f6404887ff0fee240c8dc93ab275a287c23981a304ce1724052911d1bf61a8c452893111d607949c38651052a16b2133d11f222e2e2c88e8dfb0d4624c40f28fef0532099a5c5d5552236119c3c1853d0882135c26c8b8b223237e4208970b2f723b9a5c5c409221e37dc20894f51dca520486940a58a8a445c885957107d6059c77393a10fee46f47f7804f014a068c88584e30b6e46ac88f854b17164aa2bdfc22900550ec61ab80d107615ef6395878caf7719fc24157b9a76e27dabdbc4191ddd5ed6b7b8094a9570cbcb5454858d9a52c4a55891283f700cc42b8859107e1fc4a4241f583f600140fa5773af665dcc76d57b3848a090c78c51e78352479ab55c4a52c3533f6669835119f95a9e35e86b709c134be01996aa8aeb07b435e86b70aea5a9a618cd2f1862172c61a4d2f8bb2174c69743fd945200ac1fe8117097d434688f833921a123560cc88d4af6306a4a9053a78c2a4e9a8f0c03323c1211ea7f884723a1520ea659482af5f05a419c8ad28c6718cc22257ad836e06e49e055498c325522b11c6750cde08dc2e2556f8092528c1f2545380925cba31bc4390c6d46dea2991b72c154d86164911ea4eb2ca4b1d5115a67e552a69fc55318ff117c24148bd820222f263ac48b0912056246ac27911a931ce9ae81672c452e2e5c5911b0e7a44525c5c73f26c1287605a8a0f8ac2120a506d275296126561cc839717b126264c48a1d141a146c4c549899312283c28a8994970f2e1c6398b890a3631fa5c3cc75170e144c5c54c758a2a145c63a4d3baade34ec69f8d06ae17446c2e490d52e1610442058ee722165da601f9768944f0f5c02a840d144d5eae0ca9466af53504c45b8926a3b700cc12191daaf3700fc20e806101115d2eba5977584865dce12490f8ae973bac1228ed2aadf1de4bba53b38f425dca2fdc04b276516e61ac85fa849f093c2dc4a25811a2892449c3971125470e0c191c2a383116c8e055678aae55ba2c5c58b2f35375e1978dd6a93b012ca4e54938db25d2aa45c4d729154e360dc956680bb01749c641118222524a71dc2a91c7558062329600a9f31894a7c53bf88ce4efa911d607244552be21f94aeaf331cac22251e1a8264784bcc57a7893a4e3abd2c03f0b32095c1f3801d01d64beabd1c6e9094d4c8696b853a8387135402484a113f2487c0e19320aadf133cab754b380b61e0c23380f98cea19bc14285a501f102ae145845903524f5ca598805001a02aa48fc061123d538e1eb94e29b3f3f746cf8d9d276d2216000800511095e862cc89f6af3f10a498c579d808a5cbabcdc1e90b7a5d0abccc92104861024a6694feab83090cae054cf8066533cadf5797912a005cb9754c98c22532412c57958d7a168abc9c2770c8d5e4612c978fa58249729d3c5a7051a4e9abc6ca1905355e2e3378a1926d95e262b295a0af0f0a4497a443b88761912354c6bd0d52129abc2ca03130e) (ReplayFast.packedGroup 6 0x527462d82832e0a01340c5d1e31b55050e1548625031a05ec6bb93f313965274141411b82361e5c04c86bb0d5a0af471382a90c4a1a442e4814303ca0d3c0c581ef053a0a0c0ca818d0eea0844155826d0e8e1efc3e681bf1b920b245fe8bf11a1e2de2155c21112420e0c60c429d857e0af45e58bc906a20d645e689210705062e189815d055218440c5828d053a52746bc429d869e189435d86ad032a1dd410882ab10ae4afc9b586291bda15e4954418b855202543ff92d125ba18ac0c582b083cb0a740f2828d062752746fa41e5853a0c4c1e8818f032607941548625057e0af40f7828d1b2a372c13f8035071a4bc2189c28d1c090a7618f829d293a377214ec31f0f2e0c0417f83d1053a0afc15e8bdb178e26545eb831307120f245f4888f0da62194166431f8552189418082ff03de0c7c0c9829d04fe2f1a18fd2031c0a35ec2269705009a5a0c6ce41e58c260aa20a1c5c905520794309814283cb0afc15e8bfb15aa1f2c1c181e506b20d6c56841e5857e0af45f6836315a5050e2e48797057e0af40a181e517fe2fb456987bf0f961f1c3e68c0f1816303460187190d9a52c427786ca83cb050c2e482a90f2e02640f2839706ce139c18f839f07460aac42b884d074e305c3df8c3e874f4fac3bf43678f2e1cdc3e387b30f8218ac4d08c1b182e23c451894b1251624b218fc143013207941cb85c9055218943cb82bf057a139c18f831929621dfc488891310c60d9c5e68c19071e36021b3c79701320f443df8e0506ce31046c08bd486cf0e9cb49884b05550c7e3cb8099182e26b418f8c3d07a21efc491871b1c0a30fc95a83a725720d9c155956910a9139e15f82bd0f9634ba1cbc5c90f2e0afc15e887d1102245449594b1063e1f2c3e08d2e863f305c3e38797182e2b8461e87cd0b7213bc61441e5857a2fbc1e8831f1c09050e2e482bf057a0efc0a18bed03ca34ba18fc30105fe0af4146829d17ad07961cb87970f822fe418f83c9111e24543854143877e17241548797062628341cb83c9111e222c4468865122a21e495a88e12962050c39b87b30f8218ac4d68c3f11e228c494581e482870aa43cb809906020bfc17a8303057e0af41c78e05089a139c6ff85b924ee26c45718dcd0286269a273c62509ce1c6c4688d812572058c56644e793622b8c61e89a70f92139c6154d818da60b340f7827c941b0efc15f82bd0b922834697c38f1bf1283618987970f661f046078c0b141a55825fdc2bf057a2fec1a9971897f70afc15e8ad106a22b4a5f9c05b08aa0a44b4149218f961f0460c43838f2e0afc15e87bf0f8e1f346208c0d17f630f4615835729622b8c48881bf256a0e0c5c2426d857e0af45f7835917fd084615f82bd2666062e15f82bd06aa0d7c5f6411b81321aec18082ff05ea1e3c3498625055238fc721829d051a046c5e38de304ea0f545f991128237026418082ff051a5a4c14e8bc717d647e4320885517d21e741554099823619fc31282a9031609b404c8de31bbe4e1c71b93ad042215e46978841211a4522108c11b0cfe1894154818b04da02646f18ddf270e38dc33e82f50d5a1c3c1808261275a00cc18082ff1b4a423414d8920823709b40c58ddf0d5a0c0417a811b1c764eb473a868504c21c3c12482111be61ab435f85a31cea00cc124830105fe0a6c6da828b124324845f085d717cd084673f830105fe0bd416082bd00860844139829b1b6a0a2c1ea911b17e70f145ed411b84da062c6ef830105ea09846c0811b1aca38dc6d8804f089e2fcc9c3968497e74aa42bc8bd1a3a24b04b29411b9b0209b46ef818b05ea0c0413082c1057a2f4402192a9042215e404d9705009a046c6aa91d11a8a23c414593aa82375c140268249023610447388da48237046cb8887ee82370af4161807500e6046c01880ef1ce236625e8c2f50602098435f86ad057e0af49c385a3242e1024b82804d2bde5a946f1857b23e62f445f98c050fde1fcc04d92bf25ba2b6c31782b106ae1cdc1df838f22255a96aed8daaabdf57bc6aa526386be1e9c88f52278832485a6c0c0b1031509b6056818b9b56377c0c58d811b0a0a2c1368e37244e382402d845528265a0c40292630ff2213471d96df0125489e6ef818b1b023614136830105fe0a6c913426d85160aa42278613137a0014000826d2d3b46d4af952279c6e0a2c15f92f51bc600f49ed808d136627446e88339222609d471d95230af227da6c0c18b1bbe489c6c08d431b2235ccaedc28b2b75489e0c58ddf244e0aa49d68e37211a4b7a913c18b1bbe489c71b908d25be3552913cddf2bb635946d8802f244d576e6ef82f506020984aed8d451cd6548aaedc411262200bc9fe87ff2542376cac3d2d12a895206314857913e9062e05986850cfe377c0c58d931cea4eb4b178db483170bd41808261031652046a18d452a47474447888f9237a47e440094fb910a024aa40d4fb290235caa7dd3231b225206ad89310a64709247384e79ad060ab421794fb10ad39c614591d126460ab20c5cddb031639ae2bc830105fe0bd41818d670af652046a6418baa46364498887ff0fee4b44309818a9bb715e46d8857b2902366a0c5d1bd0c561cdca918e7927b21cfc7358e030316376cb058e710aa6133c0cb850aaa4715e42bd94812c5e35e2a7ac857292321349f552638c4a)) (q (ReplayFast.packedGroup 6 0x15ec5f0431f814a0b04033966d040e01e418082ff01320a8c6d08081013236e42d38be3189609146cd83130af218fc6da9777294223f2033c2c1040e172403c830105fe026415180a50d761ab417a8067063e36d46a2868b04921e3c3878dbb01022fac08d8be708f61e7c5ef431f80ce0b0410385c906020bfc04c82a3014a1ab417a8303072e0924027826d1cf61a2c3878081063d0e5e03382c1040e172418082ff01320a8c05286ad05ea35b46b4829106cf1a2c387831f88fe046a033c2c1040e172403c809900ce0c7c1b38d6d1cd6350c1c6c6110c5223c447c91bd1002478c000809286cf0924027826d1b2a020496f431f9b7235146ed8d732dee4c42033c2c1040e172404c86250d1e01e418082ff0546029435d86c106060afc15e831f03de4aa4021857901025ac4b828273009a019c20c83671a8a367c1248be317ba2f5c5ec85d106b20d444908be686cf0d9c6b68d4f08b6539c97188f110aa56043174367849239e218fc5c901324e1c18f83670af637d4af8826c86cf026431285c90d5a1afc2d1938701022f8218fc6250b921ab435f85a31b7235146cd85df244e3682160cdab014a026435a85e313ea029404c86b50d121a342f185eb058235b46b88d6905220d9c90b8d4285830bfc35d8099014a1ad4346878f0d1201e418082f506060c7c73d8e81071a365498887f7237a1ffc96880810c264cecaea93d908b2068c160438d8d6a178c2f59216840f01e4052809906020bfc17a8303040e0e34346868b1cee36c46b38e750522116c9e6804f2d06201440593870ff24afc96e82af2622364495480430af25ac431792e304e60d54701438d814a11fc1c6431f809e0a44136831f055e090c1cb438d840e01e405280990d5a0bd41c68db91b6235143448db50c2202c46b9802f01261ffc96886290af21c44304438d813202041038099014a0e346b68d651ae21a246b483670162350a1b3c61112f60d9a1c6c20700f20264052838d0d120c7c15782ad0486397c1cbd3cd100a202c3fc92bf12064c441cb80b11af10e5e1cb861123820e9c6cb934b25510e9e3ce9468872f39fc6c983c50086446c13996b0871b013c04c8e770d1e09b4a22938686cf353401b92f12a8e1ffc96e8903055e1e748e0431f809e0bfc35d878f06020bd4181885710aa4afc8de93cd2baa029c73d8e81034610bc22c93d9058339ccb458e6e840f02cc052411b8236081c6238ca70c7e172c65042078b9a1744627863f1965046e6518c4b196a18fc2eb8cb080f3046c04c82f50602098412e82ff0546081c1048099058602044d980790401081e052811b05ea0c044fa82608237026411e80a50d761ab418082ff05ea0c0c2fa85ff0d1a1a243c7831f04ae046c73d8e811ada081c1ea876f1c0a0f1439f84811a164ecc6844207840e0d9c6ca4207808609cc955411b8132029408d85f50bfe18043468689063e0af4103845d080655d4026825705fe1aec3c7823d05ea09b46a28481071a0f54160438d84e635cc1b3c08123fe4c42160cdbb1b6a1aec356876f1b3a0f1439f96f91a161e7c684426d8522116cb414207847a029434480990bea17fc346831f04ae09b4240861106020bfc151830300ce1aec3c78081047a0ab442b87f9257e18ac05882c1040e0d9c1c689e325d10e363cc879b195d0d9e6cb93111ae10b0616082bd0432313c629802d0f32024c6cb431f86020bd4059825a84db36d45f98e1c823717b435a40a59c4e0c0405282f501320aa431286910bea1804b18897104b5029604c811b014a389c15486250d261a443cb826d063e0aa46dc844f015a365401a89bc863f0c0417f82a3063e23c447c91f910020d9a1c1c44d0c2223c445495d311f2217c8de82912382478c05482af2d320e74acf85192bbe1c74a284367a93a02b4a778d79278a35ca18fc2a905660964a348579062602b418f94ef0ffe1fdc96e890310a20d9cb498d9a86cf113430895d3237a0a448e091e301520abcb4c8719073a567c28c95df28a10c7e1548625057a35cc1488d792dd209fc6214313807a4f0a155c569053b239c469858084db026471382a90c4a1a4408d949d2e4235720f2c05b2eb502960528e26831715e4bc840a58236026415486250d261a4405295eb2882062c0ae8191032a372c6e18dbd1aea4cb4bda87f90af222bcaa1840903ca4adc6a441e5848652746e0418b81320aa4312869302361a4405295eb057a0b0cafa82a90c4a372c6e18611031618ac31487370af2316c14080ad255235241218dc0831751046de88f111f246f4400932d1aea02b46a493cd1b3102960528dc6828723c48fc9692814b0aa418082ff05ea0c0c0a1818b03ca05740c7817b1c0a37fc6bd8dcd014a0254965963a83cb062c0a1949d04220794b874211857a0b0c8f841e5855209b4108873703ca51a2136cddd0486353a108c2bf057a0f441c741e591f220046c295471bd1062e15483010606558ca4e812f2e1e5c1402680670836485c2bc825911e246f40c5414382860794ab1949d025e5c3a0f2c2a91cde365430992ee82871aec35682a90c4a0d3c3ba82bf057a050c0f28d8b04220574bda85792e4e0a0c0e695f884231aec356834f0eea52741418c5a83cb558ca4e812f1bda090c6b141438552184435d86ad0c4a0d3c3ba874726d623c48de92ef0286) (q (ReplayFast.packedGroup 6 0x1e44abd85110772205c5388bbf17022e545628bbb0bb207c4afb4a7195522b745fa8a71185e03441d880fd24992aa65418cb51a622aa46588ceb16c132d61d082b719e232d45b48aaf043e0d5c09e83b101fa373c8e74cf183e2176467895f7149933c637983a1056e03f4afb8b03043e323ea638a369507323c66a8b15150633ae10f9214902f358c6608a9119de2c9c6038ce501fa1b3406885eb02461e9440b8cf110c61c8c31e82d103e233aa6b1d2d717410de6192837907a9353e06886d306c65d326a4c66f046e19d26a1c59f0c8d34be119802a98b71cf42a58c5a8947186433d866e8937126c2519340937b0a2c4de8d2d8c26001400091e8986b30d446b4c19807e0f8a055c4c90155305e60c8c169a57152c8c593ec9a1f1d8416d82752cb533fe9cf921f27324c0a618c7550ece50742cf849d1862011a651c44f2da1316e98496d0908b348c69287a719f111c6238815f108a3b12152c563054927b6a2c868713d930f60ec92d30e2521166519671108a30f40af803502d6057467f8d0f0a86155c214963112e215e469590cd18b64262695c0932da2561c3ff4a058af228142854d0fa13a37646ea8c6899ff211461e815f006a05ac0ae8cff0ac6343c853815f006a024c3fc88af125e42fa687cd0b0a161d8c84e4d0b9276126424f89f700c2107401f84390882134c64293db0d621b0a684c65d0fa533fe860809319fe1ffc217844b08924c2496886290e6e15e496689f7215133fe04996d125421ffc20492d1256e15e43178737259a43142a490bc995f280c4c383e8994f0f449d84c69807e10a4b1883e30b0a165424c93750ed2142a4f6c5832a2121160af816b213a05740af8c3d006a484ca2f89ed04ea024c3ff884518d215e485f9737212931a604987f9115e4adc4fb840908e653cc22590a893db024c3fc88af1bb2484c3b58625055227b4285854318d211d2006d1bd0c2221cc00691e29947057c2388ca181663b12644c4392ca911c60af8fcf08e2057c858815d02d6057c61e8ca112f637646ea909d217e322420c90c7214d32269cc804b26de0f8c2c6849926ea3222650c15f212a090c145920299131da4b2a4c87a6ea4b82642c7010dfe0ffa4f6c9ed24bd31ae344845d083e120a633c093189f46fc8f14471987a05ac39c815f08e242fc9fe8fce88e3057c0ae803518ce11c420d94f3214d11c64b890952a8e1fe44578471189e278c8534c4f9baa37642da8c4e88e3150c2ab847118d3112c85e4c6782be00d40ae8409082210346ec8dd5217e429cb7790950b6a313c2a18557217a316e2258c53ab12551a627c50b0e6e1dac09f90c08b6b1344269938f07c2127c21c843f26ea16d42bb80230805311e6958d2d0f4e33fa621c5bd28f931069ba8ef8987b057c0b690ba983741f40b3904098333064634879918cd30663d0879d1909305e6448c6b0f4e321a609c2450561303ea65954883330664b3e4bff899e155442e8506808f09d40234bfd89861cf4a364bfba9ea0ab25f9c6e705c92fbe12180330e312fae20896f297d355dc98d4be3860a0bdc13045318a6258a25f0c3a1257206b441d887e97b7186433f82948a5b133c2964bd589b60552459c545098622ca5e6c299293d2f26030842301112f1e14592f49463030448049cb8fea56fa39cc9cb1ede022c0348dfd1bf23fbc39c844f009e28c488c841b26324354121826d2d06447414285b720be4fa4232939b0cf21a044d44a31abb63fba506c84d2d2527d6206802f29e5278e20694389397023c0349728936322b48de9652935b123429784e0934f00fc95b877707c6122c9c749a18e360cfa496c45f0889248e912961a92430924208966291ff12c420348e188be135c22248b988325112455c2492d0122a66369371183d223e03285bf080522062d387cd851a4a5a3e5c5a7051a23fa3e4c4e528d11df69ab80928ea31b9438ec489094d1c6602795bf1006478a387c29111e223e496883831152217c45a91c1055e1e8cb1d470b885225c2281c61326d513fe28184ff0a0a4a9a27dc49f09f51b86a01801708011b4602a898500e51ad621283e48d1b5cac04945ed88ce19f49a145eb81a2048c936852088f713bc1b180d908f5177e3d8954e8baf0c8c36387508b734714923929e8b470cbc3874581875e4db219ac6df06690bb6a49924705d908b601f822d25f50e761ce87a302461df495a88148a330e1c92a412582020492273c6e124690cae370832b05cd125e3648708822f045caee4481890e538223dc6d1059e21a43f488b91256125c34e874a874f1044aa14397892a5d9a1b3c61508a622aa18fc61108b622aa189c8750fed0b061548e26840f073468241f98f061c4208dd3c5236a4f32057cef7262102962bc81f881331394a71408198264da43ce87a70f5234aa03cc02f23f5019e18082ff01320a8c05286ad05ea0c0c16082070b920204057806706ce39ea033c0af0132029403c82c1040e019cb3680810b920c0417f82a30d5a0bd41898e1d0d161c3c213811a8627172435682f50b4e2f8c6258e570d1618fc3878cb10bb232d2057c099014a01e4160820700ce59b418f8081062602bc1cb861129010e5e47888f911525d6c40097770002024c6bf431386020bfc1518397062615e405795231b290e5e31285c90d7e1ab42d18df5048a) (ReplayFast.packedGroup 6 0x1e9411085d30e0a24447d286a315f50bc617886ef14f50b461688b7a85e303f41518bed198e174c36387a50e12447c48d87e70246058486242a381a217ac16c87a50ba63032035c6f7198a2a4c6058ce717462cac67a82b501a2088407e84ef06c6234443088691f4a1f9c41982af023e05e442b806b2e81040e2e3807f0e561cb41d787bf06f24a1c0e6927903a6071496b83d50622075c3dd8103054618f4a6c42a38e5a1c8c39587170a221e2449686f702ae1a4c34a86250c7e172428582a315c22b1c5b28b1914a208840f885690dae205c471857e85470bc41518bb718fa2a9407e8be085e30d6c1ab8cd88547447c88986c90a9604f45de8b9714ce2f1436b83b12b921d32081c5c7075e1efc943837924f20f5417c807f0d6e1cb4395824b0e461c5c0e681d3038a0c440eb87bb0f5a536428892d702ae142c22284790a661a4c34a82a30c7e1724304840905e2125c486911f020629843d28a688207444c09e8be121463f24364810328fd24361ad835715091b2688f91130a96427a24bca3b1496294c52081f106b22492178c2b70dee0bc424b8ac9074203f443387eb12221c2451b86c91625219e1108225159d205e07e9644892f1bdc5808ac1162208947d28911146d0bc61789215092e2e445d6835710cd125e554835717250bc61788221044a125c5eb47ad8e561cb431e45c7875e1efc943837924f201fc396872b0b8e18f633184448b8f0ebc3df83790f764a1c0e681d703a607141ea831124f24b5c17c807f0d6e1cb4395824b102e1c8ca6c8511125a1a542e484450a660a8c31e87ad0b8e2da45578d1710cf034434c463d972a2a0c5fa45c78f5a447c2e38aa30f4a2ac22e3c7ad0b8e1e945c98b6a8b8f2ed46128cab19d62d5a125c65d2abe27242e3407f875e1efc1bc9287039a074c0e292d707aa0c440eb87bb077e1e441dc878f0a2255ec32e807f102e29c42bc863f0c7a4b3412588671a4233545b48aaf177e34e427787ad0da604f4068974c90cf219c486835b06b22c52486d11f22361cf43d2909f176a04f45ab486796d62f0465b8ceb15611eb61ab835916d5092e6128bf5186e2ad4531407f875e1efc1bc9287039a49e40e981c525ae0ee43c7879107aa0c440eb87bb0dee01fc125863f0c7a17cc3d68c0116f629b46058bed17b21744350c2250d411eb637b822105a21eb466f8cc51526327403682b501fa0e94b5d47ad84421bdc2e987ad197229ec663806d01fa1b1c42dd26f0e111eb63508a8d14861bbe53a8a948d430ad407e8a3705b2244406885979f4a2bea24bc0d105b328dc936812285a32e3c5d18abb14b62e942e983631725092e32782d104962e3c5d18b9f1576296c48681f111ce218c433424b8496088437b864f05b233b46628a93193a243415a80fd0b2d0b6632782d9197e2434364943c85b3193c15a82d9092d165e1d2940c892f088437b864f151e29dc48683a5247623b42978877020a2a2a16cc2b504421bdc51b891111ca3e944868c9685a31bdc5bd8a6d181630145f68bd90d9a172c15a82251f4a508a125c5d30b9e33b203fc3af0f7e0de494381cd24f2074c0e292d707721e3c32d865d0c9e1e44abd851107aa0c4417c82fb03ae1eec37e877900ce0efc24b87ad05a219ec320863f259a01fc91d852f18de092ca3e85972ee501fe3c892d70f1e1904966863f0cfe193c24b865d0a22019c377807f05b2165e056827a85b319ec32e864f2ee6092c7a085968497088442d824b143e174c69a84ef1a39092e1d082b70dee29ac54080fd10ee0bcc47688c3107616ac0d686a1027a12b45a5407f8dde1b1496682210c9e55ec37e81ef28ce2aac297885b288a02d4034807f042e00a416c8acb1626287c592824a9557119c29c8597a8ca4a92168c3bf0ef21efc1d783790f764a1c0e681d703a60f5418883b90f1e1e442889279038a4b5cabd865d0c9e125c3d68067050209f4058931d0d2e58f42c3923b0b9207bc11083a1056e1bdc28886fd0a5e31bc42d86c50b2e29ac54080fd0fd6218416882cd01a22c92540caad14962a845558a758f4a0d8c88f4a6b9502233e1d082b70dee03f443b82f311da230c41d85ab035a1a8409e84ad161d216e11086f7121a23b4b2280fd020a29f448688e51222239c43185cf03e21b5c1668357146e29423d6c3a1056e1bdc42d87ad119e2b845f38a75044a03f48e783b0919f15e41d082b70dee172c4678a3b159e03f41128c8e919f0d5c09e911f21420ac4304867b0d06215c96e84092236444c95f88b508ee11cc3d2960890b72b445358bf915862f5a3d6cab5223e0ac442d8adb119e2b846148a750f5a04f42778d4e95b7298c56c8a6f17be2b0e1129214956b0d5c1ac8ae30c7a2b6a531d11f0f4a0ac442b92bf0c5e446c320863f1865125e24b8ab517062de45be8a5506ae447c5c987a50b962e1431e8b7e892f125c5c08a63176e299c5de8ac701a218fc31e8357178a13bc56188d094c71b342e98a6315822ecc53083570c7e18f4068911f22362ee4167873d158721a44198179011e0a02531ca63158618f4564cac92b5a2d0a531c357223e1e945c98a630c7a29a25c9c6cd01a22e2e9488a3697032e5c5c88b93157218f4554cb8b1731125e2e7890d11ce239443189111552125c5cb4aa98dae07c41668357146e2b1a538c78f0cba)))) (q (q (ReplayFast.packedGroup 6 0x2584167432f8dae1b4c3668b671bae2dca178c3af0f7e1e3c39594d90a220de4035837f070201fc0e281d703a60b3c012801912b203bc07e832f102a0bc2197c39f106a0c4614581ae85e347140d5896c859f24b4349869504f20a4ea2f80b481b303f41cf82b7106a0a8c0d78b4d05261be47d2406d875e1efc1bc806b069e0dfc1c0807f038a075c0e9806d14922b045ae8b1124ce2c0406c80cd01ae0b3c5a342d985460b4e430891c859f25bcaae81ab8a16489206cc317074203f415b824b10c2218c41a82a316ae1974aaf85e90a222d6c0d786f305261f8a036c06b079e075c0e283af0f7e074c1c0837f069e0de437e806701b2033407981ab14c22e445dc9267062e092c43487e7054e2eb4243812301f60c3c25d932b0a6601941678ba70806469c090806d16f90b3e07984872656019423f82d10e1a5744907823a83570ebc3df81d306f201ac1bf80d901e6125406681d700fe0e041a783a1027a0b4c5538cd3143603f41678831107221f40ba81ab035a0cfc22c84c30e425472167c31710ca0b3c1d886cd1a3e5d2469442d380fe04f41d787bf03a60de4035837f01b203cc06681d7069e268443e886505e229fc36988d105a60c6416c8aa485e3219403f871b07420ebc3df837900d603341a783cf03ae0adc07e8be10a2231c4aaf94d90d4e19941258ccf191a0894b01871119a1092e18b88d081b3092c03f80d9027a01ac1a7838103ae074c553871b129e1efc1d7923b2aba53643958511088a2f84299810515390b6636f8dd725662a840f88a6e849701fc06c813d075e1efc035834f06de0dfc0e2815703ae03f412582d929b21e3c288871717c10b66332865b0cc611144ec828b1f5d092e3df83af06f201ac1a7838100fe075c06c80fd027a034466989e50e362f84288923b29b1036606c83af0f7e01ac1bf8381038a075c5d5850b13164894aae40d9875e1efc1bc806b069e0dbc1bf838100fe07140ab81d703a61de41df84950a1e03645308b911772034c18b86d90e3613c446887e912561d349fc8fba81b30adc09e824b14fe2a9c06c84f12085092e0699043209636fc2788cd30f5e0c5c36c8935059e217c43082b105e20aba11bd1cf11a101fe0e2806b07020dfc1b7834f075e1efc1bc807f046e092c6628ba3165633d44f882b5062e03f406888d110c221a43f3811f00d20b64396872b24ce32741518cef0cba557c496869304f202d216cc3b90f1e327432e8cef05471bdc188424b846e0ebc3df81d300d60e041bf836f069e0de40eb824b05461b1435386df0dba0ee43c7850f01e6193c16c832f1612331c65e8cbb09de034c83e432f80d60dfc1b7834f065e0e9423d886110d223943f38909044a4714649447b862e0b3c94f80d116410e963df85c924310cbe18b82b50dee338464b929f044a125a16cc6df0a1e2e3c5ce8abb174a13bc068907c85471efc197871084970cbc3df83af0e221b1435386df0f1e19746608ba119c60c5c2dc423780d60dbc1d787bf03a60de403f8a9306fe0e040eb8237152a290c54684ef14f6143c0798a8901b241f211bc32f10a501fe1d787bf03a601ac1c0837f06de0d3c1bc807f0f220ee43c785110c9e19740eb824b14f6290c54a8a7715222a3418c87a509de089416c8a8705a229b411b85d305450b662e8854f2961092e379834f0646092c16882d915da2c245938abb0d422bea16cc32305b203f45c78ba1173617445c942d986460b646638cbd0d8e1e94277854f0e0d092e379824b17da2e3c5848cc71916330465e80fd0d8e087c1d285d3046e1e9434f94c70e09092e37982b504962cb45938abb16462b4c57d88670ba61e947d289112961092e36682b50de6034416788610496301c5bd8bd9062308947d2424b8d9a03441678861056a1bcc1258ba119320bc610f8fa485471a6ca5889190b5501fe035836f075e1efc1bc807f06320c8c53d407f83ae01fa125c6cd01a2174c5c542378622296c1518a9080ff01ac1a7836f06fe0e0438b8237075e1efc1bc83bf00fe092c65e8b23173a0bc454642d1810e1804b08827524d1092e11e872d02ae1c5c1a782d104962c245968a4315761e942eb852105621394489891b10ae218c3f387f91046234440d9579012a4d340f780691ec6097cb0885f5242d092e38b831114f62a5436687a509de11ec3a58a8912522454a5885d10b962a1c1ee8a8e846f27ac4a589f30206259a03fc72b0e5a1adc379806b07020dfc1b7834f075e1efc1bc807f05a2339465e8b23173a2a3412582b50d9a034410e8237059e325424bcfa510c10b46395872d0e2e1adc1a782d106222a4454a865d2abe092c3d284ef125a08dc3498a772426409a188c103174a331c178c0fd05b31b3494742d18e561cb435b86f316122cb45218b2715760ad43d2824b0a42087411b8597122101fe38b870300d60e041bf836f069e0ebc3df837905a201fc1518b09165a290c56986cd0f4a03f42e987050efe246c12193d085470a8c5368a7b152a174c36687a509de1b2c38242a381fa0a8c66381038f4a13bc2eb407f80d60dfc1b783af0f7e0de416c406b875e1efc1bc83bf07aa1eec94381cd03ae074c0e282f906224b5c03f872d0e46055c2e3810300d60b4417882d9997a2c8c6018a8d01a2174c07e82d885e31bdc1788b09165a290c56982b50d9a) (ReplayFast.packedGroup 6 0x1e3c32e85810a2214bc0e2807f03a601ac1bf8379002a2b1458a8a4d062e03640a5401580fe0e7c035837f0f7e01b42c0852f075e1cb43c7865d08f614440eb81c5056e074c1c0834f06f2089406d80fb1492294c520893f148e1b4c082821d0fd61f8c43782f310c221ec41c88c111a20b340d7812703be00e404f8373028a037400a421d875e1efc0e9806b06fe0de45208319092e0cfa07dc0fb05da0c820a5c8152af103ee07e83170545036e55f8a39157204046f840d781ae019c37e83af00d60f3c03684390f7e1604297872d0f1e197416e864f038a0ee4288837f07024b3426d84c1087e01fc15b81d3069e0de41df80b504f209ccbb080db04d20cec10e8abf14722b1455c895b156e0404112831704ca1a6407d80bb01aa0fbca4d814a843b0cec23d85c9043a0c4458a8b6b149a0c5c36980d9050e21845b482cd0be217fc5b081f115b90c462e482b7044a0c445208a47020a125c43b88ed0b5e24241f68a4b0be6291224bc319062a29442ff8a3a862308942e4831105da233a188c0fd044a0adc18b8310843b11ec57c8a3f16062bfc18b80fd043a205c47688c32a75087610e825b10cd11ee37b86f9169909a609e826908f6058c82890771f6e4694830447ba0124fe48b24269827a11ec1eb844904d213b4a6088af092d13b678d910308f2408a24bc44907ae5304493880528263a82134c44907ae058c13489272d9611d2134c8af116a228c96e8269055d11ee23d844f09d911ee7da81631ff50b76a3c840681b7036c16e8ec121223f2c23cc2430763013c227968485bb0b7484c8ebd2e2e3f1a16ec44901fe3b347eb8055043f090cb4240ff88920f5ca6091a5115e249c74a40dba12642d485291a51f99035e1d787bf00da1cb43c7865d038a01ac1e783b90b0214441bf8381259a136c297843903ae01fc0e9834f06f20efc235847f016202cc341867f07fe036c16c82dd01ae087c1d880ff149a0fb452343b1962a0fb4587421f96060fb457f40ff862e03f410f80ff062e03f41d082b70df20c4643788390621035e59e8b3b161a291459f8afd0df21a6418b8225102e035c46f8b390aa22ca436f85a285bb0e8415b82dd148228fc523821f020a03ec18c833fa432294216ec3a1056e03f416e8af9161e087c07d832324322c6216ec31701fa0e8415b82dd16062bfc07d821d04c2219a16ec31701fa0e8415b821f01f603fe5a88b4d0da603fa07dc6f901f5087e10e8225043e098456e40db856e036c55f8a39158a2ae455b8abd0df204041128317073e0fb407dc2f3118212ba06dc0db05ba03ec0b38ec523fa411207dcf4f1ea23a0c7a280fb1e990b7623881631ec63d547b08e851ebe03ee39e840f1751036e06d84711d1a3ddc79b8f9f081e00c422a80e78492548206dd0891e963ad4863906480db499c3df806b075e0de41bf8381038a0cfc06d806d03a6039c05a8479074a59541b780fb1306264c4c0894101a213bc16e43a5af3255721b7c025003203ba19fc27901620e9434940fb81b60714035837f06de055c03f813d1bed039e06d806d075e1efc1bc806b069e0dbc1bf838100fe07140ab81d703a602cc05680e72c9a1974285923b004a00640779219076204f407d84ef08f628ac4f08225067d11ee2a3854521710ec64c8899312821c6c081433f827a03ec2778a33242a255207dd04308e23d6a073c0ad00d602cc06d806d00fe07140eb81d3075e1efc1bc834f07020f3c07380fa865f29640818b9881f70dfc1e78381075e1efca2f80fa85b334cc127c471183503ee37e806727121a4c3319571067e03ec187824f04fd03ee07d86b90f122d7c25c957f00ba06aa07dc6fd0f225af436140e78b9201a437e86ab0d8a1a9c3c8878f0a22193c32e86630cf655c429c92c5265603ec07382d9065e0b4c191885a85a729641698a84865f33641698b9685b3019c42485fd2b49039e16c831701cd0b6616c832f073e03fc1128319062a0ec409e82cf035a1a6c47488388763299c4248a54865f295c1698a7885e31c6c5f042d995622994169c71b059f04f45f040ff873e0adc37b82250fd60b4a06dc3af0f7e0de4035834f06fe01fc0e281d3077e0b3c06d86a70f220bc407f893d247503fe33286c5074a196c32e82b7062e0cbc05a867f125a03fc4ac82d912e50cbe332865d056e01a491d80ff12b225cc190c0fd05470a8cb4642f192ca48ea176c32306422c644248ad081b70ebc3df837900d60d3c1bf8381059e0e94332865d03ae0bb4638871701b60bc491d4287856e1bcc3848911050e3e92178c1c500fe0adc1d787bf03a601ac1c0837f069e0de41df893d12ca03fc4ac897304fe0c5c19781ef0546522206dc65d0f7e189431f867b2476168c4b2897912e625dc94180db0b965212176c1c5059e0e94331865b0cba075c37e80670f1214e417684870d860bc431f9743004e48ea178c2f104fd0e96045923a85e3019c9db947c85db07140eb82cf00da0ebc3df837900d60dfc1c081d305e20bb491d433f8b0e09fa176c08b127a25944ac896d04fe03f40f782ec85e3143c32e87bf0c7e19ec91d85a301b625cc50589772506172c8cd42cf875e1efc035837f03a653643c7872b05e224f416742f1875e1efc3c7872b29b20de4035837f05e2259416742f18f7e0ebc035837f29b21e3c395926705e2)) (q (ReplayFast.packedGroup 6 0x21b2284c4990a1117fe9b697990f21035618e80d5249517f620691da8be715e427c849507c117ae79482451dc117a668487d88baf117420c84012eae0ffa1b8d3e107c903ae1b880ea8bab31e463b85cf179d174650688ae8b9700bc36845c78c221c3c31445b9810e09822d7c4c5238d0f5617e830907a910de26484368b5b0f443ec45a3839602222cbc7230db650422bfc6fb0dfa1f42153d1cd054d155617d830b04c1045699581150a79153e96b87d0814700e40514533887e54e21bfc30306fd03661ae80d8854b065c152452d8aaa14b21b3c3d706cd14c60308b1e8a43103c9d344f1884e5eda153c323054d0dce3cb837289db11c481d44e788be16b2256c4612f7505e636d8178892f109c60c447b891a14c2237c465111d0fbe23594f887db1044af340cf9082033a1dcc45529650ed601a95b4874300d4973439b806a565a1bfc2fb2cad0de621497a486e711ac7a9436d8aaa217219fc6fb28350cee1d5832506da0f52199c5fd130d0cc6195967d09cd0cbe309953c8643180c10b431983ae142a188c3ad2d710bc61d6829a85db0ccc8eb42d985f2486a169c1932df50b4622a89bc859f562404a42cd898a538a151c6ff06120c3437e92f68543077c143c243144d083626c86508407080c106802a823f03f408f4273807e135c95b97a307c505167ab8f4702c63e1209acb1d01b30d441af8b2c81070754161812f025a04d401f828708c6119c95b83e304e604442bc849f0916032c0c081b525da4b34aaa853b0e5e48f439b96a3076a05143c793b7294615ac06c87970106175487c80ad01660a846c78f891e763eac07f8fa8854346349ee9546850f0b0c012812f025a00fc95b83e304e6127c24584cf088a032c982856d0302321a139c03f256e0f8c374848b094d09b60b596d884d3023426a946484cb1aac890424b82fe08ee0da957a846f497445b9542844f0be41728efa844b12ecbaf932a84471164b8d421d889611ba0d6cd49248a19ba0bcc7c30b4505d660783e482e70e24081414b88b2130c8e341458852269a0a0ca2d242e12542bc92eb09f1049e136829100024802083c41b27d1041695f88c70a961cf4b1c93d8820714149ff40ff870651a207dc7290ee9036e37a86f3187d03663d982a081af10a420e85c481ab03f41cd87ea813f184c5fd407f89161224480407d8662041c03e813680db0814b2e406b899e142a02ed5e5012900561d787bf06f201ac1a7837f03a6071403685810a5e144400a80cd00ba01fc55f8a390d322ae203fc06b06fe1efc03685810a5e0ebc396878f0cba017423d81d306f2005407980cd077214441e7807f056e0e041a783a1013e294c5208a3f149a291c10e8225020a08da04fc09f01aa2be406b832310a62c6206bc0fd01b2492a06ac3170496218406c869915fd027e58d869916a101761d787bf03a60de4035837f002a03cc066806d0b0214441c0852f079e075c0e2807f069e017404f83a1027a03f416781ad0d3a1c6c41c8819117e12b409183171999027e3df85810a2214bc1d78379013e2e6434c8bb0813f019c1d787bf0b021cb43c7865d077214441bc871b013e03541978853172d027e38d85810a2214bc15b8317013e092c1cf886101ae2ed45d686f7044a04043f540d784961fa4495886910661b4c1d7872d0f1e1604288852f0dfa1a64277810302f21d345d7808f0c4a1b7c13f8c6f0b0e168a02ec3af0f7e074c1bc806b06fe005407980cd00da1cb43c7865d07721604288852f03ae071403f82b707020d3c06d80d700ba29844a18a5714d22994277839f0dee03740a080fb11a221844349619106605e4132802f2a2a4c4207dc319062a299c95e8a5481bb0dcc0ba883310fd017600a80cd0f7e01b42c085110a5e01fc0e9806b07020d3c1d0813d00ba023c0b9882d10f220d44d081ad020a2a7a02ec07f027a035c1d787bf03a601ac1bf80670dfa0f3c03684390b0214bc396878f0cba0b741c092cd09b6075c1a783bf00ba11fc341867f01ba03fc07d91fd215503fe09e83a1152e20dc54c40fb881e42fa06ecf5b1ec63d547af8f61081e1cf454d40d780ce1bf41d7806b079e01b421c87bf0b0214bc396878f0cba0b7426d84c100fe035c09e80dd1942017600a80670dfa0ebc03583cf00da10e43df85810a5e1cb43c7865d05ba07141dc84db03a60dfc1bc83bf2ba202d4077938900ba00a4187823b047a42c47e790a70892016ca7540dd84f209cc05680b11d9a3b0475e80ff1d85035e03386fd075e01ac1e7806d08721efc2c0852f0e5a1e3c32e82dd038a0dfc1c092cd03ae074c5308a6914ca297c27780dd01ae09e413980ad1db63bc475091a51e35037623f80b314ba0fb477840d7875e1efc0e981c500da16042978a5f0e5a1e3c32e8a65002a019c37e806b079e10e416e83b906fe0e0496683792ba202d4077938900ba00a4187823b05a229741f69132802b01ac03687bf0b020dfc1c092cd09b6035c03480ad05b2005206dca7d14b2041416940d59722334c09e80fd05e1027e34c8b8c802b0ebc3df806d0e5a1e3c32e83b90b02144429781c500fe0adc0e9806b07020dfc1a7837908f6005457c8a3f156e2c1c4b18b0315fe0c5c07e83a10e362f8434c9579028a035440a883511761fac0d784af0446089c51091c8802b0ebc3df806d0e5a) (q (ReplayFast.packedGroup 6 0x270c80a42a782c202ec0ef83390fc220949a6421d80b61eea0c5c18b043a102496c421d83161d141e18997043a01a40c5846b07d65b847f1421d93860f0c034818b08d60facb7083c303160a9ca958933282609f48de84a1141222b46329105043a44221e1c3d70892062c15383c3015a3a547538a0908e620dc75145a98ac63aaa1e1c9c3054e02b478842a7854e062c23583eb015a10ac96c42a7aa2e062a0ccc62505523a546a58ecf282627b470c91bd1da23b24456821c8317062c0cc80ad219506660cc8721202906660c5887f0e4221f405683eb08d621ec0cc895d0af224bc45887f1115a225c45a87e525ba03342249483223636cc6db8ea7049253f4ac182b1055a01d42f085a907320f0c08082a690ff21f40c5872110fe02b423583eb12ba15e449788b10fe222bc95f91d1111d21fe0c5872110fa02b423583eb04be25742bc88d50082063404e863f0c8624bc45788b5116220fc96e87f110fe3f7474b824915be0ac445bc361187521fea3782451d322b7c0fa8363187521f6390818b08d60fac0c6887d21f2519c81780ad12ba3a942bc96e5053921f605689971d4921eea3382770b3e5114a0e895d010e255a431c42b183d21760ef94ce8f0b0634a3346f3885622a22cbc35d15bd062e056818b10ba10347888229881251aa0c5c86311aa062c33d86190f0a21ec42e82a9031a022c2c8971f2d561f6c114859711363c322cbc619115e22b446391bd112e21d4a61960d0872068c9d192a3289e145478642298116062c42e82a911aa186433d971f0b225aac3ed9407045222b444d91e121ed08a60c586190cf65c7c020859107d2235442e82a9031a46f4379887529861bf439185970cd6068c11448638f0a21ec42e8f1110ba062c431893321f5218e431874b230d218e154808b041a396c431478590f621f4785818b10ba0aa43c287ed0316501c2fe90f48f0b063402088d50cf618648de88972986472473381a3050a16942c883e92e3e19c439185970dfa08a640a93ff0c0a5d0c3c287b70f6a08a4b5f487d90ba45fa43dc87b081a3a7a43dd5c70316217445887f110fa22bc154818d08920f5c43f888f11aa21ea447cea70bfa3fa243dca01118e022c13e86190cf61644b8f96ab0fb6223ca278435098228c443d488f8a8a405a3edc467041a1f6c3b885b3297d21fea33901a90fb408c75094070bfa3f9242ec0ad10b921eeaca94f11fa5217642e8409081a4c6443cced9234a3a7a437d2bf27da4f7c08248678e8e58e49b5485d93862172431c5990b0e2052106c467041921760c590151d3e193c2e4885c87df1364222418b83160fbc05688671e21062e1f7818b015a3c4a0c5c3ef031521860568ea0831702b44308409242e062c74f4861815a550c45691bd24ba3a7a42ec99705391fa6206968687df218c42e886f081a550c45691bd031a2184b3e87e907d60fba437c86310ba0634b7380690e8e2184b3e869a90bb218c206885d10d3270c812485d90c621740f785c9053b0a74493436782d20d9a431c86323261034b43901a90cf0634a3388631e26219676c8e9f00b61b32431c18d28ce218642e840d132e5a1c7f1485da1fa1034499901c8e8749f474a4379a8be0a041bc43f384ea484214ec8af0c264afc8e892370e8622b444b88af109a0a741f94519a44a146242dd45f1d15214e39b89a490931f9c7454637811618da40dc81b282520e630c942a906f1324a6a4833a0ae386482a483188125332416d45f203120ae31c94d12c36164431a950d103f0bf4186825b2459206e14594911009205e14d8670902b586cb5593bc90230a34a5a47f5803653723edc4672aee1f6a3f4d12324ba3fc23f3d45f1f291f8e2d997428fb7119cae187cba3de11122e8c5d12c751f2613a8c310c951f160d18285277d1f0eb8888ae8133184422496d101264bc404c87f689d3184c9c592af23590a2622483d72d264f3c42891f9116a23c43e4847481bb213495f92372a3e5304a5a958509d20a2406e4121903e04823dfc2330cf11eeead394368f670a2c00747af83120324a9a47ad893e1654b0d479192d623c23bfc2912aa5054602d84492d09003e19c84c9035251744028823109a003c0a8426f84de10d49a644338d520fa20fbc01308665b740fb477988e622bc95f85028e9b50cc456474ba82622dc44d4749aa861cbe45788ad109a46f48f1800b23b11c8622495e728251c6e30c867d07711c362bc85c6801f003c1354709a7e20532383c7330695004600893508e07102c3e543ef851a1844aa183ef115e4afc42692fd28d10d9e30a84c5067220ac1b346f98e9e240424c8029267e1b0c9c7935e8deb1bfcb2446f380aa46f444b95f3292a0fca249c4d10932124a377c4cf2a59066ea9584a10336536c9cf429d8ad20a74a9b46d9878a0ac236bc16b274118de96c84a103364e7c31b97648da71fd444d46d182e24de2366c2992d3a4f12365c6ab09c11b26a8d83c526191b1ea89842a8d4f07a410c42bb85720aec3ed42e78dda0c9c17345e7870a1f12117c22f0bce4912351c81126511a869f192b68d3f06a422c816728ed1a7637692608d371ce47734699811a137ca5e46658dd24d6a328d651085a566231ec4952c9518267cb82671e69061e0c384d5018224044fc81c70a15180e3a493c709be2292300d4ad1c32) (ReplayFast.packedGroup 6 0x13363ac8644858f01c479a41dd83ba0d9c0ee81f580e23e520eec1dd058e0774038945f1f2e07d4b1844cbaa265c7c3b5827a898f1fdc9dd44ab8a8a1124b2843c38c3217b21b3c36721f10b1ea2f82c721f60d9ea1a9546858f11244de42bb80b646f444b80a70f8a530a082c54b08ea22bc6958105054315e431e428989ae4e3cb1841dd88d601c405a418b9ed201c60568071081a1024865946b263221e4788407f8f8611ca038c07f00e2062c23583eb03ba02b415041dd815a01fc038818903161c8426a808b089211ac1f582bb2d2e0a2423484452036183c26a846b08e622bc95f884d0c561cdc28581d7038e158c0ab86932f7a0cdc398834705ee5aa469d9573206d062e056818b0e4201fc038818903ba519c022975d1f723a7c7f1887d0d350776327872100fe01c404583eb03ba0aecb4b9017203601c403f818909aa062c2248473115e4afc7dc82c71d3248dc39b873f0b52142a163c44908e622c43f888ad112e22bc95f83d700aa00c4a7e958300e636a42558825246e474426386cf11f50aee3908e9f132e3f8a15cc5012e3d0a9e01487e2854313540c480452eba2804a3396fd011620ac222828908d10a76b0b880a85135d4c2ab81b52af6044499042878e9e142a0eed7532a96155c0da811124b101fe14482870576077403f817d28ce45fa144c1dd00fe102c144979f22f90a26205840d08124c6478c428783ba0f0a137c05b0c2611248e38267282613949614237881646320eec0ad046e432c0ee423780fe4c6420481dc834f130c2a288f32c9d069602682a680ff02b403f840d1d3e01fc2048045242e102c206818b046e3acc0d281a70b223b1416990f910363baa0d3c1a701763b320d2c17d140215e42c790f91e4e504c13c8805034a3baa11bc07f0812485c0fac05b0af211245e841e182de1d1c261814083bb01fc038817d28ce064c390901b08921de47f7407f80fe1c84430899721ea01fe05681e103ba01fc0228721031607d416995031d263a64497824500720b24b6341f59d4e59847e041e18e4201fc0c580ad1f62598474b41dd80fe1c8449788b10fe222bc95f818b015a1eecb3088a31d2d01fe39080ad00fe3f8c4cb88651d5101fe39081e100e202b40be804503160774752807f1d4d07760c580710e4207840fa817d008a406c16981dd1f7e21f47f941f582fa01147f4807f21f1078605681e11fc6265c1448ea883c301c4056804508920f5c0f08473115e21bc75589d7292e3a8a0f0c0ad132e193c14e8e9680ff1864169807e83bb186403fc67b008a1644b8f83e90dca01fc25341a5907e5c0a0ccc4cf08ce4c14989411da626559a06fc09b0c7e2b7a038c07103323f3a038c11d0576112406f8473115e4afc456819503160f5c03881990c2648dc9458737259a3ef20ccc9c301bd047615d80df015a04740ca80ad089211cc45792bf115a0f5c4e18613246e4a2c39b92cd1d4504764e18e9481bf037c86082bb032a280406f80ad08d60faca33811d0b92534431f819904921bca0cccebd1d2a05461228150823b011415d975d015a0654a3380df0316022c08e8199106e3f1c43e8fc883333ebc8f09038823b3af47658e9500b61b340cc40df8576062c06f811d034a0924b3081511f81069605687211d4d04762e480ad032a280423583eb29a24dc4022818b28ce5d7431f811d0492218a08ec4cb0e423a5c74c824502c22b7a06fc2bb032a037ca33880920360654a33969722360584145941306722014411884d04dd037e056811d0316069405d81a70062037c1508fe881bf037c87d41a787ae3b7c753803903be504c02d8a20834b0d9c7e0411d90a608da06fc031017611242fe8243050e2fbc3f787ed2a420ae40f081dd00ee20fc44b81a7034a399c37b85ab11ce23b44698877058e04740fa80df0daa15f211bc0ad0316132c26682371f625c947e14237926608dc82c44cd83160114bae808b1f7224cc1458833001e4132265c7211d250d9e75b893320ad0aee05683672176209c1b3887f111e01c601880550c2611241eb8927104a22bc45688b129fa266426484cd09964afc44b82bb0fe21bdc2b492372b0601c436788bc911f270c750487f8316270c7dd482786ce209c85d487d8062077c43f482786ce209c8bf83670e423a8402282d310fa062c87a941d04ee3fc419c96612042501c912829f204a0d2c1468c4490fb00c405d82a0904f062c3908fba903700e41eb805b103610d415348098316420a3f0d67323a10d9e43e8367111e1f8422480bb098a0f5c4128193223646a441388092826406a0c9c1932cf91f8622483d72bc6131446394f10c1e1f82451c57b23a121f643e888f8e423f3a43fc2430bfa0b2449b487d86ce214e39080ad1fc602ec01c81df050e3a7a41bd1e12129178601c950686cf0d9c0c5970d1f5e0d9cb8685e1125e22bc46384c507ae1124a78860f0fc2062c262844907ae53047e047e1a8ce50742cf815d092a502c4d243678bc2062c82087e103160d9c262844907ae420c412d4d508e50d9ea3381931f663efca0383671f851f860c5805b0efe1f848229049280e270c82347e1831613143f089c321051f8622483d728ce50742cf815d092a504c40288c7114613e430788528f773ec42fe8e928bc302b4390818b08923a4c239818b11621fc42fe8fb08787)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x414438196528b9f20dc08185cf01b9197e00290e68b9f016c22a80052ca620143fc954721cd040e41b8619283a19cc13b8d430cfa261c30c82771a8619f42cf89a528ce022ca0e805b08aa064c08195770cce197c14596830b9e312a339c837000a0374339881d903a444a339c83701ba0014b808e2b049e50940b6906e8ba720fc8f2429d853a594a2e7c5d30b9e32ca118c231241112462708575092200aa115c86510723e54115840f1d1508ae06e867f0c32118407c88750fda21e4322872310ee1ec4b508e670b4a19cc11588ea90ef19fc43b887d808e4ffca0e487981ba19fc230861910ea1fb42cf88779ed251bc745438987125642115c22b10b5030e06180c109c121be04680c100551ed63da954e90cb02cc06e4861848a016c22a968490b75e34339485387861e0c6a488329093026c56c48399e6a02c441b46cbaaee1b2c3b84837800a401a419d29b053614ec18392a4905b0234a5284448ad35dd42b48f028f933044610836115ad1d4610b823311d51d36b0d87510c8915a6bba82451dad07d6b0d86450dca0546abb877081bb00147c1409985ea0c0413096b080e30c149228a18808f186413a8d42800b07d44fa8005081205440259317000a011c8654005ab8e1d34b128151008e07d423583eb000a0254a7785692dc25782002c07103ea026404994ef000a0d3c0fa844907ae571c06e88ae8d8f059c7624569808e3aca038c04703ea01c404a8569223605c40b581651e363adc0e18ec48ad305440fa804700e20254a778e9328e23c2c023947503e901c6154804703ea0544224846b07d602640388d6b2e663caca778eb72dc23c6c0b38ec50f92161c2c6895c80e30aa402381f502a2112423583eb0b3e09d4a778569049e2574a8980708ad30544a22804703ea112423583eb2e661b1c75c4099812a07d2038d7331add011e03880470c4a05442b48257007a02640978429011216649a993b50a5520ae16d818f2b6d15a60fa8047013211244de844903ea011c2b480cd07ae20ac25588ae905724bc80c4569889207d402e840b284a406204cc1510e16026211bc9bd202902660fa8047046e11244de81f508923ee401a847129de4a843ff87f90812102c96888af013112ae3fc8093000a213495f92372b0a0d6c06e423783ea509411b42bb887e0aea11bc82b089207d402e840b20310266023844908ea150c04c84d5256e06045024099808e07d401a8449204212ac04c8a07205240c44eb9032833b065c1e581d8808f0544385819d046e011a0cec151288a1024023c04703ea1124b994047906e20cc02381f502a215a4385882d033a446c0b281c321810676250819d02a120b602d81f508925c34424908e8ad320dc419804702a207d441c885305b620b42b44853a23605c48bf45698ad207d40a88167025e4c54b8690ce907320dc419805b008e07d422488392116212601a9653237e024a41cc1f502da420a416c5990852095c416483783ea5094419419da5b202140ce4833808e406a416c12f0a5520ae21481510b324ada3e4c1852a5249ca023c04700b60544a228409089226c4ae34047889205440fa804728e2167ca2284090f9255f48424827881201723e4c1510c320b1c0fa882b1fde05ac7dc424fa83a129424e94570b3e1f22023d01d008e209c12781f4904f0544a2284091055093e80a81711fdd011e0a8859f049e063c02382db025e5392127c1f502a25114204861904ea571c45788c70ff2167c3258737283a1254415824f104e4eec80a424fa7ce093a415c1f508920172413cfbb10123ef2412c28b2e391a36097868c903b05c4a12474b82da50922bec12f262915a6b869198881b130441242c784ea5b02137c67d107107d60fa82c72e2e09ba0fac26f03ea11ac1f5815100d201c42b482a90afa10321f8c3f10fda4d622bed3990096161c2cc83e91f2e362424c86190af91c6e9cc804b07d251f4a85426f858e05440388e8b0e1609ba0eec67d03b915f633d86c30ea65c7a206d5011f2d09beb868f9483eb09bc163857d081a15a40fa815100e23e447cb874b0c3219eca0e95131f265c7c13a84670e364ffc40dc78901f115f62be826f858e01c41378f908afb07d42e4857c83eb0b1cb8681f490131514b2347038062201c30ec7f126b113de26284f68ad315a430e815100e211244b8840908e622b48de925d1e69187630e80711f2a01c4205870313b63cf23f4c40b1f291f8e24c941c8c3b15a430e87e30fd20b1a3f1c07110b518760a88071288a102430e89db1e6918760388f3b00b61dfc79d43ef8036584a0c5c61d07dd05460a887e3031507763af88390ac607720a8c151101107762cd858907ba58aa0a8c15103b9202616387e383ba5c343f18fe28f9f1264a5183d38f021f3c3ea83d30e251f8e0ee844908165cf23e2c563291d1f0e2cd8589288d1be62b1818109aa54cc28582a50df11eee8dd881c8afb01c42be47219d5a517c82b46f789423192379c4d505491b5623892528d1b1bbc44481912d9a06dc995463dab2a496a2fed5470ffe2144b4945ed8af24cc22d5c7f9109a1a322d4c7472e0e4bba0a1c14304b1163e37684a68afb21247cb456980e23e62272d2bf118e1d1c9b5816f2e0d077627281dd0ad23f8caa387ff25a220b480c901b275258c22b4cfe313c63a7a272c1dd058d) (ReplayFast.packedGroup 6 0x22460ee88910cf6097c33e88530116519426e84db0066189415481830922190431f81f12c36485cbba840916be159c253847718561bb44588bf10fe20d8c03a95bf01a23eca248c17d140107c631f961b16be159c25386ed01362b645aa81f11621060e045946508ca18640c191c311461294151863f24d612442de80232e85124602284dd09be136c40a80c31b0e46842488224914701040c1809c9123214c31282a9099b119430c95c30116519441681f5099a15de23285bd0aee07ac42d488f83be52e2125c3370495220e96c8f4684d309a485847098e12191243fc04f0d3d21e6adf900690ef582c80444cd905a133493546d5806a1b52437c0dd03ba3bba432c3c50a924c3a2c1c6190cf6570c22296370b0609ba430d2df21f1214e0ee80b4907319f478a47cf885e11d23c4d5c11ff11b4eb9684110da5197e01a904e8b9f3f842e790ea80130024a3b464d807621ba248c2fb28a9077605681dc868b1244270848d16890c9e14594ec845f09ec32641dda8be08bc0ee841d00c2119449d92f91a164df42378c8504d21264a328651242609ec193973f00ce2712193c7530c3209ecaa8865d0e6a0d14915919f2b9d0776117945f01ba077486c8ff71ee62f1c89541dd9c223dd431282a9007e517c32f81dd064e484c3c487ce864f00fca2f862505520774657865f1eea19cc19387cfa1f23f7cb6b904f006a57b2193c03701261ffc96e87891c32155c13d89c1136a271c19387ab182644da3c4c03725ca44f404987f9115e11d4333c54922690776137867d03ba158c3af859b0f9e0f8a193d36120d908bea2f822f083a018449d89f726fa11bc2cd8487094e0c9c09782f504ba5e6a328d22f2f36097417d84ba86df151426193452c9d0c9e4fb893b083a01849be858908ca3214332848708de00fca2f9225025e5e6c12e82fb064e12ec0ba94cb0f1239641b7422f845e13b606e9124845f0374a2f822f21ba3fec7bb8bc7227d08be06e88391eea4f9ca2f822f21f23f7cb6b9091089e059c02e422f9c2200fca2f8f7510c210241f18495256e16242bc8625055218640ba801f045e13b43338853089e11b43288fb490a7551c3fc88af140e46c4122914e845f119c01f812f2a5202243c4822f10a513b69f38625055213b40d08861081205d413d895e90c34c7cb9e4853a53a19e241cc83901ba436c06e95470ff222bcb27913490730374a2f8f311ef63de47b282451027593c45a92dd2cfd1a8e30c95c3088a303c351480985160ce40a74369915e231c404414f82d20da40a788828f93119c30c867d0aba214a3e1c33917951a8e26b83e92ab21912339c2e90dda166cb07426d859209b405186a30ff5038601c82c923ca204c07046678cfa1d84653465f941212e2324c27524850a9e21c89010c89087633d86190302135410e82a7120108760c084d50f8619120acc037006a4142081c21d24ae000ca0f40dd82b20374a339407032a040a2d9c1691ead0566333867301ba192408183eb02b218640458467088a135c33d95c3041a2354020905b25261914b5587da82b30014333867301ba235432481030cf60fac30c883702b216cc19b941305162014426826b03be439a2d9c0c1031a0104964943f038210e426f84dd2b8a416c3e4945b05f21b0c2d9885a82b30014889865f1e02478487540dd82b203723f1c4df038e4f1a3b2c2e90dda1d942864667906e05643f18667000a3e0c02d8455000a0f5c3a290e71dfa0b1c837481d815a3e0a3f1c61902b20374045954b000a455c0ac864901ba001432f91130e070114169465f800a173c3d980050cbd19260ac86668b9f1ecc84944cb84f21922163c033019d056600281590b9e132c80380050c32167ca3882c722261c0c83747c38eca1d4cb5689008b0f11c40b2903e89970014803815928be001426544ef806a589a265d0e7000a21848ac44b9807e04bc0c896cd09424e7c25c87c282b3001477e8587000a01540ac9443081e45620acc58703de0564277808f0c3219ec265458782b213bc00283eb0b0e54048734587811e001430c867b2a265c7c3b5827b0c3219ecb8f87530eca1f8c2c38e2b2dd9056640e84e302b2040c00295470ff61fc477e824300aa4c042048049128920762718159000a401c41c8d591aaa3b5c127881c907300142f090068fbf50d404947098e124ee23e4c0c102f651523a5c1b9121d1c26abb95288e0705aca1240cf8486594c44880cf100d19ce002915502b320dc0ac81030e960014a2f8eb10bc350d498845cfa8be040a0acc8370cce037408186730b9e056402d8455000a0f5cb2988050bc202ec32fd1e11d85173e08194070cbd05660818673280e19ec30c865f02fa00e402d845507ae594c14581df100a1f7c42680b704d60cdc2e78158819f033c0374673a80e001482891e11d61173e2c8961b0912173a333c0ad01b9173e2c8971f2ab2586a277c00522a908ae0b4833903521c220a8c6192802191c325867d02a1040e0029155106e040c2e7822b09de0faca2280ad0855173e0028e371c72016c22a9653284a20140b8816d0ff2444c83a9547049e43e2277d0f9000a47840568f028207173c081800507d6199c46a9113015a063421595af04be15a44ae8a0115ae190c61087c909de075c60e46678b9e040c41b80ad10c2016c22a80051dae)) (q (ReplayFast.packedGroup 6 0xbeca87867880cb214c381806481bf1d9c325406580ca189415488530116077406e861901be43746f08ed521a60ad433d8fdf05e6437c23393e7041a111484884d725260a2c19c8645029e1f6c3ac90e485e7013c22789b10452226a15ac0dd00ca037c0ee8ed521f21044aa08fde84d71ccc1a340df90a6037c9f381fb10a6037c31282a900ca07741358edb1da63a5c9f38ebd01ea2024771426b80ca0774135977307623f92135c06510a6037c87c84110c4a0aa407a977504d61b2487f426b87623f7211ac08b008a528c0a840df83ba037c0328e971db63b74769964f115a46f445a92dd115e2134225828b2ca60abc005826b06a60d540d340df90a6189415480df010302040fd40df90a6022ca3284c108ca019431282a90c32011406f81511402057411a90d71bde440441690971fca582c0d492ff100908d642980df1402019487c81dd04be01040e79775179e151482a80310569037e03281dd01be5dcc880844b056e3f9206fc61908ca214c15181dd04be019487c84110116519411a977501be022ca32862505521334a5284dd0cfa1904b0d8987094e2d7c2b386ed261e30ac614926317e108d604594650c4a0aa40c180df8e0e037cb2790f681bf5dd445a92dd055a0a2c7ee80df0cfa08d20c1c18309990ad64908fe6845700c449040df9fba3facbba86d880cb214c381806510de019431282a910a6022c06e861901be119c106844509ae08ac70b8ffb29460ad490b422b90a6189415480df0c32022c233844509ae0834115867b2b864a4c32287db0dca586a115c8530c4a0aa406f808b0066019406e80450456248470d82b502e908ae42980dd00ca037c045820d0c4a0aa4019822b0c32119c22284d71b463ffca51824308221b24b0d87c9200908ae7f68921221d037e032885303ba037488580df04563feca3582b5881224ca115c67b10a6037430c859128d65c7cb0d84090e6e125411881ed86d2226a06fc0df1ff624e489f40df84be00cc06f8a01039e07b42a28243179d07b67fe8921228d037e0f6825f25ca0ad4179854501be013c369822b215507b612f92e50066124415a857905e6151406f804f04862634b2940df8c8618fc7ff824303da22dc06f42f3a5ca3ff4bba82b7809e5a1215ac03312ba586c90b8495081208c444d88b311625dd40b787f12b7e3ed2118c9331ff907b6208930e81b72b4c04d8bca80cb214c06d806503ba01149f381fb01165194232862505521864151870702ea10240f697b31dd23b1c75081df05160ce4b3f884b04d507b612f8ee71e1e091411a86c9107103d633e80f481b7077442981ed03f6097c032808b28ca1194383823101b6091411a867d1e3e1b2c2b38c03179e30ac1ad8848846b2f4c604809b15be0d5c1a9835b17ee305461d83250bcd08c674c91171d7e5d2c22781a9064d07ee045946508ca18649bf867b046907b603288530116519426086250552077426e8081099a124433e81830c7e485c204961b092a3c7c12f81f108ee22bc45a88c725ba07b40fd97b32cfe3a820fdc16f09e61d0475d41ed9d325d2cb3f40818116519426e84df08ca186433d85b72b865e2c94980810c89036e7528f210f663b2a040c7590aee49aa032c08110a6022ca32889100ca135c23286250552077430c82a3008a5e74607817504be586c0a886a3094e1aa437686df04622d140f69775168a19f432084090116519438384d70066119430c80db03f60a6c15a853b0cf2043c1fd80cb24110ad6232865d080e013403987f325ba0ac404d869b078a0364843918302de2b42118c46507f20fdc297848f046219e206dc5110066022ca3284650c3218942a185270a4a148c23b80db115e22c441f87f100e601d4adf800b009a014402981f3080e0ad418b8661261e2654179883b035e2dec5c28893170507ee0dc878b0a750206429808b28ca224403284d7041a119431282a903ba186402082a30e0e528cab7979d102a5aac204825f0b7a15dcba1867d0c82008c0f597851b0e14bc2918679050a0a6c17b83ad05c65dd4040818d223e2b5415680d903f50106020818d013903d623286192b86022ca3284d7041a0f0c3c1866f1a9216f414d86c3075a1d643e886dd0c8901960ee88532f3a019433e80f52eea2244045846528ca1b2c12f87070ace2d7c6158c03056e1384491863f179d0ade35582e917e20d6434d40f580ca19f4429979d2f0a2d7c2b3808b08ca519444886cb03ba097c02286250552186415182b70042013407a870706461044b3d972c8647097c38440f5808a5a9c045872d0bfe1384a94881505ee1aac31f82e31402072c07a42b788ca1b2c32783450e2e1cb439982b708ee1024237840326fa15d41fe42b791621fc438482472e5a2fac6018c2d185630a406d805100a60c8c15b83a30f321dea384d775180630b46158c290f324342032c1dd10a6224402287090c32022ca3284650e9a166cbce825f1176019442d83fb0e3b1c74516470988ca1864ae181dd10a65e7412f808b28ca2244b53862505521c242cd84652b860114b53808b1176019442d83fb145a54a43969577114522ee23283450e5a55dc6a488a38cea0a6c17b83ad0e261f442b38b5f0486309a061d5770d961384061875909124f4a11ac5b7114608d442d434588ca0d12451c4650b6e128c203872d1359) (q (ReplayFast.packedGroup 6 0x84e89891451f02453488f8171089601720c1c4092889037e011862501be0b5c16084650b6e128c391867b0c322864ae185930b16060c1bf878304261814a3086db2c2a23fc36141838cf6119430c85b71432128cae1859326fe162caa787b50bbe1edc336818304aa084c25a82dc85af037c33d861905ae008a06fc0232852037a188c1cd06310bce0508216846b3d640b08f4883130c440c440df84de037c01182770169037e01180df0c3208d42c584650c8e192c03382f3287508d618484650c320c3414d95d883bb119403081a508de46ec04441db9bf6348a06fc0232852008c0ed82750b16186406f826f0c8e192c03387670eaa0c5c0ee84b109ae2d149ca826104690c5e30c802304ea192c3aa87670c8e019c2c582fd0d86135c18b41dd83ba1b0a16fc32d0c91037e06f802303b609d430c826f0c961d5416f83178c324e54179c08b0169037e01181db04ea162c30c808d28ca077426e84df0bf649ac2ce80de85bf1384244941c858b2d645b687ab16610ad669b8f6308e2412a0edc0230b3e076c0458023008609dc232815084f33154889426f8b3e008a134c0f5222505560aa815706760fba11ac019004e0852118c477222508a6a228022843b123c01541fb966e2cd43cc8b32826b04d45848b1b06aa2c2a0facb4916ea2d4c5b941f389b2518a0f8c69b222507ae62393b31a521e7467d41a58e024a620cfc1a5033d077623282a283b7008ca1480b4834b069467e8ce8834b06941af835919b5069665e83551991067e889911708960dbc02e8f7082eb0c040ba41899a920a6c33a41879986335c1a88cf283071f643c0942c82eb0bd4130972681b7036c889414f87760edc33a40f581ea3e140b78f4681eb05c40b5907081b748342d98f8481b349ac0aa40818f0615743eb40659a4e348c3d08cf880832b7c5b18b6c804701942768853011618642328023010219ec2db84a3143201042c1408190a6008c045946509a61864512808111aa09e40cf876b2d8203641a680d905ee0eac920839481b30e4c1c883252481020603281dd10a6008c2b4825f0c3228940458e1928ca444c0408ec31e023a740d4870726aa2dec1458bd925360edc16f8b4481030194889885300461864512808b1c32173c011861908ca214c0459465144a0a8c06c80652226134426980db01021024bb1826902c2371206dc0230c32214c0459465144a1c1c032911300ca214c01181dd0ad2097c0ca8ad3067209a206cd7090c6d030e14580ce810302040b089331f6d02064998fcc8047214c01181fb0cf6119430c85b71432022ca3284db010201061809600804707740328efd10a61c0c032802321d2444c0ee856904be214c04594650082424c0b4909322261c1c19c80da8083019401188530116519426d90eb1fc2116402781dd0ad25a12011c02310a601140c1803300ca444c0ee856904be022ca3284c108ca186415187070186083426b8041081211bc0ba82ff211a5c146e88dc50536266c0d240418c320a8c42980652226053c11a89330081030e429808b28ca060c38381dd004601942b4825f018615e42cd80d908121c7206cd11301b2217488987c31f99036642e80408187248c9bb961a8083026c0c3402390a601140c1806503ba15a412f84650116186415180c30046102471381748047214c045820d28ca0104383861908ca0a8c01980652226053c07a8c0f03ea20540c686410b7a061cba195bf03b6008c0f587ef1b0e20fc29781f30cf20b1406c829b075a2b52061c853011651940c181dd00821c1c0228065222615a412f84650c32030c204846f145a485c2ba86e90912190c31f84e110b61cb41fe867508020a6c01082f7075a1bac389809b01de1f4456a81d516be03645f840c390a6022ca32870708ca011401980652226063406181872b7e1fbc3f9883f25ba077c0f980d90561061e80497af1f99060e03281dd0ad2097c429808b28ca136c032911303060af415f82ff06024234b828da51c6a0a6c026845929d62f641a88bd683071864232885309220a8c045946509ba137c26d80652226528c26681832c3619f432081f116be159c2538c2b0dda0d8c5f8414f92663692067c04f08b256fc40180a680cb214c04580dd0c32019470c814f019e19ec265818721be3f7c86981890f6642420c3c1dd029e0374777806510a6033c0a780dd0452022c70c86190cf6132c2c8826f0486061c11841898c32019442980cf0cf6132c31282a903ba1644b8f881f0439061e4998fed10ca4012067c14f01ba214c04580651c32033c86f844b03ba3b5487c84112eea3f7c0c3909107da582a0c3c19509aa1d14a2c904f21ca00c42a489cb08ed033e4298065056a053c42980650c4a0aa40ee80dd019e3b946a88ef5048a3a6cb3f94d10c6e215c2bc85d31d5d033e0ee80dd10a601940a7825f011638640678187048e1044a688195140218fc4314187a21e451c85587b31ffd033e06e814f10a6022c0328e1925ca077412f84d50312033c123841129a21244bb2863f07ba307a067c18909aa00cc12f910f1ffe013c121818720ce1d94164899d019d053e4298065029e0ad613c80452c09053e429808b28ca186403286250552119415184d109a6386402294a307d209bc24f84ff09f613f49ba86450b7a5d0c0118d87234211ec25d89a903b2) (ReplayFast.packedGroup 6 0xdc4234293ac5a4a52144d4532ab25bfa139d0e318a63dfa137c59b0c8909ae0eb8d3a84c3059404b87ff10a2559212ec7151a75095614682398c2a08e4b494253806e328a127c01522b908e6b3786548467005469d8907016a1e4cbde878d060a0bdc32286b90e5a505412e844508d21074bcd91a12cb108c60028666845b019411687ab0f4634f2116c0651a0e1e7c681415782fe055a114ccf71a221e8468a4219889e5cca0e8c50703a2143210ac1870645084e027829c82c7482401592510e6902fe135922b011a1112011c0bf105500760b1801d08e2419200ac023002907ee03495ae83e710e4bc541eb89b20a220ddd79f06f1068626887ae833f05ec3014179aeea17aa0aac4cf04e50546b80824e826b1c04332411f863a047a087cbdb0029042e31081f281db112497240e590d6180206fc08d0471037618e839c81af106c2da405f80be08b2043c30d010d008e01194070525021e184829b0de9010608781ba803b058c0b384712079005601194450812186400e867d0b3e507424a862501ba037c09a80150ebe350c02580410f6e1cdc0c4843d08ce0b5c04380d703d5021e043802281af05e43a8927f01ca01ec101404180460104043c2d7010e5112063c35d1995010606386190046007433e826f2f26189406e80df026a00543b0875f0e6e0b5c8f5810b283a511424a840903d600f44758751046601ec06b864d01ca03b49188203008206844f7835313f5035e3548bf305f2035a085c01d0cfa0204063c02304de0b5c01e862501ba037c09a8015003a1ec433e875925761c4c10b82f905ee08cc40b401d8046054400e81cd28cd007601194450b3e012c0a8862501ba037c09a8015003a031c3b5939f1c3249fc10c8212818f186401184670546167c02581510c4a037406f8135002a08c432081fb033e079c0638214803b008ca2284090b3e012ca0e862501ba037c09a801502a205e430c810b0ea61dac9cf850518e249fc10c801d0c8205540c4421985b20cb42dc4155888e1d44114912b00ba3dea085c0dd01be008ca22859f283a05443128135002a08c4320819f03ce159c5af821927fe1adc39385c5010e07340e281550215086632094450b3e0b7c1be85b90039067e2cf804b2dc649fc00e8219065a067c2aa8be3290d08c643e80470d6e1c8c16c85c505b90856320976f250e268c92a82f0818f00f43b3875506fa0f2c35380c68427009c10b4151804605449f3941d288a261c025826f0c4a037406f8135002a084ca80876b1c32140491882150c82021c0fd4215a51242bc138911e8427008c0a8846701ba037ca22804b04de189409a8015042619040fd808705ad084e30c887d0d6e1c8cb1141fb88ce186400e82150dce0a8c01381e903161f2a0cfc2fd061a09820a8c0df02a2008ca2280872a010546137862501ba037c09a8015004618640cf8641003a5074b9d823303f60544a33887b0a3107ee3a9876b273e1c6c17e8bf282a3008c31280dd01be04d400a819f0c825cec0139445081209bc025801d249e07ec0a882130cc6159c5af96ce83f7037406f80230c4a04d400a819f0c825cec013941d04de007492786e707e60e1c1ba856716be129c2448c7524762bbc63d88ef0569042e2ea810b1711067e137862501ba037c09a801500461864023913d2f2650744c386e5009607ec9cf84fd0a0a14041629289088a08a45f982f72a9e01945bb825502d6067c8334229af260fbc3a882a70582443a0fdc7710ace2d7c391806483d744fc89581ed228d067e1e28d011a06176460a41358552382200ac619033e119c09a80150cfa1e0c0c44015826a067c06f80230c320b5c01e826f0c8a192c13a82d90452507423381c503ae005403d88330a7a14ec33c8441022234ba0d0cf6d2136059c8864135833e119c06f8619026a19f43c181ad0c8904d616b8135010e08a2063c0c70d8504d6011826f0c3208a4a0e898705ae067c233803d0546037406f81fb0c32192c13a93e7283a00f44d284671c32111410684d70e0e046403d82032b1e34bca948acb034204d450f910e82330fbc072858e818f094c12693c12f5a4e248dd84b3018e04620cfc19f0cfa18641378644833f0b5c0568023062e09d40cf82d701be037430c913d03d650742cf9445273e1a7401e831100f6021c21c844109a60fbc1518d2f0e3507ae06e802301be067c18b859f04ea07ac2a18b7704aa288ca22939f081207d489292e500b907ae0cf861900460c5c2cf864504ea0b5c01e941d288a127c657808703d61bf4331865d28fa31040fdc02705e507ae011944508124e7c06f80dd03d6073c11883c503f63dd40b590611f6a209423b42c183ea3de479887b31ea907d60b2816b2079067e16b80ad01ba037c011831704ea09bc16b8619283a511432287bd081201ec04380850666159c5af8213033e07340e2801503ea08c419282c10d3a180c0728f5d1312080a160c31907de0b02192c33b114a0c649124231a2263db47f688250461067e06e80df00460c5c13a8213092a09bc30c864503d627f437e886d0cc6197491d85ff28fa1cb424483bb0d860764376815d033d0c8e6828b3106b6337218cc3ef2b6d058e7bb8f4502c63d5218bc26f0c32192a178c61904324a343df42dd85e219c216bc0df085608a2160c153159509567bc85491ee5)))) (q (q (ReplayFast.packedGroup 6 0x1b60b8816d02ce446c83b857d216900a61f783a3019e0bc41aa8193222601b40ca8a01005253442bc820f0412062477e824922b100a60ca93990326444c045804b01a601f47848d591aaa3a742b1828b001e3b0c26a95311446031424c874f097652f49db829f005232b465483bf0a2a4fe2069c1951402012c9cf84a103364fdc10780f703aa33fc0109391034901f68af9159032a28040c991130492067c124804b032a28049cc81932226022c90b961b0812126402083bf08923edc22c82128083158c014804100fa2b7c1b08c148053158cb03944109aa288c48094bd00520ff410b92bb2dd60b9203ec04115be30ec9188c0906a63052020cbe30aaa07f402080cb00fa0762036c35507de064c1d182f100da034c7768eff02ea184c3c840d385e20e8c1f7835500da064c88980cf028206344ae8a010af2083c10480d30492078456f8bf70e8e0d74993414187de0d5403680cf05e2034c24781932226092401881e109861d1c0b781410812061c3f792bf09ca0e5ca93418784924d64adf8ff680db0e8c0368efc82eb444c2818efe80db0fbc1aa819322260e8c06782f100da45a48b987730e8e092461d8c8317c6081490e8cd71a0a0d740c38b6f02fa48aa036c193222601b40c68a0101a609240ba854303c21d1c10a8579041e0824993859717ed08563a384c32c36125427983f91195078615b900882eb01b40c68a010326444c0ba819f8af2083c104818997ee2b7c1ae8363264d05d6036818d0326444c04592172c365aac0ba849d01b20efc0e282b1033e215c42a92bf237a140c43b90b281b30cfc06c818907fa305456f835306c2302407d8c3a81b3012c16b831a80db0d44247806d01a7458c1dd900c80db09240c9911303c201b41ee81cf03aa280410480d280db10240c991130096248c16b8469067e1124b0d819300da1bb436f854f030d01b6b0d86a927ea248c253848b0326022c0e781c7140203641a58215257601b410183fb11d50d468ac8491091e16842c682490326444c04581e108120d4435c84a30d76102c20344a3881211a2203c3fd080e2f4a1a8c2490326444c02582d708d24cf43ec92d7257617e41a841e183c24552248c1930096485cb0d892305ae10241249113063611a4247d07107763eda18dd33d0fb24b5c95d831b06a111a61df84498062092415888590fe221e21a8cbf718120d4460a440b810e06243614407853e08245f2809b051a2b7c0b791668313119499f87812aee06243ea41e9abd60f442b1960703d10ff65f1879487f34b4428143f7945253a407b43f387a20eac3b18197257654621f7c0cf074615a417883ef1dae3a7404fc28b013d0fbe80382b788b20ada1e1c171078504ae25f82fb02550fb60b88484878747dc36843ab8ac61d8c2d6439d8d565e520d9d0e704da41ba0abc1b30682055a19bc05b066e3e121c9c27f13890cde0a58f3286630eac7c2428787263d1a13cc57b2bd1034e6118a7317a6034c04d8ade83ef56bc8ac4143871609e2067c2f107460d54067841b242e28b418f8143032a12640fb828706625a047208e3f01ae45e2198d6ef083608f412196b521e6378c06b42879b4e404c6d280d683ef3c246ac8d5501af158c06b8287271d050e20d92170af25bbc0a1833109860eec0fb41439dae050c78341f79fc207dc8084331a1d2459c08d9008819f0d541d182f1073a3bf41e196e1224a06543d6819322264c64204859922be38ac713900720de158c8d7828b0062003c19b80cf21624bcca92823d0df206cc0e283ef066250621e1d1251dfa455402a814b200d0e761aa83a305e23bf41e190e70f5a090c1ce91311c1238347fb9337009e5a0489786f9214a184c0ef828b23cd0f0e1ce83c3224d0e761ce883687873fdc1ddc04f029507de22b8243006607dca6443b78e6e288a1d6d5470bda1ffa1d5c9bd20110e8e0568354873b4694873439386523eda136c16b04d90e1e79991a51ecd0dfe8d28f3286fb10a41b7979b127648bcb2c85e52c610de67128e29200e08848ae436f8bf258c2192cfe120220c94aa34357a66e26f21aacf8305e20ca4803410382ce040a194c45913790b9e19482e701110c9622b944a85f3102c89a42f1a30e0d5c8ab82f106aa0dbc17c841106490dd6454921685f33a8c17c844f0812184c14592170af247445e888f10016474a1b7cf212052113c1b4c04f138620c45e8435ba67e310a1abc0ad06ab455c1a29186869b2094ae64345a02e113c4de8f9286774edc03086e926fa1a64199c061245e123c196c2012f350c9eaf582a507a2581c06b42f185e2461a192c9c3202d0be64e18ea285e30be48ab82f10836485c2bc8a2d063e0c8e80b8e4d0b8e462218fc41b0b6e1194bbc8106862f489409a42f9a30e0be48ab841b202e3e4c18491890b6e1194083846f190a5dc482f885a861b0ab4956955a8613049c11e8291071a15e430385a52ab623f448287f9101a475217cc2f122ad0bce148955a85e3001489a42218c220a4422d838d024e478c8e0925d29765a6432982211ca2015c1d4940c83d31d8c9cc804b07a20a94632856309a613449ba87d9276e07a495d9221042d0b7e42892dd0c260b04145958125b50b76406831e85af1dd49149396858b140c47c885f26710b06309923705164f5497842b5825e20aa153c57b048a) (ReplayFast.packedGroup 6 0xdf621c82a486eb27dc20e803f2ed21a8421e856b25f10d5696e8903237a0882043c03d010e0d469e081dc865b429cb0e910a86372d645a7851316e1082e13f820b07210c26aef80a685e30c0c18095b285cf2f44478800b27950b761c38f72845700048f141a1842a099a0cdc12f20dd02a69eb828b100a02a20c4c2dd24b903a62a2860881c740548c08e451c92088205bcf7d1c3e454c870906926ea0d42014c4290a7e125412b8599000a45047be854509865664834812f0a560b6c1f6911a801f02dc007802901af001489c40b7831202b405b40c780c2038c074832c816f06240078e3b016e031c20d9217145a12640ca819b1ad6035c796419badde0c6c80d80f7823643ea063c00f018e00a206cca250c3e119426a808b2d2e4e64a5e8c410341031e788918d2bb6406a05bc2f10052003c0c480b708364c64516831f22fe593c45788ad109a46f40638ea71dbe4f1479540c786364f3480d40b78052003c17881891c76465405b918d1e2243ec49c901a816f067c1728477115a46f422580b71e4e5c6c81740b78326446c172819f018e11dc45691bd0116112c05b822b031a28040ea80d9092a0f7424e80f7047a092408c83191d4e080c026965281ef11dc45a92dd03360ab40f6828b2045036650094db2c3502de0c9911b05ca067c063808b016e0f7468d822b031a127425280d9047a176469192bb240a0c6206cc0d9077e4c3a05bc1932236067c23b88af10460114b0d822b031a470c5009371041e309c07b8249016e3c6c8d48ecc84573c44841822b2035031e90b8d0d039e075c5008b4119ee0dd41848193041e031c88d419fa31a1044788418987d6003c1aa80b500d200fc030841d2932342c49d81890b921c2c1be82e7033d0d46152803704da446a0cfd195054a0a0c0cf418986aa02d4007919503120d421b4cc5321f50d8e50b92f886ab02d41aa95712f4200a400782f106c63e847b58fad0a8a17421b1d7a12ae245fc22585452c9e314c45785ab220d0d5605a8029001e0bc47cb917f0a8a112c19fc4752ca222bc3fc969522360cfc1a8c3932ed10cfe23a88af083a0c9c2d5833b915a46f4457884d0ff253ec81a432788ea22b48de88af109a1fe4030937d14520ad4a7d8fc086370c7c8c94309aeea572c79342e58a8a45fa0bbc2671fbd033e35286b2801f003c05680ce808324ec4fb841d010e0cea007c0cf00520bc400782e502ee112c1849713032a485c2048475115e4afc0028267246e401439b856300810c2600281950f5a150c89e8e111c1e0c242049217145a4b642c284990d864dd43a781aa861300144e18ff882ef53442bc844b2c6a0014225854302ee44dc77792d920c608ac7fc4177832a10241ee8473104205da172c2f10052003c10b800504ce3fe215bc2671ffd085e00282158a8a44ca0bbd61b270a143a020ca15081a142a007c0cf0082003c01482f1032a28040bb841b242e28b42bc831f089609f4b1a8543064e407c73285c7232d05de0678041001e00a41788195140209f41a781771d3e07c67878ed9051613a20bbc25f032a138c047844b2eea26ac56f81f1081211cc45a88ad11624b743f882b1055a01d41cc831d07922234417955702ed07c690b83750af2104473890188083003c067802905e2112c020841b242e28b42bc831f2c6a15140ba90f50486474447c885f055a39c414690248083003c01482f104be01041338613089658d40f882099d4a15ec74b41f1aeea26ac31e9014808315140ba90f512d245f2007c0cf2dde00a4178844b032608240ca8a01001e11d445788ad257e184c1339635246e15e439b9217081201047558563142a288c3a1404184ce07c40cd82492031003e0c9844b0a861a6c0208e9f1e2a35746b0828b1386003c2048ec5242e28b451184990e9e4eda020d6ef008a034c0ca8a010326022c020836920310106b7786130d364e64208824908e6270c45788b5203e36ac6d792bf25ba474431382b10af212641df80408413033cb77802905e20824225847511621fc445792bf118e064c30982672c6a15e490b8409042a084c80a42159fe63fc474c8249133e5652109d527072e219a104c54502ea45f4aed901483374c3c1b0835f15be081458b400788961514261964f2da222bc00394c0819f0bc401480b50336033c0fec0051ee9066e0cd80cf083a360c79a92b7072624ec2bc9769063e07a62e38f988337033c30480cf0a8a3e6c0c48f90819f112c0cd81e9019e001401f844b0a86151486d913d1c1e384489980372542102495b92d907c615e43749063092a1264136910b07e628d463441e98896033c002803f0896150c2a2913d1c1e384489993990e1633fc83194ef006a1ffc95092d108124adc1f18579093218bc12c93b70e6e0f4c89d419b833605020f0cfb1061241620cdc03f03360e4c9ed841d00c20014034844b0a86151411b9499256e5da41f185950b920df424c82e7033e0a0c51a83ab1cd231a20cfcc6d1902316420b976d146d066e225819b019d06262b181888337112c2a18545046e06244de901e831300fc20e83e309324adc2c6939929325e8403081e90502089c4e293db08165054b2c8a2923420cb20c3c40925b23aca0bac5451e15050622580cf88ea22bc3fc94ef012a024c00384aa80fb018424584870a6200aa014c02922b5)) (q (ReplayFast.packedGroup 6 0x38400480150292089c4fb4149829200147ba81490012005407082f3061d0eee00a830f800a022489d42f3800a00fca2f8409288a0f94113821d1ee9089e23192f907fa285c03e812f2f350876002913b0bfa0576b6b90f881131134b994083892a0eea015c2912a8e480c3fb823d237a022402691e2801300240a480e102ba38ec7cb80d7232a118c20e8061080212dc97c85a502aa06941f787872cce0c3cb3a802b1f820f3c81a402b807e464c8c682912f0e277487d802b2782020c3fa415d82920024070848f03fa3e6c231841d00c2100425b8155034a4be42ae87870946599c10e815d1ae63cdc187852d256e24ec374856b282a4f84140822682bb118c20e8061080212c425b92f92cce01840d2841d1b0a3e647c8830f0522102c95b89dd088a5da40ae858d295d087679a84a3083a0554231878700c2100425b92f90b4a069401f8d851f320c3c14882f313ba23f410e92bf082e51cc7b744a380c2118c0d28d8507dd123e0a48453203e03840a4800908a60f2c247846325f216947dc83cf2039123e0308463034a36ac1f743cf889a00d43be43cb800a3fe2187c5bb04a246ecbcd40ff9c2a123a004c14901c203fc00491951f36114c80f4127879e0f2c18740099412063c108812f0aba0f44b0381d9036e06e400280090946049c8a044a3800a04bc2ae818f07a207640dc81b72c0e282410881271eee0c362298ffa801304bc2ae818f07a207640dc81b70346581c10889530012049e0308463083a5e6c48f84010a6a55aa004c0051eea00147fc8005089e11a4001c1670b62000c00440ff81c2052407f911f1412460c8ca84911f3503fe0a480e11412254c097800501fe049c71d911b228243247d08e6d20465e6c0b283ef047a20a48ce412781fe052400280e1141204bc0938d8d1b163cdc7bb846325f25e6c1f785a5047a3e8c148830c824f03fc07084a3141204bcbcd823d00c2118c0d290151c8e049c1f79180894703840a4800501fe28247fd880f137903fe0a480e101fe38ec09780d700c2118c97c979b034a0fbc50b89f681ff052407084a31ede1d1c0fe806108c606946c28f351b060fbc07f8f9889470524070812f09220bf4bcd823d00c2118c0d28fef1bf2049c1f7911c89231d1cb4a817125de1ffc3fe842f086a4b44464805d09f2549c20482a0891f08848a144699f963d548568453889e26f210ec4012cea08720a4c0ad02923e0a1f6d0e902ce424a0a4c3ed02910dbe00a836e88935e1c86c4439a84a44ba219c45b08a63fda1f4d3ef07d1105e2ae89df036a568c042808287df157420e83ef08de04bc8dd81550e9505260a48f8284d3036c4a982688817018401f841d25f24adcb338a170b462c121f7d5710f0601842ae841d2f364df4237956b096e0f320a4d15f200e05241b7c22b22b90c261b7956c85bf1fdc8de87ff12064b748978e071c16088215dd11302e20fbc04a4149a2b60c24070814907a24ec43b191548293401c88980e1061205244eb82bb0ffe02542c3949901b50aee16f9112829305241e893b10ec60e1a0a4c9d72226103415d90091f9a22240d1840b1f6e13bc3ff87f710a246e40a442bba2260aec04a440da226275c2c380db081700ec34642bb8fee46e43ff885113ae0aec89390a51112068c0a443c1812a0b7c3ff436b93ae4494858900702ca0aea184c0e10f061574205957106120f4404093b12ad61d74902979a8613456c803911309c603844eb80db0a2202543ff87f70ffa4b7444391bd11920dac1458e29216213dc2a892ef055e5a6446c842f07820c22205c9d70816403c89690b502ce5092205d00705a2449215dc7830aba11541c8809503461fdc15d891686c30a44402880b257e4b74a348361055d0fbe1f79175225e0b448084407a07e41e48308fb720ee13141eb8188880b0fbc04a43f9af1e51ca1f7c7f7237a1ffc9689473201e49748964387a2ca449c80484550661038605680e085fb001488542f9800a44ca149c0bb26e50386007801501c20a4c0a8807d07fa3e6a149c0e103fa03847c14151825e0fe2070c00f07de0544a2f801501c250a41fe9191232e43fcbc3901e81c30054a2f82fd07561894154800505f2384489e90630ac61d7c1c380350526288c88584952a1a11c485395a9285602ec2bc859f01c25b5a1d5c00522750bf6002913685f34e7c0979471094252640c884b901e60bf437d8e2307561baa0a8c3ef001e00140a882f900fa44d217cc00528be005409783f911ba451c8a582f92e650546002844b02a201f410a8475115e1fe489993bb20c505462258005002a04bc1fc821508ea22bc2d58475115e1fe40028e21228609ccb4a815122210ff6685945f0ac61d7ca2c83110396488cbcd407d807e517c20e893b13ee01842cd84a7090e01f421e840087f759a421985c087f3517c20e893b13ee5e6ca148061093a16248d1840529c20fce185865087df003c1f6c01522ba0f76115900687a7113cb6243bb8af209b2115c29108b618542d58ef3100a08aa1d1d011216e459cb64916e872f3dcc4ed8f888723537c04a41ed913622bc95f81ed092a4e0cb0d438798ca0eac36f83d10ec615fc0cb856318d2288cb4f8c3c8257018420e803f06ea0b6c12683f726fa1014a0a92b680bf063c097808d0afa030409589e70266017c9c493930f75) (q (ReplayFast.packedGroup 6 0x38400a8005015a047c1d58f75288a102410c411f804600540708005015a3dd4a2f800522760a44b8e821d2b990386803802328be0384a2280ad0812093c115839681c3008c056945f01c210cc08f8f731ece22047c4411fa8be08ac07040e382b2551c04890e902da4142070c0151f1a45c45e390f0817308ac0fe4087ae7210240154041aa8e0fb2011c0231c76002405c80ad083a0104070949901c63e5c80d844f010e5624a779082810f01842a4918708c6100425b822b23264e3404340e3815a0e4cbb482af1f2d0386056802320363e5c00480230172010471d917f089e038408f40d1883a0342070c0ad01c2113c23a88b525ba22bc3fc80e32d2a446c093822b0675049e3cb841d03c201842318401096e06942378087024e0bdc3c58715045a0754bcd823d2cfd047e0048023008202e405680e10f2e107407181e122fe02b419f40e39f2e406c070825321f503862a5917e819710b421a8ef28173010401180d680f7446c14182e9078a05ac164961f039a315a020d15b004702b40208737004600fc004879701c61c2c657939900f6107468589f712760c442c684991a76241c37e93db297a1b0c395844508c61e4c13183050b86596203dc0e1000a0024020873f0e6e008c01f879701c61c2c65782fd032e4b340a481db038e075c135890710da57ec1c792ed05b6083c10282b7256e583c475807b093234bc0658307061659da020c0e10012008c01f879701c61c2c65781e9032e047c030841d13ee24ec2c684990082140410182bf24ee5b6c21e80b913de25d4200905d131e04f46ea42038eae1da409a86ff2cb1010649d84990e1627dca4c8d0b032e00fc3cb8caf145e4b3418893db008234ec4368617041e0e3a0f4c009004600fc3cb80e30e1632bc9cc81e9083a342ca4c89f71276163424c93650ede140435786bb0e521c8c11680b905b20714a5e957725da170c23183332cb107a608f80e18012008c01f879701c61c2c65781e90e6e1cfc8898197259a05240ed81c703ae09ac483886d2bf60e3c97682db041e081495b960f00f6126410180cb060e17fc3c9866b11d63e2407089f72255076e3cb850b108a16040ed41498e6e1e5c2a187a50f521e6c2858d030b0234f2070c2d12019008e00480e100461cf409240d1a40e0342092d01508a63e42068c3092f3501963f48f74804708a41a780090f2e038c09280e103de01a40a4841d01a2147c12e8023025e07540e9826900ca592c39185a10ed9008e030979b047a093416582db0046063c09580f30422118c37281a50eda4f0409397ad0e521c8c1de8285055a215c96e92bf116a1f3c31542cb927609a637292250ed909762a5901505823e42068c00501a2344c2a5846d046e3e420a4c0e1023f001408f41258852078208fcff905823dd2068c7971a4a05242b381c703ae07545e18d05156603f41e3812528c2335c06882cb248e047a092c51104d614a468c8125249212ba114c0090f2e4d9a070c0e10e6e07a2070c00901c2038c3cb81e90e7a38bc7199009070e0cc4030841d088e116422d81e12cd610048b091670b7e12dc043812705ee1e2c12e41e99f060b0480341e184ae166429f860d28c20cd429540e18f2e1dcc889873f078a341407081d704d22d7c69241219e663dcc19b8f8681c702b409080e303c227dc2bc83932ed255c46c181e91e69078607181fd0241066e00282291eed038e09080090726038c18782ed083a52644fb97690af255c40cd81e0861f0024090839301c60c3c2298fe4861f0c3c20e800902420e4c0718105089e3f8a187c00902420e4c07182ed800a436a071d5470ffe038c17685ed13ed0bb600282ed0af215ecb18913685db551c3ff92d1000a0964aa2862918a6183c118954b2275038e01b8c5b000a44cc07195712ed1038eaa387f7237a1ffc48192dd006e316c07142dd889e112c79c4229800a04142278f3082433e0c090842921ce456411480372a0908a6873824522b104867c18121256e15e40cdc03504410486090819b11063e120cdc19b25b241441d692b6844356c4049419b824200247188e2d21d241c401b812f2012024c3ff87f725ba240c3f291bd0442459c18c82c082430024090819b024200240c28f82833710a47c193bb0ffe439c8ac92d10af64fb20c2c2f3277612543ff964b25a215e49f641218336048400484e3061e41bc39e84e3007e1e5c0c781850452107439e818f06d23e0a114c03f0f2e31b4689963d070a03bc07987f5094a1db439182ed045104860cd906f007e0024271830f0e7a1e5c0c7818505ba0fac0908f82861300fc184412180d242c420981671142048452742dd8012138c187818f0f2e1cf401f818505ba1cf41b442a18e7a00dcaa392f10ffe1ff421a92d1119213cc15093ec86d3401c89290e72162115401b8167000613145b78af1034623342a1838886330e1c030979b112a1194b35823d22c61694158857b0f4e1772187c79722261cfc141830e855f406c2278369089e108cab8854921f6464c8c395470522118c3ff966b25ba240c2d282af0f46195a187c77319050bce0b6873d27760e6c3fe84352cbd0a1e16d8318830b063c4a980c1030a2d7c2b3945b0eda3492113c4c3065d081e143907282932dbc0e78d2481c3081c5b74009815a00240708f9b002a407c115919681c3) (ReplayFast.packedGroup 6 0x2b47999009083a00fc00a811fa01e04160b880950ffe1ff496888c904d103fe20e80610012342ca4c92b71276127c24c80db01ea04f4348856328521d7ca2c863f0b1219cc18881cb2bf24bec91e83090fa503d649d8499083a4adc03080970bc65e6cb2c812d29c1036e49d8499093e342c030803f0012019cab88465027a4be40d285630cb216f432e94bd0d860094013874f0e6a058c43887d28077000420e80610076005405bd45f00fa27dc09781510b124bec03dc46323464be201dd11300021074056806107d60024034807b0d221a4c2e481bb0f2e0a0c04b979b00760b840e981cb01ea2b945758acd02862ba41af8315082a2bd444f87c101f6246c57986c50e09025e2fa89f680f7444c056807b22b6025c7c1403d883a01849be8465096e05543c3803c812f03d41e0407b800255c420e846f015a018409781ff25f6036c11e807b1f1602543ff92dd041e0ab203dc061083a04bc97d823d13ee008e2bc8e70801755c41ba40018012002ca2f842900461a4c03d8001012e02b49a792b70af2081c00290011f6a400c798816b2da5025e004800b0046517c349807b00020412041c217202d00063cb842928be00fc0338005000202b4385934f256e0f8c2bc85950b0a125405b8097071a020c8884097800a3dfc6be838304b1020e1c6906b049e438a000d45f015a001406b910b000a3dd4002849103d2450c07f8001012a0d848f1407b801610a401f911300f6025c80480ad0e164d3c95b8f3307c63f840ac80831f6d025e056800b28be01ec01182bb1e6501ee889800b00f610a401f83e3092a1c2c95b8579015a025c7c1407b8046002ca2f80ad269e01ec89382bb1ee501ee005934f015a008ca2f911300f63e347c283f91f1501ee889807b22ca45d40b8840480f7444c15d8e311c5a459c92e812706c20252011c00b0852008c03d8183015a1c2c95b82070af20024340945f000a4004798811f2009041610380ad0209060e03d8023001602b49a78207020b517c79a8005200212447fd407b80460024005868128be203c214800500f61c2c885803f07c6125495b8579015a07f400281052272047e002873f0c5e23e4400954729de413a082d06d049e4392051c42928be02b40cd407b800a10a4a2f934f020a10a49a7945f015a00140cd807b22a6450450392cb2d2901ee214934f28be02b4229819a8047401c005842928be00fc0048023015a1c2c95b83e30af2165424a8f8322261a04051811f20ee01ec87740a382b2024c3ff92d10c5e1cfc83d826d21e5025e0ac81b28047002c0119113015a00243408f8f078a517c7c5934f058a3e12011c00b28be4d3c056911300121a04214803f0046036c04a87fd11921ffc968915504d2456a011c95316be45548ad915709860f0a005c00900461a4404b8183015a04f42b1875f14464cd40e1800522160014227800b00ca3dfc39784728017001422781f5012a01743fb8409227646f495b94451052478c2bc815d001609140519066840f00147f641838012008c34880970306070e7fc8005012d060e002910b015a060c00281c2830700142279133226e44ec0b8978700ba060c86d41c380ca1d247bf40978012008c348813d2226070c056875f0ac6288c99a906f200e3e0c01a84712162025c3ff8851040e5594897420788e250920e1d007004620748aa911302e208ac21c4023804609340e140f5815a03d20e1c023103903ce40696ae8047002400a880f027a008c00281c301e6035c8858005040e05ac2298fb4840f158c002803f012a01743ff87f708123fe496892b707c615e41b6862f0e6e288c1969134838700140e18fed08a6446a0e1c00522720014248830c8047002409e802301e600548ad9113002a023c40781c302d6103410341c38ac602543ff92d107823fdc1eb92370e6e288c5ff8fcd086e402a079c563007e019c09781c314124e7c25092d903225b3490f875b2b3654bc079939109a61f1c15193b7010a4b4c1714023802a023c1c39113001204f41439159200e44941b5802322ad0a1e00a915a84d305c4a9383430b51066e0028f8103363df2131c12729dd0416886911f020a446a12ec4912d2a1ffc3fc92dd115e593cb3f902a849f00d413641db800a076a126c0ad03f9021604281d88467005410e422d88960f4a114c28d206108763af856300ce09d4909964d054a57eca0b84d309a2497c3e986fb0b3900f60308465034a00f41a84219825e0a1a108c4870a0d083e145900e840b049caa342039fda400c7e582931f690036227964f0986003445641e9812603fe3fb91bd0ffe240c96e8e1301fe45020f0c1270125076e7fd80052286021c86e41a7834e3e4a0a4c015051a0a2c808403b807604bc5e4413d8d2e005434a41278ffe0d543fb411f802a1a048bb40e18fee46f43ff890325ba0de48ad40d1839e0fda011c4c308aa016c0b883c3012a0e443ff87f70a2a4b4444b83f52a4e1734b06400981c201840118625015a50a449d89f7023e0aa409e84990012118c90981a51e8609ec4e2400980121e5c070802328be04f4068893b0932342c312811f055250a400a80ad024e1dac3a9850125025cfc1ea822c827b038401189f7002a01f409781512f36118c1b141278f2e0c44119411f815a047c1ee8f82823f093c01140e1823e0f2c070411f8046))))) (q (q (q (ReplayFast.packedGroup 6 0x455a01cce2b00bd008e7bc8f771e623df40068f7e803b3e3c7c58f731f0a3e1c799873d07ae1154113400ba1da44b489391292262151c15040079f6e403c80481852025000e00080ad001204f401c8003000e1d8c2b18a230a5a02dc005801504663e9c0028f791ef63cc47aa8f6522760a440d4824529d9002e0038009027a00040568691010a02aa003c00b000600e405681fd00fa002405680390006002c003813d03fa019c348803d06e9001e0058003007202b4003807d1f2203a47c9400b801204f400086f70002063c0978009027a0f44033800b0aba076400e8061083a118cbcd8401034a0c24bd685350fa61d841ba401d8072002409e8001001600140c7812f07a215740ec81a3000602b47bb8f31089e007400a8f7f29760194af3401d800600040568009027a105c01c80051eaa1314798844f031e04bc1e8855d03b2068c0548f7c801700040c7812f000e5e6c09580150015001e01c80ad03fa000e004813d0002000c3488039000a001c10e80b7018d001e00480030d22008c01c80050012000c348813d000202b40038087082e0074067944507961024227805c819f0014063cff9227644dcbc390da810f001c01c80050012000c348813d000202b403388dd010e033ca22801d104d021e03d800522763fe410b90df2f0e451a03dc00500f6314c86e40078072001400480030d2204f4000803f025e343c1dd8ff92276021c0ae4003801204f40008003000e02161e88067032e1d8c1be8c65054a14b421f84d30932158c51182a30109001e01c8003002a002409e8001015a019c06e841d018e040c003918708960b9436a8326800f04940038453202d040e20e806126fa28a401f8105023d037601c801501b7035c22983ca817b085c0a04003800202b4004813d002a02ac1ba800281570f4408140038072001400a8001001204f41e880ad015614442ae89d70f0644cc00183cb003a113c04a805d0fee10248dc9063214e0554b9a811280070014066812f031e07640d180032a8e1fdc8dc827f08d2059c2d8814d147a2bdc5778ae9017a1c7c06e4003800a3f7c848844f000502ae00280ad01da44e41a28217000a314c0bb407b800a314cb28904e8073002405680db00f63dcc7c480ab0d223e34a14800b13ee3d9c7a38579048a00e44be40ab80f6000405680db1ee63ccc004813d016e10740308067002a4df47c58375018e3e1c5148127056a3d5c0a280aa816f342c152407b81b6002403d8691016e50a4897822b1fed02de004813d000201ec348876101b602dc90987c5054a158c99a8d0b20de44bc7fb9129216211c41489430816f002403d869101b6008c897912b08923fda03dc0db001204f4000801500f60a942968d0b01fd01ee05b801501b60004004813d07a200fc033807b0aba275c3c1812d018f031c01e412d9fee44b489390a50582059c1458737012a10c43e987ff047a4aec968885126c6474203dd15701b600540048001016e019c093900708b226f48b2807b2169049e01f912500c210749be81051452047e4f381dc8207065c3b1856314464cd408140b7823e005406d80b708ce049c09692f90b7a15ca096d12d054e4362093c467002a036c01f912b083a4be42de86a0823f005406d851106ea03fe7fb83572259036e06d881c81f75314a0f40db81fe000400480db0d2203ec909915681f7002409e800101b61a441f5803f023e403480885a701f609d4687828d053e0fec62540fba0220fac21980fa823f002406d836f0d2103fe004813d0002036c34880ff023e343c0a490b120de11c405d92b1200d047e22880fa810b4edc9b7871b010a17a496985ee8207082c13f87d306560e5207fc009027a000403380ff019e036c34840cf8afa1bcc0bf83d10ec250742cf8275019e079c92f839502ae031416a40ff88a2036c07dc0fb201a3f84440901081f70d9c145822b25ea43c205bc015016d01b64de806d284903d60ac87de81b700548ad82d1200d02de8b6916b054e43aa04bd155200e040c858407b8352000a01dd45f2ae2025a011c07d001727dc2c4812f2f3601ec0a840018002018420e80db016e000406d8023007602b40048067002a55c4232813d25f2197433080f51fde002c01e82811e6a405412e823d01f503d607a80c7001503d6030841d025e4bec11e846f2ae207fc0568fef01ea0b7479b8f3d00223cba07ac25d2029036e20e80610012342c95b80db01ea24ec04b813d093250a4a2c858903964bec8d192f92cb2120423183f28047000420e8061004602de05b809780121a4404b979b025a03fc2f189f681ff10740309659090224ea011c03b000202b40048067002a55c4232813d25f2197433080232236114c7b74023815a008c005803d050203fc7cb8f910e8e03ec0828acb034d041620e806126fa28a4046820113ed03ee20e806126fa00fcbcd81dd03aa074c0e581c1245e46841de84eb0d5603ea07fc44f083a00fc07f91871cfa0b9416740ff889e041411b4023815a1074030846f2ae204bc0ff92fb047a002c06380ff13ee3e5c11e802281ff097422991870f664322063c061083a04bc97d8465034a4df4237855d2f5a12dc48b83cd088227dc49d80c703b100ee00080ad222603fc01d8f332012049c808811f28be50a48068fe1051a4bd208fc0ad1e66107401f811e824f) (ReplayFast.packedGroup 6 0x33c7508ee91d8e0a2c07140cf9e261d2406d4089805a11ac00a80bf020a5e74044846b002a5e740678ea902f2204c79140cf88d6005403d80ce820b11ac00a846300b902260828f1c80bb3c4c74f8ed9089e1f34366872f0b4a01349fd9542805b02fc016846b002a5114204805d1d520d34748405d9d1600f6a228409011100b615480bf005a11ac00a803d00ba11ac00a811f0a8a3c8c7518e8f1e425e1c76e411f88d6005408f8ea91d22094c770411f88d60054067c0cf023d00f615480bf005a00f47508e8d1db601ec129403d855202fc016945308d6005411680bf007a047c457884d0242314cb28872080bb3a847468edb2ee6275478e402d805a11ac00a8e9f1d163c3c78997871db100b6235801508c6106cb978c85002e00b42008403096212dc2d285bb0512017474680a90efa3c7202ec46b002a5cbc01680172dfe1644a29841b00ba047c45787f9109a024c090ce912d263a1a08fc4752c7604762278ea880bb150c2a58f150d0e0f3402e4113817e3c42082cedb2ee6040e0ef972281c3092407040f58116047205fc0f52dde02fc0cf9541203503d605f80f52eea0ec480d40f5ae5202fc07a804f089e087c87d40f58836485c2bc82a91fd200cc12194ff107a47e4b49801d206902fe235801501ea5ca4bce97ab017d03fe07f901c81eb5ca402282d301ea5114a338785081205f4aa0901508d6005434d8fcf203a0a4c7dc40f5ae525e742358015017f02fcbba805f2d02019205fc46b002a5ca4bce80f5017e22ac07fd7251fc503d6bba90f90066463c38c901881e30a2c11440e9851a4072071c3391889038601887188157119c05540dd8e8e1c3ca3440cf915e283406740db9d323a4c1498e94819f1cbc74b409788d600540458463099e111430d818b032a155ca2c8533260a025a063c8032e3502fe80e893321f902f6002846b002a44ea05bc44f016d01ee01e807a816f112c75140ab8f061a0433740a3832a4b34ab38557099e022c233930517d2028c1b640a9889e113481240a782ce429a051c08b2a96187c23281952ace155c96694af17d212c43774097896252ba043c0452e5e022c23184cf088a106c9ce9217145a161431181950aae1c940d54085912a041c20d8017003e1c041f19313063d020e0cb8a1080fb15e49b7407b82ea3c5a02dc20d0056016a036d01d231e24e487e406588224062030c1b525d9017e208918e80bb10ec3ec94a90801016eaff93b7094a0d6ca944041a37a229c053851d050a501201fc0051ddd0046788869b00223b1201ec5451e1900ee20d96ff0b2252a43064039868e1cc405f402b893a522a014c011221d008e4b48fe2803b106c90b8585145a022c083831f041a04d2004c4110ef1001e3cb80038d02003a000c00900ce0004001945f085200ec00392b70b2a16142f8800b0d26019c21492b70b0a00fc1f18499004616542f8800b0e164b640cb945f015a00740768005005600a479882671ef900ae00285430462388c634402998a6197cb684023832e133c966855708ce4c143b4401da8be02b400e80ff1ee50076385945f015a00747b3837f1f15007600e945f22b50076385842925b2056495b85790441002e1e88763054a158c3e986fd26e9001e0038003007602b40fe80030002001c005803b28be02b47c58f731f0a3ccc1eb84550c2600747c7873d27b20cbc47884c523f23d5c12592da803b001c00080ad000600ec7b9800b1e66115402d8f8528be3e2c20b85af1ead0036317862b0af210d499783e6800f000c01d945f01b6001c001803b2249001e00580030076517c00080ad0012007412b859900460e1c0038681082e101c07093ba800f0004056800328be007412b859900760e1c2148023001a001a00ec00328be002c21480010012007401480f5003b401c005802b0002063c09780030852517c01f800900ce1a4c00e83d10aba07640db81b904a256943fa813280570024001800b08ce00040c7812f085200fc0338e2b03d600ac2ca85f525f61fd400f80f1093a4d02015d631000500a68079009000e3edc3408417277640447e682cd0fed002e001803b28be02b4015800b000a3de479881a11ef9002e001803b005603b4000800b04ae166401180050052020c7fd96511f6900a6015800328be00a42299186805300ac00580030076517c05680bd005100ae001803b28be02b401581211f1500ae056800328be00ec005838701fe00348034023831e0862006c45500d9002e006800328be02b401c803b00160014011400d8006517c01d80ad007e10a400588dd00720014006812f00f6085c89a400d805600340ed402b800a020c6298fde801b001406b800d229600ac86f400d800a085400682728073000c01d800b28be02b401c8f8b1ee63e147c38f331f1a0f5c26181888073000ca2f800b007600f401c900701c61fdc0f287f7237a1ffc48192dd06f245d201ed12d21b23fdc16f95468073000ca2f80010012002c01d842900ce0f5c01c900b201e402426183248073007402f80390fee010404a4039a37a49741d1401d8de2390471e8de51a820812005c01d0016002400186810076028a00ec0030076002c07680090d022d7c62982ec8017002400186810076517c056801d0012000c340803b0852517c2e480010072001c07a800a8073019c01c9125012e)) (q (ReplayFast.packedGroup 6 0xc01682671d3100a60018f13000600b47738e9f1ab60372011c46300060172004c8f501ad000e23580030169001625d847b0a11000e0048003005a1894235800529a215e40368411014a5a5c407807e800b008caed8023089e002401e8003000a00b489f80a50326443c06b854b0a8a453c8a389d70051008e0368411005a11ac31280090046064c4078473115e4afc00187e080130024aed806c8013002405296972732034c01e8465000600b431280650102405c39c8dab1b5e3ee422580d908e63f3c457833902c202ec264969a8103065404580a32ace4b3498e82f500ce2fa40e28713010100260368411005a270c80a803d010e029403684110492022c01687391b5636bc3a386c90012140c0f6901f085a23c480b91b900b6275c7dc8fcf1fa254fa052c06d08220924011844f2b76248449c8473051e00c445a88ad11624b748de87f12b2601d407e8deb1bce03541584023804601b2043c06d082200b40c989c30047008c016406d800601b401689c3203101b6001806d009e0192036c409242e15e4001806500bf00b42278bd0808b11942679115254e12c43778264807b00f40228003000a00b4312846b00da5344b4b8579101e021c02f81fb07b5017e05e8ffe808b000c002802d020a184402283a7115e22b495f91bd279a46b47ef4045aeea5a047ff4029a27e00a4855403d80be113401e82490822029201ec05f089a01140f7802d0006001407880a92a860f6c9859665115e08fc95f803c8153000c016840900ca485c72a870c80bf11ac03680452d2e00b431280030d22022c02f80a90492065405580b9001e08b423988b525ba1b6488e40b988c6133c96684450e6e4eba055c00300be4b4445a96b708e502a6001903101e256e2022c06d08d600b431280030d22097cbba89ab032a0114b4080652a8648cc1ed88af116a13042bc92bf25ba586ca3482b10e6e4b34285800f0ac6261c3d38c38814b0a34985406d800601b405496f508e622b48de80a5279a4052052c02d00065bd4434406d80da00b40018087089a064c39c947311e24b448de88b5279a01942394087800600b402f89c3203901b6001804500da0e9c07f88ac80db5dd4b409018808b01b4001c0ab008a0294043800303fa010608397710109000e05580a5000a3dd401680450156029416e8087000611d445792bf115a106c2db8465112a041c18f8c85009a12a4bb893c920be15e47c98f35008210d43144087815602940028f752dde02ac0528086807b51a4367803c814b029402280bf01da0014016862508d6036c98c840908e622bc95f80e32d2e02e44e192370e7e003c340900481c7011405f80ed005a036c98c840908e622bc95f88c7014a001417c80030426064c05c40db808a02fc076800501b6102423988b10fe21e2417640db817e001401692170af24d2486d40a5808a02fc07685c9000a00b405281ef2632102406d40a5814a02fe022802d0c4a11ac20d94d3242e28b42bc85850b2a02fc18f822d01c6065450081130a92003c0338693001717c4005827c822758d401640e3864600b205fc41b145a011418f80450836534c05f92170af200b40718113202a39142e34113a42e15e4016854524e902fe11692170af200b405f9725005a02f47f340bfa05a02f60278bd0808b02f4b778045017a044c44a804d01563cd405f8f688227011405580868207046c7b440879f325c947b440458206022c05e8463008a106cb7783e30f5a0f946428585010e16dc620846f05ea0bfc033825b053619c40fc860a810f02f40438103817a534c05e810301df16dc022801d08360f8c16182bd0d820bd418086ad00ce129c12d818d01de182c0e091ab0e21040e02280bd08360f942bc80e3005a096447880ffaeaa03fa071c02d269243f205ec0ab000a3dd405e80a5020602f40714103817a040c0524105800a400c23c90e282070014016862508d64c642048193101e11cc45788ad257e46f489d93cd1ff651cc7f640a5800a0292071c5c9000a00b4312846b03de4c64b4b8409101e036e23988af116a4afc42689030756474491b86cf10224b3c0f1803c814b029489d40cf892a5d4205ec0ab000a3dd405e808b099e119c02282f10aae4c1407a40bd815607f417c80bd019d035e0168475115e231c95f8212819f00147fc847921b502fe227821e817b0014016862508d64c640c98409101e11cc45792bf005a140c05cc02d13863fb2055c08f2e51000e016862508d60dcc0018b5e807b0aacb1f402d800a00f40168eee807b00b406b8005005a11ac00a913b007a02ac002802d2f560292055c02d017a02ac235802d2a02001401691330156164c01e9467008611ac00a8005005a0b4c3c2817d0406013c3bf8409242d02ae0168005014b5c9486d403d805a02f4052802d000a00f47ba40a5805a02f401680b9000a00b4b928fde805b00b408940978b6e417c34080ab001d00b605f82a9005a5ca423580151e265eac76c8e9f052211ac00a97ab012e08b4bce804505a6033cb4981df04721cec397884f23f2145c23b884110aa10240c3967f242e0294ba540cf812e3c32044c245020500b62358015017e00b4044804328ce1e14169817d01b6511420480cf00f63a8478e872f08ed036e235946702fa010c169878504ee022c00a846303160a7c1a594450812) (q (ReplayFast.packedGroup 6 0x12c003897b0162028e7ca80b31d16092409993e51ce1001e31280a90016008c0c980ad014602d40218081009e116414e8159078a016c0038064811302243ff87fd25a223242f9862e8113551c044417fa9ee10bc05741798c32570c41641779e1e461485f887f22f905d600a808682df5dd478782451db1058e2308875081231fa08cc4610231054e1899310829f0d040a78152813b30d404e4145828a4f1a0b0c54301d905760598e8a82b7103c1f84159809e0924b4241578002010a06bc55b18fd00ee4a4801712f61094344806b28be117463584030802283c2ad94090b76035c01d41558d16159424140f1802a03ac30c8565052a01c64a4971f003200542b2855b0ac211840758619088a55dc0aa81d7039e03c4038815907c101c600a846101d618642c8807081e303ac0788619002a1184ae185bd02ae56740acc3e5009204920abc59b0c8649c4b20926b29464ddc24686e082ab11f400a4071835a01c42ff4129838204a435f8145a4d60afc0a940d9a8c20c8204dc7470672026a00ec19301160834233817d036a056c26d823b260e2f5496b8347019215049db95ff0222036400e8be28137318c04d8b2c81475a5c051402d8ab6119c0468953036a056c26d958b041a4c1c3a596d5028a006c016811082a311541eb88730c1e21d20a2c4610ac2051205cc5b701710536a2081448293261c501959c828b0234a99812d0c3e038a099c28b026504662b081188287077ca7f89bb296d0506a94977e827b2614a3740f38d0a03ca09dc02f2622092470095be81e711843c1855901e504ce156885710aa216442691bd0fe22214adf412fac3a507a096c08d09aa1112093c01501da106408380b70c32118407595c3273e12842c493750a0e1d7c09340bd86ca02f2092c489024904ae00a846101d6186403582b91299049e0d680712a9d0496aac826f094d04862a984cf097a5a2a07ad57701e903ce1dc83d9087e2274079853c823f012421286b52f4e0f8a08ec6211035046626a808d09365daa089c6a9294d041e0248948820b117c8ee410388b60a646968b2e805b1064a01802d07c903fe9db936e8077514c01d40f580960b5a06ac0fd01a9037635c80dc8173106405c40f1887e07ca023c0eb008d02f605e94d681df47b400a40ed895a0052075c67f0029037e64280de81c7127c62040dd8d5e1a6206dc2eb04690366245811880ff116c03f40d785f6096a069c56511ed02de2cd84a52771022698893bb1d59010602080b703c2022205fc0b3000102f6230801481731174201977b002e500a03fc29923be4f1203bc45d08324dbc02585d72806163424384bb0616170cade406b884a50ba01ec55300d5003e004803d0162008a004c00f001200f4058803f015a102498c80430236011201ecf35001e002c059800b12f6040c7454009801e002405c80b100ee00fc0218bef007a011203bc03f032a010c03b9467017901de02180bd2d2e02d49e68805109a01dc05e804f08b61664b0d849500fe021c01892e3053a5a2440840bd97de011205cc00f0016002479a8e8b12f602e205dc1bd2d1502e65f78f688007000c2a640b78006354a05ac003222502ae00190b08153000c71340a5800638aa04ec0030aa102260018f04810f000c8ad40818006455a03fc00320dd01ee001915c80db000c78340658006457a02fc0031c4901760018e2880b7000c8ac404d80064492022c00321cd010e0018efc8083000c6ab403f8006401a01ed39d2dc100260598008801f003c058803d1e6a3a2c4558f94807b02cc007c00322aa003c0c8800b015a00f40698003007e0104806403f800602b42b4803f2d023c0a007c0030016456400181950c9e011402194672d2e02743489113053e0a3480388ab000606540568eb11e0a539c582885502c2512476183bf078a0d4c1ae800f19363244ab381b501d604ea022c003007e01060448fe0807f02b4455800301123b5a01ec0030c9e10ac0fb803d28ce1a4414f828d194900f6001825f0ad2193c14f828d17b900b63548316805352b41a493248047000c8aa400b80063e0a004c81d0007000c2358000800711ac001808f0169000e0048003007d002600180091d16008c001802d0c4a11ac014800b0082019401e800f00ce01140368d610326034c06c828b1dce3accad58ec4808b000c786400b804600b4312846b00ca0654500803d001e019c34886930836534c3d692170b0a002a01ec0030a923c32011c00300f600b41338003016e00b47518ea10a8a035c74c81932c6a15e44ff820880230a2c17391d08013000c74580230116118c001802d0c4a0024267801100ca150c982803d03264e646ae8044807b022caa5861f0c4a097cab380f527c2019c6a682791ac90046001841b112a007490b804d007a3512004c023000601fc0c9800900523c2c227854b002100f62bc805e8023000c01686251e2a275c0084009804601fc0c9808b000600f402e80d70012113c0b78d451a8e016c749405d800601740164009801200b203fc02301de00a4036c00303e200b2032c02d04ce00a60018e9e8047022c2318003005a008c26781950aae559c9669305088a127c24c87370c1e18ac96888b50052321c2b692170812550c08e84728053000c01682b31a8a1c3c6b640238046064c00180291e1501761338ea0807b) (ReplayFast.packedGroup 6 0x102420783e307ca44e424e84a501be03740a0933f044a15bc08b4037805e030a019c459000e395c72d80210ac20464bbe92d919fe430420497752f6100560328f111e2635740028eb31e1a01a47858015008e063c76c8041006e31cc76240159e1600547738171006501a600a8561024d010602480150c3203ac23080c102f2053c1f28645247e102407c84f0800b0014020804f006a319a002c005009b01ec010c00702e9003603493d90e7a10d400640058082013c01a8005009a001c0108c67230100860268103009a001c036804127761ffc9688089232e15940108005019a025c04c83e30096024a04cc0071cbe1aa491281352b1a001c027814b2311025e026800700da01049b78093911e43f2044c2f327da12542bc83e0809b0014026804100da00848bf80cd1c8e392c04291810236236a026c04d0042136c0da845f0ab614f402093bb0fee46f4046806d01ae48ecb10808d09b6117c29e923b020a374c31894ad2de20f92026c04127761fdc8de8021000a01b4066804d1c9e394c8c38f25010b023423080eb0c321114416812507c1013602093bb0fee46f41114021804200140368041009a43048bf91b72776461c3fb855b237a4f348c989af00fb58bc8c6404d804211c4002806d0082013c0348035000e319ca77807d2302430c3ff87fd01ae131496888c9009a1e5c39e868f12f60032026c007006a01040278c6700fa465c273962f231d00860369445009a00843fb91bd08e200140208035279a01f407680f101d618640e7807100d205dc02dc25f0bb5013601087ff25ba01b4020855b08be5534a22806902de59fa010c47127420102002c06d00820214010805b011201340d18097100a1fe40498041004201b4042805b011201340d1809710164b7440287f90ac20014a4794450dae447486a82912d1d0016010805b230e116403680850112464c02681b1030215845119441011a01040d18097100e226400284930132117489c8677231a25c487d8291048653b204cce5b2aee03fc07b40898ac211840768e5b029a4302026c05b004202142b0806d0082013c0268089189e024e23893a081131584a208a2303024bb43bb94170e52006c0648a2907ca022472994a3230d0226394851b02d602241bb8b868113446c6fe94a2809b430c8c99189291e06049768777223a505c514804c80b700842b0806d008200d4003808914461cdc04987ff0fee4b448de809703461ddc00d83e50af218b402d86111cc5016e3bb801b07ca03242b08a2325da1ca4a9986e5288201a4361858500b5025e098890b08b64622044c00700420104027803518ce01f2010c08500da0104027803500420224860800718ce430a044c45f0ac203b4aa690c3115642fa010c45f0ac2133c9828d3f00ce023451181812a66562cba980c50dca1264952801b0042321c35883e4810b00d40af8091008201b48db87f7237a0224b1780848113057c020804f237246f48a881a302724f342b0806d135e010403480cd028e01f422f8d3f099e5a2c9a3954d088a465c1d291930c1e0c1c17b83a1026e067488e4085a30a34fc9e6918f01d6001c8c6406d810a1094036918d000e040c8c740858082102409d407da31246dc861406d80da102420c84250082013c03e80850112115412480c70435025607584610c32172a044d44321b5021603e8035010a44ec0238249221656fc0b5948c810b00d422a80c726b1020607584610c3209242e5407da26e463c07584610c3221d42e587f72eea011c36b911880db10240208419084a038489b9509277650948be847102d61584a4791188083055c059804102ae01b403e8ee702d600ce0478ee7284a13c4a22827b1aba3c4c075846101de035c0bc803280fb01b40ab80411dce05aca12942709e2511476c406d80da12540ab8041006a0a2c03e8f0b02da1f7c065822b09e212140b08f1280fb055c02085612426523c7868ec508e250c2036c04102ae01ac787941d178e3b62020c03500da01f4327804080fb01b4043806d000e01ea036c0b300da3c446ad8d5f04c501b67888065800e3c4a026c16b0a350106000804100d9004e01784570986513404980130fb900ce76c8f0d1d8a00dc097400d811201240064023a1ee1a7c84a401d80ce416c20c8a0e800f019400e8007009a02cc019802280cb0074003804d01663b6403289bd0516106422c90f701ae1a0c430406585a2436a026c0452a8e00ce8e592848047551cb19401d800e007405f8613004625ec02d802d00664c443ff92d105a258bc8be913727b21064bc4919080673c2c36380ad012a46cc9ec40238c26189405280a90086008c98882d10ffe013496893d90065007605f804b000e023c3128613003a11844bd856100b600b4504938d099e4c1403293110ffe4b441f48499246e1cdc9668197050200e404c810b26264edc14b4065803a184c7628eb305a2057c96a84f100f9016e02d962f06523c3200ec0a900860b4402680850039016e19491848067019404b801dac5e016a003c01d016200740038f6905164a148fc885501665a3c745401d800e002c0228001008600cc12189331062050a003c0070162001c4bd804b0145001e00384e30c4a002c0458193000202d4021804f02960204233801d041a03d4055834b02d2026a056cf152e9e102407984f0800f)))) (q (q (ReplayFast.packedGroup 6 0x133c22f93050c6a18e431d950d2529014e030864f053e026403d833902ca0a34029806f15f50266030802b08be133c327829f012a111403e833902ca025c0e696550c762b9a04bc4cf0aae00ac22f809718be31743d48c610c66318a04bc02b08be062c2ab84cf088a4c1431a86390c764a5401e81bd2d161e3c17f950c812b484c2678095008e0a341e2809713ba26cc4e9926503a200f44f0837b06b2273a04bc28d078a274492889d2812b023403d911f02ca0a34029896100df06440374075a6560484183878e80e709941084053806a0982028c00f007e1cf4017813e806f431c02e402d8f2e00b401b803f01a600bc98880430ff6431c12487f125be47f402e807300ea0e6420c805300a20c743f5978911160134aeb83c8812700ac049808700b2118402680b3002600fa049c02308be00aa045c035027d02260458058810f02c4015408588c22872040c9870a3e3cfa000c00101d101fe000842080fb00047e7407b80023f6a038c001035d01be0008fc480db00047fa406980023f62032c0011f8d017e0008fd480bb00047fc405b80023f8a02cc0011e69015e0008fb8809f000481b404d80024072023c0011fdd01160008ffe8087000480c404180023f7a01fc0011d3d00ee0008d9c806f00046d64033800236aa016c0011b5100ae000803e8047000480b40218002406a007c001203d001e0009014800b008422240018056008c0038001000a003c7cc4023804600ae058802a804700147cb802b00460004002800f1f223e64230861901d604ac7ca802d01da102420c84271eea04f4745402d800a00042b08f908047008c015c001000a003c0264023804602c40028f97000200140078f911f32118430c80eb008e51c4a0e859f025a19147b785051eb2036c91888428047011400280b11ed1008629980110a6d005635c84d90022045429b401189b25e62005c6bd0c462382000c00b01620002005c00500020574000800500163e5c0088f99002a046c7b4897b26de3e542bc9322802b0004002800b00223e647cb8409084a10647ca8f7505224e92008c005000e3e5a005c00109c60014005846101d618640088f95002a156c05980d71d16102420c8f7501e6058c08e87ed28de3da4023941d0b3e254200ac001016600147c9800b000200440028e8b1f2a11640ac40118c3203ac0389782801b1a2421280d680170034002800b000222ac0ae400d800a00347b4800b08b600047ca87e70076041c7458f751d123d241eb82c6801b0014000800d12f63e52006c00500160004ba388b91d1614847ba400b800a3e62000c001000a002a000c011010e0004006804f00850036026800d016a478c402884d2aca02ac02691e3100a21340be9467278a0112008c00d016a0004026947311e246f49e68042801b00343818086801b013422d800d00ba017c3e6807f179a0954008809f0e76394402c805707520904a06400d83260112002c22b00460034003804d002a00142ad802d00423c4475980ed141213c40158f0a804300dc0268023002a156c0068033004203b42048419008245f40409132808300bc0268023002a156c006803308be00142678a092102056c8314021801a001c0118015000a45fc5048020806f00340268023002a00cc003807d005e00340268023002a00b42ad803301d618640768409083200dc1249137217e058cbac4037801a013419e8095014d00ce2ad9782801b008c0068f1280571b1ca12400d80460054002802f210a254c50490c32302059c9ae87fb0fe200348c7804d000a421402481471cc2398c72f802f009e3974011801508be09249ac833d00de44ec204802b07ca15e47a1919329ee05fc8fe842f051e03540e4400d800a4214011801514124604017895321864d743fe88c90ffe4b440b3804d0ab6117c212954d09ce25ec8c9800d232d008e11580b3009900868428007210500760cb876b1912553200ac22b002a00748c48459051602ba00ec02f000a0084230803301d600dc00e907f1c9e42f40838069230a45ec0b3935d098a1fdc011815501da511408781cf00b5008e0108461081210640a89134803b00dc01980eb00421184017800508b2007482081a918e641f40958a0f21021024073401d806e00cc30c802108c200bc083801d088a009400f80a12bea05dc01180412c1631cc403861d226501062f090a680470124230841901da0344200401d8066008408380370c3203ac230802f009e0074271869f02ee5a9c0209623214e1cb420785cb26ee091ca0e802280833754220810708c203ac30c95c3083205040aa80ed2aee1cb4087826b21890076024802108c2010400e8e46808311040198021020e00dc23080eb0c32570c017806902ee5a9c85d960b100e1fc49ac9133083205040aa80ed2aee1cb4087826b230500de010803301d61864230812d011a111426e803709be570c0178041016e0194ab7840908324c440a987fb226e1fc48fa4065818205ec02482bd05fe0c0409496c2808300cc30c802108c20234222812d01d6570c02780051b8e02140928409283a510c8294037820e01acaac971e80670084003802f009e00148c38e5b2106395c019917f0d3e430401b97830fc6047a01bc007005e461c0278005210600cc8bf869f218200848c68041049200da020d18d011a012472b8e5b08c2) (ReplayFast.packedGroup 6 0x500c01b803e800b0004011801100ba002400b8005005602e401584192f12130c02b80190086003c0018249006200ac20c816d2b32024424a88cd0ffe500c96e87e50096002c02d87a72d21005e01580b3001900260048006802300ac00b8011092a0fac004800700ae130c05f803f0036003c2a395990005006e015846101a602c4021803700b1006601585430a8e56840074017802212541eb802b0012001c0268057001a130c21380170042021c02c816d003213d4049854702aa003a00cd27b1189005e01580b100b21ee42634011805600cc00484970026015c01580030056125c01f8055002257f41f084092886016a008c0090056125c01f803108a20f5c1f58461000e130c0b6801701d601ac0bc8010802f03ec01040098056002400b85612f05005e021802b002e017405f803f218e000a00bc02b0832002400b80eb010e02cc0424017802e00640444017802e00ac20c936f0b1a012ca01800908c2321401980e2803300ac00b804b280610649b7858d000200242308c85003e10042019771281204d418380190ac200aa00cc08d0932002401584610906197400c85050ed24994177895e8033110c220808d0a161cd40cb922a802f00ac20c80010012118400b8a2d0035005e00b8403003a16f400c8370802f005c03183e528124f842de83fe803b321420084032ee216f4071401b8056002400084190abe052423083e107c60e7400b80190802100c25d85bd060e1b8c2ff802b0abe1584abf850f039a0a0c60b800e80130134004805d003600742e4802b000201dc02d401d80360024015801d008225ec022401d8056000400e897b00b5007603b90f8803702fcb92803e8013013400d84e3001201e4002401b8056006c2128042803701341eb83eb0056158400084e30012023c02b8023008625ec00d80210b221a24241806b003a503c11787bd008e1d4c3af928102e605ac18d401b89c6002401a802b0ac218441da92f1076e01f2009c007001b00fc0438059009a004c006401588320172006c0010045002e22e959d280615e400b947b0bb900060158003005602cc01f8001218e00ac005800d0085000602e802b0166002c01f800111720134b92805a80030004015800b001a02cc01f93e70ab603b420c8011805e01f4021805d26ba38049ac400b805602cc01f802b0016156cbc18043218e0174015800b004202cc00084192e9e0142005c021009a0014000861100164bbc023802b011a041422f855b2b16254c00084e313be044c00d94030221002e015800b08321844017800126224bc43ff873d25a209642bc936f002201ec03284e70af6017a008c00b0056000498887ff25a209642bc841926de02cc00884e700a100460b39775051a10c2005c05d0002184401792f10e7a4c443fb802b23f6538c262805f09ce01ea002c02b016600fa000c02b0002000e0588058800300ac059803f000600ac2738043218e4b7c02e84192e9e0002001c0070006021c02c4003800a00ac22f8557099e000c00581c1039614e408484190219002e015847f000a023422f8557099e002c29c81bd141225d42388056801700ac23f8005004e023c005803d032e0a044e2400b941200ac23f8005004e023c2ab89c514260a041c48381032e14d491c807f12e9000e0158005004a00e401384cf011e000c140827f032e020cb2a8757001620ac39b808b00ad002e2ab845f0906019c2679305038214e424380fe800700ac0598005004e155c26780030382482c0e581d32d165954084886b0e461b94b21838b0edd000e2ab89c108be120c28889470006236446b8819106a002c4359267136e26cc1cf801512fe0714008831d1371005607e80708023023482e81bd137e257c08084710245002e0468557099e1444b4581b9037a0714b2a9679138227344db89b90f460272002c02b08be155c2678445000a187c005848300ce196cb458537037a00a2005c0050056155c059841900164e040de8f9d03320f7c178400b8aae0014015978301021064059845f099e111430f820d004e4c14005807302424cac91d86690aaa004418192a680234dec47580428017155c0cb808300520c0c9524005804e00ac2ab800500221064005401188be1a3c24140058056155c22f84cf088a009c00a848300ce00ec00286230ae215b4a108402800b155c22f84cf000a0044222403b8aae00ac013800a80231adc00880bb0051002e22f84cf0016001200ac45f099e001420f800b802a002c03a4029899e117c98280288073009c01040299f3a121ca5740278056484c01c806108be00a401d80271c32062c027806d00d21e3c19c83af012d009e90980470056484c01c80610052014c075802704e201ea013c02b242600e4030802900a60f1401392c700f9009e2ab80ed01d6009c00c92130056023c0e69289137202042fb80d904f5014e0278069078a4b1c19c81cd13d100ee014802b242600e4030968b037200ec037805300d901be07580bc80a7013c03483c5258e0ce40df89e8807700a40159213007201842ab84cf1c32013c03680690672059404b81cd295624c201cc45f01ca00e41d9968a8053484c015845f0c9e0a7c04a818b0076014c0728029036a5a2a01dc45f099e025422292130aae447c146803b189a31243198689007a314404081cd0f4a1ea464f403b8076)) (q (ReplayFast.packedGroup 2 0x97c0e781c72f0a176c0b3807d01820512004c04d000600ac059864f0025000e002802b2f020172000c02b000600140158001000e5df402184a10011000601580030056008405980010046001401f93110ffe1ff496888c90016003c9f680cf17f9002e015800d08c25e24204802c80130014024802b092e) (q (ReplayFast.packedGroup 1 0x162001c0030086017400097970011000e0018007001200ac05f80150056118400080eb0c32570c00280b7009217240438059288a0f9407697890b12) (ReplayFast.packedGroup 0 0xac0008003020e0012001c043017e00fc0018087218e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35326 : (runProg 6 (evenMask 217) (s35326,get4 s35326 0) p35326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3903 := (m.poolC true [13] [4, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h38 h44 h56 h71 h72 h80 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s35326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3380,(R Z7142 u71 71),(R u1 Z3 1)⟩,⟨Z913,Z4550,Z913,Z913⟩,⟨(R Z1813 u97 97),Z5353,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2692,Z6512,Z2692,Z2692⟩⟩,⟨⟨Z181,Z3596,(R (R Z7274 u44 44) u108 108),Z181⟩,⟨(R (R Z1145 u85 85) u88 88),Z4985,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u72 Z2057 72),(R (R Z5503 u22 22) u56 56),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨Z2890,Z6710,Z2890,Z2890⟩⟩,⟨⟨(R u27 Z522 27),Z3823,Z7552,(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),Z5108,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2367,(R Z5739 u56 56),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6858,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4198,(R (R Z7821 u44 44) u108 108),(R u80 Z701 80)⟩,⟨Z1541,Z5203,Z1541,Z1541⟩,⟨(R Z2565 u34 34),Z6070,(R Z2565 u34 34),(R Z2565 u34 34)⟩,⟨Z3239,Z7008,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3441,(R Z7159 u71 71),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),(R Z4678 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1851,Z5380,Z1851,Z1851⟩,⟨(R u101 Z2740 101),Z6596,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z320,Z3660,Z7349,Z320⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),Z5036,(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R u98 Z2161 98),Z5545,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u57 Z2926 57),(R Z6742 u71 71),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3868,Z7720,(R (R Z587 u16 16) u44 44)⟩,⟨(R u27 Z1402 27),Z5129,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2406,Z5844,Z2406,Z2406⟩,⟨(R u57 Z3123 57),Z6874,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z722,Z4271,Z722,Z722⟩,⟨(R u27 Z1565 27),Z5253,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u98 Z2587 98),(R Z6134 u71 71),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3271,Z7024,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3491,(R (R Z7181 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u24 Z1000 24),Z4908,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1902 101),Z5417,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2794,Z6624,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z437 65),Z3722,(R (R Z7380 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5066,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2276,Z5593,Z2276,Z2276⟩,⟨(R u121 Z2944 121),Z6770,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z624,Z4054,Z7784,Z624⟩,⟨Z1476,(R Z5153 u56 56),Z1476,Z1476⟩,⟨Z2434,Z5922,Z2434,Z2434⟩,⟨Z3174,Z6901,Z3174,Z3174⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),(R Z4342 u22 22),(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨(R u24 Z1608 24),Z5305,(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2641,Z6178,Z2641,Z2641⟩,⟨Z3301,(R Z7050 u71 71),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3563,Z7257,(R u65 Z118 65)⟩,⟨(R Z1040 u88 88),Z4930,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u101 Z1987 101),(R (R Z5450 u22 22) u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2839,(R (R Z6647 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z484,Z3776,Z7536,Z484⟩,⟨Z1354,Z5085,Z1354,Z1354⟩,⟨Z2325,Z5674,Z2325,Z2325⟩,⟨(R u121 Z2976 121),Z6804,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z677,Z4134,Z7803,Z677⟩,⟨Z1516,Z5178,Z1516,Z1516⟩,⟨(R u80 Z2476 80),(R (R Z6004 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3199,Z6929,Z3199,Z3199⟩⟩,⟨⟨(R u1 Z840 1),Z4414,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),Z5334,(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨(R Z2673 u56 56),Z6368,(R Z2673 u56 56),(R Z2673 u56 56)⟩,⟨Z3321,(R Z7087 u71 71),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R Z7146 u71 71),(R u1 Z9 1)⟩,⟨Z922,Z4598,Z922,Z922⟩,⟨Z1818,(R Z5359 u56 56),Z1818,Z1818⟩,⟨Z2697,Z6570,Z2697,Z2697⟩⟩,⟨⟨Z191,Z3613,Z7279,Z191⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4993,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u121 Z2096 121),(R Z5508 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2897,Z6722,Z2897,Z2897⟩⟩,⟨⟨(R u91 Z544 91),Z3835,Z7565,(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z5115,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2377 u102 102),Z5750,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3076 u44 44),Z6862,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z706,Z4222,(R (R Z7825 u44 44) u108 108),Z706⟩,⟨Z1546,(R Z5215 u22 22),Z1546,Z1546⟩,⟨(R u98 Z2573 98),(R (R Z6076 u44 44) u108 108),(R u98 Z2573 98),(R u98 Z2573 98)⟩,⟨Z3251,Z7012,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3447,(R Z7163 u71 71),(R u65 Z31 65)⟩,⟨(R u91 Z964 91),(R Z4694 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u98 Z1860 98),Z5400,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R Z6603 u44 44) u108 108),(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3668,Z7365,(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5042,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨Z2170,(R Z5562 u56 56),Z2170,Z2170⟩,⟨(R u121 Z2932 121),(R Z6746 u71 71),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z592 80),Z3876,Z7771,(R u80 Z592 80)⟩,⟨(R u91 Z1423 91),(R Z5134 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z5850,Z2414,Z2414⟩,⟨(R u121 Z3138 121),Z6879,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z739,Z4294,Z739,Z739⟩,⟨(R u27 Z1572 27),Z5275,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2604,(R (R (R Z6141 u44 44) u71 71) u108 108),Z2604,Z2604⟩,⟨Z3280,Z7031,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3512,Z7186,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z1008 24),Z4914,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1959 37),(R Z5424 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R Z2803 u102 102),(R (R Z6631 u44 44) u108 108),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u65 Z450 65),Z3746,Z7385,(R u65 Z450 65)⟩,⟨Z1324,Z5071,Z1324,Z1324⟩,⟨(R u37 Z2291 37),Z5601,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2948 57),Z6774,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z639 u5 5),Z4066,Z7788,(R Z639 u5 5)⟩,⟨Z1496,Z5165,Z1496,Z1496⟩,⟨Z2443,Z5962,Z2443,Z2443⟩,⟨Z3180,(R (R Z6910 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u80 Z813 80),(R Z4362 u22 22),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1629 u16 16),(R Z5314 u22 22),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2647,Z6210,Z2647,Z2647⟩,⟨Z3307,(R Z7057 u71 71),Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z141,Z3569,Z7262,Z141⟩,⟨(R u21 Z1057 21),Z4935,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R Z2009 u71 71),(R Z5462 u22 22),(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨Z2843,(R (R Z6652 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z498,Z3787,Z7540,Z498⟩,⟨Z1358,(R Z5091 u22 22),Z1358,Z1358⟩,⟨Z2339,Z5691,Z2339,Z2339⟩,⟨(R u121 Z2980 121),Z6833,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z681,Z4146,Z7807,Z681⟩,⟨(R Z1524 u22 22),Z5184,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u57 Z2490 57),Z6018,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3203,(R (R Z6952 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u65 Z866 65),Z4470,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z5338,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2678,(R (R Z6374 u44 44) u108 108),Z2678,Z2678⟩,⟨Z3339,(R Z7092 u71 71),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3415,(R Z7150 u71 71),(R u1 Z16 1)⟩,⟨Z930,Z4650,Z930,Z930⟩,⟨Z1837,Z5363,Z1837,Z1837⟩,⟨(R u37 Z2703 37),(R (R Z6576 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3618,Z7311,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u24 Z1158 24),Z4997,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2109 121),(R Z5517 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2908 u88 88),Z6729,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u91 Z554 91),Z3858,Z7703,(R u91 Z554 91)⟩,⟨Z1394,Z5120,Z1394,Z1394⟩,⟨Z2382,(R Z5783 u56 56),Z2382,Z2382⟩,⟨(R Z3101 u108 108),(R (R Z6866 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z710 80),Z4242,(R (R Z7829 u44 44) u108 108),(R u80 Z710 80)⟩,⟨Z1550,Z5240,Z1550,Z1550⟩,⟨(R u98 Z2579 98),Z6086,(R u98 Z2579 98),(R u98 Z2579 98)⟩,⟨Z3260,(R (R Z7016 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3454,(R Z7168 u71 71),(R u1 Z37 1)⟩,⟨(R u91 Z973 91),(R Z4718 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1882 37),(R Z5404 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2780,Z6607,Z2780,Z2780⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3691,(R (R Z7370 u44 44) u108 108),(R u80 (R u72 Z394 72) 80)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),Z5049,(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2207,Z5572,Z2207,Z2207⟩,⟨(R u121 Z2936 121),Z6756,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u80 Z603 80),Z3883,Z7775,(R u80 Z603 80)⟩,⟨(R u91 Z1428 91),(R Z5144 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,Z5854,Z2421,Z2421⟩,⟨(R u121 Z3149 121),(R Z6892 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u80 Z751 80),Z4307,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1590 91),Z5290,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2620,(R Z6154 u71 71),Z2620,Z2620⟩,⟨Z3291,(R Z7039 u71 71),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3524,Z7207,(R u1 Z90 1)⟩,⟨Z1025,Z4918,Z1025,Z1025⟩,⟨(R u37 Z1969 37),(R Z5429 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2827 u56 56),(R (R Z6635 u44 44) u108 108),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z471,Z3754,Z7394,Z471⟩,⟨Z1331,Z5075,Z1331,Z1331⟩,⟨(R u101 Z2307 101),Z5635,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2952 57),Z6778,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4106 u56 56),Z7794,(R Z644 u5 5)⟩,⟨Z1501,Z5170,Z1501,Z1501⟩,⟨(R (R Z2460 u16 16) u44 44),Z5996,(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3188,Z6916,Z3188,Z3188⟩⟩,⟨⟨(R u80 Z819 80),Z4374,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1648 80),(R Z5321 u22 22),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2655,Z6262,Z2655,Z2655⟩,⟨Z3312,(R Z7062 u71 71),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3575,Z7266,(R Z163 u8 8)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4947,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5479 u22 22),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2854,Z6674,Z2854,Z2854⟩⟩,⟨⟨Z507,Z3810,Z7544,Z507⟩,⟨(R u27 Z1374 27),(R (R Z5098 u22 22) u56 56),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2348,Z5700,Z2348,Z2348⟩,⟨Z2999,Z6850,Z2999,Z2999⟩⟩,⟨⟨Z691,Z4166,Z7813,Z691⟩,⟨Z1531,(R Z5189 u56 56),Z1531,Z1531⟩,⟨(R u121 Z2525 121),Z6026,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3207,Z6986,Z3207,Z3207⟩⟩,⟨⟨Z898,Z4502,Z898,Z898⟩,⟨Z1787,Z5345,Z1787,Z1787⟩,⟨Z2684,Z6386,Z2684,Z2684⟩,⟨Z3353,(R Z7122 u71 71),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3434,(R (R (R Z7154 u44 44) u71 71) u108 108),(R u65 Z20 65)⟩,⟨Z934,Z4666,Z934,Z934⟩,⟨(R u98 Z1845 98),Z5371,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u101 Z2729 101),Z6586,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z284 72),Z3645,Z7317,(R u72 Z284 72)⟩,⟨(R u21 Z1164 21),Z5014,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u98 Z2148 98),Z5527,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 Z2917 57),(R Z6737 u71 71),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z560,Z3862,(R (R Z7714 u44 44) u108 108),Z560⟩,⟨(R u27 Z1398 27),Z5124,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2398,(R Z5833 u56 56),Z2398,Z2398⟩,⟨(R u57 Z3106 57),Z6870,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z714,Z4258,Z7837,Z714⟩,⟨(R u27 Z1558 27),Z5245,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u98 Z2583 98),(R Z6102 u71 71),(R u98 Z2583 98),(R u98 Z2583 98)⟩,⟨Z3265,(R (R Z7020 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3463,Z7174,(R u1 Z43 1)⟩,⟨(R u91 Z982 91),Z4904,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),(R Z5412 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2786,Z6616,Z2786,Z2786⟩⟩,⟨⟨(R u1 Z408 1),Z3713,Z7376,(R u1 Z408 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5060,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2217 u108 108),Z5588,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2940 121),Z6762,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z618,(R Z3915 u22 22),(R (R Z7779 u44 44) u108 108),Z618⟩,⟨(R u21 Z1455 21),Z5148,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2430,Z5866,Z2430,Z2430⟩,⟨Z3166,(R Z6896 u71 71),Z3166,Z3166⟩⟩,⟨⟨(R u80 Z760 80),(R Z4326 u22 22),(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u91 Z1597 91),Z5296,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2627,(R Z6162 u71 71),Z2627,Z2627⟩,⟨Z3295,(R (R (R Z7046 u44 44) u71 71) u108 108),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3547,Z7213,(R u1 Z100 1)⟩,⟨Z1035,Z4924,Z1035,Z1035⟩,⟨(R u37 Z1973 37),(R (R Z5439 u22 22) u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2833,(R (R Z6643 u44 44) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z478,Z3760,Z7531,Z478⟩,⟨Z1347,Z5081,Z1347,Z1347⟩,⟨(R u101 Z2316 101),Z5650,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2956 57),(R (R Z6799 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z669,Z4122,(R (R Z7799 u44 44) u108 108),Z669⟩,⟨Z1507,(R Z5174 u56 56),Z1507,Z1507⟩,⟨Z2469,Z6000,Z2469,Z2469⟩,⟨Z3195,(R (R Z6925 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z826 80),Z4394,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5328,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2662,(R (R Z6268 u44 44) u108 108),Z2662,Z2662⟩,⟨Z3316,(R Z7066 u71 71),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3589,Z7270,(R u72 Z173 72)⟩,⟨Z1141,Z4977,Z1141,Z1141⟩,⟨(R u72 Z2047 72),(R Z5489 u22 22),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨Z2858,Z6698,Z2858,Z2858⟩⟩,⟨⟨Z511,Z3817,(R (R Z7548 u44 44) u108 108),Z511⟩,⟨(R u91 Z1380 91),Z5102,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2354 u38 38),(R Z5734 u56 56),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6854,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z697 u16 16),Z4182,Z7817,(R Z697 u16 16)⟩,⟨Z1537,Z5195,Z1537,Z1537⟩,⟨Z2541,Z6046,Z2541,Z2541⟩,⟨Z3211,Z7004,Z3211,Z3211⟩⟩,⟨⟨(R Z908 u22 22),Z4530,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1800,Z5349,Z1800,Z1800⟩,⟨Z2688,(R (R Z6506 u44 44) u108 108),Z2688,Z2688⟩,⟨Z3373,(R (R (R Z7138 u44 44) u71 71) u108 108),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R Z7143 u71 71),(R u1 Z5 1)⟩,⟨Z914,Z4570,Z914,Z914⟩,⟨(R Z1814 u97 97),Z5356,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2693,Z6518,Z2693,Z2693⟩⟩,⟨⟨(R u72 Z184 72),Z3598,(R (R Z7275 u44 44) u108 108),(R u72 Z184 72)⟩,⟨(R Z1147 u88 88),Z4986,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2058 u102 102),(R (R Z5504 u22 22) u56 56),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨Z2891,Z6714,Z2891,Z2891⟩⟩,⟨⟨(R u27 Z529 27),Z3824,Z7554,(R u27 Z529 27)⟩,⟨(R u91 Z1385 91),Z5110,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2368,(R Z5747 u56 56),Z2368,Z2368⟩,⟨Z3052,Z6859,Z3052,Z3052⟩⟩,⟨⟨Z702,Z4202,(R (R Z7822 u44 44) u108 108),Z702⟩,⟨Z1543,Z5205,Z1543,Z1543⟩,⟨Z2568,(R (R Z6073 u44 44) u108 108),Z2568,Z2568⟩,⟨Z3245,(R (R Z7009 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3443,(R Z7160 u71 71),(R u65 Z26 65)⟩,⟨(R u27 Z951 27),Z4682,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1854,(R Z5386 u56 56),Z1854,Z1854⟩,⟨(R Z2748 u85 85),Z6600,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3661,Z7351,(R (R Z321 u5 5) u8 8)⟩,⟨(R (R Z1199 u71 71) u88 88),Z5037,(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2162,Z5546,Z2162,Z2162⟩,⟨(R u57 Z2929 57),(R Z6743 u71 71),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3873,Z7721,(R (R Z588 u16 16) u44 44)⟩,⟨(R u27 Z1404 27),Z5131,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,(R Z5847 u56 56),Z2409,Z2409⟩,⟨(R u121 Z3132 121),Z6876,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z724,Z4274,Z724,Z724⟩,⟨(R u27 Z1566 27),Z5255,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2589,(R Z6136 u71 71),Z2589,Z2589⟩,⟨Z3274,Z7025,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3493,Z7182,(R u65 Z67 65)⟩,⟨(R u24 Z1001 24),Z4909,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1903 101),(R Z5418 u22 22),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,Z6626,Z2797,Z2797⟩⟩,⟨⟨(R u65 Z441 65),Z3724,(R (R Z7381 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5067,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),(R Z5594 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2945 121),Z6771,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z628,Z4055,Z7785,Z628⟩,⟨Z1483,Z5154,Z1483,Z1483⟩,⟨Z2435,Z5954,Z2435,Z2435⟩,⟨Z3175,Z6906,Z3175,Z3175⟩⟩,⟨⟨(R u80 Z810 80),(R Z4346 u22 22),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u24 Z1617 24),(R Z5308 u56 56),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2642,Z6190,Z2642,Z2642⟩,⟨Z3303,(R Z7051 u71 71),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R (R Z7258 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R Z1041 u88 88),Z4931,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1995 101),(R Z5452 u22 22),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2840,(R (R Z6648 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z492,Z3783,Z7537,Z492⟩,⟨Z1355,Z5086,Z1355,Z1355⟩,⟨Z2329,Z5675,Z2329,Z2329⟩,⟨(R u121 Z2977 121),Z6805,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z678,Z4135,Z7804,Z678⟩,⟨Z1519,(R Z5179 u56 56),Z1519,Z1519⟩,⟨(R u80 Z2477 80),Z6006,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3200,Z6931,Z3200,Z3200⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4418,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z5335,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨Z2674,Z6370,Z2674,Z2674⟩,⟨Z3323,(R (R (R Z7088 u44 44) u71 71) u108 108),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3388,(R Z7147 u71 71),(R u1 Z10 1)⟩,⟨Z925,Z4614,Z925,Z925⟩,⟨Z1824,Z5360,Z1824,Z1824⟩,⟨Z2698,Z6571,Z2698,Z2698⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3614,Z7280,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4994,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u121 Z2100 121),Z5509,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2899,(R (R Z6724 u44 44) u108 108),Z2899,Z2899⟩⟩,⟨⟨(R u91 Z546 91),Z3837,(R (R Z7698 u44 44) u108 108),(R u91 Z546 91)⟩,⟨(R u91 Z1390 91),Z5116,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2379 u102 102),Z5752,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3077 u44 44),(R (R Z6863 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z707,Z4226,(R (R Z7826 u44 44) u108 108),Z707⟩,⟨Z1547,(R Z5221 u22 22),Z1547,Z1547⟩,⟨Z2574,Z6078,Z2574,Z2574⟩,⟨Z3257,Z7013,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3449,(R Z7164 u71 71),(R (R u65 Z34 65) u97 97)⟩,⟨(R u91 Z967 91),Z4702,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1869 u108 108),Z5401,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R Z6604 u44 44) u108 108),(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R Z326 u5 5),Z3670,Z7366,(R Z326 u5 5)⟩,⟨(R (R u24 (R Z1223 u22 22) 24) u56 56),Z5044,(R (R u24 (R Z1223 u22 22) 24) u56 56),(R (R u24 (R Z1223 u22 22) 24) u56 56)⟩,⟨Z2181,Z5567,Z2181,Z2181⟩,⟨(R u121 Z2933 121),(R Z6747 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z593,Z3879,Z7772,Z593⟩,⟨(R u91 Z1424 91),Z5135,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2416,Z5851,Z2416,Z2416⟩,⟨(R u121 Z3142 121),Z6881,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4299 u56 56),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u91 Z1580 91),Z5278,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2616,(R (R (R Z6142 u44 44) u71 71) u108 108),Z2616,Z2616⟩,⟨Z3283,Z7032,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3517,Z7187,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1013,Z4915,Z1013,Z1013⟩,⟨(R u37 Z1960 37),(R Z5426 u22 22),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2804 u102 102),(R (R Z6632 u44 44) u108 108),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z455,Z3747,Z7387,Z455⟩,⟨Z1328,Z5072,Z1328,Z1328⟩,⟨(R u37 Z2294 37),(R Z5613 u56 56),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u57 Z2949 57),Z6775,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z640 u5 5),Z4074,Z7789,(R Z640 u5 5)⟩,⟨(R Z1498 u85 85),Z5166,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2449,Z5968,Z2449,Z2449⟩,⟨Z3181,Z6911,Z3181,Z3181⟩⟩,⟨⟨(R u80 (R u72 Z814 72) 80),(R Z4363 u22 22),(R u80 (R u72 Z814 72) 80),(R u80 (R u72 Z814 72) 80)⟩,⟨(R u80 Z1635 80),(R Z5315 u22 22),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2649,Z6226,Z2649,Z2649⟩,⟨Z3308,(R Z7059 u71 71),Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z155,Z3570,Z7263,Z155⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4939,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨Z2011,(R Z5463 u22 22),Z2011,Z2011⟩,⟨Z2849,Z6658,Z2849,Z2849⟩⟩,⟨⟨Z501,Z3789,Z7541,Z501⟩,⟨(R u27 Z1363 27),(R Z5092 u22 22),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2341,Z5693,Z2341,Z2341⟩,⟨(R u121 Z2981 121),Z6835,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z688,Z4150,Z7808,Z688⟩,⟨(R Z1525 u22 22),Z5185,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u121 Z2516 121),Z6020,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3204,Z6956,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z872 65),Z4486,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1765,Z5339,Z1765,Z1765⟩,⟨Z2679,(R (R Z6375 u44 44) u108 108),Z2679,Z2679⟩,⟨Z3341,(R Z7094 u71 71),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R Z7151 u71 71),(R u1 Z17 1)⟩,⟨Z931,(R Z4658 u56 56),Z931,Z931⟩,⟨(R (R Z1840 u34 34) u44 44),Z5366,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6577,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3619,Z7312,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1160 21),Z4999,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2112 u97 97),Z5523,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R Z2909 u88 88),(R Z6731 u71 71),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u91 Z555 91),Z3859,(R (R Z7705 u44 44) u108 108),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z5121,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,(R Z5784 u56 56),Z2388,Z2388⟩,⟨(R Z3102 u108 108),(R (R Z6867 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z711 80),Z4246,(R (R Z7830 u44 44) u108 108),(R u80 Z711 80)⟩,⟨Z1551,Z5241,Z1551,Z1551⟩,⟨Z2580,Z6090,Z2580,Z2580⟩,⟨Z3262,(R (R Z7017 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,(R Z7169 u71 71),(R u1 Z38 1)⟩,⟨(R u91 Z977 91),Z4722,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),Z5406,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2781,Z6608,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3692,Z7371,(R u80 (R u72 Z397 72) 80)⟩,⟨Z1254,(R Z5052 u56 56),Z1254,Z1254⟩,⟨Z2209,Z5574,Z2209,Z2209⟩,⟨(R u121 Z2937 121),(R (R Z6757 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z605,Z3890,(R (R Z7776 u44 44) u108 108),Z605⟩,⟨(R u91 Z1429 91),Z5145,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2425,(R Z5857 u56 56),Z2425,Z2425⟩,⟨(R u121 Z3150 121),(R Z6893 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u80 Z753 80),(R Z4314 u22 22),(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1591 91),Z5292,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2621,(R Z6157 u71 71),Z2621,Z2621⟩,⟨Z3292,(R Z7042 u71 71),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R (R Z7208 u44 44) u108 108),(R u1 Z91 1)⟩,⟨Z1029,Z4919,Z1029,Z1029⟩,⟨(R u37 Z1970 37),(R Z5430 u22 22),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2829 u56 56),(R (R Z6636 u44 44) u108 108),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z472,Z3756,Z7513,Z472⟩,⟨Z1332,Z5076,Z1332,Z1332⟩,⟨(R u101 Z2310 101),Z5636,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),Z6795,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z665,Z4110,Z7795,Z665⟩,⟨Z1503,Z5171,Z1503,Z1503⟩,⟨Z2463,Z5997,Z2463,Z2463⟩,⟨Z3192,Z6921,Z3192,Z3192⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),Z4378,(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u80 Z1651 80),(R (R Z5323 u22 22) u56 56),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2656,(R (R Z6265 u44 44) u108 108),Z2656,Z2656⟩,⟨Z3313,(R Z7063 u71 71),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3577,Z7267,(R Z164 u8 8)⟩,⟨Z1138,(R Z4948 u56 56),Z1138,Z1138⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5481 u22 22),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2855,Z6682,Z2855,Z2855⟩⟩,⟨⟨Z508,Z3811,Z7545,Z508⟩,⟨(R u27 Z1377 27),(R Z5099 u22 22),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2350 u38 38),(R Z5703 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6851,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z692 u16 16),Z4170,Z7814,(R Z692 u16 16)⟩,⟨Z1532,Z5190,Z1532,Z1532⟩,⟨(R u121 Z2529 121),(R Z6030 u71 71),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3208,Z7001,Z3208,Z3208⟩⟩,⟨⟨(R Z904 u22 22),Z4506,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1788,Z5346,Z1788,Z1788⟩,⟨Z2685,Z6390,Z2685,Z2685⟩,⟨Z3357,(R Z7124 u71 71),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3436,(R (R (R Z7155 u44 44) u71 71) u108 108),(R u65 Z21 65)⟩,⟨Z935,Z4667,Z935,Z935⟩,⟨(R u98 Z1847 98),Z5372,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u101 Z2732 101),Z6588,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z287 72),Z3649,Z7344,(R u72 Z287 72)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),Z5019,(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨Z2150,(R Z5528 u56 56),Z2150,Z2150⟩,⟨(R u57 Z2923 57),(R Z6739 u71 71),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z565,Z3863,(R (R Z7715 u44 44) u108 108),Z565⟩,⟨(R u27 Z1399 27),Z5125,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2401,(R Z5839 u56 56),Z2401,Z2401⟩,⟨(R u57 Z3112 57),Z6871,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z715,Z4259,Z7839,Z715⟩,⟨(R u27 Z1559 27),Z5248,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u98 Z2584 98),(R Z6114 u71 71),(R u98 Z2584 98),(R u98 Z2584 98)⟩,⟨Z3267,(R (R Z7021 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,Z7177,(R u65 Z63 65)⟩,⟨Z985,Z4905,Z985,Z985⟩,⟨(R u101 Z1896 101),(R Z5413 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2788,Z6618,Z2788,Z2788⟩⟩,⟨⟨(R u1 Z411 1),Z3716,(R (R Z7377 u44 44) u108 108),(R u1 Z411 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5061,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2219 u108 108),Z5589,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2941 121),Z6763,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,Z3931,(R (R Z7780 u44 44) u108 108),Z619⟩,⟨(R u21 Z1461 21),Z5149,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2431,(R Z5869 u56 56),Z2431,Z2431⟩,⟨Z3167,(R Z6897 u71 71),Z3167,Z3167⟩⟩,⟨⟨(R Z776 u71 71),(R Z4330 u22 22),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1598 91),Z5298,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,(R Z6166 u71 71),Z2630,Z2630⟩,⟨Z3297,(R Z7047 u71 71),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3548,(R (R Z7241 u44 44) u108 108),(R u1 Z101 1)⟩,⟨(R Z1036 u88 88),Z4925,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 Z1974 37),(R Z5441 u22 22),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2834,(R (R Z6644 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z480,Z3762,(R (R Z7532 u44 44) u108 108),Z480⟩,⟨Z1350,Z5082,Z1350,Z1350⟩,⟨(R u101 Z2317 101),Z5656,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2973 121),Z6800,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z670,Z4123,(R (R Z7800 u44 44) u108 108),Z670⟩,⟨Z1510,Z5175,Z1510,Z1510⟩,⟨(R u80 Z2470 80),(R (R Z6001 u44 44) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3196,Z6926,Z3196,Z3196⟩⟩,⟨⟨Z830,Z4398,Z830,Z830⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5329,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2667,Z6278,Z2667,Z2667⟩,⟨Z3317,(R Z7067 u71 71),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3591,Z7271,(R u72 Z174 72)⟩,⟨(R (R Z1142 u85 85) u88 88),Z4979,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨Z2054,(R Z5491 u22 22),Z2054,Z2054⟩,⟨Z2886,Z6702,Z2886,Z2886⟩⟩,⟨⟨Z512,Z3818,(R (R Z7549 u44 44) u108 108),Z512⟩,⟨(R u91 Z1381 91),Z5103,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2356,Z5735,Z2356,Z2356⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6855,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4186,(R (R Z7818 u44 44) u108 108),(R u80 Z698 80)⟩,⟨Z1538,Z5196,Z1538,Z1538⟩,⟨Z2554,Z6058,Z2554,Z2554⟩,⟨Z3233,Z7005,Z3233,Z3233⟩⟩,⟨⟨(R Z909 u22 22),(R Z4538 u56 56),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1801,Z5350,Z1801,Z1801⟩,⟨Z2689,(R (R Z6507 u44 44) u108 108),Z2689,Z2689⟩,⟨Z3375,(R Z7139 u71 71),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3384,(R Z7144 u71 71),(R u1 Z6 1)⟩,⟨Z920,(R Z4574 u56 56),Z920,Z920⟩,⟨(R Z1815 u97 97),Z5357,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2695,Z6526,Z2695,Z2695⟩⟩,⟨⟨(R u72 Z185 72),Z3602,(R (R Z7276 u44 44) u108 108),(R u72 Z185 72)⟩,⟨Z1148,Z4989,Z1148,Z1148⟩,⟨(R u57 Z2067 57),(R Z5506 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2893,Z6715,Z2893,Z2893⟩⟩,⟨⟨(R u27 Z531 27),Z3825,Z7558,(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),(R Z5111 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2374,(R Z5748 u56 56),Z2374,Z2374⟩,⟨Z3074,Z6860,Z3074,Z3074⟩⟩,⟨⟨Z703,Z4206,(R (R Z7823 u44 44) u108 108),Z703⟩,⟨Z1544,Z5206,Z1544,Z1544⟩,⟨(R u98 Z2570 98),(R (R Z6074 u44 44) u108 108),(R u98 Z2570 98),(R u98 Z2570 98)⟩,⟨Z3246,Z7010,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3445,(R Z7161 u71 71),(R u65 Z28 65)⟩,⟨(R u27 Z954 27),Z4686,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u98 Z1856 98),Z5398,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2753,(R (R Z6601 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3663,Z7362,(R (R Z322 u5 5) u8 8)⟩,⟨(R (R Z1200 u71 71) u85 85),Z5039,(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u98 Z2163 98),(R Z5547 u56 56),(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2930 121),(R Z6744 u71 71),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3874,(R (R Z7769 u44 44) u108 108),(R (R Z590 u16 16) u44 44)⟩,⟨(R u91 Z1421 91),Z5132,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2411,(R Z5848 u56 56),Z2411,Z2411⟩,⟨(R u121 Z3136 121),Z6877,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z735,Z4286,Z735,Z735⟩,⟨(R u27 Z1570 27),Z5256,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2594,(R Z6138 u71 71),Z2594,Z2594⟩,⟨Z3276,Z7026,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3495,Z7184,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u24 Z1002 24),Z4911,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),(R Z5419 u22 22),(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨(R Z2800 u102 102),(R (R Z6629 u44 44) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z443 65),Z3742,(R (R Z7382 u44 44) u108 108),(R u65 Z443 65)⟩,⟨Z1307,Z5068,Z1307,Z1307⟩,⟨(R u37 Z2285 37),Z5595,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,(R (R Z6772 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z630,Z4058,Z7786,Z630⟩,⟨(R Z1494 u85 85),Z5155,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2437,(R Z5958 u71 71),Z2437,Z2437⟩,⟨Z3176,Z6908,Z3176,Z3176⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4354 u22 22) u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u24 Z1621 24),Z5310,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2644,Z6202,Z2644,Z2644⟩,⟨Z3304,(R Z7052 u71 71),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,Z7259,(R u65 Z130 65)⟩,⟨(R u21 Z1053 21),Z4932,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1996 101),(R Z5457 u22 22),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2841,(R (R Z6649 u44 44) u108 108),Z2841,Z2841⟩⟩,⟨⟨Z495,Z3784,Z7538,Z495⟩,⟨Z1356,(R Z5089 u22 22),Z1356,Z1356⟩,⟨Z2332,Z5688,Z2332,Z2332⟩,⟨(R u121 Z2978 121),Z6830,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z679,Z4138,Z7805,Z679⟩,⟨(R Z1521 u22 22),Z5180,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u80 Z2481 80),Z6014,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3201,Z6950,Z3201,Z3201⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4442,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z5336 u56 56),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2675,Z6372,Z2675,Z2675⟩,⟨Z3326,(R Z7089 u71 71),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3390,(R Z7148 u71 71),(R u1 Z11 1)⟩,⟨Z926,Z4622,Z926,Z926⟩,⟨Z1825,Z5361,Z1825,Z1825⟩,⟨Z2699,Z6572,Z2699,Z2699⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3615,Z7282,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4995,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u121 Z2102 121),Z5514,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2902,Z6725,Z2902,Z2902⟩⟩,⟨⟨(R u91 Z548 91),Z3839,Z7699,(R u91 Z548 91)⟩,⟨(R u91 Z1391 91),Z5117,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2380 u102 102),(R Z5770 u56 56),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R Z3099 u108 108),(R (R Z6864 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z708 80),Z4230,(R (R Z7827 u44 44) u108 108),(R u80 Z708 80)⟩,⟨Z1548,Z5227,Z1548,Z1548⟩,⟨(R u98 Z2577 98),Z6080,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3258,Z7014,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R Z7165 u71 71),Z35⟩,⟨(R u91 Z970 91),(R Z4710 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),Z5402,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6605,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3689,Z7367,(R u80 (R u72 Z390 72) 80)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5045,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2193 u44 44),(R Z5568 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2934 121),Z6750,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u80 Z596 80),Z3880,Z7773,(R u80 Z596 80)⟩,⟨(R u91 Z1425 91),Z5136,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,Z5852,Z2418,Z2418⟩,⟨(R u121 Z3143 121),Z6882,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z747 u16 16),Z4303,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1584 91),Z5285,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2618,(R (R (R Z6143 u44 44) u71 71) u108 108),Z2618,Z2618⟩,⟨(R Z3286 u56 56),Z7034,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨Z88,Z3519,Z7204,Z88⟩,⟨Z1018,Z4916,Z1018,Z1018⟩,⟨(R u37 Z1961 37),(R (R Z5427 u22 22) u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2805 u102 102),(R (R Z6633 u44 44) u108 108),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z459,Z3749,Z7389,Z459⟩,⟨Z1329,(R Z5073 u22 22),Z1329,Z1329⟩,⟨(R u37 Z2296 37),Z5630,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2950 57),Z6776,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4078,Z7790,(R Z642 u5 5)⟩,⟨(R Z1499 u85 85),Z5167,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5974,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3183,Z6913,Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4366 u22 22),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u80 Z1642 80),(R Z5316 u22 22),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2650,Z6250,Z2650,Z2650⟩,⟨Z3310,(R Z7060 u71 71),Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z161,Z3572,Z7264,Z161⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4940,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2016,(R (R Z5469 u22 22) u56 56),Z2016,Z2016⟩,⟨Z2850,Z6664,Z2850,Z2850⟩⟩,⟨⟨Z504,Z3792,Z7542,Z504⟩,⟨(R u27 Z1365 27),(R Z5093 u22 22),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2342,Z5695,Z2342,Z2342⟩,⟨(R u121 Z2982 121),Z6848,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z689,Z4154,Z7809,Z689⟩,⟨Z1527,(R Z5187 u56 56),Z1527,Z1527⟩,⟨(R u121 Z2519 121),Z6022,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3205,Z6983,Z3205,Z3205⟩⟩,⟨⟨(R Z878 u85 85),Z4490,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1773,Z5340,Z1773,Z1773⟩,⟨Z2680,Z6378,Z2680,Z2680⟩,⟨Z3351,(R Z7119 u71 71),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3432,(R (R (R Z7152 u44 44) u71 71) u108 108),(R (R u1 Z18 1) u5 5)⟩,⟨Z932,(R Z4659 u56 56),Z932,Z932⟩,⟨(R Z1841 u34 34),(R Z5369 u56 56),(R Z1841 u34 34),(R Z1841 u34 34)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z6579,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3620,(R (R Z7313 u44 44) u108 108),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u21 Z1161 21),Z5000,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2117,Z5525,Z2117,Z2117⟩,⟨(R Z2910 u88 88),(R Z6732 u71 71),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u91 Z557 91),Z3860,(R (R Z7712 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),Z5122,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,(R Z5785 u56 56),Z2389,Z2389⟩,⟨(R Z3103 u108 108),(R (R Z6868 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z712 80),Z4250,(R (R Z7831 u44 44) u108 108),(R u80 Z712 80)⟩,⟨Z1552,Z5242,Z1552,Z1552⟩,⟨(R u98 Z2581 98),Z6094,(R u98 Z2581 98),(R u98 Z2581 98)⟩,⟨Z3263,(R (R Z7018 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,(R Z7170 u71 71),(R u1 Z40 1)⟩,⟨(R u91 Z979 91),Z4726,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),(R Z5408 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2783,Z6610,Z2783,Z2783⟩⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u88 88),Z3694,Z7374,(R (R u72 (R Z402 u71 71) 72) u88 88)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5057,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2211,Z5578,Z2211,Z2211⟩,⟨(R u121 Z2938 121),Z6758,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u80 Z608 80),Z3892,(R (R Z7777 u44 44) u108 108),(R u80 Z608 80)⟩,⟨(R u91 Z1430 91),Z5146,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2427,Z5860,Z2427,Z2427⟩,⟨Z3155,(R (R (R Z6894 u44 44) u71 71) u108 108),Z3155,Z3155⟩⟩,⟨⟨(R u80 Z754 80),(R Z4318 u22 22),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R u91 Z1592 91),Z5293,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2623,(R Z6158 u71 71),Z2623,Z2623⟩,⟨Z3293,(R Z7044 u71 71),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,Z7210,(R u1 Z92 1)⟩,⟨Z1030,Z4921,Z1030,Z1030⟩,⟨(R u37 Z1971 37),(R Z5431 u22 22),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2830 u56 56),(R (R Z6637 u44 44) u108 108),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z473,Z3757,(R (R Z7515 u44 44) u108 108),Z473⟩,⟨Z1344,Z5077,Z1344,Z1344⟩,⟨(R u101 Z2311 101),Z5644,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2954 57),Z6797,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z666,Z4114,(R (R Z7797 u44 44) u108 108),Z666⟩,⟨Z1504,Z5172,Z1504,Z1504⟩,⟨Z2464,Z5998,Z2464,Z2464⟩,⟨Z3193,Z6923,Z3193,Z3193⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),Z4382,(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R Z1654 u88 88),(R Z5326 u22 22),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2657,(R (R Z6266 u44 44) u108 108),Z2657,Z2657⟩,⟨Z3314,(R Z7064 u71 71),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3578,Z7268,(R Z166 u8 8)⟩,⟨Z1139,Z4949,Z1139,Z1139⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5487 u22 22),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2856,Z6690,Z2856,Z2856⟩⟩,⟨⟨Z509,Z3814,(R (R Z7546 u44 44) u108 108),Z509⟩,⟨(R u91 Z1378 91),(R Z5100 u22 22),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2351 u38 38),Z5705,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6852,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4174 u56 56),Z7815,(R Z694 u16 16)⟩,⟨Z1533,Z5191,Z1533,Z1533⟩,⟨(R u121 Z2532 121),Z6034,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3209,(R (R Z7002 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z905 u22 22),Z4514,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1791,Z5347,Z1791,Z1791⟩,⟨Z2686,Z6394,Z2686,Z2686⟩,⟨Z3359,(R Z7126 u71 71),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R (R (R Z7156 u44 44) u71 71) u108 108),(R u65 Z22 65)⟩,⟨Z936,Z4670,Z936,Z936⟩,⟨(R u98 Z1848 98),Z5375,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u101 Z2734 101),Z6590,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z298 u102 102),Z3651,(R (R Z7346 u44 44) u108 108),(R Z298 u102 102)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5029,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u98 Z2152 98),Z5529,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2924 57),(R Z6740 u71 71),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z579,Z3864,(R (R Z7716 u44 44) u108 108),Z579⟩,⟨(R u27 Z1400 27),Z5127,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2403,Z5840,Z2403,Z2403⟩,⟨(R u57 Z3117 57),Z6872,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z716,Z4263,Z7840,Z716⟩,⟨(R u27 Z1560 27),Z5251,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R Z6126 u71 71),Z2585,Z2585⟩,⟨Z3268,Z7022,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3488,Z7179,(R u65 Z64 65)⟩,⟨Z989,(R Z4906 u22 22),Z989,Z989⟩,⟨(R u101 Z1897 101),Z5415,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2790,Z6620,Z2790,Z2790⟩⟩,⟨⟨(R u1 Z417 1),Z3718,(R (R Z7378 u44 44) u108 108),(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5063,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2220 u108 108),Z5591,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2942 121),Z6765,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z621,Z4050,(R (R Z7781 u44 44) u108 108),Z621⟩,⟨(R u21 Z1467 21),Z5150,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2432,(R Z5870 u56 56),Z2432,Z2432⟩,⟨Z3172,(R Z6898 u71 71),Z3172,Z3172⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4334 u22 22),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1603,Z5300,Z1603,Z1603⟩,⟨Z2632,Z6170,Z2632,Z2632⟩,⟨Z3298,(R Z7048 u71 71),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3550,Z7242,(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),Z4927,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z1985 101),(R Z5443 u22 22),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2837,(R (R Z6645 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z481,Z3763,Z7533,Z481⟩,⟨Z1351,Z5083,Z1351,Z1351⟩,⟨(R u101 Z2320 101),(R Z5659 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2974 121),Z6801,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z671,Z4126,(R (R Z7801 u44 44) u108 108),Z671⟩,⟨Z1512,Z5176,Z1512,Z1512⟩,⟨(R u80 Z2471 80),(R (R Z6002 u44 44) u108 108),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3197,Z6927,Z3197,Z3197⟩⟩,⟨⟨(R u1 Z833 1),(R Z4406 u56 56),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u98 Z1752 98),Z5330,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R Z2669 u56 56),Z6358,(R Z2669 u56 56),(R Z2669 u56 56)⟩,⟨Z3318,(R Z7084 u71 71),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z175,Z3593,(R (R Z7272 u44 44) u108 108),Z175⟩,⟨(R (R Z1143 u85 85) u88 88),Z4983,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u72 Z2055 72),(R Z5492 u22 22),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨Z2887,Z6704,Z2887,Z2887⟩⟩,⟨⟨(R u27 Z518 27),Z3820,(R (R Z7550 u44 44) u108 108),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),Z5105,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2361,Z5736,Z2361,Z2361⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z6856 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4190,(R (R Z7819 u44 44) u108 108),(R u80 Z699 80)⟩,⟨Z1539,Z5201,Z1539,Z1539⟩,⟨(R Z2562 u34 34),Z6065,(R Z2562 u34 34),(R Z2562 u34 34)⟩,⟨Z3234,Z7006,Z3234,Z3234⟩⟩,⟨⟨Z910,Z4542,Z910,Z910⟩,⟨Z1811,Z5351,Z1811,Z1811⟩,⟨Z2690,(R (R Z6508 u44 44) u108 108),Z2690,Z2690⟩,⟨Z3376,(R Z7140 u71 71),Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3385,(R (R (R Z7145 u44 44) u71 71) u108 108),(R u1 Z7 1)⟩,⟨Z921,Z4594,Z921,Z921⟩,⟨(R Z1817 u97 97),Z5358,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨Z2696,Z6569,Z2696,Z2696⟩⟩,⟨⟨(R u72 Z186 72),Z3603,(R (R Z7277 u44 44) u108 108),(R u72 Z186 72)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4992,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u121 Z2093 121),(R Z5507 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2896,Z6717,Z2896,Z2896⟩⟩,⟨⟨(R u91 Z541 91),Z3830,Z7564,(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z5113,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2376 u102 102),(R Z5749 u56 56),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3075 u44 44),Z6861,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z704,Z4210,(R (R Z7824 u44 44) u108 108),Z704⟩,⟨Z1545,(R Z5214 u22 22),Z1545,Z1545⟩,⟨Z2571,(R (R Z6075 u44 44) u108 108),Z2571,Z2571⟩,⟨Z3247,Z7011,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3446,(R Z7162 u71 71),(R u65 Z29 65)⟩,⟨(R u27 Z956 27),Z4690,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R u98 Z1857 98),(R Z5399 u56 56),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6602 u44 44) u108 108),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3666,(R (R Z7363 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1206 24),Z5040,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2166 u108 108),Z5548,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2931 121),(R Z6745 u71 71),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3875,Z7770,(R (R Z591 u16 16) u44 44)⟩,⟨(R u91 Z1422 91),Z5133,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,(R Z5849 u56 56),Z2412,Z2412⟩,⟨(R u121 Z3137 121),Z6878,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z738,Z4290,Z738,Z738⟩,⟨(R u27 Z1571 27),Z5270,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2600,(R Z6140 u71 71),Z2600,Z2600⟩,⟨Z3277,Z7029,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3496,Z7185,(R u65 Z69 65)⟩,⟨Z1005,Z4913,Z1005,Z1005⟩,⟨Z1958,(R Z5421 u22 22),Z1958,Z1958⟩,⟨(R Z2802 u102 102),(R (R Z6630 u44 44) u108 108),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u65 Z447 65),Z3743,Z7383,(R u65 Z447 65)⟩,⟨Z1321,Z5070,Z1321,Z1321⟩,⟨(R u37 Z2290 37),Z5596,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2947 57),Z6773,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z634,(R Z4062 u22 22),Z7787,Z634⟩,⟨(R Z1495 u85 85),Z5158,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2438,(R Z5960 u71 71),Z2438,Z2438⟩,⟨Z3178,Z6909,Z3178,Z3178⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4358 u22 22),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u24 Z1624 24),(R Z5313 u22 22),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2646,(R (R Z6206 u44 44) u108 108),Z2646,Z2646⟩,⟨Z3305,(R Z7054 u71 71),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3568,Z7261,(R Z139 u71 71)⟩,⟨(R u21 Z1055 21),Z4934,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u101 Z1998 101),(R Z5461 u22 22),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2842,(R (R Z6651 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨Z497,Z3786,(R (R Z7539 u44 44) u108 108),Z497⟩,⟨Z1357,(R Z5090 u22 22),Z1357,Z1357⟩,⟨Z2333,Z5690,Z2333,Z2333⟩,⟨(R u121 Z2979 121),(R (R Z6832 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z680,Z4142,Z7806,Z680⟩,⟨(R Z1522 u22 22),Z5181,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2482 u108 108),Z6016,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3202,Z6951,Z3202,Z3202⟩⟩,⟨⟨(R u65 Z859 65),Z4446,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5337,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2677,(R (R Z6373 u44 44) u108 108),Z2677,Z2677⟩,⟨Z3337,(R Z7090 u71 71),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R Z7149 u71 71),(R u1 Z15 1)⟩,⟨Z927,Z4646,Z927,Z927⟩,⟨Z1828,Z5362,Z1828,Z1828⟩,⟨Z2700,(R (R Z6574 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨Z247,Z3616,Z7287,Z247⟩,⟨(R u24 Z1154 24),Z4996,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u121 Z2106 121),Z5516,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2907 u88 88),Z6726,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u91 Z550 91),Z3854,Z7701,(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),Z5119,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2381 u102 102),(R Z5779 u56 56),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3100,(R (R Z6865 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨(R u80 Z709 80),(R Z4238 u56 56),(R (R Z7828 u44 44) u108 108),(R u80 Z709 80)⟩,⟨Z1549,Z5235,Z1549,Z1549⟩,⟨Z2578,Z6085,Z2578,Z2578⟩,⟨Z3259,Z7015,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R Z7167 u71 71),(R u1 Z36 1)⟩,⟨(R u91 Z971 91),(R Z4714 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),Z5403,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6606,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z392 72),Z3690,Z7369,(R u72 Z392 72)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),Z5048,(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2195 u44 44),Z5569,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2935 121),Z6755,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u80 Z602 80),Z3881,Z7774,(R u80 Z602 80)⟩,⟨(R u91 Z1427 91),Z5137,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,(R Z5853 u56 56),Z2420,Z2420⟩,⟨(R u121 Z3144 121),(R Z6885 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z749 u16 16),Z4306,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1586 91),Z5289,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2619,(R (R (R Z6144 u44 44) u71 71) u108 108),Z2619,Z2619⟩,⟨(R Z3288 u56 56),(R Z7037 u71 71),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,Z7206,(R u1 Z89 1)⟩,⟨Z1019,(R Z4917 u56 56),Z1019,Z1019⟩,⟨(R u37 Z1962 37),(R Z5428 u22 22),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2806,(R (R Z6634 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨Z462,Z3750,Z7392,Z462⟩,⟨Z1330,Z5074,Z1330,Z1330⟩,⟨(R u101 Z2304 101),Z5633,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2951 57),Z6777,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4094,Z7793,(R Z643 u5 5)⟩,⟨Z1500,(R Z5168 u56 56),Z1500,Z1500⟩,⟨(R (R Z2458 u16 16) u44 44),Z5986,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3187,Z6914,Z3187,Z3187⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4370,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u80 Z1644 80),(R Z5320 u22 22),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2651,Z6251,Z2651,Z2651⟩,⟨Z3311,(R (R (R Z7061 u44 44) u71 71) u108 108),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3574,(R (R Z7265 u44 44) u108 108),(R Z162 u8 8)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z4945,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5474 u22 22),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2853,Z6666,Z2853,Z2853⟩⟩,⟨⟨Z506,Z3799,Z7543,Z506⟩,⟨(R u27 Z1372 27),(R Z5095 u22 22),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2345,Z5699,Z2345,Z2345⟩,⟨Z2998,(R (R Z6849 u44 44) u108 108),Z2998,Z2998⟩⟩,⟨⟨Z690,Z4162,Z7810,Z690⟩,⟨Z1528,(R Z5188 u56 56),Z1528,Z1528⟩,⟨(R u121 Z2523 121),Z6024,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3206,(R (R Z6985 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z883,(R Z4498 u56 56),Z883,Z883⟩,⟨Z1785,Z5341,Z1785,Z1785⟩,⟨Z2681,Z6380,Z2681,Z2681⟩,⟨Z3352,(R (R (R Z7121 u44 44) u71 71) u108 108),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3433,(R (R (R Z7153 u44 44) u71 71) u108 108),(R u65 Z19 65)⟩,⟨Z933,Z4662,Z933,Z933⟩,⟨(R (R Z1842 u34 34) u44 44),Z5370,(R (R Z1842 u34 34) u44 44),(R (R Z1842 u34 34) u44 44)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6580,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3642,Z7314,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u21 Z1162 21),Z5013,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2140 u44 44),Z5526,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2911 u88 88),(R Z6734 u71 71),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u91 Z558 91),Z3861,(R (R Z7713 u44 44) u108 108),(R u91 Z558 91)⟩,⟨(R u27 Z1397 27),(R Z5123 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2392,Z5829,Z2392,Z2392⟩,⟨Z3105,Z6869,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z713 80),(R Z4254 u22 22),(R (R Z7832 u44 44) u108 108),(R u80 Z713 80)⟩,⟨(R u27 Z1554 27),Z5244,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2582,Z6098,Z2582,Z2582⟩,⟨Z3264,(R (R Z7019 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,(R Z7172 u71 71),(R u1 Z41 1)⟩,⟨(R u91 Z980 91),Z4730,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5409,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2784,Z6614,Z2784,Z2784⟩⟩,⟨⟨Z406,Z3696,Z7375,Z406⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5059,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2214,Z5579,Z2214,Z2214⟩,⟨(R u121 Z2939 121),Z6761,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z615 u108 108),Z3903,(R (R Z7778 u44 44) u108 108),(R Z615 u108 108)⟩,⟨Z1447,Z5147,Z1447,Z1447⟩,⟨Z2429,(R Z5863 u56 56),Z2429,Z2429⟩,⟨Z3158,(R Z6895 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z757 80),(R Z4322 u22 22),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u91 Z1596 91),Z5295,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2626,(R Z6159 u71 71),Z2626,Z2626⟩,⟨Z3294,(R Z7045 u71 71),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,Z7212,(R u1 Z99 1)⟩,⟨Z1031,Z4923,Z1031,Z1031⟩,⟨(R u37 Z1972 37),(R Z5432 u22 22),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2831 u56 56),(R (R Z6642 u44 44) u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z475,Z3758,Z7516,Z475⟩,⟨Z1345,Z5078,Z1345,Z1345⟩,⟨(R u101 Z2313 101),(R Z5648 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2955 57),Z6798,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z668,Z4118,(R (R Z7798 u44 44) u108 108),Z668⟩,⟨Z1506,Z5173,Z1506,Z1506⟩,⟨(R u80 Z2465 80),Z5999,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3194,Z6924,Z3194,Z3194⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4390,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5327,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2661,(R (R Z6267 u44 44) u108 108),Z2661,Z2661⟩,⟨Z3315,(R Z7065 u71 71),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3579,Z7269,(R Z167 u8 8)⟩,⟨Z1140,Z4967,Z1140,Z1140⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5488 u22 22),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2857,Z6694,Z2857,Z2857⟩⟩,⟨⟨Z510,Z3816,(R (R Z7547 u44 44) u108 108),Z510⟩,⟨(R u91 Z1379 91),(R Z5101 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2353 u38 38),(R Z5713 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6853,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z695 u16 16),Z4178,Z7816,(R Z695 u16 16)⟩,⟨Z1535,Z5192,Z1535,Z1535⟩,⟨(R Z2537 u97 97),Z6038,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3210,Z7003,Z3210,Z3210⟩⟩,⟨⟨(R Z906 u22 22),Z4526,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1799,(R Z5348 u56 56),Z1799,Z1799⟩,⟨Z2687,Z6498,Z2687,Z2687⟩,⟨Z3372,(R Z7137 u71 71),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3439,(R (R (R Z7157 u44 44) u71 71) u108 108),(R u65 Z24 65)⟩,⟨(R u27 Z941 27),Z4674,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1850,(R Z5378 u56 56),Z1850,Z1850⟩,⟨(R u101 Z2738 101),Z6592,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z317,Z3658,Z7347,Z317⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),Z5034,(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨(R u98 Z2160 98),Z5539,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u57 Z2925 57),(R (R (R Z6741 u44 44) u71 71) u108 108),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z586 u16 16),Z3866,(R (R Z7717 u44 44) u108 108),(R Z586 u16 16)⟩,⟨(R u27 Z1401 27),Z5128,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2404,Z5841,Z2404,Z2404⟩,⟨(R u57 Z3118 57),Z6873,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z717,Z4270,Z717,Z717⟩,⟨(R u27 Z1564 27),Z5252,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u98 Z2586 98),(R Z6128 u71 71),(R u98 Z2586 98),(R u98 Z2586 98)⟩,⟨Z3270,Z7023,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3489,Z7180,(R u98 (R u65 Z65 65) 98)⟩,⟨(R u24 Z995 24),Z4907,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1901 101),Z5416,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2792,Z6622,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z434 65),Z3719,(R (R Z7379 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5065,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2221 u108 108),Z5592,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2943 121),Z6768,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z622,Z4051,Z7783,Z622⟩,⟨Z1470,Z5152,Z1470,Z1470⟩,⟨Z2433,(R Z5871 u56 56),Z2433,Z2433⟩,⟨Z3173,(R Z6900 u71 71),Z3173,Z3173⟩⟩,⟨⟨(R u80 Z806 80),(R Z4338 u22 22),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1606,Z5304,Z1606,Z1606⟩,⟨Z2639,Z6171,Z2639,Z2639⟩,⟨Z3299,(R Z7049 u71 71),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3551,Z7245,(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z4929,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u101 Z1986 101),(R Z5447 u22 22),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2838,(R (R Z6646 u44 44) u108 108),Z2838,Z2838⟩⟩,⟨⟨Z483,Z3764,Z7534,Z483⟩,⟨Z1353,(R Z5084 u56 56),Z1353,Z1353⟩,⟨(R u101 Z2322 101),Z5669,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2975 121),Z6803,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z676,(R Z4130 u22 22),(R (R Z7802 u44 44) u108 108),Z676⟩,⟨Z1513,Z5177,Z1513,Z1513⟩,⟨Z2475,(R (R Z6003 u44 44) u108 108),Z2475,Z2475⟩,⟨Z3198,Z6928,Z3198,Z3198⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4410,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u98 Z1753 98),Z5333,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2670 u56 56),Z6366,(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3319,(R Z7086 u71 71),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3595,(R (R Z7273 u44 44) u108 108),(R u72 Z180 72)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4984,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u72 Z2056 72),(R Z5493 u22 22),(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨Z2888,Z6706,Z2888,Z2888⟩⟩,⟨⟨(R u27 Z520 27),Z3821,(R (R Z7551 u44 44) u108 108),(R u27 Z520 27)⟩,⟨(R u91 Z1383 91),Z5107,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2362,Z5737,Z2362,Z2362⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6857,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z4194 u22 22),(R (R Z7820 u44 44) u108 108),(R u80 Z700 80)⟩,⟨Z1540,Z5202,Z1540,Z1540⟩,⟨Z2563,Z6066,Z2563,Z2563⟩,⟨Z3237,Z7007,Z3237,Z3237⟩⟩,⟨⟨Z911,Z4546,Z911,Z911⟩,⟨(R Z1812 u97 97),Z5352,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2691,Z6510,Z2691,Z2691⟩,⟨Z3378,(R Z7141 u71 71),Z3378,Z3378⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35326 ok35326)
