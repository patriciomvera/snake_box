import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s37235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211569) (lf 7231970438291049119770) (lf 57349)) (node (lf 1044936279962468516) (lf 1117018061242564708) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 745551) (lf 8265096203806836424750) (lf 745551) (lf 745551)) (node (lf 7315742763) (lf 846751500763217928) (lf 7315742763) (lf 7315742763))) (node (node (lf 13490004103) (lf 3211631) (lf 1071984262045827104) (lf 13490004103)) (node (lf 434227) (lf 7896044216647034552344) (lf 434227) (lf 434227)) (node (lf 5839052823) (lf 98415417753608) (lf 5839052823) (lf 5839052823)) (node (lf 2023635) (lf 1071933684510359564) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 1026927927893983260) (lf 8707854102468317904964) (lf 1269787)) (node (lf 1126003273486450842) (lf 7084387479601361141788) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 53332690001951) (lf 15838576691) (lf 53332690001951) (lf 53332690001951)) (node (lf 9372081034554964132026) (lf 140747018862606) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 53330676293657) (lf 963877534721294388) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819325087) (lf 7896161319033439420456) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425509) (lf 1153057307581481030) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889394241) (lf 108862657576996) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 1204359) (lf 3408193) (lf 8560289133987883630618) (lf 1204359)) (node (lf 33538124898341) (lf 6420169582758764707864) (lf 33538124898341) (lf 33538124898341)) (node (lf 7449731143) (lf 1135017070146060352) (lf 7449731143) (lf 7449731143)) (node (lf 68726792429613) (lf 8781541966586139164680) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1206980094170578948) (lf 3219847) (lf 8781532974780047196196) (lf 1206980094170578948)) (node (lf 1098981675319574692) (lf 7896161310237346398232) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120868889) (lf 1062947927477813256) (lf 8120868889) (lf 8120868889)) (node (lf 8389566517) (lf 1062926485121482764) (lf 8389566517) (lf 8389566517))) (node (node (lf 1286173) (lf 1116979578335592478) (lf 9445723866517553774662) (lf 1286173)) (node (lf 35738221912093) (lf 8265105201110486532124) (lf 35738221912093) (lf 35738221912093)) (node (lf 122610245099679) (lf 16576233504) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719085) (lf 846754799298101262) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 55528894341157) (lf 963877535526600768) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922748) (lf 7084333445201925619756) (lf 140750441922748) (lf 140750441922748)) (node (lf 8707908163813707907236) (lf 8190984947447971807240) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 1157564759124410560) (lf 107764756545596) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 4630814725) (lf 3244363) (lf 122052099260448) (lf 4630814725)) (node (lf 130303739076749) (lf 6420223625954293252120) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843407) (lf 1008923977697722454) (lf 1843407) (lf 1843407)) (node (lf 110621361574202983892762670) (lf 9445372553860781031436) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 13892837519) (lf 878297595049787416) (lf 990899676335603754) (lf 13892837519)) (node (lf 2023575) (lf 6420178592157042720796) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 1153057303689166860) (lf 16846151899) (lf 16846151899)) (node (lf 1040503) (lf 8191246158425383026700) (lf 1040503) (lf 1040503))) (node (node (lf 120956816408716) (lf 1135014319756378152) (lf 9445777921807710224476) (lf 120956816408716)) (node (lf 139100906021045) (lf 7895981169550786134046) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838173) (lf 1112496871106445348) (lf 8657838173) (lf 8657838173)) (node (lf 2089087) (lf 8560280120191559106574) (lf 2089087) (lf 2089087))) (node (node (lf 125905692565637) (lf 125357748936804) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377215173) (lf 9297996777246626889772) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394278) (lf 107761266884616) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326217) (lf 122059079008326) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208302727) (lf 3244383) (lf 1153029265336860704) (lf 11208302727)) (node (lf 130854635823270) (lf 7895981166252251250712) (lf 130854635823270) (lf 130854635823270)) (node (lf 51132995625029) (lf 9150593983432754987092) (lf 51132995625029) (lf 51132995625029)) (node (lf 8657936489) (lf 7231817308207136849932) (lf 8657936489) (lf 8657936489))) (node (node (lf 14429659287) (lf 711654512359882780) (lf 1153052355081388074) (lf 14429659287)) (node (lf 12953526425) (lf 9150341751067296202780) (lf 12953526425) (lf 12953526425)) (node (lf 139103322218715) (lf 16577232932) (lf 139103322218715) (lf 139103322218715)) (node (lf 1121531563521933496) (lf 9445777877827245113356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122606218043535) (lf 1144021519279570988) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697948) (lf 9371720700947792756776) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15772475619) (lf 1071960072789655603) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 129752707727386) (lf 2105473) (lf 2105473))) (node (node (lf 11745419399) (lf 1135023667417153620) (lf 11745419399) (lf 11745419399)) (node (lf 8486466157489772093634) (lf 9150539918246993887276) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915945) (lf 738665108095631368) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440927) (lf 140753058660456) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 155655) (lf 3391797) (lf 9445579727140221845530) (lf 155655)) (node (lf 1044936279962452104) (lf 1144039659006836836) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1695939) (lf 9298276001523035996206) (lf 1695939) (lf 1695939)) (node (lf 8255266859) (lf 1152996279987814408) (lf 8255266859) (lf 8255266859))) (node (node (lf 13490135177) (lf 3359091) (lf 1153052355081388064) (lf 13490135177)) (node (lf 1482931) (lf 7822284261949826400280) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951382) (lf 74770213584904) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056371) (lf 7305649320498383061004) (lf 2056371) (lf 2056371))) (node (node (lf 85231410240267290920763402) (lf 1135014318951071772) (lf 8707863109667572662340) (lf 85231410240267290920763402)) (node (lf 35738222026797) (lf 900825489059872796) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664186958) (lf 15973376110) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 68726792364093) (lf 78068144406542) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625756967207516225560) (lf 1116999922052169780) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17114325151) (lf 9150548923247225389096) (lf 17114325151) (lf 17114325151)) (node (lf 134706081112293) (lf 1153049059969204328) (lf 134706081112293) (lf 134706081112293)) (node (lf 8657838145) (lf 129753378816036) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335435) (lf 3195205) (lf 90162772344864) (lf 1335435)) (node (lf 59927477723179) (lf 7822122132363240767512) (lf 59927477723179) (lf 59927477723179)) (node (lf 7449731087) (lf 9298113881832055013440) (lf 7449731087) (lf 7449731087)) (node (lf 139104127639725) (lf 8781641045777941495816) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10537246853) (lf 3441021) (lf 8191345250811324891172) (lf 10537246853)) (node (lf 1564857) (lf 8265105198911463276568) (lf 1564857) (lf 1564857)) (node (lf 1549304248956272664) (lf 16577036300) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980582645) (lf 7305757406889440149516) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537051025421) (lf 878297596123529256) (lf 8707908146763358076998) (lf 33537051025421)) (node (lf 68723570810925) (lf 9371954881531346681884) (lf 68723570810925) (lf 68723570810925)) (node (lf 8265145767599913156766) (lf 108863664209952) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304224653501) (lf 1044913185855193102) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 95119098552483) (lf 1026927930309902400) (lf 95119098552483) (lf 95119098552483)) (node (lf 565315) (lf 9150368781461153497132) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 78074452492296) (lf 1892455) (lf 1892455)) (node (lf 1157563659344150720) (lf 127555966140476) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 140746078634016) (lf 11074117765)) (node (lf 129753983254668) (lf 7895963151853741735960) (lf 129753983254668) (lf 129753983254668)) (node (lf 5839167571) (lf 1117015866312949856) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 9395585036) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171593) (lf 109964250251288) (lf 1153029265336860714) (lf 1171593)) (node (lf 3825639465) (lf 7822131141761518780444) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 98415820488718) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2089207) (lf 9445624755439914237964) (lf 2089207) (lf 2089207))) (node (node (lf 1302559) (lf 878304193461829676) (lf 8707908159957497610334) (lf 1302559)) (node (lf 106115557138605) (lf 954873082769211422) (lf 106115557138605) (lf 106115557138605)) (node (lf 15101321437) (lf 1071946878650048548) (lf 15101321437) (lf 15101321437)) (node (lf 141304358985967) (lf 8781695092272004923406) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8412526037914533249156) (lf 138551888011388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276696404162) (lf 9150449846254446313516) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274597) (lf 127552476479496) (lf 7047274597) (lf 7047274597)) (node (lf 3260685) (lf 140750776959046) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 1062958370958917664) (lf 13355835527)) (node (lf 3154485289) (lf 9297933715856727310360) (lf 3154485289) (lf 3154485289)) (node (lf 64327672045637) (lf 9372063005305799114848) (lf 64327672045637) (lf 64327672045637)) (node (lf 1657395038999380072) (lf 8559982881516640485388) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 14429642887) (lf 878300893853155356) (lf 8117459208518689669180) (lf 14429642887)) (node (lf 16711622809) (lf 7084324429206577840156) (lf 16711622809) (lf 16711622809)) (node (lf 139103053766813) (lf 13154803780) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615723) (lf 84671925010446) (lf 8389615723) (lf 8389615723))) (node (node (lf 999903581552459926) (lf 963877534318641198) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 900825489865179176) (lf 4362592287) (lf 4362592287)) (node (lf 1876069) (lf 1112511166905303108) (lf 1876069) (lf 1876069)) (node (lf 70927023841345) (lf 344096) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1384489) (lf 1035945575126450262) (lf 1384489) (lf 1384489)) (node (lf 8486466157489704943750) (lf 9371909854331165917228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108474212521) (lf 891787497707929608) (lf 128108474212521) (lf 128108474212521)) (node (lf 3277089) (lf 738675003700281370) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548899) (lf 3522869) (lf 8560172040397571784730) (lf 548899)) (node (lf 90068884532267570048622602) (lf 1144040762276560998) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1794243) (lf 9298023803242437673012) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 8191237149027105013768) (lf 16040943843) (lf 16040943843))) (node (node (lf 106507) (lf 3539315) (lf 1062939679261016100) (lf 106507)) (node (lf 93091568025198314593337380) (lf 9298023787849274884120) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6510272597) (lf 1112496869227397128) (lf 6510272597) (lf 6510272597)) (node (lf 9224480056518695862450) (lf 8781388846397831544844) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85232590957989897410068490) (lf 864777999202385950) (lf 9445777908613570691140) (lf 85232590957989897410068490)) (node (lf 33539064504349) (lf 8412580074508629049372) (lf 33539064504349) (lf 33539064504349)) (node (lf 123710025195735) (lf 17180917879) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672121417788) (lf 1044913185855111182) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2886000675) (lf 109963646165050) (lf 2886000675) (lf 2886000675)) (node (lf 70922862567457) (lf 9298167911833444024360) (lf 70922862567457) (lf 70922862567457)) (node (lf 134705812644005) (lf 5682227753418909384712) (lf 134705812644005) (lf 134705812644005)) (node (lf 141304358969569) (lf 13153894442) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1597603) (lf 3342661) (lf 999889283538255904) (lf 1597603)) (node (lf 7315234853) (lf 9297861658262689251352) (lf 7315234853) (lf 7315234853)) (node (lf 1695887) (lf 9150593972437638709312) (lf 1695887) (lf 1695887)) (node (lf 138554371817644) (lf 9445732839631948070920) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1171471) (lf 3408255) (lf 8781650068370359042084) (lf 1171471)) (node (lf 1564851) (lf 9150593950447406153752) (lf 1564851) (lf 1564851)) (node (lf 6241869851) (lf 882803942651101196) (lf 6241869851) (lf 6241869851)) (node (lf 16980549861) (lf 7305793435686459179020) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129505521677) (lf 109964250382376) (lf 9445795924111591833670) (lf 51129505521677)) (node (lf 95509714830349899919622172) (lf 9372080982320913285148) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9371950412022486253726) (lf 135804584968224) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664395965) (lf 9445579720543152078862) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 125905692565667) (lf 1135012668542779456) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630403) (lf 7822230229749414133804) (lf 1630403) (lf 1630403)) (node (lf 128108608643271) (lf 8190993954647226564616) (lf 128108608643271) (lf 128108608643271)) (node (lf 3318163) (lf 108864805060676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3178845) (lf 999902477677985824) (lf 1105927)) (node (lf 1433647) (lf 9150341748868272947224) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1144039663100477540) (lf 14295916691) (lf 14295916691)) (node (lf 1076488969238724782) (lf 120955675049996) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570256915) (lf 1008889888743620632) (lf 999920069864292394) (lf 5570256915)) (node (lf 3825541145) (lf 9297870667660967264284) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 1062947927880466446) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034793) (lf 8781641047976964751372) (lf 8658034793) (lf 8658034793))) (node (node (lf 52229017165839) (lf 109964250415148) (lf 9445795942803289505896) (lf 52229017165839)) (node (lf 139101174472877) (lf 6420241649148895789096) (lf 139101174472877) (lf 139101174472877)) (node (lf 140752589668572) (lf 107764152565802) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304358756543) (lf 90170288537626) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6912548903) (lf 963886881576763476) (lf 6912548903) (lf 6912548903)) (node (lf 1630279) (lf 1008916279237279788) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 693629111553441800) (lf 8121032805) (lf 8121032805)) (node (lf 3211535) (lf 130856648556636) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3457381) (lf 1044956066809085984) (lf 1122313)) (node (lf 385065) (lf 900815593186639896) (lf 385065) (lf 385065)) (node (lf 1098999269653364932) (lf 135802302988339) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 111830139851395718072385586) (lf 76968632778764) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797321) (lf 109961632899100) (lf 8117459212916736180292) (lf 2214797321)) (node (lf 33539064422427) (lf 9297933718055750565916) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053717661) (lf 16577511494) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980599019) (lf 103363622961166) (lf 16980599019) (lf 16980599019))) (node (node (lf 35736342749213) (lf 1035935128356700206) (lf 35736342749213) (lf 35736342749213)) (node (lf 4228243487) (lf 9150449844055423057960) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918533) (lf 1112518863486812228) (lf 64328745918533) (lf 64328745918533)) (node (lf 8658083937) (lf 14764703776) (lf 8658083937) (lf 8658083937))) (node (node (lf 3825541129) (lf 1026943869671735392) (lf 3825541129) (lf 3825541129)) (node (lf 15638012103) (lf 9372062976718496792620) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 1062924286098145288) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3309861) (lf 999883785980084250) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 8191345245313766752282) (lf 1204357)) (node (lf 3020251173) (lf 1144052856904466556) (lf 3020251173) (lf 3020251173)) (node (lf 1925259) (lf 1135017069743407162) (lf 1925259) (lf 1925259)) (node (lf 68726792478821) (lf 9445615746041636225032) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1155211) (lf 3449251) (lf 7305793448880598712356) (lf 1155211)) (node (lf 846777897163571364) (lf 1008916277895102488) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6510272537) (lf 999897532694511624) (lf 6510272537) (lf 6510272537)) (node (lf 8121131093) (lf 891789696731267084) (lf 8121131093) (lf 8121131093))) (node (node (lf 8043492070650799079562) (lf 963877533244899358) (lf 8191345269503022563398) (lf 8043492070650799079562)) (node (lf 68723570860061) (lf 1026930676673052700) (lf 68723570860061) (lf 68723570860061)) (node (lf 123710025162911) (lf 882803943590625306) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224768189) (lf 7231862345302922264590) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1351717) (lf 1116999922454822970) (lf 1351717) (lf 1351717)) (node (lf 141300197728441) (lf 9150620980841263448104) (lf 141300197728441) (lf 141300197728441)) (node (lf 130307497435301) (lf 6936606350433440595976) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304224751809) (lf 15570108458) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 103358119886880) (lf 2483101701)) (node (lf 33538124849165) (lf 900806797093486616) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040845519) (lf 9372062987713613070400) (lf 16040845519) (lf 16040845519)) (node (lf 8523735143) (lf 8781713103371979554824) (lf 8523735143) (lf 8523735143))) (node (node (lf 9961593105864873598986) (lf 702645114081869848) (lf 882808885621522474) (lf 9961593105864873598986)) (node (lf 1564823) (lf 9150611964845915668504) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 1044933529236733964) (lf 14832853203) (lf 14832853203)) (node (lf 16443547829) (lf 8707745985290935238668) (lf 16443547829) (lf 16443547829))) (node (node (lf 121506572230797) (lf 1026913083346157608) (lf 8781650099156684619868) (lf 121506572230797)) (node (lf 106115557187741) (lf 6420241643651337650206) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332690051105) (lf 140754065293344) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345000124) (lf 8781532962685419290638) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 125906229469349) (lf 117661167083606) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459221260487139394) (lf 7084387488397454164012) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 131407143526599) (lf 9127067656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211529) (lf 129755526299716) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3293533) (lf 999906875724562464) (lf 4764852231)) (node (lf 61026049810447) (lf 6862963498122637312024) (lf 61026049810447) (lf 61026049810447)) (node (lf 8043744303020015894674) (lf 1144050658216755320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449976937) (lf 130851279847436) (lf 7449976937) (lf 7449976937))) (node (node (lf 2080579607) (lf 1035935126880305176) (lf 1044957166320730154) (lf 2080579607)) (node (lf 12416622761) (lf 7084306414808068325404) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 1466400) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141303956185273) (lf 8781650055176219508748) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 86441664369572614550765582) (lf 1026927928967725100) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139100905971869) (lf 7822194198753371848744) (lf 139100905971869) (lf 139100905971869)) (node (lf 6913024035) (lf 140746078707754) (lf 6913024035) (lf 6913024035)) (node (lf 9445881521099734106302) (lf 108861986488346) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11342766215) (lf 1026937276360065108) (lf 11342766215) (lf 11342766215)) (node (lf 12027736550504384708614) (lf 1144024268058640428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136904835916005) (lf 8191047997842755108872) (lf 136904835916005) (lf 136904835916005)) (node (lf 3162395) (lf 130856782774366) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188972293469052934) (lf 3424615) (lf 1044957166320730144) (lf 1188972293469052934)) (node (lf 532525) (lf 7084360455804573614104) (lf 532525) (lf 532525)) (node (lf 1098999269653364932) (lf 9127780360) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007251) (lf 990868890009731084) (lf 2007251) (lf 2007251))) (node (node (lf 12349284502) (lf 963856091493089308) (lf 8781541999571487998020) (lf 12349284502)) (node (lf 138001394393243) (lf 6862999529118679597084) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135028616763703452) (lf 14899634270) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816731) (lf 122055320911886) (lf 17114816731) (lf 17114816731))) (node (node (lf 53330676293663) (lf 878304193998700596) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575599) (lf 1026930677478359080) (lf 12953575599) (lf 12953575599)) (node (lf 107598382910851810972958756) (lf 1153057307447263300) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 70926889590881) (lf 15972810784) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 128105521160357) (lf 1117015865977405536) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490495625) (lf 8265006131814288850990) (lf 13490495625) (lf 13490495625)) (node (lf 1925227) (lf 8117306057544056471560) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 7231862351899992031258) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3244337) (lf 8117414153830718210074) (lf 155653)) (node (lf 1044928033423917192) (lf 1117018065000661092) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 876623) (lf 9150593962542034059310) (lf 876623) (lf 876623)) (node (lf 7449960547) (lf 999873890375516168) (lf 7449960547) (lf 7449960547))) (node (node (lf 11342520453) (lf 3285391) (lf 1153049056546455584) (lf 11342520453)) (node (lf 483379) (lf 8264979098121896673304) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 135798813097992) (lf 122609976631495) (lf 122609976631495)) (node (lf 2023603) (lf 1152998479010988044) (lf 2023603) (lf 2023603))) (node (node (lf 32437673631771) (lf 1035935127148740636) (lf 8781641078763290329156) (lf 32437673631771)) (node (lf 1126004372998078618) (lf 900822190524940316) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701855) (lf 15839158380) (lf 69825498701855) (lf 69825498701855)) (node (lf 2072701) (lf 7231817309306648477710) (lf 2072701) (lf 2072701))) (node (node (lf 10625612834976808796184) (lf 1026919680415924276) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114325179) (lf 8265096200508301541416) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681093) (lf 999920075568562268) (lf 130307497681093) (lf 130307497681093)) (node (lf 8658034785) (lf 120957285662756) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335431) (lf 3522881) (lf 8781650062872800903194) (lf 1335431)) (node (lf 24741897609229) (lf 6862891440528599253016) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302181903) (lf 1144024269400817728) (lf 5302181903) (lf 5302181903)) (node (lf 13429788191944845590572) (lf 9445624753240890982408) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206988890263601156) (lf 3375485) (lf 9445615761434799013924) (lf 1206988890263601156)) (node (lf 417831) (lf 8265096191712208519192) (lf 417831) (lf 417831)) (node (lf 8120967193) (lf 1153019920025387016) (lf 8120967193) (lf 8120967193)) (node (lf 7852564565) (lf 1071933684510441484) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143888236557) (lf 1135014319085289502) (lf 8560289158177139441734) (lf 18143888236557)) (node (lf 68723839311917) (lf 9371909845535072895004) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202699612319) (lf 103358119960608) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224719069) (lf 882783596853936142) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88253503491431971867082756) (lf 1008911878976176192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441922744) (lf 900815594528817196) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003056068993060733092) (lf 8559919828922833928200) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 9482770506747171569856) (lf 108864268189756) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 9463472261) (lf 3260747) (lf 127550328487968) (lf 9463472261)) (node (lf 130304812884109) (lf 7084306412609045069848) (lf 130304812884109) (lf 130304812884109)) (node (lf 1843401) (lf 1035945575461994582) (lf 1843401) (lf 1843401)) (node (lf 140203773485287) (lf 84671790792716) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 13892968591) (lf 878300893584719896) (lf 1044942872669356074) (lf 13892968591)) (node (lf 9076653869361316282518) (lf 6862900449926877265948) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 9529876494) (lf 14967070875) (lf 14967070875)) (node (lf 974951) (lf 8560181039900245147660) (lf 974951) (lf 974951))) (node (node (lf 120958896808090) (lf 1144021519011135528) (lf 8781713149551467921500) (lf 120958896808090)) (node (lf 103916399599773) (lf 8264916051025648255006) (lf 103916399599773) (lf 103916399599773)) (node (lf 6510321697) (lf 990882084149420068) (lf 6510321697) (lf 6510321697)) (node (lf 115457138711704186634747998) (lf 9445723835731228196878) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6641602578041397330052) (lf 126457260564582) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 117111478853765) (lf 900825490133614636) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076843046387410583718) (lf 108860778528776) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178765) (lf 127556637229126) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355786375) (lf 3277151) (lf 990900775847247904) (lf 13355786375)) (node (lf 130853629116558) (lf 8264916047727113371672) (lf 130853629116558) (lf 130853629116558)) (node (lf 6241820741) (lf 9372081013107238862932) (lf 6241820741) (lf 6241820741)) (node (lf 893033) (lf 7305604284502109274124) (lf 893033) (lf 893033))) (node (node (lf 10671546515) (lf 756690508633669660) (lf 8117450201319434911804) (lf 10671546515)) (node (lf 16711688377) (lf 9371702679952213475356) (lf 16711688377) (lf 16711688377)) (node (lf 123709890977949) (lf 417834) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153058410315186360) (lf 8781713105571002810380) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122608365592719) (lf 878300895061114926) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808193998979228) (lf 900815594260381736) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15504007331) (lf 891820490371940420) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 130852219371546) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 15503581351) (lf 1008923977362178134) (lf 15503581351) (lf 15503581351)) (node (lf 7896134315035445444742) (lf 9371900847131911159852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608430249) (lf 74769609523208) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178785) (lf 130857722298476) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286727) (lf 3424565) (lf 7305793443383040573466) (lf 286727)) (node (lf 32438747504683) (lf 1144039662764933220) (lf 32438747504683) (lf 32438747504683)) (node (lf 1794255) (lf 7084387492795500675124) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 8117414143935113560072) (lf 16040960235) (lf 16040960235))) (node (node (lf 13490266249) (lf 3391859) (lf 846766893926006820) (lf 13490266249)) (node (lf 1532083) (lf 8265006119719660945432) (lf 1532083) (lf 1532083)) (node (lf 1108003719927611542) (lf 98415417835528) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 8117306059743079727116) (lf 1859795) (lf 1859795))) (node (node (lf 85232590831888008332066826) (lf 878294296917508126) (lf 8781650085962545086532) (lf 85232590831888008332066826)) (node (lf 35738222026781) (lf 7822284264148849655836) (lf 35738222026781) (lf 35738222026781)) (node (lf 105784551419033653416149022) (lf 16577839214) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792889672658419804) (lf 846754799298019342) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10625756967207516209176) (lf 1135014320561684532) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 1581121) (lf 8412724196293774934056) (lf 1581121) (lf 1581121)) (node (lf 130307766132933) (lf 1153057309863182440) (lf 130307766132933) (lf 130307766132933)) (node (lf 141304359002361) (lf 130852890460196) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1597579) (lf 3227973) (lf 882795691481792544) (lf 1597579)) (node (lf 59926403964941) (lf 8264843990133075312664) (lf 59926403964941) (lf 59926403964941)) (node (lf 1695943) (lf 9371900858127027437632) (lf 1695943) (lf 1695943)) (node (lf 139104127590573) (lf 9445723832432693313544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11610988677) (lf 3539325) (lf 8707854084876131860516) (lf 11610988677)) (node (lf 1515687) (lf 9150548914451132366872) (lf 1515687) (lf 1515687)) (node (lf 1549304248956256280) (lf 98415686189068) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16712114405) (lf 8117414146134136815628) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129237069837) (lf 878300894658461736) (lf 8781695123058330501190) (lf 51129237069837)) (node (lf 68723570810909) (lf 9150611967044938924060) (lf 68723570810909) (lf 68723570810909)) (node (lf 9371954918371161194654) (lf 120952453488672) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304224522429) (lf 1152999578522697742) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 99517145063587) (lf 1035935129564659776) (lf 99517145063587) (lf 99517145063587)) (node (lf 581699) (lf 6862999537914772619308) (lf 581699) (lf 581699)) (node (lf 61029942616135) (lf 6051171642093026263048) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162371) (lf 129754989428796) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 882808885621522464) (lf 13221601413)) (node (lf 129754989961356) (lf 8264898033328603856920) (lf 129754989961356) (lf 129754989961356)) (node (lf 102157552558725185994768402) (lf 1144037464077221984) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140203773255855) (lf 103363488743436) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1155209) (lf 954846693215076376) (lf 990900775847247914) (lf 1155209)) (node (lf 3825639449) (lf 7895918118056491204636) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 135799215833102) (lf 1810525) (lf 1810525)) (node (lf 2023655) (lf 8191345237617185357836) (lf 2023655) (lf 2023655))) (node (node (lf 18144022454287) (lf 864785695783780396) (lf 8781695136252470034526) (lf 18144022454287)) (node (lf 106115557138589) (lf 963880282023968798) (lf 106115557138589) (lf 106115557138589)) (node (lf 141302345490653) (lf 1153019921904435236) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985951) (lf 9445777878926756741134) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8412526040113556504708) (lf 138551888470140) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954873085387358340) (lf 9298023798844391161900) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273498665) (lf 129751499767816) (lf 57731273498665) (lf 57731273498665)) (node (lf 3293453) (lf 122060555403356) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355901063) (lf 3375461) (lf 1071965570347876384) (lf 13355901063)) (node (lf 4362461229) (lf 9371720692151699734552) (lf 4362461229) (lf 4362461229)) (node (lf 12544308438262509879364) (lf 9372081019704308629600) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007733) (lf 8707556834106585333772) (lf 1007733) (lf 1007733))) (node (node (lf 7895918115861830975622) (lf 878304192388087836) (lf 8560280145480326545468) (lf 7895918115861830975622)) (node (lf 9150449853405299277976) (lf 900814493943431196) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 16577495108) (lf 139103322218709) (lf 139103322218709)) (node (lf 8389615675) (lf 9529720846) (lf 8389615675) (lf 8389615675))) (node (node (lf 999903581552459918) (lf 1008913530592428078) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 7822284270745919422504) (lf 8523358271) (lf 8523358271)) (node (lf 59930162520133) (lf 1044942877702815812) (lf 59930162520133) (lf 59930162520133)) (node (lf 8658083961) (lf 12616957984) (lf 8658083961) (lf 8658083961))) (node (node (lf 2751766537) (lf 1117010368419266646) (lf 2751766537) (lf 2751766537)) (node (lf 13490512069) (lf 9150593961442522431532) (lf 13490512069) (lf 13490512069)) (node (lf 136904835670185) (lf 990866690986475528) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326241) (lf 846761396367786010) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 8781532969282489057306) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 1135043454868357240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1925315) (lf 1135017069340753972) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 8560172030501967134728) (lf 16846282987) (lf 16846282987))) (node (node (lf 122891) (lf 3252619) (lf 7231970443788607258660) (lf 122891)) (node (lf 11363716799950966136882) (lf 9371810764144247308312) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120885333) (lf 891811141637423112) (lf 8120885333) (lf 8120885333)) (node (lf 2007157) (lf 9445471633052583362572) (lf 2007157) (lf 2007157))) (node (node (lf 102815008792731) (lf 878307491057238046) (lf 8781713136357328388164) (lf 102815008792731)) (node (lf 68723570860085) (lf 9150449837458353291292) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202833862875) (lf 738675004706947098) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792886373586534460) (lf 1152999578522615822) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 11208532131) (lf 109964250529850) (lf 11208532131) (lf 11208532131)) (node (lf 8657575969) (lf 9371954888128416448552) (lf 8657575969) (lf 8657575969)) (node (lf 128108474179749) (lf 630578716770140168) (lf 128108474179749) (lf 128108474179749)) (node (lf 141304358969537) (lf 13288128554) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 1062939679260966944) (lf 7158066364012550996100)) (node (lf 4094009357) (lf 6346391613663047041048) (lf 4094009357) (lf 4094009357)) (node (lf 14966972615) (lf 9298167925027583557696) (lf 14966972615) (lf 14966972615)) (node (lf 1135037413930598572) (lf 8707908112678497615880) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961448981879698046982) (lf 3441023) (lf 9445732855025110859812) (lf 9961448981879698046982)) (node (lf 1466535) (lf 9298167903037351002136) (lf 1466535) (lf 1466535)) (node (lf 8255168603) (lf 1112496869495832588) (lf 8255168603) (lf 8255168603)) (node (lf 16980549845) (lf 8117450174931155845132) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384602653) (lf 954870334661230632) (lf 9445804931310846591046) (lf 51131384602653)) (node (lf 95509714816837451367415836) (lf 7084306415907579953182) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1843297) (lf 127555362160672) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 8191237152325639897102) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 99517413531813) (lf 1135014321366990912) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 8264952087519248678956) (lf 1728707) (lf 1728707)) (node (lf 131407277777095) (lf 8559928836122088685576) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 120959433146436) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006706695) (lf 3195229) (lf 1044938474622779424) (lf 1006706695)) (node (lf 3154468879) (lf 9297915701458217795608) (lf 3154468879) (lf 3154468879)) (node (lf 14698602707) (lf 1117019164847833190) (lf 14698602707) (lf 14698602707)) (node (lf 1144045712696787118) (lf 122055186694156) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10403111059) (lf 1008913529116033048) (lf 1062970465587003434) (lf 10403111059)) (node (lf 8120639529) (lf 9371657643955939688476) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 1153019920428040206) (lf 68725718556701) (lf 68725718556701)) (node (lf 113643749955258445950943288) (lf 9445723834631716569100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 52228882915343) (lf 954870334929666092) (lf 9445804950002544263272) (lf 52228882915343)) (node (lf 139101174472861) (lf 6641602578033813061672) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 135802839924778) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824383) (lf 10335109146) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 6912598055) (lf 1008922874092453972) (lf 6912598055) (lf 6912598055)) (node (lf 12027736550504854511682) (lf 1026930677746794540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258153) (lf 6936669400828223897608) (lf 7047258153) (lf 7047258153)) (node (lf 3244303) (lf 140752253354076) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740061028098481635332) (lf 3539301) (lf 1062970465587003424) (lf 9740061028098481635332)) (node (lf 532527) (lf 7822203197156533583896) (lf 532527) (lf 532527)) (node (lf 120960574963908) (lf 806221308240166920) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023669) (lf 846753699786391564) (lf 2023669) (lf 2023669))) (node (node (lf 3825410057) (lf 109964250284060) (lf 8191246189211708604484) (lf 3825410057)) (node (lf 94905178124558541550665770) (lf 9371720694350722990108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1135030266232520916) (lf 14764703795) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599003) (lf 107761669537806) (lf 16980599003) (lf 16980599003))) (node (node (lf 53328528793629) (lf 1116999921649516590) (lf 53328528793629) (lf 53328528793629)) (node (lf 8523341871) (lf 9298023796645367906344) (lf 8523341871) (lf 8523341871)) (node (lf 59930162274341) (lf 1071964475467087940) (lf 59930162274341) (lf 59930162274341)) (node (lf 8658083905) (lf 14898937888) (lf 8658083905) (lf 8658083905))) (node (node (lf 7046766601) (lf 1026943873429831776) (lf 7046766601) (lf 7046766601)) (node (lf 13490512009) (lf 9372080991117006307372) (lf 13490512009) (lf 13490512009)) (node (lf 9150634525732254580904) (lf 1152996279987732488) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3457321) (lf 1044919782924877850) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 8560280126788628873242) (lf 1335429)) (node (lf 4094009387) (lf 5829873772398985314328) (lf 4094009387) (lf 4094009387)) (node (lf 1053962173398139018) (lf 1144024268998164538) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8389501029) (lf 8117459179931387346952) (lf 8389501029) (lf 8389501029))) (node (node (lf 1171595) (lf 3473785) (lf 8117450188125295378468) (lf 1171595)) (node (lf 9002857885867424759972) (lf 1117002668952191000) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8120885273) (lf 1112511162878771208) (lf 8120885273) (lf 8120885273)) (node (lf 8121131061) (lf 990868890009813004) (lf 8121131061) (lf 8121131061))) (node (node (lf 8043618172539944263818) (lf 1008893187278503966) (lf 8560280150977884684358) (lf 8043618172539944263818)) (node (lf 35738221977645) (lf 1117002669220626460) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862863) (lf 90163376324640) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067180253) (lf 7305649321597894688782) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 29140078370853) (lf 109964048818240) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304824) (lf 9298275998224501112872) (lf 106115624304824) (lf 106115624304824)) (node (lf 134705543946405) (lf 7231754255613330292744) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304224555201) (lf 15838576682) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 107756703268896) (lf 4630585349)) (node (lf 59926403915789) (lf 7822131139562495524888) (lf 59926403915789) (lf 59926403915789)) (node (lf 14966972559) (lf 9372081002112122585152) (lf 14966972559) (lf 14966972559)) (node (lf 7449927727) (lf 9445795890026731372552) (lf 7449927727) (lf 7449927727))) (node (node (lf 10671480967) (lf 711652313336627224) (lf 990895278289027114) (lf 10671480967)) (node (lf 2023615) (lf 9150620972045170425880) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 1071955127001006092) (lf 16846135515) (lf 16846135515)) (node (lf 16443416757) (lf 8781532961585907662860) (lf 16443416757) (lf 16443416757))) (node (node (lf 121508719730843) (lf 1026927928699289640) (lf 9445732885811436437596) (lf 121508719730843)) (node (lf 139101174472891) (lf 6641602572536254922782) (lf 139101174472891) (lf 139101174472891)) (node (lf 8657838175) (lf 90163376373796) (lf 8657838175) (lf 8657838175)) (node (lf 9445872513899808129212) (lf 9445615749340171108366) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125905424130181) (lf 117661167542358) (lf 125905424130181) (lf 125905424130181)) (node (lf 1459212463387459588) (lf 7822257251347178405932) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 127008828350631) (lf 90169080578056) (lf 127008828350631) (lf 127008828350631)) (node (lf 3227913) (lf 130855037943876) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764917767) (lf 3342685) (lf 1044942872669356064) (lf 4764917767)) (node (lf 131403384938639) (lf 7084324427007554584600) (lf 131403384938639) (lf 131403384938639)) (node (lf 1744981) (lf 1144052857240010876) (lf 1744981) (lf 1744981)) (node (lf 909421) (lf 140746884644876) (lf 909421) (lf 909421))) (node (node (lf 10268893331) (lf 1116976279800709144) (lf 1071978764487606314) (lf 10268893331)) (node (lf 12416622745) (lf 900812294920142876) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 974880) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1153058410315284712) (lf 9445732841830971326476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 87421577519247) (lf 1035935128222482476) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100905906333) (lf 8264916056523206393896) (lf 139100905906333) (lf 139100905906333)) (node (lf 15504023779) (lf 882808893070671932) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 120956614574106) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503532199) (lf 1035944475614822484) (lf 15503532199) (lf 15503532199)) (node (lf 127008023060679) (lf 7896161321232462676012) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659657) (lf 8559982879317617229832) (lf 128108608659657) (lf 128108608659657)) (node (lf 3195163) (lf 140752387571806) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188972293469052932) (lf 3539303) (lf 1062971565098647584) (lf 1188972293469052932)) (node (lf 532521) (lf 900818891721572376) (lf 532521) (lf 532521)) (node (lf 134155184283844) (lf 693629112828510216) (lf 134155184283844) (lf 134155184283844)) (node (lf 2007219) (lf 999876089398689804) (lf 2007219) (lf 2007219))) (node (node (lf 101165338640520) (lf 1008892087766876188) (lf 9445624786226239815748) (lf 101165338640520)) (node (lf 855787295844221082) (lf 7084360458003596869660) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1135030266232471708) (lf 15570108467) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 17114816699) (lf 127552879132686) (lf 17114816699) (lf 17114816699))) (node (node (lf 35736342732825) (lf 878307492533633076) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575583) (lf 1035937876733116456) (lf 12953575583) (lf 12953575583)) (node (lf 107598678076773038304034852) (lf 990900777659367494) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 70926889590849) (lf 17180917792) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 128104447385737) (lf 1135030264486920288) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 954873083842953262) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449976939) (lf 8191093033839028895752) (lf 7449976939) (lf 7449976939)) (node (lf 3309867) (lf 8191093043734633545754) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3309873) (lf 8560136011600552755226) (lf 286725)) (node (lf 8560118005452542083208) (lf 1135032459752079460) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 876635) (lf 9298167915131978907694) (lf 876635) (lf 876635)) (node (lf 7449960491) (lf 1044909887320309768) (lf 7449960491) (lf 7449960491))) (node (node (lf 13490004101) (lf 3457393) (lf 1071986461069115424) (lf 13490004101)) (node (lf 417827) (lf 9150422813661565763608) (lf 417827) (lf 417827)) (node (lf 122609976533143) (lf 738665109102297096) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056419) (lf 738667307521572876) (lf 2056419) (lf 2056419))) (node (node (lf 32437539397651) (lf 1116978478823964700) (lf 9445723865418042146884) (lf 32437539397651)) (node (lf 1548349) (lf 8264979100320919928860) (lf 1548349) (lf 1548349)) (node (lf 69825364451359) (lf 15838666860) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889492573) (lf 9445426598155821203470) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10625756950164884652056) (lf 1026927929504596020) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819226783) (lf 9150539916047970631720) (lf 12819226783) (lf 12819226783)) (node (lf 130307497681061) (lf 1044956071842349148) (lf 130307497681061) (lf 130307497681061)) (node (lf 8658034753) (lf 122056797306916) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597575) (lf 3547567) (lf 9445777885523826507802) (lf 1597575)) (node (lf 59926403964965) (lf 7084252369413516525592) (lf 59926403964965) (lf 59926403964965)) (node (lf 7449862223) (lf 8265096213702441074752) (lf 7449862223) (lf 7449862223)) (node (lf 139104127639781) (lf 8191345235418162102280) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1206988891270258698) (lf 3391869) (lf 8117459195324550135844) (lf 1206988891270258698)) (node (lf 93696104730989123072213014) (lf 8412670144302153367576) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1549304248956272724) (lf 1153057303420731400) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 7852564533) (lf 1152998479011069964) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477275) (lf 1144021518340046878) (lf 8707863110767084290118) (lf 33537319477275)) (node (lf 68723839311901) (lf 9150593952646429409308) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699579551) (lf 135802302988320) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224719037) (lf 891790796242894862) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274378863047984037892) (lf 1008913531800387648) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140750441906360) (lf 7895990184446622285868) (lf 140750441906360) (lf 140750441906360)) (node (lf 9003074083391570215076) (lf 8781280757807751200776) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1157564759124213952) (lf 120958896275516) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 129749620178976) (lf 11074084997)) (node (lf 103365704188044) (lf 900812294651707416) (lf 103365704188044) (lf 103365704188044)) (node (lf 15034073288) (lf 1117010368754810966) (lf 15034073288) (lf 15034073288)) (node (lf 131407411994799) (lf 9395503116) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574514024582) (lf 864774700667502616) (lf 1062957271447273514) (lf 7600842271574514024582)) (node (lf 1515577) (lf 7084261378811794538524) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 12013649934) (lf 14698569883) (lf 14698569883)) (node (lf 974935) (lf 8707754992490189996044) (lf 974935) (lf 974935))) (node (node (lf 990895282651873420) (lf 878297596391964716) (lf 9445795936206219739228) (lf 990895282651873420)) (node (lf 139100906021037) (lf 9371720695450234617886) (lf 139100906021037) (lf 139100906021037)) (node (lf 70925010313249) (lf 999889283538378788) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634747966) (lf 8560289127390813863950) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8412526040113757855906) (lf 136352864755832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125907571875973) (lf 7896071249239915102252) (lf 125907571875973) (lf 125907571875973)) (node (lf 9076870067985174806694) (lf 120955406614536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195149) (lf 129755660517446) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3318163) (lf 999907975236206624) (lf 10134610055)) (node (lf 130854635823246) (lf 8412490000317058220056) (lf 130854635823246) (lf 130854635823246)) (node (lf 7852499029) (lf 9150593984532266614870) (lf 7852499029) (lf 7852499029)) (node (lf 1056877) (lf 8117261023746805940236) (lf 1056877) (lf 1056877))) (node (node (lf 14429642899) (lf 878294296783290396) (lf 8560172059089269456956) (lf 14429642899)) (node (lf 12416524441) (lf 6641602571436743295004) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766869) (lf 2023466) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056315) (lf 9445795892225754628108) (lf 2056315) (lf 2056315))) (node (node (lf 855771350710796430) (lf 878307492130979886) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592315) (lf 8264925063722461151272) (lf 4362592315) (lf 4362592315)) (node (lf 15772442787) (lf 1112497972765573188) (lf 15772442787) (lf 15772442787)) (node (lf 8658083965) (lf 140747824168986) (lf 8658083965) (lf 8658083965))) (node (node (lf 15503515783) (lf 1026938372113596502) (lf 15503515783) (lf 15503515783)) (node (lf 8486430125394151096454) (lf 8265105209906579554348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899593) (lf 846751500763136008) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211553) (lf 140753327095916) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 8117450182627737239578) (lf 286739)) (node (lf 90067113590792198824411146) (lf 1117019164512288870) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1925327) (lf 900822192135553076) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 8560136001704948105224) (lf 15906726115) (lf 15906726115))) (node (node (lf 110512261243017) (lf 3424627) (lf 882795691481841700) (lf 110512261243017)) (node (lf 1466531) (lf 8412580072309605793816) (lf 1466531) (lf 1466531)) (node (lf 1108007568553853078) (lf 846751500763291656) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1859763) (lf 8191093036038052151308) (lf 1859763) (lf 1859763))) (node (node (lf 85232590957989897477251082) (lf 783713205909569566) (lf 8707908145663846449220) (lf 85232590957989897477251082)) (node (lf 68723839311931) (lf 7896071240443822080028) (lf 68723839311931) (lf 68723839311931)) (node (lf 105785658228184424664186910) (lf 17180917811) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 114852675792889672658419772) (lf 882783596853854222) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1335331) (lf 1144021519816441908) (lf 1335331) (lf 1335331)) (node (lf 4362575905) (lf 8486511172588747358248) (lf 4362575905) (lf 4362575905)) (node (lf 130307766132901) (lf 1153057310265835630) (lf 130307766132901) (lf 130307766132901)) (node (lf 141304359002337) (lf 140748495257636) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335443) (lf 3260741) (lf 891802890870751264) (lf 1335443)) (node (lf 4094009381) (lf 8412417942723020161048) (lf 4094009381) (lf 4094009381)) (node (lf 1827023) (lf 8486466149786613104704) (lf 1827023) (lf 1827023)) (node (lf 138554371817700) (lf 8560289124092278980616) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11611119757) (lf 3359103) (lf 8781641061171104284708) (lf 11611119757)) (node (lf 1515671) (lf 8412724187497681911832) (lf 1515671) (lf 1515671)) (node (lf 1794139) (lf 135799081533452) (lf 1794139) (lf 1794139)) (node (lf 16712114389) (lf 8560136003903971360780) (lf 16712114389) (lf 16712114389))) (node (node (lf 51131384569883) (lf 878304193193394216) (lf 9445777909713082318918) (lf 51131384569883)) (node (lf 95507501207548606221221916) (lf 9298275991627431346204) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9371954918371161129118) (lf 120958292295712) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527069) (lf 7231970431693979353102) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905424130211) (lf 1116998270033264704) (lf 125905424130211) (lf 125905424130211)) (node (lf 680003) (lf 7084360466799689891884) (lf 680003) (lf 680003)) (node (lf 108203214782563847118798886) (lf 639585916695986184) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227907) (lf 130854501072956) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221798021) (lf 3227993) (lf 891816085010481184) (lf 13221798021)) (node (lf 1062952877763625100) (lf 8412471985918548705304) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 1035953272043389028) (lf 14430150867) (lf 14430150867)) (node (lf 1144045712696983758) (lf 107761535320076) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 9530605704) (lf 954870333587488792) (lf 1062958370958917674) (lf 9530605704)) (node (lf 8120639541) (lf 8264852999531353325596) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057749) (lf 882803942785318926) (lf 68725987057749) (lf 68725987057749)) (node (lf 2023639) (lf 8560280119092047478796) (lf 2023639) (lf 2023639))) (node (node (lf 52229017165851) (lf 878307491996762156) (lf 9445804944504986124382) (lf 52229017165851)) (node (lf 139101174472885) (lf 1144024267119116318) (lf 139101174472885) (lf 139101174472885)) (node (lf 17248821471) (lf 1153057305299779620) (lf 17248821471) (lf 17248821471)) (node (lf 141304358887647) (lf 9445795893325266255886) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526040113757855876) (lf 139651399639166) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026930679425286276) (lf 9371810775139363586092) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032807) (lf 130851011411976) (lf 8121032807) (lf 8121032807)) (node (lf 3326221) (lf 127558113624156) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13356032135) (lf 3391845) (lf 1153030364848504864) (lf 13356032135)) (node (lf 385069) (lf 6641611576436974796824) (lf 385069) (lf 385069)) (node (lf 121510330785989) (lf 9150621013826612281444) (lf 121510330785989) (lf 121510330785989)) (node (lf 958563) (lf 9445426597056309575692) (lf 958563) (lf 958563))) (node (node (lf 1253401) (lf 864776899690758172) (lf 8781641074365243818044) (lf 1253401)) (node (lf 1531963) (lf 8412490002516081475612) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 13288128563) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523833403) (lf 90169483231246) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552427150) (lf 1026916381881040942) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4228341791) (lf 7896071247040891846696) (lf 4228341791) (lf 4228341791)) (node (lf 59930430971973) (lf 1112516664463523908) (lf 59930430971973) (lf 59930430971973)) (node (lf 70927023808609) (lf 13153894432) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 7046766629) (lf 1135024766928781398) (lf 7046766629) (lf 7046766629)) (node (lf 128106595147973) (lf 9371954890327439704108) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 999873890375434248) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3195173) (lf 882790193923620890) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1106053) (lf 3522871) (lf 9445615755937240875034) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 1135043458626453624) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1925339) (lf 1144024268595511348) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 8707745983091911983112) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 221195) (lf 3375481) (lf 7305757420083579682852) (lf 221195)) (node (lf 11363716797751741530148) (lf 954873082366558232) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 5839167513) (lf 990866690986631176) (lf 5839167513) (lf 5839167513)) (node (lf 8389599349) (lf 846753699786473484) (lf 8389599349) (lf 8389599349))) (node (node (lf 120409073901723) (lf 109961767116830) (lf 9445795923012080205892) (lf 120409073901723)) (node (lf 33539064438813) (lf 9298023790048298139676) (lf 33539064438813) (lf 33539064438813)) (node (lf 123710025195679) (lf 84665818234906) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768237) (lf 738668407033200654) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15235063971) (lf 1026922978950807610) (lf 15235063971) (lf 15235063971)) (node (lf 96718788228421268288241696) (lf 8486529186987256873000) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134706081079493) (lf 6051162634893771505672) (lf 134706081079493) (lf 134706081079493)) (node (lf 141304358772929) (lf 14764703786) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1089541) (lf 3211591) (lf 1071946878649925664) (lf 1089541)) (node (lf 7315365933) (lf 6420178589958019465240) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 9371954901322555981888) (lf 16040714439) (lf 16040714439)) (node (lf 138554371768492) (lf 8781695088973470040072) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 9961593097067773902854) (lf 3473791) (lf 8781713118765142343716) (lf 9961593097067773902854)) (node (lf 1466519) (lf 9371954879332323426328) (lf 1466519) (lf 1466519)) (node (lf 6376087579) (lf 891811141905858572) (lf 6376087579) (lf 6376087579)) (node (lf 16980549813) (lf 8191237151226128269324) (lf 16980549813) (lf 16980549813))) (node (node (lf 51131384569869) (lf 963877533915988008) (lf 8560289170271767347292) (lf 51131384569869)) (node (lf 106115557187765) (lf 900812295054360606) (lf 106115557187765) (lf 106115557187765)) (node (lf 6510338141) (lf 135805524607008) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131228) (lf 8560172033800502018062) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 95119098552453) (lf 1144021520621748288) (lf 95119098552453) (lf 95119098552453)) (node (lf 1859779) (lf 9150395803058917769260) (lf 1859779) (lf 1859779)) (node (lf 131407277777063) (lf 9445372551661757775880) (lf 131407277777063) (lf 131407277777063)) (node (lf 3383707) (lf 122058944790596) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2617319431) (lf 3244381) (lf 891820483057057824) (lf 2617319431)) (node (lf 7449468971) (lf 6420241640352802766872) (lf 7449468971) (lf 7449468971)) (node (lf 14430134419) (lf 1144040762612105318) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712428351662) (lf 127552744914956) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14161240211) (lf 1026904287253135384) (lf 1071977664975962154) (lf 14161240211)) (node (lf 8120639513) (lf 6346436651858344083484) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 1153057303823384590) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141303956283625) (lf 8560289126291302236172) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 86440483642843358226989070) (lf 1008913530458210348) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 103915996946589) (lf 7084324435803647606824) (lf 103915996946589) (lf 103915996946589)) (node (lf 7181475939) (lf 120952453488682) (lf 7181475939) (lf 7181475939)) (node (lf 140203773386943) (lf 103364428267546) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 11342766243) (lf 1008922877850550356) (lf 11342766243) (lf 11342766243)) (node (lf 12027664488512300269574) (lf 1117002670294368300) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500738601) (lf 7305604282303086018568) (lf 66527500738601) (lf 66527500738601)) (node (lf 3260687) (lf 127558247841886) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1188963496369373188) (lf 3359079) (lf 1071977664975962144) (lf 1188963496369373188)) (node (lf 4362444841) (lf 8264925054926368129048) (lf 4362444841) (lf 4362444841)) (node (lf 134155184283858) (lf 9127223304) (lf 134155184283858) (lf 134155184283858)) (node (lf 2056437) (lf 882782497342226444) (lf 2056437) (lf 2056437))) (node (node (lf 101165338640520) (lf 954848892238331932) (lf 8560181070686570725444) (lf 101165338640520)) (node (lf 94905178124558541550665754) (lf 7084333436405832597532) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1008927827197329564) (lf 14765416540) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980598971) (lf 108861181181966) (lf 16980598971) (lf 16980598971))) (node (node (lf 35736342749209) (lf 1135014320159031342) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341855) (lf 9371810772940340330536) (lf 8523341855) (lf 8523341855)) (node (lf 107598678076773038304280644) (lf 1112519962998456388) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023611969) (lf 15570108448) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 89464347826474012186542088) (lf 1035951072684589152) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 128106595147913) (lf 900825490267832366) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129196200) (lf 738665108498317320) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3162411) (lf 1062934181702795290) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1597573) (lf 3309885) (lf 8707854079378573721626) (lf 1597573)) (node (lf 3020251149) (lf 6198808653873847435288) (lf 3020251149) (lf 3020251149)) (node (lf 1695823) (lf 1008916280579457088) (lf 1695823) (lf 1695823)) (node (lf 7315693613) (lf 8191246156226359771144) (lf 7315693613) (lf 7315693613))) (node (node (lf 1269899) (lf 3539321) (lf 8191237164420267802660) (lf 1269899)) (node (lf 1098981675520925874) (lf 1135017067461705752) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 8120967253) (lf 1044933528968298504) (lf 8120967253) (lf 8120967253)) (node (lf 8389566565) (lf 999876089398771724) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043618171440365453450) (lf 1008913529518686238) (lf 8707854103567829532742) (lf 8043618171440365453450)) (node (lf 35738221977629) (lf 1135017067730141212) (lf 35738221977629) (lf 35738221977629)) (node (lf 140202833862815) (lf 98417296834592) (lf 140202833862815) (lf 140202833862815)) (node (lf 139105067180221) (lf 8117306060842591354894) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 55528357437477) (lf 109964250579008) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231151800) (lf 9372062974519473537064) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041039229124) (lf 7305541231908302716936) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141303956119745) (lf 15972810794) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 2483134469) (lf 3162443) (lf 108856349114400) (lf 2483134469)) (node (lf 103915460010125) (lf 8264852997332330070040) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714383) (lf 1008922878186094676) (lf 16040714383) (lf 16040714383)) (node (lf 8523735087) (lf 9445804897225986129928) (lf 8523735087) (lf 8523735087))) (node (node (lf 11745222791) (lf 878288798956634136) (lf 1062952873400696874) (lf 11745222791)) (node (lf 1368215) (lf 9298275989428408090648) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 1112519959240359948) (lf 14832853147) (lf 14832853147)) (node (lf 9298276040562678857908) (lf 9445615748240659480588) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 121508719730829) (lf 1035935127954047016) (lf 8707908158857985982556) (lf 121508719730829)) (node (lf 103916399665325) (lf 900814494077648926) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338081) (lf 846775147242684452) (lf 6510338081) (lf 6510338081)) (node (lf 9335178535360133824700) (lf 8560181040999756775438) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 99517413499013) (lf 123158725681248) (lf 99517413499013) (lf 99517413499013)) (node (lf 1459221259480481796) (lf 8264979109117012951084) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407143297191) (lf 9127149576) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260681) (lf 140750642741316) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3162463) (lf 1062957271447273504) (lf 4765048839)) (node (lf 131404458745999) (lf 900814493674995736) (lf 131404458745999) (lf 131404458745999)) (node (lf 6241820755) (lf 8265105231896812109908) (lf 6241820755) (lf 6241820755)) (node (lf 909417) (lf 693631310576697356) (lf 909417) (lf 909417))) (node (node (lf 10671562903) (lf 1116999920173121560) (lf 1062977062656868394) (lf 10671562903)) (node (lf 16711622837) (lf 7822176177757792567324) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441811996) (lf 11006271524) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 9445854497302812360888) (lf 8707908114877520871436) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014032031887) (lf 1116999921515298860) (lf 105014032031887) (lf 105014032031887)) (node (lf 7084401006900703232156) (lf 9150359772062875484200) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772459235) (lf 990895278289027123) (lf 15772459235) (lf 15772459235)) (node (lf 9445881518900173848766) (lf 122056126218266) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11745419427) (lf 1117009265149542484) (lf 11745419427) (lf 11745419427)) (node (lf 118210990497927) (lf 8265096202707324796972) (lf 118210990497927) (lf 118210990497927)) (node (lf 128108608659625) (lf 8781343808202534502408) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277083) (lf 129757942218856) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10268778631) (lf 3195245) (lf 1153043558988234784) (lf 10268778631)) (node (lf 1369129474180087848) (lf 8412526029114077249560) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 1761367) (lf 806229004821676040) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 1044912086343483404) (lf 2056439) (lf 2056439))) (node (node (lf 101165338640520) (lf 1008913529384468508) (lf 8191345268403510935620) (lf 101165338640520)) (node (lf 1126004373065261234) (lf 900818891990007836) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1826911) (lf 15570722920) (lf 1826911) (lf 1826911)) (node (lf 16846250171) (lf 129751902421006) (lf 16846250171) (lf 16846250171))) (node (node (lf 53328528777241) (lf 109963243511860) (lf 53328528777241) (lf 53328528777241)) (node (lf 17114341567) (lf 1117002670025932840) (lf 17114341567) (lf 17114341567)) (node (lf 130307766132963) (lf 1112510067527876678) (lf 130307766132963) (lf 130307766132963)) (node (lf 8658067553) (lf 103365099356196) (lf 8658067553) (lf 8658067553))) (node (node (lf 128105521160329) (lf 1144037463741677664) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012041) (lf 1008916279371497518) (lf 15638012041) (lf 15638012041)) (node (lf 7315742819) (lf 8781388844198808289288) (lf 7315742819) (lf 7315742819)) (node (lf 3326251) (lf 8707601877799440515098) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 8781496940485470027802) (lf 90119)) (node (lf 1044936279962468488) (lf 1135032463510175844) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12175328519692063621130) (lf 9371954891426951331886) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7181459499) (lf 1071931485487185928) (lf 7181459499) (lf 7181459499))) (node (node (lf 11342651529) (lf 3482023) (lf 1153051255569743904) (lf 11342651529)) (node (lf 417811) (lf 900825488791437336) (lf 417811) (lf 417811)) (node (lf 1108007568553951430) (lf 806234502379896840) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056403) (lf 7231862344203410636812) (lf 2056403) (lf 2056403))) (node (node (lf 50029859659795) (lf 1116999920441557020) (lf 8560289157077627813956) (lf 50029859659795)) (node (lf 35738222026805) (lf 9297996768450533867548) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825364418591) (lf 15972810803) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889361469) (lf 738668406630514702) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 10625756967207516225564) (lf 1035935128759353396) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325167) (lf 8265105207707556298792) (lf 17114325167) (lf 17114325167)) (node (lf 125909316706469) (lf 1062970470351863900) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926620958785) (lf 127554355527716) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 1204363) (lf 3178821) (lf 9445804907121590779930) (lf 1204363)) (node (lf 33538124898317) (lf 900805697581842456) (lf 33538124898317) (lf 33538124898317)) (node (lf 6375989263) (lf 8486457142587358347328) (lf 6375989263) (lf 6375989263)) (node (lf 130307900350637) (lf 8560280116893024223240) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9445624768634053771300) (lf 9887652997285959254020)) (node (lf 1515699) (lf 9150539907251877609496) (lf 1515699) (lf 1515699)) (node (lf 1549291054145634328) (lf 12013633548) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 7852433461) (lf 7231970430594467725324) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521691) (lf 878296496611885096) (lf 9445732873716808532038) (lf 51129505521691)) (node (lf 33538661785629) (lf 9298167905236374257692) (lf 33538661785629) (lf 33538661785629)) (node (lf 9371954918371161194702) (lf 107764152565792) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224653533) (lf 990869989521440782) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414894044026257412) (lf 1026926277485690944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1597507) (lf 8264925065921484406828) (lf 1597507) (lf 1597507)) (node (lf 9003074085041038983332) (lf 9445363544462503018504) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1157564758855778496) (lf 122058407919676) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 130849266024480) (lf 13221568645)) (node (lf 129754989961380) (lf 7822176175558769311768) (lf 129754989961380) (lf 129754989961380)) (node (lf 1728595) (lf 1144031966519083094) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 90169349013516) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171597) (lf 878307490654584856) (lf 1071964470836232234) (lf 1171597)) (node (lf 4362543157) (lf 900806797361922076) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 16577052686) (lf 16846119067) (lf 16846119067)) (node (lf 2040055) (lf 8781541968785162420236) (lf 2040055) (lf 2040055))) (node (node (lf 120958896808076) (lf 878300894926897196) (lf 9445804943405474496604) (lf 120958896808076)) (node (lf 139100906021021) (lf 8265006123018195828766) (lf 139100906021021) (lf 139100906021021)) (node (lf 8657838113) (lf 1062947929356861476) (lf 8657838113) (lf 8657838113)) (node (lf 115457138711704186634616894) (lf 9445732842930482954254) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8412490009117514285188) (lf 136352865214584) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 8265006130714777223212) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 122054918258696) (lf 1908841) (lf 1908841)) (node (lf 3244301) (lf 130855172161606) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3342687) (lf 1044943972181000224) (lf 11208351879)) (node (lf 1071961176664227982) (lf 9150359763266782461976) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7852433477) (lf 9298276029010826690656) (lf 7852433477) (lf 7852433477)) (node (lf 1056873) (lf 8191048000041778364428) (lf 1056873) (lf 1056873))) (node (node (lf 14429708439) (lf 878297595318222876) (lf 8781532987974186729532) (lf 14429708439)) (node (lf 16711622825) (lf 6862963500321660567580) (lf 16711622825) (lf 16711622825)) (node (lf 121510733455517) (lf 12617932860) (lf 121510733455517) (lf 121510733455517)) (node (lf 8523849851) (lf 9445804899425009385484) (lf 8523849851) (lf 8523849851))) (node (node (lf 999886538786652302) (lf 109964250431534) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 900822191330246696) (lf 4362592303) (lf 4362592303)) (node (lf 8634112179769926238370) (lf 999906881429028932) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841377) (lf 11006148640) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8486285992611741450374) (lf 1026938375871692886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 9150548925446248644652) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899561) (lf 882780298318970888) (lf 136904835899561) (lf 136904835899561)) (node (lf 3244321) (lf 140753461313646) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548883) (lf 3506485) (lf 8191237158922709663770) (lf 548883)) (node (lf 90068884478223274941366282) (lf 1135033563021803622) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695883) (lf 9297996781644673400884) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 8781496930589865377800) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454317793297612932) (lf 3473779) (lf 990882084149346340) (lf 7379454317793297612932)) (node (lf 1466515) (lf 9150449835259330035736) (lf 1466515) (lf 1466515)) (node (lf 9076798001593970114710) (lf 882803942382665736) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 8707601870102859120652) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957988797898440714) (lf 878297595452440606) (lf 8781695121958818873412) (lf 85232590957988797898440714)) (node (lf 33539064504365) (lf 8265006121918684200988) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664121374) (lf 17181335680) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658288700) (lf 891790796242812942) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2885984291) (lf 878307492936286266) (lf 2885984291) (lf 2885984291)) (node (lf 8657575997) (lf 9150593959243499175976) (lf 8657575997) (lf 8657575997)) (node (lf 134705812644037) (lf 76974940848136) (lf 134705812644037) (lf 134705812644037)) (node (lf 141304359002305) (lf 12616957994) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597587) (lf 3293509) (lf 990882084149297184) (lf 1597587)) (node (lf 3020201997) (lf 9150287705672744402968) (lf 3020201997) (lf 3020201997)) (node (lf 1958095) (lf 8486511185782886891584) (lf 1958095) (lf 1958095)) (node (lf 130307833233580) (lf 8781650052977196253192) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 774704907278172292) (lf 3383707) (lf 8707863092075386617892) (lf 774704907278172292)) (node (lf 2023609) (lf 8486511163792654336024) (lf 2023609) (lf 2023609)) (node (lf 6376104027) (lf 806234502648332300) (lf 6376104027) (lf 6376104027)) (node (lf 16712114357) (lf 8781496932788888633356) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537319477261) (lf 878307491728326696) (lf 8781713137456840015942) (lf 33537319477261)) (node (lf 95509714830349899919687724) (lf 9372062967922403770396) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 9371954918370892693662) (lf 122057803939872) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 139104664527037) (lf 8560136005003482988558) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 99517413499043) (lf 1116999922857476160) (lf 99517413499043) (lf 99517413499043)) (node (lf 1614019) (lf 900818893063749676) (lf 1614019) (lf 1614019)) (node (lf 131407277777123) (lf 7231763262812585050120) (lf 131407277777123) (lf 131407277777123)) (node (lf 3252619) (lf 140750105870396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 882795696314450053) (lf 3277145) (lf 990895278289027104) (lf 882795696314450053)) (node (lf 1062952877763625100) (lf 8486258962213521129496) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698586323) (lf 1117018065336205412) (lf 14698586323) (lf 14698586323)) (node (lf 1144045712696983726) (lf 108861046964236) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 963877532842246168) (lf 1153030364848504874) (lf 1204243)) (node (lf 8120705081) (lf 9150296715071022415900) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 1044933529370951694) (lf 53332555767837) (lf 53332555767837)) (node (lf 2039929) (lf 8707854071681992327180) (lf 2039929) (lf 2039929))) (node (node (lf 34636831121423) (lf 109962706640940) (lf 8781713156148537688168) (lf 34636831121423)) (node (lf 106115557073053) (lf 9150593953745941037086) (lf 106115557073053) (lf 106115557073053)) (node (lf 17248821469) (lf 103358119960618) (lf 17248821469) (lf 17248821469)) (node (lf 141304358887615) (lf 10335027226) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 3154452519) (lf 139651400097918) (lf 3154452519) (lf 3154452519)) (node (lf 1026937276495052932) (lf 963880282963492908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047274537) (lf 140746616209416) (lf 7047274537) (lf 7047274537)) (node (lf 3162383) (lf 129757136912476) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7305658333200028598407) (lf 3424613) (lf 999920069864292384) (lf 7305658333200028598407)) (node (lf 4362461225) (lf 7084333434206809341976) (lf 4362461225) (lf 4362461225)) (node (lf 134705007206597) (lf 9372081032898448162936) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007699) (lf 738667307118886924) (lf 1007699) (lf 1007699))) (node (node (lf 1677910025) (lf 878307490923020316) (lf 8781695117560772362300) (lf 1677910025)) (node (lf 34638710399019) (lf 9150359765465805717532) (lf 34638710399019) (lf 34638710399019)) (node (lf 139103322218653) (lf 13289021510) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114833147) (lf 9529802766) (lf 17114833147) (lf 17114833147))) (node (node (lf 18144022470681) (lf 1026927929101942830) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 8265006128515753967656) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 1062957276212330564) (lf 57731139018789) (lf 57731139018789)) (node (lf 70927023808577) (lf 13288128544) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 57727112224777) (lf 1144031966183538774) (lf 57727112224777) (lf 57727112224777)) (node (lf 110514274869385) (lf 9298276000423524368428) (lf 110514274869385) (lf 110514274869385)) (node (lf 1117020816129425576) (lf 1044909887320227848) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227941) (lf 990876586591125530) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 9445624763136495632410) (lf 1138821)) (node (lf 1417261) (lf 1144050657881211000) (lf 1417261) (lf 1417261)) (node (lf 1794187) (lf 9298023806540972556346) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 8781532959386884407304) (lf 1941613) (lf 1941613))) (node (node (lf 352267) (lf 3408249) (lf 8117414159328276348964) (lf 352267)) (node (lf 103916265447589) (lf 963880281621315608) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967255) (lf 999873890375589896) (lf 8120967255) (lf 8120967255)) (node (lf 8121131109) (lf 882782497342308364) (lf 8121131109) (lf 8121131109))) (node (node (lf 6862900449933387776138) (lf 109964250300446) (lf 9445804930211334963268) (lf 6862900449933387776138)) (node (lf 68723570860077) (lf 9371810766343270563868) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862871) (lf 846761396367941658) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768221) (lf 6936714440123032567822) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 1017911383462019235) (lf 1035935129162006586) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 141300197744829) (lf 9150611973642008690728) (lf 141300197744829) (lf 141300197744829)) (node (lf 134706081079461) (lf 630578717441228808) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224751841) (lf 14898937898) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 872488965) (lf 3227975) (lf 1153011673150554144) (lf 872488965)) (node (lf 7315234829) (lf 7084261376612771282968) (lf 7315234829) (lf 7315234829)) (node (lf 13893165199) (lf 9298276011418640646208) (lf 13893165199) (lf 13893165199)) (node (lf 1957999) (lf 9445777875628221857800) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105863866925062) (lf 107213926793227) (lf 9445804912619148918820) (lf 9961593105863866925062)) (node (lf 1564839) (lf 8486529178191163850776) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 999897532962947084) (lf 14967087323) (lf 14967087323)) (node (lf 16443547861) (lf 8560172032700990390284) (lf 16443547861) (lf 16443547861))) (node (node (lf 103914386186381) (lf 1008913530189774888) (lf 8707863122861712195676) (lf 103914386186381)) (node (lf 106115557187757) (lf 8264898036627138740254) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010329693) (lf 140749501890592) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345131196) (lf 8707745986390446866446) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905692598437) (lf 116561655914580) (lf 125905692598437) (lf 125905692598437)) (node (lf 1613893) (lf 9297969755648862617644) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 84671522357256) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178761) (lf 127556503011396) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 990899676335603744) (lf 4764803079)) (node (lf 7449468943) (lf 6641602569237720039448) (lf 7449468943) (lf 7449468943)) (node (lf 14698569875) (lf 1135043458961997944) (lf 14698569875) (lf 14698569875)) (node (lf 9372022478413690945710) (lf 129751768203276) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 945853788618670227) (lf 1026927927625547800) (lf 1153042459476590634) (lf 945853788618670227)) (node (lf 12953526453) (lf 6420223628153316507676) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 417824) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 136905641238713) (lf 8707863078881247084556) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 86441664369572614550798358) (lf 1026915282369413164) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100905971885) (lf 900814494748737576) (lf 139100905971885) (lf 139100905971885)) (node (lf 7181492323) (lf 135805658841130) (lf 7181492323) (lf 7181492323)) (node (lf 9445881521099734106334) (lf 107762474844186) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11745435815) (lf 1026937272601968724) (lf 11745435815) (lf 11745435815)) (node (lf 12027736546106338197510) (lf 1135017068803883052) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032745) (lf 8117261021547782684680) (lf 8121032745) (lf 8121032745)) (node (lf 3326223) (lf 129757271130206) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188972292462395396) (lf 3408231) (lf 1153042459476590624) (lf 1188972292462395396)) (node (lf 368681) (lf 9297942723055982067736) (lf 368681) (lf 368681)) (node (lf 134154714497220) (lf 12013600776) (lf 134154714497220) (lf 134154714497220)) (node (lf 2007267) (lf 891789696731185164) (lf 2007267) (lf 2007267))) (node (node (lf 10268885128) (lf 954870333855924252) (lf 8707755023276515573828) (lf 10268885128)) (node (lf 105016045559963) (lf 900815593455075356) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232520860) (lf 16577691740) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17114816747) (lf 120955809267726) (lf 17114816747) (lf 17114816747))) (node (node (lf 53328528793625) (lf 1144021519413788718) (lf 53328528793625) (lf 53328528793625)) (node (lf 12953575611) (lf 1008916278968844328) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280612) (lf 1153029268759904324) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 8658067577) (lf 15838576672) (lf 8658067577) (lf 8658067577))) (node (node (lf 128104447402149) (lf 1117015862219309152) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012101) (lf 7822284274044454305838) (lf 15638012101) (lf 15638012101)) (node (lf 1117020815994978472) (lf 6936714436824497684488) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3195179) (lf 1153006175592382490) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 9445723842328297963546) (lf 1138823)) (node (lf 7315234859) (lf 6346382606463792283672) (lf 7315234859) (lf 7315234859)) (node (lf 6375989319) (lf 1117002671636545600) (lf 6375989319) (lf 6375989319)) (node (lf 8389500973) (lf 8560181037701221892104) (lf 8389500973) (lf 8389500973))) (node (node (lf 1155085) (lf 3187075) (lf 8707745998485074772004) (lf 1155085)) (node (lf 1098979476296319140) (lf 1144024266716463128) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6510256153) (lf 1112516660436992008) (lf 6510256153) (lf 6510256153)) (node (lf 8389566549) (lf 1044912086343565324) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618172539877081226) (lf 1026907585788018718) (lf 8781641079862801956934) (lf 8043618172539877081226)) (node (lf 68723839311925) (lf 1144024266984898588) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202699612375) (lf 3422896160) (lf 140202699612375) (lf 140202699612375)) (node (lf 139105067049149) (lf 8191093037137563779086) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 55528894308389) (lf 954870336271843392) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231151800) (lf 9372080988917983051816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041039229092) (lf 8117197971152999383048) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 1157564759124410592) (lf 17180917802) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 4630618117) (lf 3195211) (lf 120952453414944) (lf 4630618117)) (node (lf 130304812884133) (lf 6346436649659320827928) (lf 130304812884133) (lf 130304812884133)) (node (lf 1695945) (lf 1144030867007455316) (lf 1695945) (lf 1695945)) (node (lf 69826438291503) (lf 78074720927756) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 11745353871) (lf 878296495538143256) (lf 1071960072789655594) (lf 11745353871)) (node (lf 2023591) (lf 6198817663272125448220) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 1153019920293822476) (lf 14967070931) (lf 14967070931)) (node (lf 991351) (lf 8117459182130410602508) (lf 991351) (lf 991351))) (node (node (lf 103364630364300) (lf 1116999921246863400) (lf 8781695135152958406748) (lf 103364630364300)) (node (lf 103916399665309) (lf 7822194193255813709854) (lf 103916399665309) (lf 103916399665309)) (node (lf 70925010329633) (lf 882803944261713956) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872510601273245884) (lf 9445624756539425865742) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 125906229502117) (lf 125357748478052) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565910645915652) (lf 9150422824656682041388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266394310) (lf 103363220307976) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293449) (lf 120959567364166) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3211615) (lf 1071964470836232224) (lf 9597689991)) (node (lf 104465350049934) (lf 7822194189957278826520) (lf 104465350049934) (lf 104465350049934)) (node (lf 5704933445) (lf 9150548947436481200212) (lf 5704933445) (lf 5704933445)) (node (lf 1056879) (lf 6936669403027247153164) (lf 1056879) (lf 1056879))) (node (node (lf 10268893319) (lf 1135014318682636312) (lf 1071984262045827114) (lf 10268893319)) (node (lf 12953526441) (lf 8412471988117571960860) (lf 12953526441) (lf 12953526441)) (node (lf 123709890978005) (lf 12013830180) (lf 123709890978005) (lf 123709890978005)) (node (lf 1153058410315284664) (lf 8781695091172493295628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076303) (lf 1135014320024813612) (lf 122606218076303) (lf 122606218076303)) (node (lf 9298023808194401697964) (lf 9297933724652820332584) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789603) (lf 990895284127760444) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 127553684439066) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503515811) (lf 1117009268907638868) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044231) (lf 8412670155297269645356) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835915977) (lf 9445426594857286320136) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359007) (lf 130857453863016) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11342520455) (lf 3309933) (lf 1062977062656868384) (lf 11342520455)) (node (lf 1466419) (lf 7084387477402337886232) (lf 1466419) (lf 1466419)) (node (lf 6376054855) (lf 74770213502984) (lf 6376054855) (lf 6376054855)) (node (lf 2023651) (lf 1062926485121400844) (lf 2023651) (lf 2023651))) (node (node (lf 12349284488) (lf 1026906486276390940) (lf 8560280149878373056580) (lf 12349284488)) (node (lf 9224227824150620029082) (lf 9297969746852769595420) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701911) (lf 16577790056) (lf 69825498701911) (lf 69825498701911)) (node (lf 16846119099) (lf 130851414065166) (lf 16846119099) (lf 16846119099))) (node (node (lf 53330676293661) (lf 109964250480692) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819325103) (lf 1144024267790204968) (lf 12819325103) (lf 12819325103)) (node (lf 128108474425541) (lf 1153030368271532102) (lf 128108474425541) (lf 128108474425541)) (node (lf 8658067521) (lf 107763145932836) (lf 8658067521) (lf 8658067521))) (node (node (lf 828755251310133384) (lf 1035953271707844708) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044945627757707400) (lf 1144024268192858158) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8255283307) (lf 9445471630853560107016) (lf 8255283307) (lf 8255283307)) (node (lf 3178801) (lf 1153006175592464410) (lf 3178801) (lf 3178801)))))))
set_option maxRecDepth 524288 in
private def p37235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a3e3598736a51b00dc051528b8d9a1b2429852898d9a1b24293528785661a342e047d981421f0c3e2889f11421f643dc810b001201da942c03700ed1f7644187dca5070bc481d4725808e023a38cc7190e4a1a4232bc25f0cad4a0654f84a318b149fe0f18260a4fb21fc42c527b851e0a34019527983d6068a93bc399058549d62d983ed07c920164328804804f009c00c80aea4e707448ab487f90ca21fa297c2e501f914ae297840b0a5549c620684150a5149be0728488a3cf1b241c191e68eb71b243ad526d868a1bd439b526b85ce081a509c6e70d821d9431e874493630a2416d829c85f70a2c17d49ad936226b43bf8a12a4d3063c8b647cf8f9e499e44f87b6a4cb028c3e288a10f7201d2422c845080d0bee1c082fa8dbf1b1c36f52638136489a23dc6c708f549863e3807724bf224c3dd46e38d8e1b8a92ec25f03c61932904c417081e14b448d8526915b4824456487d914221f28c0c6c72301495e06e925701f148ce04e809b246547a68f48292a4b70ba48c05201881e111404c809b0112033248dc09d01360dec0738164917722ec4d1891b11a122ee90088bb118948060c09200a4b3037407c520781360de490342f585060bd292bc09d0136495615682a902c9490e04e809b2485494e45788aca4a30724124524f8d8e0b9c36e524d896a054c085524b85720e8a924d2350145491e3e88829914220a2922c6ad2399490e1bd83a3055a0592920d1710f8548fe1d49237807e48dc050447b8bd611ea91ec0e72477113424552398752028c91bc3bb246b1f3440f8830a4670e1412f82bd02c948c641b88930fa548be78282531ffd202e44c880a902f22bc40b48bb82f222ea48dc1750302246a916c1d704be0aa4100522b82563d5a6e8c12b1ba148a60ed85c2a44f0de490c52259eda39340918f56a447048c7b152218afa1a4290fc16b0525487636385e70db9479636391e4a4370dec1d1521983ae097a90bc6870e7148561c38650a3bf477c3c287831345481635a829ea36b0a948da87e090230e0c90247b38f662042149c2810525484e36486ef0ead483e04e8099241e484c72981231eb9484e04e809b02a20534774521185120d3416b86b50539483e04e809b1dd648367b9920b82a63d3a904c8af112926c63bb878513611fce44387f2a40f0e8c155825ea40b027414586fb0605480e3588738a40305dc48842a185120a828ffc6ef0e6d47f6122862b0391477614482d705393d560918f5482d7202444b416782ce0ae40b551db813a02648ed91dca3f706148fcc7c523ef22843f251f58d0a1cd27f8cff105e241028f9c6b50e71208e3d98822a3bb027404c91f2a3b7476c8ee51f3a3b63d6a8f8c37d074547be80d8ecd024641c28f6c6c70d5647ac15586dc91131b1c35782dd0db91ed63da88890ce147ae2ad85c2a3d32084404c8a71011479e37d875a90eb22bc43a51e58d521b72442c8871109478e0988f4ea3c31ae414f51df935a1e244fb40eb81d60b0a8eecf4f0262390a8edd1d91c8a049c72851d98256048c7b851678516459a8ebc28b0d921bec348429b85120a6a14fc289053d475604c8029002e07240e3835704950bce375828305e5459e37d916684cb1bbc3ac426384c60adc13251d185ca47428e9ca67093a297a8e8c0e101f5473e531861d1559079e0c981e6a39b113423b473f897a046214cc28905311cee39f86750e75472e14586f50601472636680e1089a12228e3c6c70d562aaa8e2c28b05f5470e36391c297132a3430d8a9096e31acc39e4b6d8d8e2e225b5c6cb03be158c2e045a796e22db42498b6a8b4319d43438474874b168433b85a681ff118c77b40f781fe0ab407b43a1874a0aa41d051c385ce1ab4370420585ca03f415e8204a3831adc2ce51bf8f2a0df43ad51bd85ca081a415c893105546ee15b839ca3730b8c371484b9052228442551b780960f328dac89910250f961d883e4a3671b1c23dc2e70dc5082610482b90eb911ce239867908f546c633a868708e146b63a6854d0ca6105429342098d92122434387568407080c155820895570b9c3704aa7a35a2a9c5558491156146be17486e297130ba43704b85a35e2e245c78491170946be8d78b8709262e0a8d7c497093a2e028d6caa11552124c5514aa1892e127455051ab83c6156c2e051a98d561b6a400c7c511422002107c097041d469e44f87f4a34b0ea42b6803b07791ebe05187c70f5e20ac1de51a385ae0e7a8d0c7c9233f220c42b519d875215cc1de519b875215cc02083bca3331ac434847fb807207bc03b47b18f621fea8cbc60b0835465641787f190ca1fc28c9c4bf0d214646305862e8fef22843fb518f80b2463612b80b6a31702dc8b7d16f0fed4626261841aa2db00f48b680a38122028a8c3c04103d6461602b8076a307181412a820ea3031aa436f40b7812602da8bfc2e703fd45f617083a29067227c419517b8fea227c3e1517980b202da8b5c3890dde45aa8bbc097016e100c10751758f8645ce44f87cea2e3227c3ec516f91421f428b6c1a50f8e1fbe44987eea2d71b2428e878d0eb545a636581db0585459e1c18302a2cb10f406241bb835a06ec019516385c203f28b0c6c90c92457e0f185c4973317242e98b98a2bb076c2e0515b8b92154c2bb515981c212228abc5530b5945560d481b50065) (ReplayFast.packedGroup 6 0x4d360c7820ea69716cc1f053498a6a135a8c4c43923114d1e35b859ea68b018c019534384a64d0c3e880b6a6871fdc049860104a6204c008820ea6831edc41983d4a317094c8c59274a67f00141dd47fd8ffa083a99ec85109ad1ff63fe8844a677014c8c65339882a19322c0c1950b0121964328876a66f118c1df533584b2083a999c03f2663118c1dd532f880a1362996c5870b361a42995c55b0b3d4ca62d583d6a64f014c03a52d7806e0282966c03f07754ab623f91aca557014c05a52a9846e4a3294ec43507c516062c085af0acd4a4621b8069018949d63008253042149ce37d838305f9493612b9178911f054c447923f801202d291bc5b307c947fe034886ea35b01641ea518380a61f0c8b980b6a2af02dc005820e9d2b10e48ff4aa1812248da457c2351d29229e04892cc914b0ea496b48a1812248fa44fc43923591ebe1d487ae9133184c94e489388724aaa448c4392559223e04a924c911b1b0c939488b8d7611da104c6c90411221e2518aa0841b025c1064213812e084a441c6c322ad16b636185ac87770ea41dd4215812e0852108c09704211b4e04b9182877f0ea41df43b987520ee21dec3a907791afe35f86d28e8f1b043a347438d821d0a3a2c6c10e89044604a811082130254084410f812a043a086c09502190f4e1d583d287b30eac1ec43d787560f5a085c095021502e604980b885230a04148429585020a52059c093016502d604980b487ab0eac1ea40a181220282052c0910149029e04880a690e30a2c954486f886a49d2434c4392521210644c8840854b2264152481f913221ba3fec81f0ff91f5e40f87d69027228440947ed91421fb2424c869109121b6443887090cb229c445485d914e2292427c8a710d9206645388188fbf22bc3ef481d90ca2072426c883109d004e4498012908f224c4264837912620da225c89f08951eb644f87ac8f57227c3d54843913e2172338c8910ce121064468670907f223c338444b908e112a203c843080d20f64208406902720fc20347ad907a101a152c8130549004e3d680128f571eac0095325813a026c0b351798846024c8bc5323808e0f3292dc6c724b5284e1b98a12a4531b2c914526f88aa49ba132c6c904c94876173921ca3db17648f651eb8d9647aa8dfc6c9237d1cfe04e873ea35f1b1c8d751a98d8e46a28dcc6c723712aae3638aaaa3571b2c8d5411b813a046a08bc09d022d047604e811c823f027408f43e987620fa21f0c3b107c1459604d9164818b026c06247578d921d5a181c28b06050c0614583008ebf1b243af47598d921d6208cc09d023111661d98458815f026405746e18d8e1b8236ec6c70db91b6e36386da8ebb1b243ae40d7851e035a14ec2890539170e36585c2a2bf1b2c8af45c58d9617122dfc6cb0b7d4576365915c8b831b2c2e043e787620f9a1f1c3b107c5159e1da856687930ebc1e443cf875e0f3a1e6c3af0799065e1468196a2b31b348ac44878d9a121a247c6cd091d12263668488891b1b34246531d875e4c72943c683250d471e2f391c6a36f0ebc8db532188b613d2431c88310c54c7e41487b8a63b0134237859b079d4c6e21a841aa60f12ec983531988fe101c1ea883f114220d298bc57f0b1e1a423d7c03f047615cc3d75315892a01d23e0c81f0f814c4e3588736a6231c2426c530f80ae4a12986c0f10a86062a0e6c0571fdd07160e6801b03894c2e358873ca613113c264415b82b60b0a983c4b90d214b6601f87aea4fb002c0394825a4fa188a40ac2a5104a20523edc8a10fb51fa696c87e8a60b0b7c1cd51f789b2062c429d1f710a54c0e2fb85f50ab61712801c24b03990f2e1d783ca9cbf400c7398e5f024e3aaa801d303024604c48015303a09e04ac7f54e95846e3a52980c1f300f14bfe3dc87c591421f1297ec1b704054bee1d9841aa5f30e4c7d750bd846e087485e52f7875e01341e652f5806e4b7a74ac21f1d29215e42b888310594aee25b84f49737127c26d4b918df21d6a3ecc0370fb11db65cd8b910eda2e7a3fad2bb0fe94bce154826085ff0a2c1c082fea5e31f1445087b91fdf03c403a4e5d9cba04bc09281331cc939767f78135025a39727f7ce7902523fba977c927129a09bc4a252ed818e3962975d2950a554ba614582fea5cf4a640c152e585560982971c0c71dfd21e644c8878a5b7005496d52e1889a1a4296fc1f32309222e4458670a5bb008c0e352db8046070a586c49b16194b6644187bca5af00fc2b687aea5ab150c26b52d383e64b4607880788f77053429e80f1030901ee44987bb00f301ec0008078a59f0fdc22252cd88c648fa965d16305c24b2615c839aa57f0ebc95f84f2a58f11bc23692b2a58b14f45e352c381ba458a960c7c92532062a95fc46f08da4ad291ec6cd2479122e29386cd01ce122a95eca79062629fa95dc89f104d4ae60eb8260a56f20a43f242fd85160bf23f5c81f0fd54ad6959841aa4771b3491d52b38c26184434852b1871a061a8ffc4b7252247fc29652af805e106a956c7550a594aae3a68652a5531bd417e52a7876a1a42952c53d254703c40c55267a4ce1fd2950c2e1073514de29b84d89037220c40d529f846a08cc76247cd903e1f3294ec7490ca54a6e0788182a533220c3f452979142214a94ac6cd09154a4e25b852ca52312dc3a6854b0a59)) (q (ReplayFast.packedGroup 6 0x2de2a85c7c3014554262178444aa0f05242945467a8ce1f2291fd23f0215135e8d084d6aa0b018c1f1545d812e5172a81c05907ad540601f94aaa9ff11fc25344db90ae136a430c41f08fe2182a7ec3bb10ae135aa7dc21d041953e63008212a9ef015c1ea54f5825653ce01f80a0a9e3005401084bd0272047439f80af09ee0e041a28870a9df07442e581f4a9db1d743ab82a90cea1b7aa75c5eb155553a62f38200a9cf130c08d41dd806649ec0ee82c2a9cb1bc4379841aa9c702fc0b6437386e61d12a70c0150046072aa6fc255042153761fa8063246d4b661d492d8a9b71bb417a54d98d3e134c38754d78dce1d12a6ac6750cf2145c24482b90eb5534e1b48394a9a319cc3408476a99f0d644d854cd8d6a26c2a65c60b0c615326377875a8a6f12bc29b54c7896e10e420d54c5807a08ec05154c380020282a60c3890ebd52fe22c93dca97b1034938852707121d620c8c19103a6083aa5dc60b0c594fee30593fb083552e625b9496a96f105431754b5897a13d2a59c7270f5152c620a84f4a95f152c9ab54ad806e52ae09880a0a95312f408e535788724d5a9a9d3530f6d101e203919f09a9529e36385eea7bb18d431786f127b9529620a862ca9471a2c30a54a18c1e1834a4fc46f08da1a42934c22324d152760f7822322d9526e39384f2a933063c0d25497887614a2a4ac5cf261d524e2588812a92345cc3ff548f8762157c2ad803307ce0f94219926ea91b152c27b5459886647228cec3b128b11fd602087f52339522e21983e4a91345cca355487898605b2a42c03b2661462e10f84232315520e3058652a48f00ec21192ab248e0ef2a2fc6b928bd52060d2947f801601daa31c03b28c551462319450a8fb00e49a0547b88fe142a8cad195034951e601d947788c64b5442b83baa8eb1f0403b5463a8c6461aa39c55b0d2151c626084bf287951be0208573077d51b630087aca8d7016421180b4907b20dc41e546990a24b52a33d19f25a9519696a885110aa45c4415810b00060eeaa31c7b90ae620a41de54618fae4ffaa2fc1bf0535501e0789406a8bb180440953eb87f64faaa2dc50b08fa0f8aa2cc4352569515e12b80b8a8ab180410f820ea8a7180410753f5823a4fd408c5451a8a20eea8c6c4292319514642b9372a89f0b3435f544d857a098237dc4f709ea1acc378869087071bec1c18758a89712f40b683810239512642e870ca88f213441c5445889a11d23f4c7e90309510e2d08614a88301b42e083e0a87f131c262943d8b061654348543ba6e64ffc3eb885aa87312441ea543789262942a1ac4232867052c955540780a6501a96ac46325a950c60ef8563032d50be073848c90970eec42584a6a67b12c4a0b853922e24cf2a16c6b10b3d50ae21287ac90c3048c25a814d0a16217c43087db106e042c00483d4a8534f8c053542786fe0bf2550c1311541509600586d2a84712540c2542182c2058c161541f88aa4a529b9c53926e54b5e96b81cca683073402b841f08fe4d02a0ec41b023a1bf417e541b896e13ca96bc7b90f8a4b5aa0cc2a902d1505e0a684b502155056302820ea827019403382c2a6531084994415b82ba056aa08d3df0835503e939811ea5e3014c97847dd8962052c3ee810a95430eac550540d80460722a05d2ff039950268b780b8a6370ec498d540782a214f49ff9405830a500e94c87d4a8031edc8b993ff884e054405a53fd87020bf29fdc3b527554fe602c84230296048c9fbc0b522ea02828c4c60b013a46229fac38110e14c9e0789326a7e700fc2b693f1a7c6028291bc435246d45de129818f22ed4fbe1208049015d4c6e305931aa7db08bc05153bb8d5e4eea9f5c58b26454f869f09178988716ac6214aa188c62a829f4c42702a602e29f3c03f045e15bc9f2c0a327c748d41de53e18fa21f1405153df8c1e4f763068690a7b71ae415053d987ae09442d48650a7af088c99a53d5906e21529e9c47f07a94cd6302818f26694f46048821d0c0a4a343e68844a79f1f1c92f930ea79b4c1c348860f08354f2e2c583c908da11bc98386910c1e4f029e4c2b904c94f1e04d843d0b03182c2c68580a78b15a41de53c39026217a9e0c3af08354efe99d93bd8f9e01ca9cfc427273d4eee16e86dea77300b40e353b78b324bda9dac22f03d64ece9d0930ea7630b7414e53af87ae48c48bc45818b024eaa9d6c6250835213e26286908aef21dc4278576a75718b497dc72d0e364c1c97d8690a7530dfc43853a7a7424bd29d2d2ff01414e8e117918727434bfc946539f82a602d29cec7c322e64e129cdc7c5014d4e66393862ca2af1f2c3e187b122e6455a9cbc00b016d4e5601e818f014e4e4e8bd86d2a7234e149c7c7d10f8a02929c6c75f0f494e2e3e180a6a71301342cc83cea443162491053878ab6170241fc57710da20fa9c2c25322f14e0e3c58738a7031034317537fa2f6083a9bec06505854dee2268488a67710a499d537983e601dc98f83baa6ef1aec4d853758962043a9b9c4af09ad4d262579348a6e31f34050536f8f8602829b6c3bb1066209a9b5c56f07794da61bf92e8a6cf142c9b2c86310714d8e3598738a6c320cc3db535f80764d764159330a6b7094c059535990560eea9abc74d0a4d4d56128820ea6a745cc05a47dd8fba1f5405a535188b60eea9a7c7030c45) (q (ReplayFast.packedGroup 6 0x4f6602c917310664f6405b5461a55a0164a30883aa8b7015c23f936707a94f2e258812702154c460998539095e4c42971c12f014d46b61f583c89a1712bc42191730a724ffc0a8805128b53426419917300b246b405a847d2a0d06460c88882883b015c1eb420983d601da021c043083a08246848dcd07f211142a4956e9a13082402192e30a923f6420f8fc707d610742138eff00d20f9404d854f1fce342468586670cca3f7c7f185b127954bb611b80a2a5c7082420e92ed1cb211141f592e2a5db08247bc841d006e4bb405087c724be11141f581cd1f8d55a61c99542a5db08247bc8043083a0484091812f1ec63eb425e84f70e661cac7f18fe70cc211141fb8fde84133de40218fbb04123f1c20f8fd9096e15249768e59007e55a46e680571fde1ee43e2882901420eec990c121264155a61048fc70846032477f52ed84124b8e7e3842325c508267dd8f79008655d46e6803b01e2082472c92ed1fbe07cc03c87b90f7a20a494c91a526d63f8c7c593ef018e048409e81391dfe3eb47b1838d0296060a976c3f10086107422280c70a924bb2104cf792aea37340788fbb01ee010c20e956907e211142a4854f1fb23f9c2138eff00d20f8c104866507262a7c7f18a870eca0e843998a9caad303c47ef803b03e601e43dc87c52ad2028aabac0c907e610740218eff084e3f642a48444aadf0324976cfd9084e3bfa021cfd100863f1c2118eff0192031c6e68e591ef24b5e01b813125ad03ee1dd885709a9010e0218fd9084e3bfc06480431fb2109c77f80fb25d95596226944181ce122207dc0fb1b9a3f4401b944126e2116c0218fd926923f4207dc0431fb203ec7e8527d8b1a18d207dcdcd084e3bfc93e8fe32aca3734034841d07d64edc1e483e51f16160c2c58fdf0b8245740f782bd055603ec7bc946f81e2291293ed56f006a51bc7dd83eb0792012c02685691cb23e2c11d9441014e1f1c3e4925f25323de498680f104f649f48b6546f884e51bc77f556f884e3bfc55295659f7651be9768463006e0eec416919f269251060988f78954b0fac1e540439fa251047f1956f00862a9472c946f2a320f2c7dd551988c65462a37c3eb1f76118cab24aa580863f8c0658dcd154a0fc41f58fdf1f764694231957a954b0f2c7dd84632ae9010e7f1946f0a6615347bc8fe70e0a55fc72c8043009601246e680f71f763e2c07884630ae655d455283f1074955fe01a84012afb04c4abcc4d926e34dc442d546fa8de118c7dd83eb2af951be7f1957f0086012c024946f07e255d2a37cfe31f163eeca37882d109a55e47ef557f9cb255fc7c5804d1f765596ab29238aaff0664abe83f307d6013aabec41d088955bea208fe31fa2107422d847307d655f41f1848308ea1adc1e691b7006a013472c8f8b04761114299956f1ef155f623983eb0b4251047f18fd1083a018c6e684450a9a3de407b8fe7291603c4abbc70515395106a208fbb1f3a3f4423984632aee0fcc1f88dcd1fbe00ec1dd957b905a2134abccdcd1ef203dc2a180f1154612ac2a686d11fcd55de231841d2ada3f9c2a08f792aea032c72c803f043a55baabacf791b9a03dc0788a94aae7130c241957181aa1162ab7c4010262135aab6c54d088951067ce8fd1083a342468583eb276e3e2c22285331ef255b42c59440aadb10048db83cd0792396401a845b0262088c26bc4d7014d51061d8858328e21654a20848327be11d420d801707955106a209538aad71acc23a5569843a3e72ab3d241014155961158f9caac71ca431a5561896e152ca4d555f8262557626b80a4aab70fb497b47438dce1d0aa5ac13929695566043852eaaaf057c08f555584364312582c2f11609554e07b8886aaa3022407b551daa3a3f72aa7c129111d553602583ceaa97015c03a554988420f525eecbeb09422f72aa3c03b264d5516056824aaa87151c0c5439f86fa0e7aaa0c12329e554fe034843707c54d2e21a934a873f0b841cf553d81c24a52a9dc2b9055203f2a9cc44107c54abe957811ca81b0054a06526580a600dc9325537805a0722a9ac423235954ce03d87c6aa23054c955548b89d61acc39a4bc18a3a0e243ae4bb9827a02ba5dbd295291612225d5c489110d064e0c98411082e0114030803295cf4cb4193c04d079d0c561908327062a302a572cae716fa2b941838ae896fb2b9c185831117592deea888b7d0b9a2dea573cae717560c745dc40df81be2f2c5db83071781037e06f8bb906262eb206fc30d063e2eaa06dc0df01b600caa98c03b00e954be01f80a2911f45c48b98427111d54b62b683bcaa5707b40f58dc8aa5315f49835527a63e46129f8c03f27e154960728032aa4716e41f455218d760a7aa8fc7230d6e13ea622c053016531066208c451532125c54d4c45893612646244c4198822a5c2518c4498330a9c3704af186560c4460c4aed95da186c578551d9f123ee49f38e56aa3739547db9519846e48e2a27c69b289d545e350832b05261c4ca8ac7b31155544e40b88a2aa23175c2e78c52a47300fc91c550f882a102ca86c6cb0d9219329bcc05300ed319603583e498c300ec9bc4c5f8822105c15a806f24f5317620a840b0f261932553c5df0dc1221e553888718ba126424a8c6098bb317c24f8c64910f1284443849b18b92de65bc85d30bae313a5bccb7d0ba2) (ReplayFast.packedGroup 6 0x45de9ec87b6834b01cc00581a4a0a30ebc23684df256940261fb8feb8b264bda798c03725ea4bfc9764e5f875612bc20f87ac9cbb015c48f4a0987ee162c1e64a0580ae1f0c419891e9403109c68549f1808e0fbc1e549e5a32a0ef24dfc1eb0432014c01c899500ed02d60a884270a7212bc05a49a788b64b324cac7b722e61ee43fb9176930751d4418496d889a121a4abc4af285524e611780a68cab0d149d4464f8caa1034327416babfa05aca27491f883e4f4a48dc0e101f1192e323864b0835054e7f5815320a11c3e375870e91ff1a74375861b0e19235635282929043397472f480b83a618ec44146ed8d2e175416986be86e71fc43e580a2811b205c40340298dda026c4f289a7005228040468a050ef60dcc46a899506ca09cc4b682630c6e202c45994d714120e1c12f827b03ae24e2405c95713ca269c0148a01011a28143bd809906e6092c12488d5101647521b9c08d083218b2046c9e5134e00a450082cf0132026caec8995137e0234122835713061e1434d827312da075c916825f0b8e0e1c35f8a09112a494c1b9408d811a27944d38029140226fcaec899506ca0b3c4ab809d013606640d989832bfa202441088ff047e1e147989009072a09cc0a5891a91ff255c0148a0113ca269c1678199137e06cc4c195fd10122084aec899506ca576c1ad88ff0f0a0e541398171123725b4919891e805327944d3808d013600a48c082ab05520b9c12f891b127100a604693bb083202640148017013618b412481c92bba07ec06649e5811a106404c89e5140257dc17186df0d5a27c4316824a93e3105c1a788ff09f2476a4f2c08d013a026c4f28351066e0d3c502899511fe490c903891f12da040c3bb922e93cb02341d04957811a0c144ab83a1134d255e18289571306571c4dfc27b1271255e18395f4923709bc4b6408d8ec2246c04689950dda23564088a092bb228143738099049609241828337067a06644d3898306d60b1c3508291100e1ecc92988ab29ae196c38646ed92ae1bb44ab809b04f2269c91389be811b02344d3891b082e026446a824b06a20d3c47f91db0a9e13da46ac08d134e255c46a89bf84da25b246ad2630ddb09dc49c408d8dda02344f8424d8d5a53aa046c08d049a246c4df81790302247c92b88d4937f255caf895ec811b09344ab808d04ea24e2046c08d13e21bb622189be811b26fc04689e50bd62802126c91b0dda093240cc6950bae1afa376c2ed013200a400b809b04960924376881906aa0724139896d070e4862376c0990dda09228eac199140a20641aa8983058e1a84148481987160d8413d81b312711bb604c809b019a103c8ea878d01161112126c3650716246c3b08099081e026c50483731162206442e824d11fe0c2ca6d8103019a092448f93250a9a1e94222808b23a909361c582ed12361d8404c824d13e21bb412583552b95275e35082928ddb0d6c2779208849b0e2c48d80990a661e941ad824d2412576c27894cd13ae127c46a43738dda0d9404d83730e8a25b431b82629237027420c862d0e52472c4ca87271236269c904c09d0132051447f830b1cbd246e04e84190c5a1ca439380990f361e3c4f88a09028a482448d88ff123e480472e850311aa05dc82855fd8d360a42afdc2d72bf31ad414d55f78f320b8c8c055ed813200a400b81cb2bda39baafac31f132a576450255ed8052005c4ab81cb2bd9572e4ca83051306027404c8a0506c21a8437595caabe357c411d95f384464112af8c0991ce257be1128e7eabdb40ccaf5c22b205157a635486da86e718f43b986ed06e5579e37582f4abcb1da4af1c6e70e8d57861bf830293cb023450086af1555023624b84a313ca235404691d0abbf0dfc32955dd8052005c9dd91b30391576e04c8029002e092c0e555d9813a0d148e542118bbe1932087d1a722e208441068405001a043aa04c85d112d4cd621494092669575e1c394c8821712c408592410149246e04e809b02ce105c207891b0f361e3c29355d585b21ae40dc829eaba70d2412555d18ad24fc2ae7c5d327e14e6e01b939aa46f0fc491b55cd8d5e573245dd3251175573616e86e0ab970504265870eab930b74357829aa7b3108c9ec4333814e0ccc40dc81b0f91571e04c81b30489477635d91dcab8b497c03955c38e6618c2ae0c22b014d4e4610e9390ab7f0ec41d9953c87bb03a41ee923aab7b1e2c8c055b390761f5cad955bba4624ca205ac0b50a15219e3eb8866ab73076c10055b7869e0e82a3dc4af28f556d609880a4ab674e1486255b1827a5682ad7c139015d56b60c786d2a7db00f49f655ab8e621a42ad2c4b7085a56923ecc0910fb156a60348032ab4f0a5c0fc81c2ab4b15242965511884e5442ad0c0492b41568e1c681332619568611e80ae86630e3c198559f8c0a537aaced25f25a1566e15e81feab330b6c14c5597832e00caacac0ed0315564e2098032ab231abc4d85353a6a601d296ec01525b9563e0118b6b07c95636210841cab1710ac1f9806307c956262ad85bea6c34e9403940b590ce1f5c05a518580ae46149b0932886631c1c198558785b20a62ac2c1332561560e0349236821704ac085558184a602daabfc5970b0a1a42abdc42b07fd4abe04e84c705f24aba684c4231a1155d61f884450a2e4d2aab7c21d0145541e2c682412321)))) (q (q (ReplayFast.packedGroup 6 0x10dc6464f55846218047aa51d98076087c0f5857329313fa68bd80329eab1ec43f8949904e24d32429c18b10a613720d2c7f124be06926b0c3930a7e061a6aec8512621079e0ad80bf03cd35662da81e68a17053425a850a9aab04e46a7c4bd02350cbe04a832e9a931bec20d4d4586f60e6a6a1c731260d34ee02f806907fd34ae8ec91e31eb5348e00c93b89a370a2414681ca9a2b069c68a811c9a2f04bc7aa4d1581aa4f7a689c03f025633b48d080a699db12c409584d899c7057c8b28c978042047a64ac4150c61323636586cd00d20fa2644c12f1f4932167b881351ed531fe0539235077531ee2318cf498e3063c4f2481b8d960fa22e5c18f2829100e098937286e718b420a84f286671084a7b432f896a1eb2196c4af0c0a50aa140c7c724be1f0c419841f261e172c20e427f80ae4ca20d3c28f05160472088d02f02563fa2009c01308620cb41998217050e0a0c142803f0752024405187cb0f861f1c3d8881d22e21eac4158051065e069c1068ced080a17e412880c5029204441b993c50862026c13f82810c5909fe13f8c711a2e358425e93fa86e70a0c19781a7080a0ccc10b803f01461f0c8b882870752024414287ab00a210c43e587b1041a09440628149022203243f8823f06e631ec93c8d1286e70cb4399832f034e17e4671862c865f0ccc10b803f01461f2c3f8881b042e08fc64442818e4e1c0c1418281065e0e3c686432d807e0ccc10b80a30f8e20ac3e5881d06e634ac0649485191a0cb463f4373807e0ea40488285050e0ccc10b80a30f861eac02887c92532210c3e587b10fe210c4141823f192a490464481a70da6083420184050bf2094406480c50292346c642815f06e649e463d4c8584a2321493c8d491a8a14e468a8652990b04c46428c972bda14e413781869a37346c93c8c7e991303246444c958666085c01f80a30f961fc46a192791929347e2319238991334ec93c8c889037347c40d8d4e9a2b1d04287481b807e206a1b9cd432482344a199cd151ab20ccc68a83728667345401f8d2b1aaa02843e3882b266e357469195750665357601f80a10f962074196862f0bf2069c6a74d55826a58246914d159aaa15a46ae93f119c634540d385f92b85345668a81231a3d338e2b48733007e577422d83bf10621f346714d5dac4235566aa87330c69355601f8d5d0f8e20ac1dd84631aaa069c2fc862e992b032464a484f898e213a6acc569007e0ef441887cd1ab158862b4803f27c6357601f956f1aaa540468f4d599aba028a0d3c283050a00fc10e81a72add0cce1418281007e08cc09a833286e718d43818283050a0a0401f87270c5e17e46ae80a30f961ec440e82131a9e0dcc6ac4d5d846608746a74d2b807e3574695881b84660cb440d80a2ac3f1b44255561da30217bab0dc6b50539586600e80310385585e14b81c4ac2b1ae414d56138cea1a142d156118d9a039c161560f86be044c1b1560d8e525322a53c6cb294d582e1a681c4ac1304bc0988d5cabf71ac42d14cc382624fc2009c013198555d6381863493cb01044f2548f885655d2a30c67f291d1f7609387dc932b08644ca533584b24cd2085c12b0215516e20f945a96fb108ca304315862a2df28c5c05923154cf6093933ca72b08749ca55e580763fba93cc03924f105ae166816a90331ddc40c52ad88464ab2971c03725c5317e1598c5ea9c70e14a71536b80824daa225c03926d50eb61d6844aa4eb087c93a480b8b92202aa91c36b2bc9540e2119502aa4310b4ab654db886a548a553c6ad154d0dbe1b794da911b172c44654fb8876058c1c380c4a3bb0d2c8ee54cf869a57ea9ebc04b079549be16d9520a43b1ad4a67517b8d9a49ba67dc6ab243933ce206863099db0a0c14286050425337614e81c486e70e3c19742e98762106a0d3d17b0425004eb048cf329f631d40d38cdd06e6004c676806307e610ac1f182e927ae33eab01c37904cd4f5e222854f0cce3432174c04503f61634222808f0bee15242a7915905d219e436f4d078e665772671d56f19c5004e01f83a901260a1c142805900250dce680960b007e0a0c14280a30f961ec4a7c8ce2834f00fc142828119c6088c1b981a71a0e15bc67d4d0799c6088ca7d8c75007e0ea40498287050a028c3e587c30f621eac9eb80592c06341a1b9c03f06e5582e1158ce2a9f70ea401f8093050e0a14029801380261fe4a7d5609a66620bc3d894fba9f6338ab03c4af0a1558160989467a8ce5402b01d4dd19d94cde2b49336865b08cc19654f58d721672920c12b29ea4904143828326e9485690a864cac03156c2ee915ca9f70a0c142825329f54c86966932129e557fe02580aeabfb0fbc99155f587f24c8aaf8c54f088949e6142828124f157b61428281007a068a196c283050204bc1c6832caa63015ca9855dd897a04ec27c4b4b88fe2d2aaddc53d08fe107c285518f80b2108cadd918eabb716340e355cb8cee1aacae3c5c50be1567617486dea99b10ac1f1549d8fde1fe2a3ad31507a950062319348a7ff138420d535fa6be1f1a9e9c45b24714ad625481e90d9e17da953c05327fd498e25784d8a4af04c44535243831e15bca4e5233846e2292917c41b244f0ecc9535219ab3a1f1a904c831240f1f040e651db80a650047f751d583e6260c8d24633848218ca8cac6ad0db5) (ReplayFast.packedGroup 6 0xa3414480490482070ab3bc21d2ced56a604d828d051e0ec4ad457438c16531aba0c2b3054e081c14682890b320722b9fc72904895cf602681c8ae77162c316445d88ba2102a48d49104f95ce6045899cae67013411f9732ae6f0e344a64ac1815a2b020d3c137034d49e68b79278ae6b5cd40bb816f161d5cd654581731449351e0568af4994332840f58d46aca7012c1209732a90f0a2c1479652834f0ac415a828b051e045ca4381a6a91352243e15733851a0a242cc81caae630fb4b825345851a0a3c1d89344ae4b04e4b92572f962a0c4c580572d82765c92b95c2a7056a03f2b94c4ed2e495c9e12180aeae4b12f40d35723815a051ab36d3dd0e5a18d2acbc069086e0ec404d966d07ca45ec2db9596a82f16249e64fe980d210dc1d8809b1fd1003e091800e9fd359b4ac78fe8a69f15a49a784f28fd31fa403c400fa2e20cbc0079416ae0304ccb8057218f521e9436c87510585528e34394a2ae3f15842e0571d8d721a42b8dc7c9233e150c26e55298b1254a2b8cc12320195c5e20584f8ae2b08ac0515707844e5c1a904c56924120ef2b89c7c72e23497caf2570f82be0312b86c7b128a5525e261815f292d5c2e3938372ae131c9c31a5707a8164b8a202c40509f55c162c583c8992f325c06248639072218c28457038986057c08c483d875612bc41e8e5cae031c2426e56ff895e516ab7ec6b505415bee4a3819f12b15be619b811c84735be411c822721195be68498223217108961129498ad2308a4b4855fb876a104c31895fb0c5d53fe76c94ff1d8d5bde2318e509d5b3ab40928e7cadeb18c431a860d0b455bce29e8860a03b04c480e411182620442917c71b0e5a18a491752178cf2485ab76c4b70a965bb2644c13119115bc60988fcaaddf03740b456678e66599ab76c7272cd55bae28c8488add31cacb3355ab8e3e56aab73c6770c29374631284f2880b12f409f42139ba204c40918dd6821b1adc23881098d16168a006c109021a00342028212adcb174c56d56e382623f3ab70c4631f9d5b7e7bb812f1f554c86b3e85490f86209c99056dd88464d4ab6dc4631f995b6619c811ea99b018c1f994cc975f2d5c0cf8baeadaf4ff439f41e181aa11da0eec1dd03c20b0ab6ac1311f491826304883eaba318d464a95d109ed55ee0788f7685d355ec17483feacfb10b42a4967cada71aa439c56d18e0e14dab67c41509f159de3029676ad9b109c9a955d18242574295dc54925754076091901c9feb41cc0958ff4ad974c7ca4254bfa96e52faaf9d5f320655b2641887c11fdd5b1e38a86909ba337446f556c597261dcc5b756c3825e3eb2b60d3bb0dbe1aac0e456bf86fa194ab5ec38102d95aee1c08118ad7304ec08e83452bb95ade36586c70be959de01f9676ad6b0b0415780f8ad670a2414681c2ad630524a3556af88b6506ab56d1790c76540ab55c1311b895aa609781311c155a9eaf886df0bed07be0f79498ad4b0ed42b0841aad47460436f86ad09f15a8623f907cad3f0fc421595f0ac9b0a24b26569d90621f04af2569b87e21112b4cc3332d2f20cc3e1569582761cfa6acc0671ab15a4e00595e4ad230bc4a7c800d02115276a4e9498a7174e2ca42568f9066447c72e9138ad1b16cc9a58c650c9a485424486870eb54816902835cad17109c3d643e780c60f9ab44c6870e69327e64f8c9d05855a1e2b9856d1f0d4d4e0299352ad0b1b24327568385120a2c1ae568188c64482b3fc4631f7d59f625b8d08a7cb15a49f2567b87b6221ab3cc6c70d921e9ab3bc42904b2455e8ab80a2aceb213c08f539781461f2c3e187b122e64e5ca2956738fa620dc956538bac72209a087c2f10252043c9c556718f8a20a4990566f8a9e5422b36c06907c53586091814d1ac159ae01f84f309ee116c0908c7eacd3118c7b85667897a04ec27b547580ae51d26becc8d1af9506e2a4941aaccb07aca9993ecacc70ccc02b9314acc314f499b54238922508ab2fc1230309597609892638a72498a671c4c319c5596e10e8f9aaa5b00fca96565983e64612ab3c1232ace5942b2bc393031559561da81950065594e25e811eaca3048ca0b564f8d62169214bc29705d5437610e90dcac9b0b5c161564b8ad24b62b24c22f043a4242b23d49d24f10cbe212832eac8b0bc4acf5527807646940f99526ac8719242f74c718ade0864638546d812e51b2b20c78f04c958fe0eb8200ac7b0de41ce563b86f20982b1cc8331cb958de2fd895690a71c2442956358fb6505aa3fc125030527962fd84210f59219601d919b0ae608c40f5883113ca1f04a3f475d896251e2259c37d0eb906460c884b310c958ce37e8300ac6320a4a42562f90621f04968548d8e565232b16c1eb25a158ae0ca8566865b025c196560981e25822a46c4b7291958a6ad88dbeac4f19241f445778aa615dc2d647f58fea49e29e1c49f0305142e04a850aa67f209c99f450b896a4f0c285562586aa07229e5c00322e24f2ab11c48d110d513615c944cac430dec1a7839aac13118c42555ed8e9a152c3d352f385564bcaa32c31f02d550ae144828d0391505600193ca853306cc16c835505314ee615e82ab01f14dce15b8168a66f11fc2854b6584ea09ac5b2531181ba0b0a93cc601044a4d32920c4630962049ca32523586fe0982016c02d0385478e12e9290991b)) (q (ReplayFast.packedGroup 6 0x43aa80dd01b1fe604b4838501b8266049480d4c6d864e0ffa629c5c90ba2314a627c08922c52e5e2b485d1172d31363b18b929733313c2e68c4c972f24fc2e98a02972b2e545cc8b9718d9606e26984d113a90a7633a829c96470ddc17e4b21b0362c8c590850716512c8e28185011645606e5668acb09fe2b4ac0cc29d0cea0bf2c0bc6631f6d5ffe1ed92948aef18ec2bb41d983b25ffac0ac2e52ab2021cacd53d5a8024f5448f5813a63e0efaa74c2e729d1530e01b94c2ab77054429c84af26cd49c620a853124e2191c1c3854d0eb1216eadd885ab02315349674b9b89622e6c67647058a821c1467645378e0a14da6e8d4a11ba25532c07c03b26815b360a896cc85030a049f8580d884654d49d7847d082a4d5a990c4b72641602e90a94c8a8a300fc0989450b01300ec9f1928cb00f1b6c8d486a90c596016a5681312581600e0a89456b00306cc38857ff83aa00cabfec55f00651a5e34b85d10d7d235618888d4aff71bdc3ab57f98a8253f2bf4c4b70e4e558427b845b2fd14cb69968ae70d221aec0e55197813610f48cb56a1ad4241b2be8c2e32d455b1e34d944f2893512444b5635ac6a4f7c39085890c6958d631786310b1215f4b634073807201ca6fcd6352fa237e2b1ac1ed03d6389a99bce5d20c5217e29e84b5029a107c99b936510be0024b1a5283a1263fe4178908c90fb1a2c34284c88c474a5c43e862283df00e40f74c2fa5063fb241ec41f107930b63ce8550984f30bc613849118592e5e2e78b96afeb0ec4bfa57f782a2052c8104b958bae17342e88b9482a7054c78557f58856106abf9c5e124510f7e8bd803307be03a424657f180e203f2bf7c19f1f0d5fb615b82a903fd475601d91d4a46348c49c25411875e51c4a0857eba8e2189c9e057e982422282bf3c60b08724f02bf2c6530c9a078c2e157e388fa014405a4d0b884e04c4685488f8246223ab77d53b2ddd223e44787c32a81357625789e51ab95f8601b9340afbf1524beec42d08895f6e35991ccaa2709748b2471388a2113c08e444b8f7220a422542f58dd61c34a8982f48e230b64afc466b8e2219ac3894ff7a0920bc47fb57d98c9246aa635c28905b20b0a605c77318d52fa6194831718152f96218844496871a6c90f944e96832d045f28b430a0e2fb25a0cbe9168213fc5a24be98a02140c5f44c0f86120c8c18d8c0eafaf0aac15e80fca79b0ebc2c193cc8fd303c43f457d5808e0fbc031808e9bef37dcbe9c1eb2fa307cc7c34df79c1a07b46fb50bd846642f2ba0c04d2e8157ee1d795fa9ab307dc6ac55ad843256b2bdec5852f795d9e0978ce6a9c71a9cbb3481985a62062a0fc0dd29c5318e0738c6281cb0394a0f541d813a50723fec0970ff91bee20a86faa687087c9a157cf8dee106abe6c7d10f8a4fb203dc1f300f557160f5803722db4fb48b687c700165712aaec5432ab94f2e0a5854308c612c496a94fd27962142be5d1f929e5530e97894ac9a17342c05a87c329855f2622d943aaf8f1d2432657c58d6e11d2be1c25322ad5f0601f93f8a75f01643a684390ca6193412885a9275d27961d589e4af7f0874700420980720822a0bc57d282d5ef60ca85b92ec15eee345859eaf73090431757b7a42a097abdac64d242a2e42bd9c04b141158c699d96310fa15ec610b92389307260ca4251b1a3624d8abd7c40d0c595c6e23181312e365402bd6c68b0cee11d2bd5c3f72a115ea63e79300af4f0fc4a8454578852515aaa1c39301e2550a973d2e70fa95e9603580d307c6039c39f57a387c25e86632937a98c714649bd4c2b8572097a614cc2918561dfc6314c298eca1dcc6145649846e5922bcfcee50cb63b9ab12d625038d5e761c38758a45748ac7d9579b8d6247d42d250b38ece42cabccc2371f715e5eb7b8e4caf2b1a3c94a4c6f8f0a31babc9c76b0ee61d9461b4c6f8efe31babc8c2b50d1e1222bc7c76b0ee62f22bc6cfb904623a1aa48c25329225602b88d7110fa55e2e32281e32e3d50ee20181312876216c00095bb8f9a52aa9b2c91f26ca56eabc4c5692a995e1e1c8818aa72f08dc1299396aebf183c206806313e25d7c22683e2af0b051ca734215a2de0852bc1c24317715e06155971eaeff52849e0577d802a01b49c383ccaef71ab4370577982be14b2a39c4bf0982105421c874d299618bc326872128e55b26a42803b00a65b22bbbc09927ae4b1e963975caeeb090cbb9c72929955dc62a69508ac4f57f49a389f0a81700dc41fd40b25d9186628f96268aab155430c86e9107d5dbe01b80a6aedb04dcad0456383be158c2e1532f829651aa311d32f0c454d9e213847f26ce54d2bb5c6ad28895da617186ab0f3a1b7aa32c77b28c95d9e1658294aecb1a3c33d8470aec71664afa4ae582523ba218acae5062a5d8c57c830915f55d8e18d830f160131a6bb1976518621dcc63457658ee21e2461c57638f0a1e0c3b58c34aec318342b3575fa87a57f291ec4b726ae48f4434575d875e531abadcf751f9a04c472a451b8a36144c20d57598b325d5e02681c6aeab1c9ca655753825602829a9c05302961f740019352acaf1514b2b575188aa039406b574f8d5a1b7aba6c21d2b695d2e034843707c902a615982a72e8a02a42c68206ae93001436940a9851a0a2412093ef0152072aba3c47709e531c60f68c70ae8b) (q (ReplayFast.packedGroup 6 0x316c3d186951f5e0cf41aa8c1b163e134438742f3a50231649d88c1523a22274411889710ba225440b8c2318961e1c167832106ce316c3d186951f5e188458f833f18360d9437582f3043e1c32310c4d10cd609d43108b7f2baa31421b3c32105b60a2490e8b1f02fe534c1ca8b4d06ce0d9413a8bff18362dfc98883411a490c86191832118b6487458f58dd8caa637c62d8325163d4a069408c4aa3a3312cc6e8c2318961e1c8e88b7f31c609d45ec51d1892e474462358d9893a30fa8e8c08723a14ec66118c4b18b263642518a9f0f0e4ec4c73c27b16fd63960568248b1b30c7418f8b1f18b6127461f849709e21accc6c58e3893a1bb461f8c51037e49bac6dc4a1187e1aec27698dab1c30d5cc0058df8686044aac3c1b32b0d63762518a9eb1b7126cc6cc475089a311ac6bc26f17fd635616b8349073507d61378c1b0caa2ffa06ec0dd03e9634e25b84f69e633f347288dc51e623efaa09d41301892a0e27b85a093af0b2c4eb4a819506125c54058d185c61b7ac67c2d706920e72c66c6cb03c60b0a6a2d2551a89632e32681e30ca563262cc862eb18f04cc72558c58ac6170c1da8032b187182c3265127a24e223c80b58c1a26659dc8675649a4aa1b829cbc7cf26f145be38a862c8cdb08dc12993970c020014000820f22de56022bdc22f04323a5a2bcc5790cda15eaa4ed49d2b59510602094409d43094c12b90c69d0b3a14b248ea104323a3a742d6491d092fce02383ca97df2fbc5f958bf8c1610f4a869227260e465ac5ed417232d03ee23180fab1771f2c9f6531183ae4c42c5cc23f0c69518625d94e509f1105e4f8846d08de57f403183ef008e102c20b84bb31664d14a308690b16f46a48ca83ceb0af116cc2b58b588da35269838d48b1671b3436583e0b16350f431658afa63e4c02b4dc42b2d3562b61018a44ab8b08bcae258aba60e11b495993c0b1530ab4154816cb14f0f048e64bef97de2f2c3b18bc897df1dbc3b48bee97e72fcc5e6877b17e1505e25c84170816505abf3d4712fcd629625b854b247a13cac51c2d705be0722c50c4130486627ec4a8630b13b4fd48e557c788260ed41d984090b22176cbe38690b1371acc23858998e2a1c8491358978bb21932c4ac71d0e5e489ac49d7ed260962460f5803930e94a3ea72928eb11f0adc1548206a7cb00fc39995c30c5a085c9f254418ade5262290c521288118fe0e9863f110562361bd816cb117182cc03568b895e5a2ac44c4c302310fd603183f5011d621ea509398abdf0b7c0eb81fe847708ecaf78e70b10b04eca545883885a12fc20d58638b12618c3185881843a3da2c3fc4830aa15fa62a597e8b0fb1a742aa587b87d64edaa85c03f2a15475602991d4b0f31f0c9f653cd88da4f322dec06d0b7a0f92c3bc43d30e5542e9ec950ab0eb014c9bc87cf23193fae06d80f887f70fec7f5587389da139c27892bea0a311bc8285627abea156cb13587180ae45de8bb8076b0df0fdc1e65749843a5d24ab7586d88c64b36966986b90621f34c34c03f2ade3da2c33c03f025612c4a7e5865899634aac31c71d0d216186b2a8690ad17024cb45585f870e1bbca6482650e725d0c39b585d8f165322c2dc2cf29a705c4a6954d986fa2e42337c6a305261ecc455880f109253645a195170cde15b42355311870a4c42c0fc2dd303d5676356959c8e4b011c0ec8724a7630b94c0a80872ab2066415e816b0b8e081a357c38b0f4231bc7d742fb8d5e4ec2089c11305f5549635782dd053d03a60749524901b21b44064bb7889a2eda319d3ef0b324e24a5084f10c655e2622d9788b0b310ac1f98444b0af15a4924585589d611c2c29c259007a088c8ab555785160a3c2619556b0a3110c4435365895e4d92c27d79318de30eac26c67b1831612e2e18b94a307460c9465849806e5962c23c5392c0d61161f5974ab0871d8c3b38c02b0830b345a1583f87d646dac1ec04d28554d363dc87c52add327e3fb934c990f5f4c15982b1054e0ad464f81ed190d49e61299279270950462ca9410b0772c6c2eb8adab073087c11b8e96b06f0ed42099832a49300fc92483be965b0ecc1d784f708f12c9e5968b2716492cb63c1877d16595bd6b7a83a4b06b0adc1d15833875e18c42d24b2f8eca2cbac18c37907454006800982f845e08748475719ae323acac16c37d0eb560ae1be8793074560a680e8e4c9c8734ac7218e50abe71be48c955eb8d0211d2721ce45024e390a742c2311d0940767d981311ed93fd680e8ff4847757cc11d95eaa1a708748694e85843e3a12ac9c4192b2545a62fb91690bd957beaf78e6eb04f12f425c80d6b04b105c27c51efafda0e8a7f9d1ef304a39a40988ff2b04b60948f75719ae32415ac12c127025639f2800ce8b04323a6a480c3190e1d00a6480802900650b4e47888f3006507d604380fc839f0b4c0e781f498a73eac10d8ea09733314c5cc4feda0023fb482b8125201940068719001024e412a7f6c133025a3fb2087c227021d608e1bd816891f723ec48258218eee2cc2593c777164d23ee47a849d11f5607e3578cdd2b915026a04870aa0a70b6c07c500587ce0f8c21a8b6a9d5b40147568e68a00b414c802812f1fe5414e094812320a5607636386c90f3d43ae2c685f696632cb43b58b30964f2cb43c18b26a037406c8299005024e) (ReplayFast.packedGroup 6 0x74135978308260ebc1d9862f0c621ac423c82791686254a135c0c701962c1c1d88faf071a41b46f98eeb00760a741358275272e45e214ec03b08261024139827b128a61c4131420b81a2104c1d9820b1f5e0a74625857105160dfc4a6862f0c621bd4910822d1a990dfe2b880d1053a312c1058413081249cc686897b0ae624bc1388965018e098c1bf925c8ae71c4416c945f0c5915c61058faf131e15c42b9892f0b2302b4188c98f11de2734188980112f515ce068898f0ae2082c7d7841100561024017827112ca031c056826311de04744e68c6106223fdc4bd812502660a24917901e8ae3034414e8c4b04163ebc209894d0c62318c3888c50853b082c7d780d1082615c44a6829d131e18bcafd8c6304ee06e4497457181a2032c1208203125e5f4c6928e36853b0a2c06580d108260ecc4a686310dea18bcafd957f04ee0abc15f8207125d082e0688413003a090cb93820b068e18c2105c0d10486253406380cb131e3e7c10c820b12ca098c63098a10152352a068c0cb01a23f942b98571053a08f42c8429d819615cc2b88fe501a210440178faf046a2534056829d023a4fd440989b312f606fc6efc61b13510a7606585730ae203447f28faf046a253405688ef018e2c1c1d8829d2396263c7fb81251bbe405c7ff8f051b1b014cb889384853b032c2b9857101a23f947d78235129a02b447789b3139a0cac8e2830112f60aa414e4d0d9f5e02b4409c411005e23bc195989d136516464a6821f1f3d15c62098411006200741d095a1047a0d2c19c83532c32072c16f83a305760ac41be988f0e021644913455585be47ba068cfe50ae606640658b071b1a3ebcad0976d2b6204840638f7b1b9e0e9c1d88fc900ae549c7808d0d1a223d947e9809308464cbc0a584b126a61f743e892470302034494b88130ae2155426c4e739f5e36361c68f7a8ae7032c5838f8d1fca01042b9919b105e3d544328e089a4b07cc0f68dfe990b24ec2eb8a0298c7318c4a6830f12f5318e1848307128d05de0bb81751349318620984090caf1b2c15d82bf0d92195a62ac2771299314613b892e9897104c2c697b8988f104c204950d1b1930fe11b8fe49837015c018801d0bde16a40e3821701461f0c3e3883324be4c541ec4c1587623f225ffc49f09422e3a4efc9d513be2fb61d983b10946125c466953d13a12fae1d7847296ff1ac42ce4b4d88fe14d44f14b4388c63f4a58fc46330cd2c1e1d78fbc939b23bc4c78319136526c6156924a9203511c25348abae5e0c1c18f8b06913b56b476f4883805e04641a1811e90f3182c21786529093014c63043698b1a3952190c369064204bc0998e50904710bc407d8cb23d61932406c41f08391fce21c864c8fbf1304abf47a38b86562421798ca8cdf19bc5f6876b17d51c3e7508f388d5f138427793f48d2f08cc7d7466f8ee21e0c5f8466b8f16479415482648c430ed4bfe45d580c607942e14577884e12bc9a144d387da4d2a151c55310f22104151888289a31bbc354878b0e6d11ae15482ab017e62a413384fd0c6e1d0a0d7c77d035d111e1bc92a0872b08f4aff4369990a39121b3d1d3093e128c5f04365843e39c2192c9750ef625ca190c3212daa631c7554321990a39ca179c4c308765de2137c6b7314d074e35281d30aed081633595150521073e148880d22b506be266866a82ab039cb7540f583ea06bc07a8c5b06b6055207ac1cf040a30540d780f518b2308ca32819904de306c1a180ad048909be3bd946503321bacb63861731c9073e62c8205182a06bc07a81cf18460d6c62d877b0686306c375869b04de1ecc45586630e190a66bd6934684df1a6c61182cf0525073e07a8c2318b2073c3574205835e0d5407a81f518b2308c357921d31b62a7a0d7c0f518b2308c1678b1f04de316c34a877b035e3054357833d18360d9410286bf112a225c44e881710ba208caf38901024e0e52102c5c70bae17442e68b7f18a2315416c81b92b7106be62c81f501ea2c7c13781af18b5037617280dc835f308c3bd8695059e06bc5a691e930b506be3bd8695059e081461f84d30526545c337880f168606bc30b8c511092171c22386790d1616741db846a840b1dec34a82cf18c6311c14c88190d2e513c5bf8c510b8e173424d81b718aa2a7c0ed855b2c02170c10284352a090a66167921e84df03d462c8c23059e1e140e7826f16863052137d8e131cd073e2e881cf0d6231420e7c5c70bae17442e68b7f18a231540db862b265506be2508493153e311c28c915881eb308c62c81af163e03d462d830b183619545ff831d182a63841378b7e837b18ac98541af98b2308c18281f501ea316c0aac4ef2e4503d618282cf0ef60c7c1868c15183603d454f81552b0e2dfa0aac30502aa314435c81bf0541055618286ed112a1f7c0d782ab055209bc5ff98dd169a47141b480d902ea04040aa80b104bd06bec6b830506fe606207ac289139e273416d959928be561c0cc81bd035e31445bf80db0dda175407a889b00e21fcca7781cf18aa2ffc1bf98cc83eb308c9d88c1525020bcc5ec8321060a07d462d8325061a2c7c60d89b1053219d45bf826f284e2ffa0fad21d31c22c7c5bf830b03e90c861798bd9276230549408c5918960c841ab937731b10c861798bd918b24ec460a91d1112e21746118c4b0f0e))))) (q (q (q (ReplayFast.packedGroup 6 0x353416f8ca500ee38641ce83511c46104c1d7862f0b1a273471dcce9312927361d786c91a82354c10c89cc9c47104c2f3862e9c330ac415d8d649a9b38644a18d4d00ee1dacafb893e9c3338646a683af003a1b241be839d312a0d446a896b31a7e08644934e199a9a362615782a71acb62541d04d4d80ee25043bb8765127e250c6a5c2e3305534963bd878113f134362ba88730f660a4a684c21b2185329660d83af1f6d311e15591ba987f28342e889fe9837199c03b48fd8d921bbc91344cd899a23f211cc2391d4e08b474345ab875e0ec46b285ab1ae90c961928964982b1aac2d1497592e61ddc4ba4b0780ee47ccae48b0696872d0c4fc877713f5241e4848777120d2d0e3be878314292c1e37789bc939b25843b5895c937b26f43b98785142d26f64da876b135d0a7613589b30eee26ba135c7850efe2852068c78513f101de58380771fca034401f829d082618bc2b493e301a209ac209829d0c5e1634318803f27da028c6a58d4d312a1a5a068c26b00ee0a7406884131d0632fc6608ee50c5e18c42c698951d263ebc7528221137909ae13580d1139a369c01d8ee100ee3b946608cbf182a0a7420983b308120ec4b2c8ee72322203c31895fb0dde55fa4e6c077053a104c4e690831b12362c8a8989f18352736135803f182a0a7420989cd0c5e18c42b483bd10621f343e0952f25be1a5c6528ca3312927361358077182a38ec0f98c3f276501de60a826b01a20ebc4e68ebd1d06369c01d920901a2273460a826b1b4e0ebc75e94631d26015c01d829d006200740e381e900ee1ee441483bb08b62d0c10f8ea496870a7400e8031038e09ac4a8844308f603dc1b38954939b305413583af139a4184a058e18939b08dc14e803f182a09ac05192d90f5e48e43e3856924be273432d861b188e257c6848b43206d342601f8c1504d62d0c0e68dfe96870a741da801d0766346cad58b4284d70ec41358fc899ab087401f825327c13186211866c98a3086c7524c4b8fb61fdcb484c1b8d2e26f614e8c1b1f5d09ae4de826a98370e84b9b49bd853a110c4a8827904da09dc4ce89671262269e16f983084d709ac60d89bc84d70ebc4d3906104d610441d880c92ce23bac41a93212d4254d260dc3af134e41841359077266614d4413907d082210240648d091dd5269e1358411075e102406489bd0a7a150c4d391051e8644ec01f8d090f8655bc86b49bd937a0a744aa808b04ee24da4d3c26b01920ebc7de84112ce21f4441a8f0108460164a35943902e62282489c4b526cd220e01d96cb03990a760688e5b053a104401788831226116cb5c891316862c1a489d7b1160d23cea9787c724be00fc0e648839eca085c583952f0f8e20ac4d38f7b02462c1c60d8fd31896104444184f5088623ca441c8831ef60a74208835b069e13cc22180f7133a244c48b81751191312e0648882983703442658141168623da441c3b11106085c58392392d02085c583923908b60ec44418f3f1b0235fc7bd829d076a0eccad595dd2836449a441c217160e54bc3e3882b007e0a74209888319a6335462598951835312e4418f7b042e2c1ca9787c71056497c01f829d01a200c400e8f4d049254b47a583bd0ad2312c066861b03f6272c1ab81c898970ff40e68db491073dec10b8b072a5e1f0c8b9803f053a108c02c93f928d656040a48fff0822220a60dd3c50c59244e14e8031003a009401782d3017e0d3c4b38273133905de0bb891d0302244a4f2c4b113c9204e910862c8ae745cc41996ac86ff17342e7893e853b0a747d780d107420dfc741838d0ae603346d3899d0886015c1d780d11d7a00ec7418411076610241d880f1268257944638edb0f7a54f4a4b92990a5239b40a4947e8ae70344741838d019239042b9844301120ff44d288c71dc2463c25186631dce26bcc458ee48ae70344741838d13390dfe1d0829d1f5e085c409838d139a0dfc7d78217053a204c1c689cd019204bc1d782710ae63cec9c791788ae709c40f4801d004a102401f952f2b9e4f843e48f4b25320ff42b98444939b0e847d78813071a0344066899d10260e3409783af004a102422189a5139a07a460d8e192a5e48e43e587c9100a4a6413e8251018a05249e14c1ba79e4b8a4e6c813071a110c497827112ca02fc489817701ee231a409c3af00620074830803f102637cc9d193b303e6602481b923903d2420c2b481c92776306a409c3af20c200fc0648eeb27c2094c824429d8762034476483af21f60a7479f98c1042e0ec40688ec9075e43ec01f906d1f5e04bc053838d053a033479f87c925321f2c402881304fa094c867481387620ebc87d906d01a23b2400e802503d2573c89683fd2a1215ce04785332b290a7610b83b101a23b241d790fb007e41b47d7812f014e0e841c688ef0f924a643e588051b0235fc0648e230ae6204c128827d049607cc14e912c90270ec4836838d0192388c0688ec9025e009420480c502924a6a2b9c3b5076244cc2b9896504e218ec49789ab0b03076c2e24573876244cc32e912d0cb644c420983b504a2457c13e89ab03d618e485389b50b1a0e1c132862c8ae31ad40e4437fae7224ba14ec02b081209142c0814684d7034472d420b8b1a0912068c413003a0344135820b0742090cb9383530c6109ae068826b048639ca135c0d1160e) (ReplayFast.packedGroup 6 0x2e5eb5b93029687049c9e54b078a9648f2088c4cb0221282e20a8d1492b30ed41d897f2852b01dc14a89591685273608e8e4292b3110c14a89c70eee01da14ac95908860a520cdc19b127624ac0d08926852b0a544e78d4b139925664e682e300ee0a54c158958939b09ac03b89cd04d6110c4ce49cd8efa26924acc77d13f90b261bb82d7066a0e7214ac077052a0b2243bc3af0766222a164c76b0eca285214ac07712b227344cc82c9277621dc4c586a723725da414a89ca90ef1d9403b429588f6177c14a42c98eca278214ac0770eca281c4c58941141e0b240cf8639111a21dc4048294939b1d943b889fa92b309ac03b8765136509ae03b826b12b2272c23d89bd84f625024ccc3af076621aa4c6c3af07661aec23c496398c23e424a6c963129904a67d08f57025239324c4c963134925ee1d783b308ed25d616c829e853b048420883af07660a7444584f888e31acc1d783b308e125be1da83af29e9258e3c4877313f903463c480d092b31dfc03b494d8ee226d2483c3af120e427a494c6b90b49241e10f908c90e71aa4377873490d71ab423b4571806200743588570908b0d348d147eb86f25afa3d9c61b12b11e1e3f58844833b067403b83af0ed319947dc4103820605bc7a74711af325e32380cb97190915e6c1c8fb8853b48ac72642398d6611da0cec19d1949074e1bc92e5306106760ce841303a618b42c498d10826074c3168589033a01dc1d982390e020a742bc9220853b0a741d04701833a164615883a28af3104c1d7840905760afc6a9950d1aea098412a8974853b104c3188337082247c43804239882618c40ce8077075e102415782a7244e0e841a78243255e489448341d3833a08e46c4819d03a609dc1389831128908e60ce95f7033a0d4462381d303d218ac60d861700ee0ed420483b10bde08e42e2948306f258f4c6782c5053a15e4505876b140515e60cf86a50af221cc3d98294853b26243b5898c8473074c0f4862b033a0ed41d8837d22c2633c3888271075e25bc4b1819f1efd067649481d303d201dc1d7819d04721e1c2c889bd0d920a74138865f312a18ac4b296431ae51646363819d047208fc49481d304e2259443598950ed20ac4159859090d724a43c38077082626643164787833a306c03b83af1ada35acc4a8787053908e64948c5503a5067649481d303d20ebc0ce894d10d625ec11c822d043642324bdc031003a576a435c929033a253460d83af1a1243920cec97b048a06745838413037e18b20cecb071252074c60d861700ee0ed41d8862b135209c432f89cd12ca06642bc886b10ea22344d5916103392c1e4bd81d303d200c400e91fd03a607a403b8413160e1c44c03829c960f09144bdc92903a601dc20983b5075e09041388965015a27344bd8b070c5a0a7435589990b452c1e20883af005e18ac32a93f51352263c0cf9282939b01dc20983b50056102414495c9053a26f43158b070d924eaa0ced3bb1379066eb7d819b033a26124ccc99d0bca0a72494c27b03a51e1e20983b5075e18c4316823f18291da61d78769312a32440f58d40864b0c941d78cea8ef7124c4f14769991e07ac69f4711806200742c681c88b23032412f4325875e38ec7d041d38b22074c3638711075e46049dd82a705ce62544958325125a0c1c7d041d38e2216440e98ca51836185c03b8413076a0ec43b4877b22c218bc2f7865531c21e145018a0d133226242a982c7060e1a94686477b80ee27344de4769939a01dc4de8591194a1c4403b83af07661b2437792210726349a388c9cd125e164403b87111a9a26f2388c9cd0b2224bc0e98077070e53243888d4d135d1c461d783b30f06269428b89a10926267c387c6b330a916464e68ca500ee1c3c4e68077125e1dfc4a041d3939a074c497827312510c963638413076a00ac20486f525f65b4a0e9c9cd194a01dc0e9871112ca1da42c883248ed301dc3b989770d92104c20498950562099432887850bc225ca388c1d3139a329403b8413075e10243888769137a1b1cc4a86531aa209546b94769875e009420486c90ed262540628d5104a633323b4c41308121b243b198950ca20acc70c476387120992388c9cd194a01dc1d78025081239042c881f7018a1c443b18a150f0e1dbc4fd8bc114311d8e03b8d250ef61da45e08a168e2301dc4d989af0ec61de44da8bc11349074e4e68ca500ee074c387c29d0b23104c2f3862c83ef1c3c75082551e45074e03b89cd03a60a2c93988710dea0aec91386a91379074e0e9871100ee32944e681f7075e1644711823920960e4c4a64e2398c60e3c4c7459180ee16441d790b91c46259412980c71e59388e03b878504e625cc6a6c2e7230116461c78590847342e410c909283ef0ebc12282391c4625343c2895c83a732940fc858d139a306c03b8031003a35340e982412c36072a0e9cd4d03f60334209858d0c5e60040fb81990c2e0ebc0128409018a38640e98e6d871e0e4c82541d392f625944d481d3135538661da8409076217142f1948322d611126a6c58d082618b24e6cca5082610441d98d4d05be273470c839d05760ac41be83771cd9390620984090ca217743164e199c8232946a689cd1c320cdc16f841308220ecc1d182b106fa39b638088129c8301dc1d784090d961b24c61865f1ae938662098630939b)) (q (ReplayFast.packedGroup 6 0x2396472827111cd259e36386a9244d25661a883a092a3318c4c7915112f10e7e1cf88ce92630ed41d7964e91d70d6caa248e991d623a4185897891d70c7418388ea924b11dc27a45718ae2091a48ec35b2e45246612f8650922f1044204874b0a4d23be4de89b291930e944b79618918304dcb9348b584f6315244dc8e504f623ba446c2bb05626262442c27104f6259218dc31b142921de138894490eb0ed41d982b505821c62438ce57043e39222c8c2a70b2121b6178918a908b095c01f93e090170aec1d146ed83363e1a34dd127214e285a34cc0d10f4e01da283c50713fa356449245078a0e247427f89188a0f140c28389e28cd325ac4b984a31181195649f9841125518fe20884091d42149a235cf4312750dae1d1826a863f0ed41d9916e8637187c4ae429388220a4a184c2ab05b22e5a169c695059e512435f42938d6e2cb20dfc3552a8906f635888fc810f021c2048444810f11ac1b589c7010e06f416a82cd119225fc43b9053136e038424989ba837b271c4e7876b00ee06fc0de899d0f360b7c4e586950dce1afc44a889724a62174509896706f20e6c182870d0c3e2544c6a83371b1106f64e389cf0ed601dc0df83b507660e2c3d08699112a225c43a880905260c14184899305161bd40de897f0d6a1a4415d8870837b0c244c986f5060a273c2098031003a0094204802f063a0c6c169895109de19540de865312ce27044ea863f13850c26183830912fe63844a8429384f22544c70897f0d360a4a043c46b06d6271c0df86690ec21e343ca89cb133a1a5416786bf112e202404382d905ca25fc464831f13ad06fe1da83b10b8e173491489c2810f11ac1b589c70cd21e544ce81bf010e202c37691bc9017202c0df46ed83ae1bb2405c46b06d6271c3348795133a2114405827912a1202e0db9814837f0dac4e3846b0cd21e544ce82cf0f1a1d8444289b7101621141b589c708d619a43c689cb0d2a1e544ce82cf0ec2171c35f889710ba0ed41d986b723ae264c375830d0e1a09e430b8951037e3622405c9cb0d2a104c1da83af076248a44e185cd0d7e225444d887510da202c4e086b72382168c0db863090170ec41da92291386186c405915b12ce0664b1f4885919212844e34845876a0ec42f691610ddb09cc4b3466980ee1e144ce85e785be47c21b5c36b139e1e4414a91bb13950dae23582e706d6272c3cb918086d711ac4ac89c30c721c0c14a87650bce1e744e0899d0c3617241b594d7116a2214334446b926211ac4e386ed13960a543ce914e8ddb11ac4e389310f2e01dc8dd89cf0ee62674171983104e2259a235c9310062007436785d708d617dc4e0891713961bb403b87850ed626744e7837d108a25fc0e497ee8ddb1d843c686ed139e41f444a888d1385245e4e085d708261c0c14a861b0c5a245c3ca914f84f6267248bc9cf20fa3cfc4e18639229d11ae2358077052a1e143b589cb133a273c358881986fa23f415383a288d724c420883b3005e0ec43b091d1133a1e6c3ca89cb139e206444a92531426259c1bc854d090e26ec13b895123a6245c05f846b02ce0e6cb1096f8a3a70dd428395e2a3a309ec49846998d7e1a6438789b6a3771aa48d1c8fd23370a9cade49d1876a0ec44e8516f85121ad4348515186362522899d13313bd44ee37786a9270526be7508471119926264d08491133d261630e898481a303444d28783135d25364a689888ef7233c4ef95bf0ef544ce4fc849113d51dee24e877a936b268427f89b4891f123c4a15131855e0aec1cd51278ee21dac4fc470f875e0ecc387439f8f1e0e7a867c6b3075e0ecc2788478a14f1dac3c189fca0fb0ed41d88f3f0b7d18ee31e863a891f123c281890aa0ef0afc1599898a03f27d424b89e8891f13f427f848f1269248e27e850309fe248c24789ec911b21d431c888ca02f186c4f041bf837e24a2014c02912114016209862d28be18c27ffc03f28513fde1bf893d0bae28327a5cf43033e186c4c54f438c36250279fc413003a00ac0128409005e0ec479cd8cb318a1932501c2950ec20ed41d8861b140626140b585c7245230fa014c031003a0094017861b005124a61da83af12513c161da83b305125c72711c6c70d921e8261fcc3f182b17242e68a028bcf179c60a49d5876a0ec42c049d183b6178c2e148dd855a0af410348cf93be233c250849f13f1233e4698bed11b923364e888cf1c4623324e8c9d11c4612644ea49d193c6127c4e84ee79dce38ec4f184a313d53b9e46988dd092e233a750c411076610241d884871ce74a54073852c891f0ecc1d880e7091d390603883fe9c77126c24c89f89c47125424888d284d709ac14a89b2982b104c1da83af182a1aac0db86310b391ece70c87b312bd386630f861d140d362614a8761138e264c4bf83133081356628089ee8c7718ec50849718c7225c26a6c5cf13fd30561da83af1829352e20a94bc929b14cc4a64bed893a2fb2692c60f22dd345610d96448d4f1a9c1494d0d8766620a319d6530c653426155983497d31b24af948d580c64012165c2cb11a90c8e1918be898df1dcc6374ccd883e5982652c42d3021324601f83bc8b27164caad4c8f84b635625f9c3f917e5148622985208b7b10d42de4c8586fa590214ac7030529311eb3c972083cf02ec0f34c1b88464eba5e0c4352d19) (q (ReplayFast.packedGroup 6 0x11c423cc5c700ee067420983b5075e0ecc204837f0c6257ec3588729037211e4a868f3f31321e3c8eb89511ab511e603b819d20ee171c04385ab31320a9c4c944718b8e085c043841308220ebc01586ed08d7022c17444498d7206e4c1b417787660ec4292953d02ee112445e42cf8d2a0b3a224c8d302f2231a1d3d72312a10dae31d897112ed0a8e31c9112850701dc0ce83af07661acc23c8717244d09ae44688de849b43dc23f9108834318e46ba407792ca0a0c1b58077034209ac1d880870f52093404585eb18da11c2141c1a112ca0ec41d982a32a7a22b41d3827b05050a8e0d0807704d625943d28087050611ac35f89250daa104c1b5862d1c4600741d983b107fa0a8ca158ca08547489c3a58487115a2332141c96500ee25041b5893b0d3a0a8c48581a1125e1afc13589250daa1d841da83af0766021c3d285df23ae149449e892d126a1b0c2a982830dd60c3447f88a91082112449942a38d7e01dc0d0826b124a1b541d783b30546235c499c4771265235e15186bf00ee068413589250daa0ebc1d98477126d1b063a59295056a489a151c8d712de01dc0d0826b124a1e441d983b10546153424342a388ce117c231846b124a1afc2e3836b00ee0684135876113da279c4f786c10dce021c38585df115227a431c82a292df235c22d846b0d7e01dc0d0826b124a1b54209836b0c5a388c20883b307621e9427984631b0e489c3a5848711df268413d893491af118c22d814912ca11f4235807708260dac316841108120ec42798529223a11fc89b48ad8d7e01dc0d0826b124a1b544bd446b915a11ac1b581a11bbd11ae13d836b00ee11aa456c077034223ba34dc69b0b92174c49e46bf86d60ebc018801d07662494ae681c910d611c6015841308220ebc04382e901960224221836b00ee18b423896872a3911c603b841109e60dac0d0847111ad0b3e16786bf115a548a1b5c36b131e249249bc27b133d249603b81a1124709ac04388f788861ea21b5c08706d601dc0d0826b082610441d783b300560ec422182e90f52022435586e1055a4a54466436b87661adc1d78476852b104427b8bea834301dc4b2836b08220ebc0d084f708e50686209807706d6249435b862d12ca232447b8295010e248c3cf837d08b6048445089370f6600740188937039625bc1cc89731d1e3a140cd895d12aa022c0ff84a32fae06824b9c3af003a2ee4239496f87624a8440c894da4763b9a49bc34f2a8924964bd836a924726641b548f792ca0dac03b8413082200c400e840913f623dc50a86ad05c6021cba78aa7049a1e4c37088c9141e25047508a190a4e19342f2898b0392248c31c8a07033e42c247bc07712ca27ec1d983b1124a27b4a9e88f6924b259403b849713f523de25188de8a4b0ecc1d88525090d232620891dd09ee2632461c34f2e45223630d88d686d70dac247c087088603421b5c077091e1e4c171837d06d51bb61d788c8899f0ebcb0c83a50dd9133626689e11212133c4fd44cdb036133447b487590ea44f432e914290eb196c331913e891f2594247808690330ab4964477b8bca18b234dcd4d1275123eaa88ea1119906fe1da83b1187e48a43804077837e021c22180770d660342238c9f3135227640c096688343230c45f81a111ad03461d983b10ef6277c46789f9092254f44f54077837e021c22183b3076201dc34c88fd056a4a5406883fd2e563b9a068c3b307620ad494a841308220ebc015847080ef01dc0df80870886104c20883af00561e3c75080d108e30ba40448ee6873f433c3bd913281a306fc04383fd088601dc3c78ea11dce313ca9d8875254101de0df8087088601dc068869b103211c40df8087088601dc068869b0d661cc41cf4471837e021c22184712aa2233a185c3b5075e2dfa0dfd5f70d52468c0df807712ca25320dfc1bf0d521b1c1da83b308121e5c3958719088a0a9c4b786e0837f25cc3cb8409088a223426886a908223a84293892529d606fc1858fa7080e26d413d848e880f269413d8936861726143548409088a53ac2388ea111360e9c185827b12590e9e4c489a4837f1aa44b9879708121114a758925082222342688ea10a4e16744c283a7037e607a1d3c88d0e060e9c018801d07620724475819b12a2422c7d590951f4e425c04b8601083e118c2578535080d2496354888d12e61e5c20484450b3a2614363801d0e2e259c18f82a70dc217aca15892511d6066c4a88d3c924b1aa44b9879708220ebc1d98924931f17940434973911a134403b896512e5223644689658886021a48ed2ef12ca09e4497488d911a1bbc48e919b12cd247648e8077111a1b2406885911ac9247644686ef0d920c7c1da83b30f1e1c9c390989923ae11c44c7895118f62474474899e931f1c9c44686c90f161ca4c4c84711abe118c4ef488d931e1c54390888d12ce0a9c370898f0e2a22344b38409088a1c9c4b7c3fd054e0ad407e89ae911b10244c784450e522234393841107661a644ce83fd1d4211c4293896f31320b048b18baa933b263c83b8409088a1ca483e899d31320a9c4c98ff719f9267689886989327022c103498f80ee1a6c4b980768b3b0ed41d785e50b39261614586f512cd251e4c2894692ff0bcc09f4979833224c4a67819a92e757dc4a6496f854e0e6a4b2c27504d22592473c1251ec5) (ReplayFast.packedGroup 6 0x3444ad81bf06fe0b4c70c40d1810e0ed41d7844301a20ff4044826b2382233a135c0d10192021c06583fd011601dc1d783b10e020dfc87a8eb71e6a318486140d1805203445068087088627d41d983b1203e128ca9e88d881a300a42358087088601dc1d78031003a1b2c4e8829d0bb609ac1cf80d10392379c693902b050611c2135c08700ee067422183b5076209ac8b0869905461e7a135c087053a176c03b819d0812274436583d9005211ac2218413076a0ec413580ad11ca101c14a82b70b8a1d3c3294407815a031c3658087088601dc0ce841308220ed41d78409005e0ec415382ab0b8a224c44c98a9244e046420387a909ee0e647f64407810e27443658077033a0ed41d987190ae10a56043844313a211e44728295091e101c442817f125d123e1a8839a852b021c2218295091d09ae03b819d075e00942048cb11b36033406280d101e20a0c13592c30f5111e60438077033a10242218025015a0334062962111d61ea2238c1eb1e9624ea1ecc02908d6021c2218077033a104c1d9840907620f642388479141a19343a68487203d11e604f8077075e0ec423c866321e911e604389d1088600c400e85db073e4942238c077075e0ec432d90f887b3085c1ec83af00ee37021ecc087088600a402b928d006e1f0c3e3883324be0f6471d807488d7021c221821700ee067420883af076243dc70a805708e23ae4235841d2b1a0f6420f911308fa4d5c8844471875e0ec403b90f7018e3cdcad9950288d75a5c946433d851201dc0ce833d0f510e7e1d783b3111603421bfc077075e06fc88641b3875e06ca14ec3af07620ffc043422b80ae02be01b92612edd00a6014822b015e021c03b819d075e0ecc6748fb719d66264b1a8443082618b42c48077033a10441d783b30f525d1c461402980ee0ebc0148fb8845730542e3808708f20dfc0d0c08b25f902be0148077033a104c1d78ce919d63ee4c4c81a1015d06f620986b30d6e18b20d0d551010d02be115862c805300a404383af076202bc2f4808b07fd02be01485a9010e01dc20983af08120e7c05781bd0c9a11ac1b58443034235cc14e41bd80ee06741d783b3076206f43c782b51ac6196c94a8d730e9a359c23f88ee88d7021c221869905473a841a8837925423b9a057c0290c2e0e7c057808712ba0a8c0de89610c72110c0d0895505062fb21cfc0290c2e0ed41d7839f0b4a1adc2474449916a249a1cfc029015e021c1cf895d124e586445a844312aa23245f6439f810e01dc0ce84430f520e7c1a7955104550e7e03b819d010e110c3cf87a906fa0ec4950881904562534127c41109e6230a115c08708860a4c4674029815e16a403b819d0062007460a802904561ecc22485ef12ca1e7c3d4837d049e63540e4424f875e01dc87286170822093c7c380ad019613dc1cf90fe8893021c03b819d08861e7c3d4837d26090e7e03b83af0e12257c4a080ad03d624240998de6867b1ad447e86988457196c1154311810e104c20883af005611aa115c5a9182a00a411580870342110c14ec28301a108ae0438077033a104c1d7801d076610241d8828905160ad415382b31ad635cc6ad85ef08860ff432681ff252a1e3c68d839f11d20c42014c08700ee06741da83af076600a4395865b03421c6422181b3aeca03420d0c07708260ebc204950d1ae900a660a85a90342066403b819d08220ebc01787b3036608ac4b287a9069e047427b905b202243fc09380288457021c03b819d066e23da0d9c7b30bde021c045861700ee104c1d7840912460b7caf781ff0ca20af41248965018e55640fb866883430c1460a85a9010e01dc0ce87b303423e1c2f781b3069223da0d9c077033a1d8411541a18f660c1460a80af0b5201dc0ce8761034217bc0d9822b940628540b5898a83431ecc11e808700ee0ebc1d890f51d6e06840f4808b2766384a0d0c23d00ee1044018801d005e0724b128349067a047414e889a815f085c0d0822b015e386418b43a580ee0ebc118823521250c6e03b8231120d0c5e1d780771f7102be0d08217045601dc0ce83b5075e0ecc0578d6f1ae21c64aaa8faa815f085c03b83af0062007411a821f04620c2c68d81cb015e42e2185c077033a0ed41d783b31a7e424c6a0871885a701dc0ce83b5075e0ecc6b68d6b221a1c6411a90e48457104c31740af842e01dc0ce83b5075e00741d9871906b235c40578cb30456354a0d0c27703410a8e1da83af003a19ecb5985a48343085c043807708260ed41d7801d08e2068418582a30cf635acc1985e92d650a8e0d0830b08e2085c0438077033a1d841d782a30bd2112488683a50636066430f898b046a05aa151c1a108e201dc0ce8761127e0a8c16989290ca90b4e18589410c3e0a8c7d58077075e35c410b819d0ec20074b0c8f050dca0b4c497834b015e15e2151c077075e0c2c4a0861f1ae2085c3768087033a0ed41d98329062e24ac49686b91252475cbe382a312850c2e10b85a9010e01dc0ce8413076a0ebc00e83b308120c2c49885e92d6606f432689430c7235d4889871921ce08a486341a188e2085c0438077033a104c1d78631034217a46b58d6d3131068620982170c620c9400e81a12d6614920d0c5a900ee067420983af081206f4c4c864d0342250a292c077075e34fc1108d50864b01dc1924471842e)))) (q (q (ReplayFast.packedGroup 6 0xa8e39598a4853b1b2cb42429b86fa1e3ca644295a842504a149c4b7295d087e10f8f76850f0914a5b4285806e3912141c74d0fe509ae2b9882684cf00ec7b6424f803a182c21e809b317a4eaa126c9bf207908860e381c5032a1aec3484211850a0a1c3d541e58d7625d20b8d73502f205d40b88a2a83bf1adc97041bfa99a562cafa8bf32c024724bea41bd89da13ac1b141b380b2108c3ee800327f106be00e83832e86479a0d0c01d03be0794019419f8f1609920cec01d17225f3c3ad419b96f247ac5bd417788fe107c28440d1875612bc98c408782d2504a03bce3503da37f2018c123271e4cba017c523172100ae21583eb07c65df41f04029a68e0f32012c1e324690076017801d0d26021c01280290c2e16741d783b308ee00740158a070d462782015c01d0d3e00c2014c077033a00940158791005200bc00e86930d8e021c20983af01a2359c88492270c5a1d242f2910b0cba441a068c01d0d26066a015c087088600aa018c69d13b100ae014802f003a1a4c012808700ee067420983af0f4a18fc17191090ef61b82014c025010e01dc0ce8413081200ac014878b04223cfa014c02b082600a400e8693004a1b1c0438077033a104c20483b10bca203c3a48c19244d00ae017802b082600a631683af076201dc87b84fd003a0ecc243847f005227b2015c087088613f400e8693004a01dc2098411075e0ecc01583b10bca121c17486e1019262a413181f7121e25ac280896880531a744f3401d810e110c0d7802f004a021c03b819d08260ebc06885e50daa18b40bb819b003a00c40cf9109036600bc01483af0766124444590170341067e2098025010e034401785e50c5a01dc1d783b1033e11fc87b80290a7a41520cfc077033a009406886d50d8e021c2f281770336007491386e50bbe171c017876113da278c4f389e90a6a186c2a9870b0aea207c454401d835e01dc1d7801d07620a246b1942b1ace34fc23f819e833705dc01286c700ee067420883af26ae245c913819b1ae505de01286c700ee06741d983b1090e1b0475040d1835e009403b819d076a0ebc1d983b101a2121c75092950e9a1e4c15685bf02ee1b8482d86ab0d3503461d7802501a20ecc43588cc835f009404383af0762022c2f583fe806300bc01286c7010e01dc0ce8413075e00c400e83b10bca1b5431681c9244e245c0d7909f2132427423f81b393da186c4f341af80ee067401286c70daa489c48b80870bca0ebc1d9819f08ee06ba0cfc98113ce067c49a41af882600bc3168077075e0ec40d08f4b049906864f9849113b1066e0178025010e01dc20983af054e19ec37085e50c5a196c6b7402f804a021c03b819d08260ebc204878b0f2e18fc750819b0bbe193401782b1056635cc6b3836b0a0e02fc133402f804a021c0cd85df0d5253ac03b819d0f2e1e2c750863f130a1e643638411076a0ebc1d9802f12ce1c641418717119a06841b5941f0a0e047c87e900f1f4e04b444d9591074d068603b819d004a104c3c58409010e066c2ef864d0f2e3a8431f83af0762440c87c8b4d2215066e03b819d004a1e5c3c58ea10d521b1c06886e1119a0a9c14140d1810e104c20883af00560224174402993f6186c4f94025805200944914029804a03440148325033626ac0d082890516261c1838996834300a40cd896513ea034403b819d0e4210441d78409313223f43669289142227a427f8d688337034403b819d0e4e021c3659899088606ca012c077033a009406887290e4e1e6c89881b33131009606880870826066c318862d037e08840d7802503423fda012c19b0826034403b819d0c5a06fc11086310f2a1b2420883b5075e00740158025005e0ec42df98c50e920acc91381bd09e6093c2668fb2835f066c20980d100ee067431681bf044218c43ca86c908220ed41d783b11ad606bc2df8749244e06f427990ff049e13320d7c0d100ee06740cd81bf082618c43ca8029076a0ecc5078987035e0cac1898903132e475c0de824e835f00a45068077033a1d84068819b037e261ca27889710ba283c3ca89f5082618b411086310c2e0ebc0d790e513b60d3c149422181a2185c014808700ee06743b083b50766171c2c485db23ae28345078987132e1bac18996c6837f0b5c2098631069240120cdc08700ee09ac0ce40d18052021c06881bf033617a44e8895b13fe187418b419b81a2066c01481bf010e176c49e80870bb609dc4ad419b837e03440438077033a00c400e85ef038e066c3d9822104d7110c3cf4221875e01dc84f83b507624584862821910ee249a0cdc0d1003a00c40e381bf294e01dc0ce83b5075e0ecc0cd8d6f213e1c644bc8fab218a0884224419b81a206fca53801d0062071c03b819d076a0ecc0cd82890d6a533c38c829b067a0b6c387831b117e254c250895c833703440df94a70bde09ac00e8031038e171c03b819d0ec20ebc1d8819b128e42641858d3f052a489c37286f50e2e426c18d908d12ba22dc4b08949289e0bbc44a92530e8e1d146ae902a852b034400e8031038e066c1858305128e06fc2e386b300ee06743b083a512ba249c4a9944f04e222d444b8945088e2024a7188be84d701dc0ce83b507621e3c8b0891c837f034403b819d076a0ebc1d883110dda1c041bf81bf1ada133c3d985bf20fa1d2418f41bf8052) (q (ReplayFast.packedGroup 6 0xb7c4c949bb8cee1a1439c49b7855e0afc10341f5989230743b781f484d32d941348b6e936b390c4c749b3a99231a238bc717104926be3058099099d261e4c389789357121c443415382a624947f848d9855623624d4c4bb097255fc31646538fd6194a4d2c4b908ed26865ee8a62933f267c79990590296403a4cfc9251e1a0534781499d82be0c6a3efc4bf0fbd24b616f892c933322248d981c4930f1df44c3476d8eda1d9c3bc8b9c932f08fca65498f931e24ae3c4892a931f2c943c28b0e931b222492781c4805b0064016498b95aa09ec5744307977a2ecc1838bc693135d440194973944a2c34589431992e62bc460683191825261e3c18789186d241621a890523c526164c2827304e22b624c2cad704f62bd24c0d2732bbe47124bcc97918ce1e14619497b91723f824bcc77f0efa1ddc61849778f121dc461d49758eca1df461a4973963a2c0c1898afc915722ac57c8aff061a2bea468c9d313ee12844684971980a610c603496f8eda31345c7496b8712067234bcfaf0d2e31424b4c03f18fd25960ae951290371b3440d4653b196097c329490587120e1432948cf96121e1458d48b99172233a47ccb250ed62ca245cc5d70ba62caa191ca1b15921284567430f920a23e424d88b881bf259406f832318220c3c60b4967af26613c6378777187125961c58c0f01bd2586129895e8617118c185495f80a6109c9bc80b78f9e02da4aec6ff05f9256e397869092ab1c84427406d80da23624a9c38929912546a42931f04111c2e385884e929b31c46cb494984464a324a3d21929551f6609584b10fb125160a581511eb924ee3e4919f25321f0c421813102a2109c49d840292871f943f187db22e648fa4a0c00927ed24fe9399784927b0aac1cd493ba846611a49bc2ad126b1aac3704701845e1c02499c2450c6924c612294ca840316f48e497d504020ab424448ef91de368a232d613118e1d6c407445d88ca1172497cae51de124b611f961689af12c409584d6841b12f41da40a980920264ba280a900fe0e7a082c105041924ae3c18b1282131adc084847692531a1c38980d52dad249e12195c2924b0544905490380b2240a491c62d30ae13ca143d3c7050d24761da84bb0be616142cb98be922f04ac5cd490f81d21232485d39d2add182609a83308c0f181c30449098bbe221a267c69b099d241e1c98545030d240eb39939e91ff116c47ec1312ab923deb09887d099219e42d148efafa607b46ca48eba3d62362474c20103352396044888691bf1e34a6448d9af6e194246bc09d287e0cf2469c47f1551233e56f85d115c1225644a9388919b1d342a6852c91930a9c15982072d65231e15b91eb242922fe2cc9190917b08fc8c848b784665efa435c7b90f8a21aa0eec1dd282522d610e8dbc915b19947cf48a98cda3e4244dc7c50fee5d222b3c1950acd225e0988fd0912b113c23a86b30c592236305823f3191222e119821d217d2216119821d217521de66a8f9c90d755bc860485d8e6662e2420c4b72efd209600c95368d3f183c34f481f8c1a58aa0e5c1cb11ba31aa3f9c1a131891f7622984868f67085c05246c38d863d423cac21d1be91e4e2b48c908ef70e24a89474b89760cf23a2c7451b751d1e38a87a08e8b4fac7c44725890e12e427947178d7611d2387c46f0afe62aa385c7210c591c0610e908c8deb04d4b6846ed8c16224a013c139097a599c27b8629004e4fd22a5c4eb2e750ba62a582e88dd713d427b86b303c307849fa46e581aa047a362c7550ca51b0e7c58f8907623e122b3c6110acd1b0625b843925124b1a35fce0d05e238122b6c1f30ad91ae6182838d07422da2006c21b001912ae42384aa8d474acc19e456d83da36ea006c14b05e2049400643118ada0c4234dc4390d351a7e260833c8d3b10ecb87426984d22fe234dc4c10c260cf234cc60b04826322349d7892e0119a676a8ed727d6368232ac23f2ac5192ead18faa8c7f2df4729447185820aec0b2928a850f10f430583b52a1a0a1ca9484708c7756b472445758aea4e1231cc14b1ec117ce3059398849f182c127843d2a19123e3fb848e8b570e842838c1c8b3b1fdc79495ad1e9115e625b843b067915ce30082290ae515d610c8253193e1f422b9c70900964f5c1e6845b0ad22094b8045718d861b141e945538a5a5844293452584aa5152291d5ad1f31146e2d797608a0f0e3497c450182663ea226dc2711741133e21c950d23260cf2266c133024e374a247d5ad1b7911e604a949288e31ccc316446b85da047c7a744498d961b1c2f94447807a3d9a00ec01d2759106e00e9460882700746a44411803a4a3a204c01d27fd101e00e872483bb00740ee40e9803a03a21efc01d30bd0f6600e8fea83b300740ec40db803a036a1dac01d232d0ece00e83de876300748c443af803a146a1d3c01d2e850e9600e864a873f007493d437f803a53921b5c01d298d0d2600e941c837700740dd433d803a106a195c01d22a900ce00e8032864b116c1e7431fa4f239c218dc4c32db2622218bc23f24f90c4623183b8850f00748cb9417050d0c2e26d83b8860306842e142ef88de163caa642e9960e13d216dd67327090b5e37f830085a7007498e843d01360f341e5858730ee4144c5a424f803a182c8cb843d01325d0c12794170b5e18b49cc980b3185) (ReplayFast.packedGroup 6 0x2ce61fb970491ab052c733426b84ce38fc59c83fd2fbe09ac21595f111aa2ddcc0187d10fee56b432f8ea496ef197c76d48d58cbe3a4a135cb3911aa0ff49f597df04d657c432f8c7a84d75f7c675840b081a197c63d97df0a9e1c9c9cc84f309ee15a422d812104d60544c01853d0faa4a640c3838b04f61ea48e38b7684d73b041358eb500820efa46acb3911aa0ff42158cb291ab095c59c83fd0c6e345421685492be2196c77283930a8e307446a8bfc9a2b196c7628c551dad33ae7448c551d1932ceaf8865f0cb63b92650c54931a5196676a86591dad2686029933b01e200e40f593bc887f4cec07897a884cf3dc41338e45134210fa648c54925761044c6949a19dd60fc421595f101963284648844504824fbc2c689a099433d9cc48865f1be5324632f865b210d10fe7228eeb087e5f7c6484c9fa576634c35991cd158110fe64880cb07ee10fc22180990c6e12dc19e8c9f257613dc359837f239a11dc560868b0e4e185264fc13d02723d3c6dc8f6b26761f443fb8d151ed132467b78c551ee531fe1fb97df037d2b06560852898f73b6c62a8ec898cf196c72b4c55ace64932133cf711eea319c62a8e450c6e31b47758db903e6099cc3a4c6f9eee47547b64c6d88560264025802b07d62a94ac7846d01d25f7c2444c679eea3bac631d18f1edd31560658e4481c3562c4f895fd2c02156c07097d49673197472a4433886612dc19e4b2bb07e00ac0258aa513e75eb44f94ac18ec6149a4f7c72913dd246e5608b3891ab60c41559602916712f4459485790ae0c42253c463094d22ce09c84f688bb1174459440f8296597a085c14b02150f9ea6e89d287b3197476140e187de011c46a83d91236038415585c116550f6603183e707c64e1c20783d889a7026c21b84d31fd12356ac7945911a92626ada898922ad314e32e9070931300149bf43d985560f62269d74b131246ac34e43ed89a65e441f64c518b4211d430a844f067909d610b82752bfe04849864c4f89860cf23cac22f0f292c96592825704a6437a626c74d1126193c20a83db26ad186630c83a498933e6c10e8e56987f03c47bc4c3b84062d6a61cc5b3086a4d2c6328488963355040a58b18986f048c6db4c3583ae504a266c4cd1c1637ac0928dd6899b04b42668de4986310cc618486f80765822111c223031e4dfca9743ed90de134c1f68015003e1b341e592c713e930c68e683e29833190c1f44c1781e23db260ac14b280a50ca609c0391efd304601c8f8a9203397423f8900981f0af49b94c0d81e2391231eca9f0c7a29c240dc4f92e2e206c9834c0b88b64e22096c133025a3d3a603c67723e92fb6c4792b897d745ec24484c502312f763e287db282a52aa5dec4cb176f5aac6dc4bb38c0a614a5b8d8b317351bf637e8b7091570c5431488aa973716545cd4ba787da5cc42c5976b0bed257617e86fd12b911e623c8834973b55acb9d4b9ba7be235a5c8c01907992dfe1f691b70afe4f5c04c84d313ea1a6c0ef4b7b9e6e4fbc78c4b718dfe0cf25b2cd4717412d36ba78c40965b51b43e195c096570fbc03183e7176e27c2594c24b06cd1f5e3eb96b0964b3ca412a8f48963b00f44854b1b9eaa62ea58cd17528ad2c3694f8fab046e3aa2457c8af217a314a581caa71f21041604983a900b20eec41788270f6204143d54aff84a6095c86a4941954e4332085c12b0216000c4a0498987c6563c4c44afda69e0f3a57dc3db0c9925a623189689423011c9f583ef13e257f4031859508ea1134508840f07c52be6ac485bf2f5a0f3a49cc03d12712bd61198fa095e315a431a872911092b963948316954f095c2148605043a226c8ab87d1154d2006400827c95c352240524adf8076476a56bc00127a92b3e0fd85f083c304e425e94b503c213da1fac1fb07e9078639181e080df0ad4159806f073d2a9e000918c9433118ca1d483d88c64db495640978c02025c41e495180a6254250bc7a906fa1e7a22ac45308aa0472071c13905f23554a54836101c6623250ac353022d284e33995ea91df5f4c4774a1180c6114422688d50065283e0378032941b19e4bdd4a07895e14d438484d4940712bc47e45818bda16042fb49ff806e55f24feca05255127eec54925890cf219cb0349f9884e19b20f2d26f03ca023a4fbc06323925d440dd97d493eb0fb42d984352f42134a4f9c5a103bd27be1a787a893db57348e181c893d703c40f787f10f7e01e239ec73d16e2166c1e749e98d961b1c2f649e78b2a18b245ec8bd181630ca4f1c03d2af127866b091f92a81277e01f957c93b75fec3ab86f906792686277863486cf0d9c4d049c38d52270c4c649d98c1a17124d4c6290679266620a89a89303213c08d495d92ba471404e833c84d309a45e38273174d1b1621e825d0d891826b1989808613102cbda428784661822127c24f050d066e2e3819a80ef5f4c03b42dd85ba0c224bbd1a9133125d63be8976917b1dfc4ba48118b1a22f20efc6cd03bd0b3e3b782ce8a3715f428d41af902206ba40fc585103d275e2be98628f47013499646a58ab61e8a0e7c6a5039d0816350820493ab026cc3b4407882a3742030c061080d274eb13958a93a31b3cc1049cf881a49c24e5c3ef2ebd271ec168652853b0afc15d825f0539270e9dd918103f207124e0c1d70c9d26f6b728b189327))) (q (ReplayFast.packedGroup 6 0x18ce11680cb0a49148e00286371b9231dc8c785231b851496002865b1b95148e6368b2a8853150c53a422d816208b468a85252ec610a4058822d1a2a148c32e8fc28a4b148c058822d1a2a00145b28dc28a4702c41168d150c6e03840664429a31e49347c385230fa108b6633822d1ada0fe431b865b085214940708633231e5f7c89e463387f25f7c88e45259ada08b432d80050c6e14947e2924d0fa21fdc80487452b5a3e6a292cbf32bea1adca668c7f090611d2214d5f50cb62fcc35b84cb08ea1134a6684290c662502214c00520123f1492687d10f8a10a2116cd6d000a18dc05881bf045a011432d8fc5249a1f443e285250c67463c7ee4525a01210a69f68744845b35b431b81bf0a8608b42928659085211fc72745259ada18dc0df822d0b8e196c2a180050cd23b1423f8428845b149432d822d224a42bc8c790092291167602394cd18fe27ca292c1310a860544c01943b08521f5494c9422885310a40a88867300510fe2168c4e848f116c95d4005848e001421480b104ae58c46af8266848f2ff4002c0051eda02c46b3800504ce132c31b8d6f0096091c5049891087e3d9a123c0b11ace001413384cb0c6e091c804843f9342318c7ba4247800a3d9c123865b2af5001621480f1000a35bc99d87d30faa497c94c9327006a10fc29293ef0b3a3eccad881391f4218cc7ab459d81e24d4cad18fa111823d5a292c0f1048e00147bf443f800a196c7dc42759ab62a8a002c0f104ea1494bd9843f048e3e1c002859d1f99149613a8d67087e4cec3e9925f264e00d45048e5484eb35bc29290090b3a10fc7e68005a6761f4c92f9327000a03c403c87d525321f443fb843f04ea1b4c7cc45259ade03c46b38d692676091c3e887d30faa1fdc92f9299264e01e40028d71215614948474d7184ea1b4c32d90909adf01c46b6c0b1019935a605884cb01a9359e03880b11acb027c0664d618726163a6afd8812305357692b8dc09ab7110c54a4a13a5e24b8a2c7c0f10a8660122bfc3f730de0f2c2bf858f142611d422896749ab344f413f911c9aa70fac21598b307920f34a5084df002e5fd24f9c3eb154a27cc1e64d4f898a131cabf94b69a9b049c60a4d4988e62a5242cca27088628aa114d70104522154002935884535c04114970d10b12d0e5a18db6996710b46869410934340244d08cb29a8f4dc49a44c91885a324239ec04d0e7934f6abd8dca9a37107ca3d426b87d609aa184c4150611304e01d8c1299c310bcc614cdf898a55c2303c6010c0d2ece23798aa81a3107c0684221a85608824ebc9d70c5d2e2e21793fa852b10ec14a42d3809a0b4a38bc4510e2d2d968c78dc895070dfc39a4a77a32a46a41934a6d80b2014c6e14a35a4261d5c37c84f29343402468d491b8852391448d8f66927b41c49f3905692372ecc7b4410d971604345c1448fa44218ba116c22d22490ca62db937b174e0ab40ff42a18cba3e1a12cc65d1c0908e6072940e84631c2448b8074845b5f349264215871a08b413e40d584ce011400680cb04620a8412c89a104b204e410a814902a21cfc6e380d50a924aec11c98d2842b36f409c9335042a085c17695af003252a217cc37912790a8606582a085df03a424442a184b226846db814b28ae123c3e842599b762ff47bf42478072014c0f593be842b10a43028259031e085405c423180965ecc1fb82312b5e091c071829f8d960abc15f86c703fe17d2071c1392e4a0fdc9eb846d009661bc2bf82ef262e56ac17c88b31a9e1524c54829f01c508c607b83f727ae012cbd982ef0c6e098c150832904622ee410b891b0cb63d8248dc14b266a196c7cd4231848e3eac12b823117450ca617797b301ee0fdc9eb804b30de0a8431b82630fb63df412b813d0652196c7fe432988da15fc0a58a3519be33840b39307262e56ac2a48a82854318dc13183050542091caff84f10652095c1c6822d0cb610cc7b043298fb6095c53b8a55065229b23edc0f11b7510ce182814b024a246c6a28b64801b10cc006865d1df500362ce80cb0cba351c006813927de2ff469e400dab622ff47068ddb0296515c3e887db0fee00347024d47ab62384c87280f10c66404409c93ef0cb64432319c38d029604943194d4184362952319d2e728ad167632e8cff0c66196c7ee44338c6e10cc065865d1f0e36cc0f580f10b3a01e269fc0f11b5116762ce87b88867032c32e8f87134234fc70280990c0a08642ba93351c3e05440a58e2d0866376a69fd8911a7b196c71944338a92009c21945238fee148a05bc053016e57925fec05317f9346e026802b07d62a9424197c525ed34569f580cc808b0114728426b88560f94bd1801515490116133826b008a0332675c5472c3d32ce21583eb25ee01340158aa50b0e11342448c7b857a17046324bfdae224cea5b5cec926823b6a5b1c90f110d0fd64b380df1f5d011671f8b6b07fa01142c681fb21d621741fa863704c6095c486cb6304f62fd21fac3a10f325ebcaf8404596d62ff4ac585b1008a0fd4a66842b07fa18dc12b97df22b21a1c25c82630c2a0cf404e932512192ff65b583fd17f931562a796e897fb5f7c7278c551ca52dae71f80450c6e2ff4a66958b16d6098c60e83b3013a4c9412b890d921a23560a888d4983b0fccbef4bfd9c9e463c72a426b84d603325bbc65d1b45) (q (ReplayFast.packedGroup 6 0x35b47e797c917e506f60188fd7115202c40de8b7d1f8906f60de80cc806322a40588031019a57d45f986b708ea1134a66825680fb4ee403e81972b2500c60188d6c8c7f356c6e342579296108c31f866d16fa3e5a018c8a9037a095c4a5863f084608dc33680311ea5252e7e084271871095e5f9846d090e0fe4b378047085e02c404e8621097a0cf4c5b861104ae3104b948bb3195233946308cf084af02744fd94872d6a2eca0dec3f92cde2fcc23695f50d6e011c21783e73166533403184172f2212248e4808f04ae26c40dc81b7117606f44578507129522a60598fb91c9a3ed421388a8968724ecada4a75994a1534bb88a2b015a298c136827704f229d45258a8b03ae264a30fd7ad0c3e110c5ee461f9f5e08f430f4b07830a062409083950a0d25068fc95689167198c89a4737853a20bc9639777257e55341fb86b101320dac308869b0a9212dc5b28e9518321cda417c06f07d65f7a3e7d2bb2fb6328214ec099085e12f4b92833d17ee1844a5a829d1765122e2a484b709165692310c84517e60274b9489408a17609c3104229a53255a2059cc1b18c6142c05982288cd319946e742299f9e5b246e540b38cd21f3c114882f00a65b24aa38f5b0f6e052c8b9943501663efc12885b3291e193a417cb431b8908a633487cf04525b24aa38f950f6e45cc33293851fa63efc3fac54d2f4d08a66e28dbd0a86118c12982290fea36fcbb68dba8f9f1f3cb648adf1f951f3e2178dc51b8e20ec2d983f107ca5f8c1f046698c725b248ea8fcc8c73198c6e4450b9836318c04c83b70a16372c0298adf2a8e3f5c3db854922e659f47e28f9b2f4e094c33486390165142e60d8c630f9e20bc28585492f4e29b445995470f6e45ccb3e8f591f26052c9ad48b39b7a36dc6e19279231636ec17896288a17142c6af8dc71f823d740788c008a1710bc2d983f12f4e0f84af8853308fa2f042fc850b0cca3f6a285c3a9084e2b7c2858db6905f1f3c2178c1b18c602641db80b1027212f4b92833d0c220a746b4854925765e9c37d845b160e1c4c45982ed006a0eec41788270f6259f493a8f929ad302c422a8d5f1b8e3f046c68f969acf094c05b4d5f95be356e5be8dc28f9f318c6ad86631f3237247af825300a6551c0a587cf0165356e60d8c6301320edc33486631b922b7c7ea4c638196306a61ec4431471214e1c68852916704e4ad788b3296a1acc936871308ed306e0588c1b019a30f463194dd1ab63f3c5508fc49ab708dc68f8fbf18c23e52631cc63046e22947e6971b0c36330a631d2571f9d30f61db84731cae5bdc728854318c6394c3318e5507fa30f42a68c678cca396a631c42f2b76393c1f994dd140239544138310983702c40668c1b189e318c6338f991fba31847e183f32cde31fe3328fe098cf1524990923330b23f12631ce550cc6395a627c5491089306e05880cd1836313ca6e8c631ca63d74be08fc098c72df4727888f1eb1313e6278e531eba3f5c7ea812327e5313e6318b7d1c9e0fccb378c4e98c7223c7b092331ebd313e72a8e570cc2396a60dcc1b29ba313c7298fc119aa3e5a60dcc1b189e394c7eb92331fa9313e2138b7d18733e4c7e2866d1c9d306e21780b107e62facb37813b115e092c28383a117852fae1f994cd2f4a45eca258bea9833351492a86e12bd9300601d814b2db919a61b58139180215243344c01827203dc21c84b70a924aec65094f10e561acc36d91cd1882149c60c83fe97fb2fdca844bfb82a22fe42a78507074228da5fcc53d02a228f25fbc42f0886246c9eb4bdda68e46da22ac42f07e230e49a597a508aa5af45f54b65827a56c4a1684f896572df476343d588fe1b441ea49798a8e25e258cc0f11b1d1f5e3a6854d0fad0a66025983f05322a9230fc5330a9a187a41dcdc32b76371a3ebcc1b301a105441d87d70a59187e0268b190886473c531859b0c3e1cd45594b19afba0f2c52e948b0c3e2a72581c0391c8d2a9e729947d1c9d27c61128e9c9343001472c494197e610bc422891b853a4142433d4c31bb108b67e880050a8608b47b1484587fa542241cc74d0a9a1e923fecfc716fa3f622bfc0190afd18ce0028fd0886b47ec052440faf5a510a1f7cc3f1b990f561ea8839109a12a212bc3ef00c610d41f189f1089a4672116c14b17ba1f9420740d5a34256d2002c0b101aa095c13380052cee3da2002c22d01aa02c412b8267013e246c00297631ed908b605880d504ae08b41334257800a032c12b400581aa00146dc425781aa246c31982571c8918ce06a822d1c89149699f87fc84af03540029881154e378cbb18d1f207508b6553865b2089035631b80b10a4a219c12b822d013e098c319800d01aa16349f782412b6218d4b8480cb09de13c428383a101ee2fe45fb849f14dd18ce1168867000a032c6e2422d90ce08b405880452cee2c647a988670162011411696770a4a00146de8f950c663e3cb33854f0cbe2502319d6770466197432f88451f323e7c3198f9292833e7cb3b8e5a90cf08b41db84cb08e6118c12b86370162098c2a18c0108862fea3e8cffb27ce4082292c5250196196c72b865b045a59dc7cd47458a9256c409c866983c23242319c42b0a4508b6319822d000a032c6e0465987fa1112319c22d16063932291c3fd2be108b61168633019608b40258a090a45) (ReplayFast.packedGroup 6 0x36f46dd8c711b9101ce3c780310c160274217833d097a0ec44a18073021a012c4608fa480e738947d380f12eda434403990a8821b250c3c780f70062182c04e842f067a12f426284c72a1a0ec4058853d13f6090c0d3976d2eea258c8c8848f040637e42a8988b0ad22ffc08649fb9c162b7c87149638c160274217833d097a1314263950d0762090c0d3976d2eea123c1018df90aa2292a4a1cd6d0f1f00c4305809d085e0cf425e84c5095a0ec406580310a02104c3c78e532c0a3ed23c7d5bb0f1e393c7d8967f28751e3e0a88473085e53341f9985908fa055468597971691104e2098fa48a0357d45f9859508e9104e7e580311ca23ecc5be8fbf29ba61647e6855127ce5dcc11f8f8281c7182c217950d11ae57d2018c9fb1402038c2098031000a3f447f18dcd0a8604cc11a96c92b463eec28087e4886702c4131838d1bba381c129843281c700c4071878f12c60014473803113f61e3c0718963071a00141f789431ec6010c0a592e72865250e0028e391bba052c09281830fca312c703478f93f6104c04c80e30062001425e8139128615246508c9107de03dc3c781711b9a010c95587d324be4c04aa38fdf194a3eea3c7d2bb0a9210b440c878f0a4e5f7c3e783eb2475250e4fd8031000a28041c68fd912863732500c0050062038c7d649fb8196104a4b1c0051f59250e078853d02a24a9ca0181888e7f401c7d3888f21cd1c7e2a18fd0886b001471480f11c5242b403990d4830b04c421a410b961609ec56e40e381c600c4002871f02163f440218f630a86052c25881271286061406583ee8e635eb4628410b806200147e880431fc639647b1823702151c7e018800508265db406583ef1f3a3e2c0398dcc823b14f42a1913881c7104c09e80cb013200c405880e3023a10b425b854919424aec238872b0e621c7c560844d239a258c0258c6d307e20bc98b411d81c6104c06580f7000a00c41f780b102ce04747f386651fc50476002854f17f23f62071c413019603dc002803107de56c462a8a6d0726151c0718549151626c408e40e398aa104c09e80b101c626c4c468d550e7e0cdc00c8bb881c7001401884132b62032c1f78c5514da0e4c07b80b113f6012c50086c701c662da536d0b71c7a01cc8704a018162098c62a95b1000a2a3c537825321c2355c36880e3164927ee0588263000a27ec5378393229a445c56f8e3c93f70014058825303ee381c56f90da93eb00145958ed892c712dc2a4842d1582122c9e4923a830303b40c080b2929f409c8a6888f222d104e01880051f3a010c72c866d1fc5047662a813b097a5cb404e842d0a9210fc65092bb25122b04398833b089a48ec3e78413023a0fac2ae8b908b3b167407048b38296054481148ad885e0e8440c8d450e9a1534bb8852b0a5a114cbff933891530e846a288688e4757b439196489077151c2a18e2a8fab2df4874473796fa3aa2384c15114021f8cac2407380a601ca349d4c31c2115ce0988573036643ca30fc61f11aa4904325ceb52b763ac2311c1b7129d187e7338b7d1cc515ce058899f15c2402a280d2970e121a4c311407383d626540394395866e2c8a174c4b705d102ce51e8b4702f62b32018c0b1006215cc059863f019603dc39b83951a7a372c7e78fc50a86108c6a68f611f3626fc9c28f890faa5db494c864a872b026439b869b10760e54bb88501201219947cf89bf1f1914069eb91b70162012c04c806f2f5a077c8d4850118824f5c8db86b70e6a03c454e86650e12187a1cac83b01e20fdc1ca85430a010e561fb866318fe0fdc2a6839504065f4c52545018cc63f321cac3f714ea198c0908fcd072a140241dcdc30cd220ec6de47378096026421783eb307e2a94bb886b708ea1a3c227844d1a1a2dfc1f082992352190c62085310a66052439b8fe510a7199c7ee47378cd203c458387e322e6311412986631f3118fe0258099085e12dc065854925121cda059c57301663ee431f8fb10cca3ef47c8883b8a9a48c4c06463f8c7e5dc43328fbc8c7f0fc4c0b4573806202cc0de80cb0c7e15cc6818fd71b963f3ca0395bb024204cc7e28fab16fe0e5414c45738c7e00c405981bd0196214c536883b01e222a44568fc11f963e5c21185431a9a15cc4df8f5d1f4e5db47c248ada54e1f4c41b8e5d1f7e15dc7c948a987ee22b45be86631f8520ee41d8dc490a718fc01880b3037a032c07b804b085e02c41f5983f154a1adcbd689f508ea4d1c226929d00a2111429988a901e2214c0b389451471214e078845b2eda0d2409094071166214c7d3434988a2113c38996bb069122a66e28dc70aee36f231fc031016606f406580f7013202c414e81670c7e340c7eb8d3d17ee2fe231fc8a90c7e19947ed8b7d1f9118fe217854f259e18fc0788bf9115b198c7ea48a98096026421783eb31662a94b3786651fb6343c6e7853d02a241440788a3c837b3ed429e81510196370402980f1254e501c3e987d50242497c94c8189071a3e84ad08f7f03d601ca018c0b1037a00c472b88a92dc6033468195f517e65eb42d081df299a3e6c9c88fc4806306f401880b111520334afa8bf307f21adcbb88475089a5334633896318c222b24b1c6651f9122a60de80310162033412bc3f92fbd06f605980b11f7239344b18fb1019a5374c0b4031915200c472b8fd7037a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ca2c2c14b02a223544339018832702c403080810062182ca65862d0d2607042c281b7036217540c980cc8bab02c4030816708e6390c0a088f511c2238cbcb899f2b9e5fda0c9c42f067a1b0c40788c70e92132422b80330326175448c46c3a99a0eccac54573816200c430583052ee61ca410b823f0c5a15a434985730199187e4a283228ae70204a6e841300c2187c5a18cc30ae51a4e058806102ce02042398e43028200c4217860b11ee0cf447a88e12f2e052c0a887d1133d152e217860b1672152c967464b901e231ca644575885e182c9e08409040212e427289aa861f04947b24081810235b217ac60b085e543419e806f2a51082e1f88bc0840310bc305833d08120c24272814facf65422040c0310c1610bc03080b101020fe45f995092fbe13b426f81670ae904265f983f904025332040c03100c202c40408c4f074e15249008109027e22a4c6985230f9e57a4283830f134605f446241098c161cccae1941b0c5a08fc08440818062182c21780610162059c040813f05ea148c1d08507029e0cf432588450812532c105862c8c9712e424384bb085e182cc45810d0c5a1384272863391ca5422086c10d101d148e2f987270a9e05b217ac13f0162059c305842f2a1a5374a6683f32b166164bc8966f0b72622c1d08507029e0cf4204930729aa259c7de8e5b1eca223c7ed414f91da483c4884081816201840b38031085e182c30b83050e66570c0398081108a0ff429184e306860d3c1aa833d139224544c8899b12fa1a840a5814f07260bd2291c031016201cc04083fd085e148c30587330c5a01840b3950d0a1654a42bac0850679142e144828b054e0ac41d18360810b23c490789148103182cae1823f0e6618b42179613101e231c3ad854f2cde0204044808502da0d3c4f788bb0d561b8419e85a3055a142a0b6c4f709f6547c2278476821b1d6c18482b723d501ce30595c3047e1ccc31694dd299a0fccac585bd30b259bc2dc85a30cf253542448c2b10f10186018806102da012c4608073000a04345048dcd00a6010c7ef8fad1f3a07cc1c6821b292110d60588263000a43b421a90d515fe09046a0416d80e60014086816d0a1f373431996c91f75095e7e884631f7505b60188061013a05b421f8549004d05b60028073021a018401883ef02724fbc0028dcd1822014c00296cd1fde42c44ca90da821b032c030c0611ad901f615a82b102da521a030c031021a01cc04e800527d6095c28797632bea0fe421f9521235215d40188073142257d42c183f917e65d8c9f58047013a0014280889708a201f40308197006601fc0cd912b2722437a2bac5f9197a32ec7488ea3139615d47634257821a095c287c10d00e600140df87fc821b01cc002810d0c96143c8818ebb2986385a287c693000a225c2874693800a3b44b648da48c970014039810d00620c942a4966713425b0c7dd850f800a53cc3e3925f2a8e3732192c0051f7600146e6800515be3f62086c073021a0274192843f0bf200147e88e5900863e7410e825313110c960028fbb000a3f4472c8a191fb104360398325021a12f4039809d000a0cf42fc8227183a3f1c72c93211f75089e0028fd9000a109c72c8fbb1f3a00fc11397c2821b01cc0868325800a10ac21687fc821b01cc0188005021a1524b338fac821b01cc002810d1fb212f404e833d0bf200142138fbb1f3a094c10e803f22ad0436039800501623abc4fa813b17d501ce04e80310162182c217950d067a131425e810d00e6032c02580b9079e2a940378b9a817355ac4f3847480e7043403980310c160274217833d097a0ec40d380cb01723ed4b648dc6817304cc2a1860b013a10bc19e84ad02a2501c05c94691b8106f6a3b80410d85069e0658fcb1b8a2b7c7d9410d80e600c4305809d085e0cf4256810d034e04cc0de850f064a192c305842f2a1a0ec4a618c991c3a235c9ec91910f861eca325c60b013a10bc19e84bd098a0ec41f5864b19f22dc2192c0310762182c04e842f067a12b426284bd021a069c0398133037a143c2a1950d1b4232dc46b862d0e06192c76093d90f6e21440e684dd006a0c92325c60b0c5a55ac8d6450f8062501c05a8d8e837b182c04e842f067a12f42628500834f043403983050062182c04e842f067a12f4a8683b101c6069c6c18ecb1c4a235c01b9191042e284a0d3c3210379038e02393eb01c5043603980310c160274217833d095a0ec40d381330a1e192c08694670d25192e01883b10c160274217833d095a01cc0d3850f0266192ca338fb48c9700c428781330a8610bc3058eb508c64b5442888551056211c3258eb529ba533476a847d07721744252464ba7b23b02287c1330a860544a0380b50c96143c6cd40b582a2150ca1d893b017252ac3f18001284602d2325c1330a8610bc3c7864b07e61c223c7c1510a86143e96a80b910a1069e01883b10c160274217833d097a069c03940b9884e45cc42180b90a1e09443a08878837b501c6e241a79f960c14190853d02a24ac47d997cb1ca104366d096c91d69038e305809d085e0cf425e976307f2038c15382b3309a4d144748d8480e700c4305842f2a1a0ec40398943021a012c4608fa72b763e8c67388d7307d04364a180730f1e00c4305809d085e0cf426284c72a1a0ec40de96c918ee36fc121976d091e) (ReplayFast.packedGroup 6 0x4341f58aa509be5422044d5ff019603dc305842f01320cf404080b5011218acaa6408980962a94b9397b3085e182c316859501121b8415588ea816b113c05c408980964f5c55284430f52221c40c848c810317cc393854f2cde0f0427d40498062182c217807f01320cf4a8680610162022425b8d0d08e602040a182432eea464406594cb0d6203dc02489d7054e0ac415986df016a097c43c4049a996032c8c8860b085e026419e950d311602d432681a7009223243ef40818062182c217807f01320cf404484b708e6343434d950d00c202c406580f70102053c0c0814b23021aa415387390486123a0a5c0cb27de182c04c8d0d0d3610bc19e84b7016202d443c98cb0c9a052c2d9825f05725fb494a98510bed06060a780cb01ee182c04c8d0d0d3610bc19e950d299618b41218589244222b415386df1a1e02d44b3414f8c165dd4a90854d0e9a0a0c45685df0f4d020606580f727de182c2178099067a12dc2398203029e622c0c080b50c9a069c8c882430ca602020d3c6b10ab6168a05ac5130169060606593ef040603dc305842f01320cf425b94cb048622b4040c5070102133480d80f103e6290a0a7c0cb085e182cbba95210a9a1d3445683ff0c9a05443d385b90e421b8415389ae811300c4305842f00fe026419e80610112053c045814304865dd48c885510612176ca84408b8c1610bc04c808b0679053e03f8031085e022406580f70c16026419e80b1016e11cc0a785510612082ca8485df0fba221a0a7c0b1006201fc044842f019603dc05b847300c2059c3058099067a5dd40c0814f1a4a132422981a714362b2c24a8ac8834f01844a2414f816200c403f8089085e032c07b80b72eea06043058099067a12b40de814f2a121e44c4b418180fe032c0308180829f02c4018807f0112032c07b80b708e601840b3861e816f182c2178099067a12e429183090416121c05b840909ca2424a8440b78196026430594cb0c5a02ac17a40898062182c217807f01320cf4030808908e602dc0a182432eea464406594cb0aa2622c184864b01ee053a05bc08908e602c403081670062182c217807f01320cf49f780cb11ee03dc10191910c5a090c1bf84c9242e02dc0c0c4cd1fda5b240d340b7836e1e5cafb8082811300c4305842f00fe026419e8089011713a405694ca811300c403f80cb01ee182c217809900c2148cc458089081208041ff95088113182c49385230a0e02c42178099067a12ec4e380cb27de080c184943131161824a65862d0ab6168c9ed86b709f6110c05583b30b4e0c646fb4081840603dc5128ad92a561f6a03fc03100c202c404081411c8601fc68a80890116033205ac51f110d022e305850107f223c46864089816201840b3807f0102390c0a08031085e182c04480f70b0a238450d833d01e22c642568dc5016a371a044c42f0c16284428080472bea0fe4bb18bf30d0e203c4639509089e46fc46f833d29960914181801f03ca0d82041c17114360604562407f816200c404080610282390c05b81930112033430583fd29ba01fc041862d24b6460435482a703fa17c42d784cf003e005c0474083885e182c2c491ed11b21b7a03fc42f07fa2114305950d11e20cf434d8d0d075e144432685af0116052c8c885f712b2020c03f81fb302a25cc1cf895b0a0d052e305842f2a1a480c31592210ca65a0a045c42f0c1654343169221056a0a9c158850b01f20e742838972811335b40e080310162018405b8193311602047218141011246440a5950912b2022c4c7897a829700c404080610282390c05b80b10326622c0449191038211cc217860b08862564478833d075e144428a887931961934a6685c3137608fc12f922d05720aa44de80f9064625cc0a583932049070601880b100c202dc0c9988b0102390c0a0860b0c5a0334044c473085e182c0e0950930b2022440788870a3e23ec19e41c1885e110c478833d075e144432694cd0d49064e217854d038254842a6874d02a21ca4390860b019a1d342a6842f30b25f94456868b0f4e1b84156925525d50546217860b0c9a18b43d2879f0bb60b8c49a40b7810211cc21780b102a2154405b8193038319640664193806202042a89509016201840b38e43028210bc305988b03266164044808b0c9606de19188b92fed064e058806102ce390c0a080f70b0a0c8a05bc031010205442a89509085e182c31681930cb202da0c9c0310c1618b4a65808102a21544a8480b108e6622c34980cd038206dc0d89859011217545b141518162033401886330e2a1c0c0c98573016201840b3808108e6390c0a0884507fa53743cb879b0f1a21e49b48401082617dc0fd98150646052c0a888d5133e5c6c80c44138b1a18ac9ed8314880302047d38401095e1f52200c0610102390c0188fa7082602d439b40b781ee02c40308167010211cc7218141006210bc30585e50bb606f419186510802052c0a8899f04a202dc6ec41bd80621634058806102ce11cc30b80050bca0c8c0a58151133e06f480c46338062182c31685730326163449841938ae602c40308167010211cc7218141006210bc30581930e061b0c319833d11ea2384bcb814b133e5c6c7ad46338e2a10bc305887d0992114ca6697e50f1a44ec31946c3816201840b38e43028203dc2c2832314362b243cb95f7093e)) (q (ReplayFast.packedGroup 6 0x56c42d296a302ca566c2f741fd80c6026405b83a7038200c43a28f6d1eee21947b34181811e018c04c80b7074e07040188c6e816f08040388063016e012c04c80b103020fb41fb806f17f9060601880b1040201c407b80b700c60a740c0842f07d662ccb3781fd1a66199c69b420180c602dc02580990062080421780cb07ee61bc6408c830e1e4f5a100c0b700c600c405880cb1902320c6f680f7053a3d3c0fe89031bd107f6217804b01320facc1f8aa52cde46a42368bb320a231042af82ee816f018c100808b038201c40fe80b101ee02dc0474201838207f401880b1011e082c7a781670402483403880f707e259bc51c8f7b0cca55ea105c063006202c409c84551ee63dbc16d8f6883fb10bc0e08063006207f4305808b02a64fbc7a78c1303e64de43db91732a2240c44df904083fb00c40e08f6d007607cc8ea907b12c241120e0c0311b72032c03141b7806206ce3318f76832700c40028f7880c700140188f790162018c0664181806208047a740e3ac723dba047c0311ee901ce076845b093e2342031c031016201cc03193eb07f653743108f4f189e08ec03e84471ede016405187c3121645cc9cf904080fb39fc737831f1ced018e039818100fa0fe4bef83f917e610bc058816700c6182ca8484df09da02149e040638162059c1fc8bf30062018c4b68f6f1ee624945a5406387f22fccafa8031008e0f9c03194cd239227dc04798810c4501f60c08073099600c4071842f07f22fccbef81530c220274058807d1766348469a89f91a6106060398031195a32ac73e842f2bea0fe45f986b72cde11b48ca8e8325661b440a98181138a5d720c0c031085e32ac65680b102ce39ec492853b124241445a74153813a12f419e4073806202c40c08f4f085e06cc0398659189e537429981fd0382182c01881531e9d01ce0d98181006202c40db80730a92064cc2c988b044e082c82d4227874e152430580b127ca4c8445491df20d901ce0188f4f00e6416c82c8031120641541f9966f0417199c83040738c1610bc0188f4f00e6054ec40986927ca542c3e190652a9e4132039c0b102ce10bc305950d00620fcca66958b00e65e442dc988125b215a48c893ab0c5a576448a8153132106de0d98181006202c473e820b032606da105c03103023d3c10583f303f9082eb3781b78cce3a0a0d9c18100623d3c0d98c4f29ba07f40db80311e9e082c0189041120640f2105d8690f8645cc1298cd527d24192100c0311ee6240c7b741fd806239ec4818e76838341644cf891320a906ce07080311eda00c4c4081b31ee90606018809d097a10bc19e860b0302313ca6e80e1036e00c4c3487c322e63da49c2894a830312f4217809d067a182c0188e4503021524c2c81c0830300c425e842f013a0cf43058e45016206040e0c1c103cb41fc8218c6120cd07060189881036606de81d905d18c241520d9c8a51eed060625e842f013a0cf43058e4517d60fccac5813b2cde191412590bd074205b65e18273174503860188e448113147c57d4061828a0126305919106b618b2021c42f0c16192c4cb8464806301840028049011204840b683ef00623f447b180431b9a150c60a403180c20124070816d013200c405881b300965ecc636818100de06da0d9c08901c204f4030804902da00140d980431f76359c7ce41b39c1e381c10d843283030224070813d00c201240b6800507de03dc058816717f63f620b6c0cb01c302c4066803100c202240a0804902da4fac1fc80e12fbe00143fe416d806201840448141027e1ccc0248005016205b4a0d81811f8e396443b8fba830310b42a48659299a562c03183f318621214a9086750cee170415b875902ca56920b6c04900c200144d08f631f76223c7ec4089809201840188005011205b402597270366060406580f707de10d42a18858837b110c51341b391ce3eb20c0c03102da022402580990092018400280b1036603dc1f78181105e06de21684b70a9211c420393c08367032c0b6c04900c200140b681b307de08b44d041b380c20124002816d011200c450889a11fa23d8c0d98fc682db05b46b641818162059c4598a1a82db02240248061000a0fe4bef89a12446012403080050162059c4598ac68113012400280890196143c00280490062022403080cb07de03dc058807f02da059c4598fe70a8e30f451e4089809200c4002808902da1c7c018804900c202240b6800513423f447b18b1f1f7505b621684b700fe152464f408980c2012401880050162059c459808900fe0014459818102da07940db81bd085613ac0e089f483cb01fc00288b309c226840e0c94f2446151c56641bd89ea11040dbc00511660cf44d0922311c105b60c08325000a18c431682170ad205b422d86b7239a53344fa92491f7505b603f800511666094b8b89db134205b44a7418180fe001445985f92ff6089c4d0873f129e1ccc0b6d22315a61d9456840899c8611cc12b8ac880ff1c9c2a784f702da5292024c061006202c4305842f00fe026419e804900965ecc0a580890116050c05a82432eea5534552864b2995052e02580cb0c1610bc04c833d2a1a12dc05a954d154a317cbf340898096032c07b97b30d32182c2178099067a0224184988b28620ecc0a580b50aa2221a0a5d7b33116012c305842f01320cf425d85750c5a) (q (ReplayFast.packedGroup 6 0x5202113c1eb2b5a499c987421f843a00dc21284af27a255bc008939284230e4c1c6870c8417182ca8688d68403199471b41fd8fbe46420f2d50130d107466ca894d1b45070eabf97b8836f16bc4274193b0fa498a0c0c13f048d055e39984e5271209120a7d7d30ada3722096c42f0c16162c40788c7033901ce468807313ba128c465407380e6127446d4111885e182c2ef85e519c24854c2e862c81eb03d43b9810f8ed6307a083c42f0c16193490a960c820b48e47de40e1ac660b5c19e40d1803227cc07240b78cf25a22049c5b304d501f68ca91a9235901b60a986111765018e12480b080a75b84b2d9238806345fc2f640058326018c018842f00da01f4002860b016e043c34c97b31f0e37bc01c81eb00a6024c8bb9066816f001403680b70302014c305842f00c600c404980d10ff61edc9ec824c81a301b400280b700621a647b340b7816e0604002860b085e00c49ec87b725ea391205bc0b70062060402980d10ff61ee43e280e112923da2068c031000a01b41f593b71ecd024e305842f01324f0402580b515490016088807d00da00c40db8093000a411483f9009137e40ca002c03100da01f40888005036e024c029804b00c603440828107025a40a482182090f6e20cc3328e5d20923294820412d8aee49e48188f87194a199481b4107a07a419c816986f03d6094c01c85692c8e0892082c1fd207d0346018806d00fa04440db809300a6018c8049067208641c42bb9079029e04b2049cde31be237bc6f4900924f2378202cd881274d00160188f7701a200c4082823b022201f403180050126016402980e1006e4a343e187c722e620cc92f80b70756108c8bc946b1cba15c49878211083a53dc932837103a20b442408815054a21ec3f085ad02ae15642ab87ab020e1eb205bc0311edd01660498deb1b26378c6f08de9007a0eac2118059298a1f2c3e187b122e602dca364181806201f46dc4105822201b4018900901a204120a7c42f0fad0346088807d006203446dc8f770062038401b97151ede1f0c3e3883324be5254a81411180da043c0318111307e0fac9eb86b7053211d43478b7e822301b41f5811100fa018c01890091bde410c83f907100a615dc113412d8cca420a088c06d00c6171c087829900da10bc1f5810f307e4f5c35b85c700fa018c0188475030204b4bb891a9029e0442096c06d07d6043c0c0842f00c611140188551025a053e10f8f68825b10bc03683eb27ae018cc1f86b708ea11341f1802307c2026422797f50c8a111402585c70b7a01f401881112b9a49ac37087972ed2070c154890d015a08f44ae8253063240e2088c44d01ee171c05880ad25fa08f41a4983b025a3daa087c07d1ad902c65e780b114b903460188f688163126c5ea407d80da011c031803100fa032c5049763142202c473e8f8720862c7483340b180c601b403e860b008e2824afa842f016200c4508856901965d8c06886570c163914087903d20524f64c3c410f8ad2023c68e902d11ae04449c840d19cf240fc838902f011f07b4934407d819601b4afa85690062023c1f3807d01a241148348b1d2065034601880d118c23da2082c1e51cf90346816903d007a2c6a047c06d00c600c480481b71cfa34cc0f2804713e65332036c0311eda034404c842f0062043c065808f0c160cf42568201041601b46f18951205101b601880d1021e023c04c842f0c160cf42568201041602c40829485104e26fc9ec8f8700da40b2082c03101a2043c065808f013210bc305833d095a08041058463016237bc6f082190082063c129806d1bd220f46f683b11e9e053c08297f91be501b621785b300da48da100c0cb00c600c481f8deb20e2541c0fec9bf205d023e0188f69011e00c47bb408f8302034408780cb006207f46dc9485104e45cc129866522f200c40478f7b0fea3dba0fec60108c60ea401881fd290a209cb458f7283fb18041d48ded04a6087c21384af2d161492087c0d1013210bc0318031021e07f4305950d067a12b410084631092082c6f18c711bc1082e305824127de5ee4a6581210ad21c0c18542019a5a40fc6f58253007626fc0f9902f12be5ee43ef906e83fb043c018820108c6198c4248df0821f032c068c1fd01620334068810f0416018c018986d20e2537412b420b8c1600c40588e711cfa094c066803100c639e4231842f07fa537473b842300b24f648bc88270fa64cc41dc8837008215a41eb8e6f0b522b3a087c0d10162038406685c7006261b401f842f0c16543403180311a5a40fc12b893d3102094c96c958b30b240bc2b485b9232218b411f904f021e3d3c04e83b12fea25542a840d181620334031803101a2082c11694dd04ae118c01892cc84af40fc66a9062845b41fc82181e50cda0fcc2138227a0f21994bb89082841700c4c36820180c600c4331907281a3018c01880931cf239c473f86010cc639f4a6e8e7700b2034473d83fd2ee2199474141fd80623db20e0c09d1a9e00720c0c06300623dc2067d6691ed902de25696b1031e51b43d594f90962033c2354063806200147bc8063013202dc1d380b10c7e02dc0318099074e00c405881c100e215240c097a703fa3d3c100813d1eee3dbc7b4886d1ed508062a497a701320dac30883a7096e10e43e78ca125760ba4294852708221acc92a87550c86) (ReplayFast.packedGroup 6 0xed423842438cce38aa120d2ff03c908eebb980432321086ea5283b484330b4c4f9421587d601a402684d325ed070e03880f6831f107c17a414b870e06720a1c43b0d3d0496af0830307020312074c0c7001902a632f90ee811701bca1e400d811603a404c860b001a0dac16e400d801a1752045c00d0baa16cc074814b01d20ec4092842f0132182c19e84ad0116541c06580a90ad9049609385bc815351e496a857710aa01049ae408b81d2182c04c8d0d085e1a7c045856d0ab215d4638848e811710bc305950d0152070a006c00d011614da055d7d316b609e45b7408b8b66022c2b680cb00961a6450485752a56080c22a80f701e251f42ab8a44811716cc05580e9085e182c27e82dd0116032c0a9892727de11542de81670b5a1824092838d00e205345628ac331260bc455f81eb0b2503a600685368157003429b85b309fa03a4055818e81d304cc09385ad0c160264217833d2a1a090cbba94cb232217f42de83090d62156c42740ab895e51e2006c00d0aea063c0a180ab01d2123c0f5803b2b5a08643fc87ef293215a4ab1865f0bfd050e055818f019600342d6863704c6123c12a821b0b660e345d0989316a207ac2ba400da7de02ac31b82630196063c04f8215094a08ec0a1800d09961634b8483a101ee099c28380f114dd08eead885b3042a4fbc090818f01d214d416e4215a7de032c07483b7027211cc252863704c603dc07f8a73000a16ca0fbc0990136187a0d1cb750ece2dca0c7c0cb08a903a606580e90a025ecc32e843481d3197407480ab019618dc131856d2f66080cbe98b25099a3e1c10c8b5081d302ac065863704c6197407b865f01d215cc07881f70b4a10cc2878a550b1a0c6410d852281d318dc04f97b3276e129c2138b25088603c421440ab819602aa006c4cb013e0032055c241048602ac10a865d099902ae07480ab076e02b40c785a300fe197c223418f81d2130412185a7087208ec05540e981d20904ad6865f080e1fe441580ab00820edc056933100fe0bba074c2412b5a469c3ff87f90fde497c0c7825501560104056863704c6090c10b81eb230e09f40d180e90a2a117418e83f115ed03a6b168240815709040558243042e18dc07497b30a0207dc29185730b4a19142e540e9848618dc04c8215087218841eb85a5099a00e4b2c8493085660fc01583eb154a160cbf580e926f5085612a95ad0cba469c21a8427042a1492120c0ad0c6e098c12082430cb602642c984010c7e5ecc1504401854209542c28423071a15dc200841d07e203c45fa92cb14e110062c2842300764d0411d8401082610b425b89a91941155e1f5859a8a6b1d742de4509b15e469211ac2350b5913568d281f32c5d129e30f800d0ae1129612a848e80bb00ec2a1805c875b0dfca4543758d662a0a16bc487091a19e415686e085ab4654af4941a821313d41a984f280bb521423180f11062212c3e0847d2bca01441f1405b97e653344e983f32646160c0ef844d082e1c6c2ce810905ad001e23f841f08c614d42578827105a20cc421884d233e247c1e98d1b0a12129425384d5000e002402d805d06ea1b9c34a82d51cbe0eb440a85570ce1195e2578ad729f9000e093933d000653f2329c85b0805192e35b93cc85f30be4b1d4579813615e2322d1a7042b1ffc10a45198a3254e2002c0051a7d18fe0028b7a8c67001449740ff800a03fa311c00519a118860028cca8c3f001471f4159800a05622ffc0051e0117f60028cc48bab001477c45bd800a3ba22d9c0051dd516b60028ef08b57001466345a7800a3c822d2c0051e45168e0028f268b37001477a4593800a3c522c2c0051e2d15de0028daa8aeb00147764573800a3c322b8c0051e8115b60028ef28ab3001477d4537800a3bfa292c0051e5d148e0028f2c8a2b0014785450f800a3cea280c0051b5d13360028f28898300147844493800a3c92247c0051ddd12060028f4488e300146d8446b800a3cf222ec0051e1d11560028da8888f00147954439800a36b221ac0051b6510ce0028f34884f00147884423800a3c1a20ec0051e35104e0028f1c881b00147a64407800a36d2200c0051e3d0fee0028cce87db001466943d7800a33221dcc59b0d450ece1d98a6117ce12845ed43b38766297c24d8be0876712542498a66873b1bfcaf0431384e609ec520430d861a0c4c53c4371845a1f1a1a4c131045e3ffa192c46108d21ed218fc091014e107c23f8535095e1f0c3e488431cbe467c68d85090bfa17fc9a4853709b20dd422e94d686331ca4121863481d3319463d80e90b2650c2022c2ef0632111406597df0cba196c32f8045063e0c8c0028efb27d63bca18fc31f06160c8e0028efc86171c9c185431f800a3d347898f47061614f439985aa8633197c002854f1e010c2e206840b19e6085c49142f588fe218c48f42ef9b8a032416ec0051ded0b6e36c85f685a30b4419e4027804e054a16bc60b0c5a54241e084f2801b003413342d19a960a74293421583d60852152c68709820a747398526853b130437b833c85331a2c30a8d0c8507595c772426ba95a47e4483425f85ba57e4b0a893284af1d24bf242539bd637cc37a8de4849b2e7459c41098a920422070c30505e20384511424784664b8a11ec0f12cc908eead192b72909077604d81dc845b07ac01c925f0fde)))) (q (q (ReplayFast.packedGroup 6 0x1c0c12682bd055646048b4424d822205dc2a681e10aaa152404c80cd013636e422184410a6607fc17385ed0a4a0cf468683af049a18bc2568dc113be03d471540318a1a10fcbf681110886100c0bb854d0a9202640f080cd0136050c29984010c160bbc95c850f0a4a00c2287c2bd0556019c8b4974f0a1d10fe088844302ee15342a4809903c2033429985f70be210fc155806703c65d3c177850f8d3a2ce46db8b1f1b8110fe04c81e10222033404d8177028615242a6850d088617dc28785f1080636e421f8c370a4a1004317835b0a35149630589d88a371aa48c095f70552261428d919104c1146e3148d0d2862098428d86908a1f5b4c499450d822205dc2a6854901320784066809b1b72110c2208533276e16346e0850d2776143c2f881c5281a085c11f952f2d52141c1d087c92532061c0a480c503c610fc28cc1451611143e2868111088605dc2a68549013207846dc81f923020c5c1d096a90a0e051c584450d8b1a0444221840302ee15342a4809903c2033404d85f70bda076c287850d028a10fe21f83b113b1143e2c68317102208fc39785c50d164f72286cdb92d52141c1d08b0888070b0415782bb057e1a0c36396b722d216340ff41778132078408880cd0136110c22081770a9e100c6e090091672162c26f84eb09da0cf4499850b13d25282201cdb90806143464c8c9b049e148a201c403186d14366e194f30f86210c6dc8ccd1b6e100e106851482ef02640f08111019a36e40bb8dc10a1a3874a288e1a82ef282459c8001006a5aac22d82ef29561f248cf840302ee38ba286c50d03c104460f081111b86026406683d707ee37042188db90a1e2a84177450f813636e4bf4831d074e12dc2bc8733116e0b44b3886290a0e0e84a97847d106a2f1c3e587b10a8e38f470494252a9104461eb83f71b8202640668db903c2143c18e87330e4e0e8408885188a4738c432f8e2e82231c9c39983b52a1e093c08884e92ece263c6514519863a1c9c28acdcf0cbe3732287c3f71b8236e428792571c35143e1fb8dc10a1b0bbc5508db883c3363c04cc0c708a901b6217809918aa52d403681e08a03132c2a18b192f2e2a8a1b6d62f290904ae04d843f2f161a72079ce610a8621ba077c4430a3103669af81e480ab00dcba987c724be1f0c8b8812b03e64c0494287d901e603bc004805526ea0db48da80d88833187c2319239043a123a180c74d1126227c32784190c22039418044d3816e522c98b954c82b3196c29b40d981b20562266c6650bfd130621684b709820b42264c42d096e0b441f884c1854a0a642604381896e10b494492bb089a1bea0d7c42d035e25741c095a489834a5424582b90eb1129661a82c289275a649544471889a026c072923b056a0194c30445d8d521cd20e5c1cb038d111e182838d08730e84521437786ee0ce44ae4435886a110c5254435886a1e0c52844358efa294cafb8789148510ce7bd812f1cb510a60788f7a80f753cc03d87c6884710244cc441d8b86193a0d1c1a30f021dd45cf4413a23244d4c248eca865310c404d8415139e0a74298421384365cfc8c8418fa4ae23f46058dc082ef03a46d08443276e37ec9ca8e02822700040c783eb2a7e3234c3d984500d210c404d8be50a9e5e444ed8d530b2a160c2c591ab02ee4e1c8d4864b18f64a44312862705560adc40d81692bba0e8c8f0811307e9063e1f5953f30f661140c783291671063e1f584310002026c0c793c117ca14cc177987b308a03a4bc592910292084c1f7c65d1b91084e6dc83ef1b4a1e540c2419ba35a11340cd418f80020faca9f9845086210540bb818f2359066e24497ad18f5063e31686b3288905de64685830b1646ac63d85c1250e4a4415b88d702d1000621880e90c160ed4a86819b000201a41f5923730f654fca84820308a60204264867509120ab43708e43028260ec6e4408187d654fc2298431013612ec2049791316100060cd84310c1654341da8db9000212ec25c815727320204a1e812118fa324c42f8c9882af0ed4305809b01d204b48c881570c5900060cd8db901d200046c88d9f1b3a3684093885e8003026c218819b076a1f74209887d0c165f9437c930900024644a65812d0f1a1e2caa94001842e066c10983b510fa12b4218860b1b72371c20997e50e82063c0008009014e1f0c8b888432ca2375429e817688272ce42d09308831f5f943a0841d031e386c42f8dd6831f14e4ada87c30f92210c94c818f1baa0534a11850c83370ed4256860b086236e4074820d03360054028806900ce02f450488790ca21d048f59191079e085c22d8423083a38942a18412883b280c20e8e1a884736746d0841d8a7a063a0cdc4310136107410585990b16108c159984d2f223274101953f03351076106860b076a1074305862d232225940748019009a09148c88049068a583408b80bf10f1108e10583c5073d107605a83ce8827557c712440780d248da200cd0d10250f5e5f2800d01990c76ae882172a5e59ac3e3841510561e4c316431994c6298424b8a6685eb04ec4ae42d38862130c0af88cc84cf1054bf24263896e1524b3541b787621cbc0db8106800f001c99942538862026c4ed42438c164f9c5db94f327e21f242b4919f232218b438182431bc237b411f8252848753cc3e4919f007e090cabc9263095a) (q (ReplayFast.packedGroup 6 0x1f248cf92990a86115406a92571b820fac08981338cd201da089cdb9026210b43a682d31b6e33b438187a50f3e0e2c17181870dc2052433b82670a59022604480770cc6389a052c20100ed022604c80cd01aa02242a48077085a029422283eb1b822294100410b81ee03ba052c0d50af2184404d808905aa12dc2a48077085a026422283ff01ee029427a83c10d820a9c1598c9d040e612a052c5790bf2026c25b8549085a048405287cb10fe042ca5c929302260e948b24113802a0f7457e410b8136152421684b7251202ec0af813f01de0f0c1cf89d481df1524a0d835b06cd02262a480992cde21a406680bf189a022417440d587de3732044c2d3054604fa03bc0011b95018637e830280231c1c1198060800336f404c800101de0332000c0891b7204cc03b800105de00c410b810b002203547174011ae9a1f2c3d887c30da60044196865d1c59042e0008031022503be00080310132042c0448db9026601dc1778099047e00c4077854d02ee36dc2589521042e05441ff88ff271105de0af893f05e505466dc807701120bbcc3d8d5c826704cc03bc0771b7504ce0f0813304aa02246dc82ef043a5d343e587b10da606346dc8d5d000200c49c4987b0b320134bac89ed11ba623c95c852f24762ea452a849b174904ce6dc808900020bbc04c8da502625d343e4919f0a86495c6e093890b32116caba84dc81ab12bc0c7408980020354018808881ab000401880770a9e1c9cc0e80d51b8204cc9c485992e82621a099cf870cba37f206ac11103c101de018800101aa054439480772a4215346dc8133007a07440cc82ef29561f1c41581771c6a381c9b58dc104060fac0f6808f0a8615a431685c90c1a16fc5c64177826636e40e882ef026205da0a8cdb9026607440a896a90002383c9ca8e0080ef054400080771c1a1974707407780020354394807704b2381a03bc13303a20004177803d045e2ef405387cb0fe21f0c6dc809103324e547178e3500ee280c047944108b615a46e083c90c5a0fac2fc8e5f1c4107460008dcd01322ddc22a80d50a9e10c4393981d013636e418e8dc103a2054c19e9399186e12e425d9395191650f20e8c41509ee13cc09094a1272a322a0a8c1331b7204bc0a88177a72a09620a8c0011b9904ce00081138132042e5bb8da481df00c406ac0010113022471b865d1c79022632f86671c6901862a2813101aa1362001c37f2331000604c80cd0062182c03086310c5a4bf42b48099000236e41d88003186e0104c45842f2a1a026c1da80ef2a124fc46e08cb307d616641e082b5190e042a030c031013200046dc83b1000630dc020988b085e182ca86808908aa026c1da857900c205142b480ef2a124fc46e08cb32e660fac1e082b5190e080c085d795170903be04d8443075e1444a9f88228113026406680890e661c0c0188099000236e41d88003186e0104217860b2a1a0ed436284ad01de15a4315810b07460a9ca3893f11b81042e1d88db9186e10bc305950d2d061f7c1018795131503bec459191047e080c45c8e271f0e20ec4f14089806202640008db90762000c61b8041311636dc217860b0a0e0e844768b130d3e0e9c06692030d8a2c4497485d10d7e2c02020c3b1085e182c2a697710e9a1bb40668151017e026c1da85790e5214ac686814501124a54a9e88190105000e0008db9076236dc217860b2a1a02640fb8c73067a0e9c6cf8543024e000c2a697710e9a1bb4a398151073a18ac3948d9700c22c146cc4003813200c407740019b7211540858113021611540008dc1076a36e4217860b2a1a00c404c8c731b4214f4001854f2cde5d542f9820d123a0ffc69d92fd1b6e23bc0a68b370a425bbca6d8b8714964c1c24d86ab171d000e29e809918e612b4217860b2a1a367c23180031b22131c26281771b3204cca3b8657008236746ca97bd2afe1c2a0bbc0992ee608fc0e841138002370492b8dc50223153c393831c821711540008dc1076a12b404d8db9085e182ca8680310216044c7ed8e37194614f49f381111bfe08349f28423133230dc28383a109d22c3a089c455006236e4000810b1b820ed42568547022208346db89e10cce38b2088cdc11b7258141218e2682170264077cda30cce369a018c09900620fc40779583019903be01880ef013203340898dc107e25d2c2d885b72a7e5e446dc81e12d3614cc201810b0292055434394c10222154417781312a022c7c3e48db72532467c0ad9585030e1b641c587a10e061ca49318fa6822300c4b4d854f0a29042e8bd9791013614cc2159291289a48d4244867908a659d419e8db70bf255043e18b1f05de153c291800f13c238f2077c0312d360fc404c85490a9a033417780692e9603bc2db929103a6098491a803107e20264066953f0906100c04d814305624884215969b0a220cf49ef82a90bf201a4077929104a2145c0f08bbd2e9615342a4853302225fb45d385f71b82118c08541119b7202649db8dc1163e5c6c6db8703062e5e12085c0990bc21aa4ba78ba7021630a46e081471c12088c18b8dfe81fb026c218833c806302640f081111b7203340bb85490a9a00c415a82a7056219ecaab8ca32f2a03f436f83a3186e0e4c0a08972806304440bb854903c236e401885690b16370466182ee8063143408881770a9a110c21f97ed0062) (ReplayFast.packedGroup 6 0xa421785d50b36156423f89b9067a182c022c663064500a65f9845b20124fac0658e850c3e175450185b2803f17542b68089037e2fcc4b6804707f200140ac85370b360c8c23f93eb15f2310c2ac4005808a01b400283f7085e57c42a580178bfe199419140058096005c002809d03ee17542cd85bd2de616ca002c0170b3600a42ac801f00da57d42a785330096000402b85d50b6617fc20f800507a900a6036801f2bea000400b804b0052187c2ea806b0b3500a603695f5009655344b6804b01ee17542cd85b308fe14f40028aa8803f01b4022801f0a9e46a4014805b17e60004037806d002e0f142cd81390b6501be036801f0a9e46a402d8443079501aebf085b280b701b4022854f085e13ac48d8045085e012c15382b107da0e8c1004029885e03dc5f996b520a20ad415380f8803f007c00b804b00da0114217844507f20f041e2806f0052105430884f32aa250b402d83b905821b1c5d5405b808a00a4308801f00da10bc22283c1082a13cca16804b2962554430983c5002e016c0359313021217fc634819d0572588a035c06d008a10bc22283c50782012c3958887121e06c41b382350645016ea1691c7316e573416b872b08b25514016402980da0114217844507f2005c1e2806f0782007ca868153278212e425d8ae700521aac2cf86e10abe0ab415580d7141d00a602580170fba01b4022842f088a0fe41e09552803f005c022842f00da012c305950d278212e425d801f07f2156401483c5011500a6022842f0c16054c006861f00da17cc316988b0e6613a427286332712080c45c401f885e182c9e0966f2a1204b426f83c8802f01140368017001a007c98d84170199007e03683eb008a005c217987b001a012c00f83e32f22016c06640178052005c03683eb25ee161c0268aa5008a59bc21798b317660fb4311866107f500a60368017009a2a941f5804b008a10bc00f83e326f6039c01484ed010900a6a848044802f01b41f5804b008a10bc00b93d700ed005e03583e502ca16e400b802880d7005403583cd26f64d1c2dc83e082cb62cc1f183e52f2216e45d94077808a01b41f380cc808b01b402283eb085614dc0b2861f001a196caf8807682cb01b40258045037e3592022c5b30a6e197402280010a6e012c2658165030e129a0b2c04501ee000403683f70b3604e6078806d0096175423f97e10c3e2a5c4b693d6808b01b41fc804480ef197c206406d8b6615b40368077019902b633385fe80ef01b430f804b0baa14f403b8323015a16f4430859b07e627840f685fe815b01dc19180ad07fa0114099c42f0c16054a022c07109960112056c4bd013a01dc19185fd0b56156405685691716197429b40ad80da187c01f83bd10621f34ab7848e80ef01b430f80772466156203bc06d0c3e00fc02585d5046e028c3e1883300ee166c23f841f0f5e0f4c2ba85a92c9607ec1fe85f080ef0ff403884cb29ba0116022853680db032c00683230096175429e800101ee001403681670b7a12d40a6945b147228f42cd854f07e217fc330855880db0034191865b0a6e16ac26697250a9e01b2039c3912581012e039856d2fbe0fe46b2861f00ee187c03980cb0ada12dc21681f7067a184434d85490c3e0034944804b2f5620bc95f8bb325765534a5a813d0d6222a498987231d2901ce2d980730c3e032c09980730c3e07dc2a484b700020224121950901ee03c4a9887bd2532095c0908139027a02b4456825905261d3443495ed01ce177c0b283850c9d096621685070306296c0a4852d074a09b45374257800203c409995310f7220a401d824da6a24aea121c13307a20edc1ff97de826701cc30f81330a92166c2ac80cb2f4e0222099c0730c3e003419180cb09aa0002039c243000215240998537189e1564247821d0cc648e4191845b074e5fa4c45920100e504ce12181330002132c1fe8044848700fc2a484b700e20224b3887b901e254c403a807900a2166c91b81f30ab1003e007936e841b2adc2e68ab88403259c4d6819c83db153c185844483c313d46a184fa83a303fc2b641918d521b820c7c68b0cee11da0c3c46b09025f8421341338cba1562044c0cd00ef003429b865b064500f601b94ab02620a02003c45b1671000622a81331b8a078403b80011b8204cc01e8bb71b7a373400393951b7500f631b81e100ee00046e088b5011231e46e38c75000e36ec01e86631b92024c6e18bbd063d001e8048638800300046e58639000e02246e381331b8a12bc6de81e1007e0ea45db8dcd084a2cb2003cc750112371c63c81331b8a078400384071b8504ce0f088b5012202240c7863700ee31e46e38c751b7a18040c38dc1075219943318dcf1b92153c09997a72a5e370c96c846708be1f2c3e1841f08fe15ac3d888330f5a06441e9418780ee10c433286631b9e061c6e4418f8002372c32d8dcc831b215ca0041878a9e4b3a0a8c87d04ae4c22099c8b52471044e33a96e681ab057c37240898112078204cc14101ee2c64515408980ee08dc22a8db9011203541fb8dc12472116c1f881130a9212dc95d809905e6525c0af813b0471044e0898dc48133022406a83f71b8248e422d807701324aeca0d813f0e5619a2089c13112d10356216956d0265029608f802129f5022603b80890a9a02943308dce81135f746dc80892b6a))) (q (ReplayFast.packedGroup 6 0x57c21d812119120464a73800d01a60cdc19a8399094a00b2095c8a129e601ec3e196db10660fc4199967e81f303c401f809f1a56050445094f3144e1f1c92f81cd25a659fc1f896da81df027c2a380ef1a56050442c40ef813a197c7e840d5800a027407385170a6602b423e84c301fa0324000815f01aa539cbc2811f02420084072869d016603bc07c88a7114253ccb3487c91fa603fe078822881f300140af94e702423db407880f9220244144a092a881f3163c1c98fbc81df001400f812108e6027421d84c302be4a2caab869f27be48840e9872f0c6a085c1aa976f0d7a1f1c3e486cf108e4a6407780f901e255a47de40f988e641840678c2881df2284b3480f10951039e00284c301fa057c21d94970a620ca42a68383192d02ce002806902565d2a056c0052f2e027423980c901ee000421d84c302be4a2caab80e7088602cc73c8ed101e228ec55180ad02e6151c32d865d14523b4c7678ecd028e0d3c19c80d52c69039e6068a948167140472240ad94762a8c0bc8a88813b007c00280c90166027407780e702be130c12e843b01fa0ca4072811f12ba5c0c09b810b01ee0cfc1a1830506ee02b41d282f30c22096c31b84fd017a110c07c85c701fe29a452b8a5b14d61a843bf8743058e0b3c4588a6704f62024bb58a3f0522066400f81970066013ca7483c8821703c400040f9803e0014261809d074a0bcc22180c902be097421d80ef01fa0ca4072811f12ba03dcb818343026e0ddc05680e700020b4c1d880f882135f4c51f40f981f23a144bb8967085203fe13c8a8681f32cf45e1817514b903be00f8005098603bcba58443074a0bca077c00500d248dc09540e7803e001404e815f0986039c07c80e5023e5c0c04f80b305a603241d88147068603341d282f3088603dc52e80ef1a7903e600f8005013a130c0af843b01f1039e002801f013a130c0af843b01ce03e61d2853081cf0014072970301ce04dc72240e7800a02740af84c3023e097421d895c813b00140af843b018a0084b8180c70166051c002843b19c6057c06280212e060ddc09080c700a2008c00a80c905a60ec4261928b2aae0bdc1a180f7282602740738e852b4e25dc14b81e910e2000401b9361046e34f2073c00502be10eca4b844319c60314010970306ee05b204ec00502be555c21d84c32516338c17b9413018a0084b81834301fa18441bb80c700ce008c00a92910762027417984430c9e170cad38e8502d90276002815f087603140329291252a19e491d955709864a2c67182f728260084b818347067e0d0c1bb8121018e008c00a80b301920b4c1d8851717ca02741fb95a71d0a039c0778e7f20e6229c82e40ef8cca3dea073c0f7000203c4065409d81ee000436d82eb03d2027406680e72af601e43dc87bd0f8a4a6407794ad12f24512077c2831d9d039e11b8870819b3ddc11b83648197298c519817914b502ce00f80050986555c0af843b0a9256941b5949711220e943088ce305ea0e02056c3472751027607b83668113022422d96690a9252d4722408988b659a4002801f0192000401d84c302be10ec2a492bb2b4a52e4090813b014e1f1c41597df234a08e403483f125221864044409b872e49da02dc4fd0996016c042408b8e660c5a02dc09f0a9212dcb35873300b5021602280848113196c840408580520014044857902260edc23b941b2576021409f4089803e1a1c14c4085800a007c1db80830af2152421d837f0e560d641ad83530c2a352c260855d0ac21594ba880c900d25d2c01984c905aa013c0e2988f0eb231a484386632105020e002801f0a9210ec25b8ca10f9e1cac1684077800a01be0648000808b00147b88f73008a01b60638e4480d706cc7ba4045813e0114c40805b830248e2025c13f2575011602380450001011e0648004808b011403898810a9212dc91c966b08b61cacaf4810b2575011600f98690f961fc4c408549074e2114bd38263000248e4c04845b0ad203dc022804720524e8c81e40479eee47647b34045a5760d6c39589c301dd00a60638004803f026c002401783d60db2006c08302e202cc0be817f146d001601485b3001a0014000801f085a005c1fc84450a9a02b200bc00500960002006c0170ab1001600b855901e2007c02385ff0a9a01c407b8543153200142b683eb0b364b5c30f800d0089001600283b701fe11cc5514047802e1d8400f80710112001407b80f10da21984191800d0762622c30f81411a5628ba00bc0470002005c025c56d0196106200bc01f194a4fac00b4047803e16cc2fe85ab000a01c4078808901ee011c2cd92d700ae07dc30f800d06461a6c025856d2f5632941fb84d32aee17fa025c5b32d3a5212023c07101ee02242d980f10bfa00141f89237269600544f981d11a91007e00f8029008e187c006804b0baa0c8c32d853701960004a42938b1062166c3e0923700a257942d9404b808e187c0068029000a007c07f85d50ab20c8c0c68311024220b4065919f0002281c2d695a110ca15d2023c01f0052175425796050b6500a600282dc803f001416e856d003e011c0148001001a34542ac861f006e07cc247956f0f8e497c96885b2808f00a400085d5064612bc023859b0756107c72e883528ba123a023c3230126198c2ac4029800a2fccafa83f90d6e11d4226844f299a) (q (ReplayFast.packedGroup 6 0x259403185f70be20b6c61686d50f2e54942da84752c1e1a3c075406392da154407b825d1d0a018a05cd5f50172096c101416b842605ac0de90dd1db902e60588147009207ecafa80f7000208a4ae682670686071474280b904db3a1407b800102120004331957a84cf051c61695cd0aa21e5c1af824904b7110c97b4229abea03dc058814700920964000822908860f32114c04d078609247428b790173084c08440b184b202e430582290a9e07ecafa825b07ee402404982491d0a02c42fb8aeb185a54943cb8363064102c64b680b104bb065c1738791138207fa058c60b1d0a092407b80b084b708a405c860b03f6110cafa854f25ee0924742820315d60c84bad8b79185a54943cb836281730014114854f2bea03f4227844325ee02e4ab584750d761ab412d825d04062de47ee425dabea096c69e80f725ee17b42fb82491d0a16d40ff82df06c60c8450f425ba5ee57d412d85ed0bee092474285b503fe0b7c1b1832115d9096e07b800104062de4bad825b042703c47ba420d84260012077c0ef0419096e516861b146108a6114825988860f22114c01f000a10c4114867d0d121a145d985a08453001400f825903f657d4218855108de08a41fb9009053e414415382b303fe5a9a114c01f04b6465411a905105120a2c15382b1074606741598207307a08a211ac2af136e202c11a425b803e0eb212cc005076a182c26f80b484af0fdc8db800683f707ec121c54900a908e61538207285508d636586c9172a259c6c54229a91609241b083f483f757d4bd581fb064e553407b8007003e027495d941b074e04fc39595e906b63a141b341fb803e00140df83eb08620f0c02a86c1096e0ad4bca839f017614a20fbc005003e10c43a68301017a02fc296852b082a039479c41eda322182c1a8862c83bf2d6c5af877916b9074607f87c8837f2f94002408d859602341b741bda0fe44f476e8a03229106ce5e98baf17b22f5c5e78bd109fe42ca08ac01f0dfa0454b5286908363620473a419783b61784935418d8a8e5e1a0c3c005003e10c42a484b705a101ce078854700e5003e091800e830335648a1417d93a22cbc59841798c2210720bad09d205614fc851416b82f205ac0ba417995721874533417594ae187453e4087810e00120b9c2ad283105c600f875f0dee1d2a052c0050986057c1c180a504c905b60b68c5b0ed6315a0b6c7650eee31620b3c0370ca50596002843d113105660ac8a4f0ba62ada0acc5c90b9e293209cd14b1dbe4204bf0912a826f14ec2a38f7282575f8489641198232293c2e68a508233173c2eb8aba81df17242e88aba81c30cec50a40d1a48a1ea2064c5990b16080a04cc2491d0a2b5202ac005018e001a020c491149100b6528849d1495001e0028007005a390c0a080c901ee0004606804108e65e5c5144041800a007c003802d0192000460680411c8a03dc0a08e430876034402a8e9b1cca03847558ecd000207cc50e8663040622347674055800a001c0648001181a03dc01681411c86150c0de80988083010401681411c86001c02a40d187ee289a065ce810cbe3a0a02ac005019203dc0de8a2b0a863912020c005019203dc000802d0282390c0038e791da23a6c0788255144201046528ecd17da07cc50e40419da23a6c12a8a211cf23b4c0e98393144900b600380291ca2007c00280c9000200a40039557013a039c07b84c301fa02b40689703028e057c08f843b0dfa0ce41a18e4501e2150c02a845b01960104193844307ee00b4be98c3a8197001472c843b02be130c94595570aba18542c58b9b0b323954ab98b032cb20f6202ac01f000a555c04e80e701a25c0c014814702be130c08f834306720d1c21d86fd019203dc07e80cb00aa15740ef8279151101560029557013a039c06897030052051c0af84c3023e0d0c1a380c901ee03f4020844300aa2a8a020c02900de0102065ca5f2f5a077c02ac635081d0106002809d01ce0f341e4923b002a513434e402d888609e45454007800a001c0648001006e027426180fd0bf2039c01680cb2aae057c02080a10f961ec402a80d1023e0bb47bc8f693102537a02ac02d00823db2003c07700823d3c695802d01de3db47b88cd719b600dc27e988100aa5dbc7ba87c9194a467c003842881df01047b880411e9e34ac016803731025dbc3e387c924be467c9808f751eda32947bd80078a821c1426b80071eed010600280410192000406ac58f01e204c407c406f800a02740598be501de00142a684c32aae057c08f857f01a901060168041019601ba077c00502be5d2c05992910b6e48d2065c005013a039caab8121203a0344b81406f800a027c02080c9000203c4037814701ee0274073955702be03bc06580f9150e034418d40f984f209eca99976e8197001404e84c302be110c1f583f701ca21d408f899d068e0d0c06586350b3260ba077c09f008201bc0a3809d005a440c32f865d0cb6441487f910115ca43049ca909a80df001404e80e72aae00b4b81801901ca27cc7d94041800a00b47d980c901ee000404f81411a5603c40778a271fa60fac1fb8fbf1f9a3cc4c248fcf00823f42016c00500de00b4069c03f2cd261ac1dd402d800a01c407b80f124ae03e467a8cf701de02747e98fd101ce1534b32847d1f0600b40958be4805b001417987510986) (ReplayFast.packedGroup 6 0x61472381eb0626290a066c63d1fa1006600f80052bea0fdc804986f002a10c407580c501ee00641e480c70036055c4ed816b022a559406684eb1881033600f800507ee0f24c378015086203ac06281572bea031c80480190036276c0b5811508de11b408480f70002064406680ef0c6a3a12066c28b0199042615f8108832300141fb83c902d611bc2369009018e57d42188249048a1114b9d84ed053e142c9ef40cd803e001421886fd019a0492077c0ef0742486cc42817281df2fbc0774115803e1b1c9dd974f05ce0ab4153817326f6054ca508e8504920454c4294a9082213b40d9411588de11b4066c115019905ae00283f702ae05962a88be482af00140638157000d056600f837482af0fdcbef40ef88522972075c005003e0fdc00d8431017e03acaf880ef2b4a0a74bce40ef800a007c21883f701d657c41e480ef02ae056426f96a50199056600280ef2bea03dc1fb83c912da10c407595f100364bcc5a64157800a10c41fb80eb2be20f2400d915f0199042615781ff089103be00d944d046903ae00283f70792402400d95f52f5a095c075855101de457c0f1953f046a5dac15681ff0bed03be2f885ed03ae1b640ff40eb800a0fdc5f240cd8be217b4173974e817302e496b8167224502e607584128083010452540b5893e12645c040418082291a024c01f0e61006e01480492f5607ecafa80012a120fac05a80b90212006c06680f7012600b452340cd800225b407b809300fb292452884971495006e002801f0036042405c80b5009201f4a8483eb00525eac0fd95f5000210c410188dd136e14bc026832708b603342b3812b1766024c03c80ef0f720684bad939a82570acc11c40cd800a542491482590c221ea407e84e52f59006e00280b9016a012403e950907d600a4bd581fb2bea10c410b801b0406623c4db804d115e0c14066856303b6072a066c01f04060134464832711ba14bc4db988f000203340e581d703b2059432884510c221e8a066c01f08b606643b081ab032a2ecc04980ef02d5006e05c80291d0a0124bd580b52a120fac01480b902ae158c5ca801b079e116c0fd95f5019a0002084c0b9016a0124a8483eb00525eac0fd95f5000207a408481570036158c1e78b9508b6053c066c159034200dc09580cd26824b5c89a4157842e5d5c742412b846e44a2084c0492a120facbd595f50002042402b81f31f85042600281e9017202d4024807d2a120fac01497ab03f657d40008431021223bc0268327307a116c0ac871702560644c0e8a1702ae06867668e7d1daa3b0c2a180f11201064600f837f0e7a0d44b05412b803e00140f488ef307a0c9c3d496790f4e0dfc39e812b0e9e55ac22780f7067a0a5c3219413172a05247668e7d1daa4d947614159800a007cc1e8327016a01f40248431263a11b40ac87a92cf213943514159809a02e403e802902b21cac908900282b3007c002832708da60f402680b9016a01f40148049086260743cf8bb30e92065411095d30391055e5ca85633146007c00281a126fa1fca095c01f03d219241d28647029e0c9cc1e873d2c56113c38c4109800200dc05187c724be024c03a40eba682446a05cc07d00520834002807d0c160ed42f98894816b0014024807d2a120fac01497ab2b9a02d410d87210f162aac670820d0ac65cf205ac1fb009201f4a8483eb2f56573401495f5000203dc04980b50d522aac05c8249064e1aa455581910f161e6416b95cd0786092c1ad872b068a072423a85630e2605640b98ff3001a2c8483c40b9838a3a1408440b5abea000402497ab005254241f580932b9a02e48e180eb038a02d2075c01f000a01f402497ab01725dec17187a50e920a9c35691c32a120f0c22d95f5000200a41f5809301ee07ecae686c70862085c12481c9104a5034b2a856317661a440ac844f037a0e941898b88817357d400080492f5600a4a8483eb012657341938249016b080c07b8e8504da295c51f97ef14c901f601480492f5657d400080b500fa46bc53b91b33116024c7428249021102d60958229016a02e4afa800101ee10a4075412b80920faca8440b5800a096c095802900925eac0fd95f50862007c002837f18d21b244b591e70296067406282b10552623c00a8023079e02d40e481c706ae092c0ab9362816b001400a83cf04ba09241da860b02ae02d212ec01f0d6646442088a8330e6481212dc12b00520124bd581fb074226c41a681ed06a20a6c68482350452264c33781c51d0908d600283eb235a4deca9f412b800a012409583eb17c904ae00f8005025652ec01480492f5607ecafa84310452261c11a8d09132605e40ce825b1d0a0924337425b803e34240bc83a3054e26c4b26804d064e628c0e281950ac656dc5d98b952eb605f20bcc37906fa05e43f5425983b6264a114c04903f657d41e4896d01ee3102095c0492f5657d400080f7085202e407592f7315903ae0fd8fdb00925eacafa800107d601e43db883301d603bc2d4880d1f9103ae72e912c817307ec7ed802900925eacafa80012fa607cc97b90831dc20fac09540b18a7a2402049d57b181a4aa43e3925f00c64c3c0788f6e80930014063804880c707cc109404981620124276825880930014afa80f7016207ec2a881470282012405c83f7201261bc049829f0792092400c801512da))))) (q (q (q (ReplayFast.packedGroup 6 0x7c20042958af20012001c01f0005085610a80048527007c3254143803e050c0024291803e0a72145d70300090a0e00f8a8283bb0774002412d803e04b2140c01f192109fe34e800484db007c4ed4267803e243a12ed1e30009096e3bd800484b32414002424f849e001212bc91d000908e600f84ce833b007c0ce4235852a0012114c2f30009088600f92fa843f47fc002401d803e007210dc01f0835086600f84088427007c686420d803e0f7a0fdd5570009079e00f941081b7007c06d41e3876a00120ecd5130009072ea4b80048393007c1d741c7ae9600120dec01f074d06eeacb80048367323c00241aba84200120d2d53f0009066e6be8004832f3234002419583ce00120adc15b0009064669d8004830b338c002416ba52200120b2d4fb0009058e00f83a482c3560c002415f803e0e7a0aec01f06fd055ea5c80048273007c9d5412b82ba001208ec01f037504568b28004818b031400240bd817a0012033c067000901960328004821310f40024103803e0cf2077c01f0655017e02f80048067007c01940eb82be0012066c163000902ee05d8004817f02fc00240c181820012063c43b0009030e21b80048173030c00240b588620012034c0690009024e03184cb00aa001403184cb01260fdc0b24093800a0fdc04980b52e96329400d8047000200a455340b5803217741fb8047000207ac00d80470163000407880f71489024e01490091c8d018e00280290032162c80483f70862018c0498e8f1d1657c43328e928127024c03180291ca2001400d8047000200a4332803907ee10c4af880b12b065f7c5b540b1800a10c41fb95f1005200642c586652f3d024e03180290032162c72b406380c600642c590091f12011c00c858b1a7a000401b856903d608bc8b6406d8f9606943e34063800a40241fb801b008e000400c856925521f1c92f80632b0603c401b95c5039a3e02031c047000200642b4865b201230fcae28f8a809307cc770401b800a011c000801b00d901065c286ab16da00ae02080b501622e0a00dc019310200ac024801b07d6018c83f81f3010301c407b957b14ba4bf45224063800a006400d83eb191a0124c4080710862166406497d300c62d5c31384452fbe020407e4063809200642cc97d300e2032400d9881000a00642ca83eb2a7e5d2c646843116ae189c22280fd0a22148422991592f2215449488b35173650f42448a452fb20e741568b670dc2040c3a388c315b5006e024809f003215a404985992fa6006cc40928d274e018c3e3409380563dda024c005005600641fb90090b1640cc0249583276a41a2024c0190b1600ac804903303d6620401b8569210a5274822402b806e00642b492a90cb61f2c0158049206a3d54823404980563d9c002804907ee560c00c92a90f8e497c3e580370ad207ac7aa930f20790126015804880c708b48164049803215a43318f8704265712015d00900564aa43e3925f0c2e00dc04f802d0cc6024caa59066805b00140268c8d07d654fcad482188057196c33190808037419c73e930f31024e8200cc0050032031c00d95f501ee00ac22d8327079246b41018443009200b403182d7008202d4058c495170d018e002805528364aec16a866b0e5625fa016cbff00590126015845b064e0064afa814e805757d407b801900360004015832704065f4c52382130cba30fa015c00500c601240158549086212dc94495f501ee0064063801b000202c405c8203019a0ad415392872f2a5dec03e8b950425033600f88411d0a09240498a3e8173001400f846f08da152421882a5096e4a2400c801b2bea01340958471293e039ca5c80bb02c2035cb2a40b1800a007c237846d054a12dc944857903d2053c026983d044211c4420949f0496352c0ca96252919018e00280490056152421884b7251215e4afa8019018e006c00083eb2e9646b410a92872942080c74282492fa62d5a015c0050032006c031802b235a08d4ab2944d2521018e00295f50032031c00d800100c602c47e1865d1f8d02c601b80b11faa07cc8c28fd881634d047ba96591ef1018e0008c0d1c8a016476180b11da9016696987b71066016432e8ec680b3397413f8ed880930014afa8019018e006c0008007019a01246068e4503424c0403187bd109a1974a7f4049800a031c00380cd003257d4000803700925d6c07780591edd012600295f5000200dc0638007019a006400d804900c604540f98f7480c714f408e85430825012600295f5000200dc0638007019a03dc00c801b0092013497b832715f2110c4b6806301e22abc55685c9017204e2031c037022a07cc0318fc311a641e2024c0052bea000401b80c7000e033400c80492fa60452066c0050032006c21883eb033600aa024d5f5000203c400c820301ee0124221814f1495012600c95f5000203c410180f7029e291200cc005018e006cafa800108620fdc804986f0792005401a845b01d603140a48019194a4b3caf895650a665eb4a9f85810daa1e743cb80490be207a406681090fd20456c4080a70f8e497c98790651a8e418a084c0ef1ee63da47b8821f1ef103be09896f126823efa066c0011ca63944b7f8e4e80931b3c2d094c10292065c07b845b0002012431a8217019a39140778c3f1ee63da410f8f7081df391494684ab0f8d033600080f1019a) (ReplayFast.packedGroup 6 0xb4e0038029194e336467a925719d1097620f801a82f305e41bd825c85a340b4815902f271640c2167c15d08b90b360f58f66859741ec9c59068858f00a4438823718910a96258812728f201da14ec29d02490a8e96d85e929c10a7e32485ec85274c3c82a41bb8bc206ea13ac90d04e209cc5b441bb83b60b9c101419f888631a2042c08500ee03c403b800708e65e5c0e182748303013c0dd40858a8614f4765404b80ee012c26180eb013a02140568113023e56942a481c3004205440b2875901ce09fc068818109e2067c14f418181a20a540038081283503462a4800703021c9c17c80d0810b021402a426794b609ec51f4085809603ac93995a48097015403b85490096031c0e1813f181a634c105815d04ce055c17f8a811509012e0258055010a0a8c133c4b70a92064c13384d0810b01542a48293000e01dc151808504cf0a5425b854903261bdc0f187271a95021613384cb09fa22bc125808501e20c62025c05500960a8e09f8ca08097015402584f104150a7e4578b28819709a406580f10a8e141c34b8a5a8527070c03b429196ba12745ac42679d4e39841788e96840f0b84bf840ad81d65e12038c007013a02b409d8082809f01c4027420380e2081a0ffc07103fd017e03882028003017c000403d826200f2086c40b0219094e084846484031d8410041c18c560702112c0691035087eae58b968107001c04141b7836e078a10ac0c70aa504b62a48380808704b40214179856e05e203fc00700fd082e00387ce840b02d42454047808e0f5a061c0c318f507de3c58872814b029490941ef80520da20f3c0b52be106e60848650835b04243264193818e149a0b0c0c70a5900c6023803082a3031c148414f818e4a2208ec1092a19044e07594e68217065c6c040f780d2030c1f440b19cc239d40939718812715240348065247602ec0ab40818226528c23b40638aa231a202cca87153e1dbc54d403da95a1f248cf87c3012200f40c98e5e809b213c0434041a5321eea01cc3f102c100b62259300803700ec94692390f861f1c419925f28e900660d5852a800f011c00080410036018c016802901265f4c07b80790f6e20cc3dc87ed000e00642b48e5d1dae3a3401c89f08083006c0238063005a00a4026800101265f4c07b80790f721fb400c85691d123b1401c82251d31006e0208047005a00a402680010036001c02c80808083011c0168029009a0004049801b000e010465b8caf28fa32d2020c0b50032006c003804d008e018c00080932fa6182c2c1812d03c61f74a8785950406082c98381510082110c05840f780360326023810a809b0fac064400780c6011c00080932fa6080c00d8019016a0134003819707d6069424181e72e5651ba003c063008e000404997d30406006c058844300320f04026802900c6011c00080932fa6080c05a80410d9a02cca38801d09e6001a059c2b52f290136040802900c6011c00080932fa6080c00d8019016603241e280f100f21edc41980f7086a198c02640c9808e018c00080932fa6080c058801a816700a403180470002024cbe98203003600641f581c70166156ca1693472836390c0a080f701e22872026c047000200b40318ec51dca015c9948e5d1dc6013476b40938052020433180190b3200b472b40818052018c0168e54809b15340fb402d809a011c00081f3003202042cc801b008e0004031802d006e3f7441f8fc28103018c0268047029d00b6031802d04290136026811d0036011c000803700c6006405a808125a21ee43e292ed1fb902062cc85830b2a3e1c67e8cff260e0a4c081801d03c65b3c7cc8fdf02424e52026c11d0996018c00d80470002006407b8093009a116c1e083c708da0324abd92d10f7a2914040884d136e080c0dc92fd238e08bc85e823319d6161c53d88c9153656ac16682051539032607b8001019251ba026c01b008e03dc08e8001013e018c00c804d019206b4399941b01e229141f584430e4a0102036c037045e01b20d6c0470032032400d80f70002060407881ac8303153c0c041ad8a0e10e20c0d49b0e4e1012026c0930036011c0008037009a42f4b6f8180809b07bc0498047000255ec07b811d00c60064026854f0e5613cc25c821f035a24dc244421faaa6471c020404d83de024c02380012af603dc0318019235206b410f804d30a20f2a10fc0012af603dc1018a49286e291a0d6c063008e00640d68203141a121c1f58a44835b018c00c804d154a099c0d68563023107be0498047000255ec08e8037257604849d2807883034864053411d83020fac0d280690036011c00080f10239060600c81810b32006c0238001006e15a410f81ef128e3efa0f7c03725be1ee43e287ed29563e0c11781ef1f29087e00c81810b32018c2b48f8724d23e620c0c0930036011c00080632af6060403483eb034a047602380f700c6006402a917b148a04741014181806e4b443dc87b70f8a20cca55911d03025f8489b809d1fea434c0534093808e000495487c724be4b4400d406d80da24e2031c0190b16402400d8047000215a404980f12b8a3e240238001003215a4049865b00c6006c07895c525ae40247c0821f1f15007e00f896a800b094c002429d803e1bf2030c01f00c1052e00f814a85330ca400240fd81fa0012092c125000905de0bb8004852f)) (q (ReplayFast.packedGroup 6 0x1dc1d080470056001c05a871b0c5e02a404980b9032239040628125032e05cc18a957f2c2902a62f29806804f1c9c1d080ab005200ac05a872d01fa0074314802709e2037405486c7230257a40ab811e81bb009c09080ab00521c9c34b80fd0c52078c7d7804700ee0e8401580070e5a061c0d7814f00964f7c2418e410126496c9dd847b060e099c24f80f111424182013c0fd0c52183405a801d03c61c9c1d0802b004e02a40968186804f03f431480b5003a1c9c1d080ab008e270c23d8026815703742a484e103c613bc3968727016a03f400e83a10c1a18a405491812bd20aac15482e712ba02ac0b584432b8d03762a484e103c613bc39380b501fa00741d0862925e65a8c05440b98152189406e80b9043103763968727041a02a43128c6900521c9c396820d01ba1c9c34b40dd8e4e3f6c07e80bf097213945a0915906cd02a639380292702464413680a909de31a434b84f100ee070c1b340a9812602a407d938123221cb438d8077025603749fe80c482574bcc66e810b83ae080a07dc0670002538496e82d90405037639391910c5e4e0439680c5021602ae1578a0b02e502a63939381232209b404980dd015231a403b80ab2fa6009c278829100521a5a013c7271f5e4e0401396fd0629009e3938faf23964ea40138433130902a6049872723224e0406e94b70e3613bc2218b7901525bf418a91cb05fa4ea49fa812b00420312054c0a91f5d037602f80768127024c05a8007005600c40df802903ce5f7c0fe83a101ba105430680fb003a18a427785f70b0206948bd86af2c6606041d081f90217586c18a8faf0cbe3eb207dc093037e00a40f397df0742037401581fd000a00c400384cb12ce3f6c07d8069034a45ec0858627048a03bc2fb410b8126132c00380310052079c01581fd2fbe06fc00283a101ba259c7ed80fb0c1a49f40c040fb8742259c34b8faf0c1a171c30b858101f61634313838d04be2f245e58bad179a1a54a2786e72811037601581fd000a00c400380b5043203f44b386310c5a138c26f8fdb042e16242be9529044a03ec66097e10215024e05a802b03fa03742a787270052285ca59879f073605c497995611942024c13f813e81bb110c1d083f10062001c01480dd130e3ebc0cc8ebd00963a0c01d8b6a833300dc18e90fb21925c1c83041399af20c7466040dd827200ac01481fb074207f41f880b50e3603743ac81f1033e0abc0cc822081bb1cb438d8139005600a40fd81fd07e200c400380b505720aec11093070c4a18a42f781e901ba5e741c497fb018a012c0c38051025a4a1409087b9015e59c457a40dd8742001c0cf8faf0d2e03747ed848d01f60e345e68bc709fe2f120fec1e32a1e093a0fdc67f0d1618342be815f2cd907c61d0871b0eb2067c01483f1006200ac05a813903e2066631286290bde1a5c0cc41f1852a088408182c10d021394bf88baa83333ebc01483a10062001c06e8fdb01f60e3496240dd830e0814ad2844d01ba0d9a09cc6cb0bc6176c0cc80b5005600c41f88139049e457c2e2860f057a0aac15b97f1073600a422194b30eb2067c34b81cf0c5210a413341cf9f5e110c0148415000e13cc91d8429030e3f6c07d8313088e09c453741998bb6178c365868b0d1a1a1430685b10b5e59b414a862d27321d5c10b8295016a001c01880fd02a608641d0848709d200a46348fdb1f5e03ec1878193964202fc4c240fb9d06418484480fb20d9057eb15824482af0ab4b4d848c823f4f7c66f813e8233027c7b9804500ed02ce7229881016503ee212801a81a712dc0c940b3a4723912044d52f1a3e5a3c3e1407d8076150407d404584860114722407183fa078a02dc07100950116c40804500b6022404e923908b6130c075822902d6034c0a884f32f3a1c9c03e4089800e39040df405bb102016c91c807d81123dda02dc4c301d6072cb4d80d301ca5a54b7681af023d01669af9868808b620402d8054806b620491c805b30d21f1c92f87c3106613f401d8463008a41d4b31906307e2314a015c00705a600a401581fb006a349c655988100b500d601581fb05a612dc15382b500b201dcbf881bf0052001c03e83f10166055c05d815f006a046465380352ce21ee40e68cee823332c46b18d19039a048c3dc87c52ede08746a8407d81e219ec15982a70d1e0ad410186e11c8206646b581f302325ffc03e4199833207cc67e419985660a9c10180f100fa4b441ed81190f7259c465c402b85a601640df82a70cf60b6c37083f10bca001c014807705aa1a3c23b970b058e00ac6938d2f19560974694402b85a6016403b9791054e0ad4bf881bf0cf60b6ca75868f000e00a416a86e10bca0fc423b970b05120a340e2824b005607c439584fb069e0c140cc85df01e209ec5468c271712073c53c428d858e0a9c15a97f1051a0a3c02782dd049200cc07880bd147e09c452a42dd9a4e32ac69493a31a390b6e02c8077054e0ad4bf8868f175619ec347800708ed0b5615382b52fe21a2433d82b10d1e1d6c36f83a318d20b5469b8fdb197e2eac078853d08b62a2c16bc2792471016603b8cd9000e0b4c2a782b10a921a243ad82d500760a9c15a97f1074619ec36f979101e201647ed93411afe110c0d240598886016216ac2a7056a5fc415883a30cf61b7c6938d7701e20e4c549876b151d) (q (ReplayFast.packedGroup 6 0x12240d24049808e00d4bb487612fbe02d4012873304da05b201ac7612fbe0094399862d0c6a52ec20a97fb2b6e5f440b64027801e1d8400380250e66110c01381bd2836061c922826f011e261a013c0250e66110c18e800f00ee1d8400380b5004e09b401a808b009201b4047858901261c043374093811e001c01287330c4e56dc07e89a509f5023e01287330c5a18d420a95b709ed01b601287330bca0b8cba7837280931d844b388bd0bd6068c0f58174806b1d8405a8443004e09b40129667000e1ccc0c8803112ce46a48ca8372806326c40e998230189009e3b0802b000e0094399860b03c6532ca5d81fd31160474184899904a6261c2dc95b7260e1adc0f0400f801e009c0038f90804f003c0888f9e801f01dc0078027006208740158007004a1ccc01a81f3009235e488b81e3026652ec4cc90150ad2428c09180f100d9012601287333012490c2b4885d297642da01ac00f004e00c410e8025006a54bc3e3925f0092454c045962d216d012601580250e66182c0f194bb03fa04744cc85692fa649a47c340358056001c6bc9117049e4442018c21d0056001c012854f18aa01dc0888031006a022c0fe969b2142404c87c81eb024608aa01ac11100ee00dc0128c550056001c399910f202252ec12b81230ad23e1c1b880a6806304440128733043a001c01a80310ad252ec7dd403580ee07cc088802518aa001c7dd811100ee00dc0158007037a095c7fc909d0246029c05787c3001245c4b28403180ee07cc10e89ea804f003c10e802b000e009439980270a9e6074088905f049e52ec12b80350ad2023c8154027800e009439990612112592ca5d400f801e009c10e80250e66001c83082631fb60ea469c860504aa00aca9782230f961f0c81b87b1065e08fc42e85972b3e3d3c31893df05da341c09d8712804f001c01287330a9e01dc088865d006a022cb4d902b044e4152007c025001e3154088865d000e009407492251f6e4e540458f7e801f087400380250e66009c7b2800f1fb6098c7de4027800e0094683845b0209003e03b80370c0a003a012c027000e00a40128549037a050cbef8ca1024a024c09f819101ce09fc11480d12f3900960138025006202a406d8049232a1b7435583728093036c03b8031074200940148007004e261c05581f300920c7488840ab81b606fc012800700ee39040c880310052009c05c83a1130e04e47ed8faf0152141c01580b50196031400f80df10f203dc055807701fa18348ae95510852111a065c14b0195037eab2852109e5032e05f810b0195036e05c80310886141c1d08077038604b403b40a9817200c41d08025005200ac05a8027055e0aac154819d0152110c03b80db133225740f1826101be0b9c13a40df85520aac15782ad0742259c13a8c6b05ca04aa06dc077074224cc8d489671f5e017cbe986b881530abc01280290056009c0df8077015202ae0558c9481530aac156800703c603f4279971f26f602a2065cb6f16ea140c5994031805200ac05a80270a9e00c43cf8a1702e2532c12b82448063009c0128029000e00c406540a981ee3902018c54f303a00ac12b899901fa00c430780a8819724cc12286ab2de900c6c0e89992ef613ca012c029005602d401380930d8e00942a781e70db21b542f285df0bd618b44998d2506e6207c20a93df08a213dc17d813f281a0654b3a942701890096049802b03fa00c401480b50172009c1d094ed2776009449985890dbe0aa4122895d01be047c7d74025812600ac0fe94ed019600c4013927d004a06d40d480db0172141c1d0812d81e22a1a095c50707423ebc07892bd1521036e06d9558804b009c2c68093277607f405c85f10a0e0e840e1811f1f5e10a45218a9104e20c34537802514fd047e0e18507074203c454887651525032e04980b9074200ac0fe8031004e110c1f885e50bd60dcc31686352b3a5d3c10b82ad25e6073c2a388bc817300a406580b9004e04ac2a497df28363284137811e8197009c31a82172976032c05c8007005204ac2a4804b04c600d432e905e8257001c82c81191cf50496003854928363284922811f839604fa05cc0b9019700ac0fe80cb0cbe3de2086c2ab05ce14942f840b9819602e42a783a109fa009c22180dd311603be37191b325e609d206ec0b50402259c1c48387000a1d4c0b5860b03c60434a5d40cb8172153c7bd40b9804e001c0148e45063a3db2055c999048902a615482e3271900d6003802920b60c7473e402781561cb439380b5000e011c1d08027006a024c0cf8191041a03143b181bd12a500d601380ab00ee1c9c1d08047005200ac05a872d0d8e496c8c095e908f6177c12782ad05525a6c0fd826504424bcc3148269019602a4278811f091a08a401a838f04661dc45e64035800e151c01a904a815302d401586c70e4e57a40558029008e177c0fd847b049e01dc8c092f30742496c110862901960aa44ae872d260e001c27a89851416116c0948d170165009e0558047005200ac3968727004e1054054862b01721b1cc0385df02be4c1a05cc0a90c561c9c01384b71fb613a427284bd0972105405580770742011c014802b000e1cb404981911c82065c983815f0b760f6c2dc8a350172017c10180ef055a035a05cc1931d5a07cc5c240a9804e13a425e84b9096e10543938faf0156) (ReplayFast.packedGroup 6 0x1b602180770082013c0048121000a03c498080290a121ef407f8ee480d753cc3e480ff1fc1010603b804f00d600a402180090242001c036969f01021424041813b0e56546c72a8f5f08b653cca0d87c900823f52041c04300ee013c040806b0a1201b4b4f8083071a3ea2041c04f008601dc0048121011653cc3e3925f2bca002c96887c925321f2c3d88081046e020c036969f00d61424952827128aa4362045c077009e0204035850900da5a7c0148e54810301b4b4f807700d600a402780090242001403f87b926023f72036c04300ee00a4027803b00120484002806d00fe1ee40e68fc480ff1f14a798e5680db010c03b8029009e0024090800500da01fc586808129e61f2494c80831f823e8c1c692a48107013c021807700120484a7987c92532228422d806b0052153c00284b7283603e40c58183093a05240b08869049613446428bc8810301b403f80291c9d01fe0218077001204840278029007607349a087b90f8a53cc0258e5280db010c03b80090242013c014803b0e5601b40e693410f721f1441494f307765abc729406d8e56002409d804300ee048402780291eb2393caa082370f92098c94c87bb1f8101ae0648042809f013c004800700d604f4726406b808601dc02780090242001c002806b00523ae4078800700963a9c75e8eb50cc6063475b87e31066197c72e8ebb00723ac2035c04300ee013c0048121000e0014030802900963a9c75a838d254a198c3f18eb710665a7c72e8eb080c3001c7dc404f800e00147dc807725521f2494c87c724be00dc02180090242001c0e6954325a63ec47de969f1f6d010e0218047800e3db2021c0051eee012402392330085011e023804980523912023c0770076002409080a10232038c3e140438cb63de401c8f74806b10a4a988fc8806716c40e34009806600a40038e4d00ee001c01980350886153c2a480b50012054c00280430102086c30a8561004a071c3b490fb2fc23f6a021c077006e001c01980350a9e152400280250ed23f6c88a86632682444401c90fa804b009482e403580ee070c01980b50012054c25e8005058e00ac00384f709ea53440c780810df60274494871318aa479c1a2833b0086298c5358a1f14b61dd40bf90608067002425e8005058e00d401993d309e900ce2a78047008600ca023c009097a001416380352472116c27c84430a9e01dc0e18047017e046c1a2804314b9011e00282c7006a110c2a78077038654bc3e3925f008601e41388a70808701dc002957b0cca10a201ac077005239140788009000a00cc62a8c671cad00ce03b81c3001212f400282c70052001c1258a5d08861baa004c005058e00a40038077038600cc12580350086011c0048c0d1ca6297429e844314c5011e0198007000a0a5425b854905024aec10593570101010e03b8007005200141638033049600d47228045001100d60e18129182e287a019c029000e00cc7268029000e00cc9128077000a0b1c01b976f0f8e497c01a8f6d0052001c9128077000a0b1cbb787c92532070c07880430f76001c03b95430a7a40542a78a2a808701dc00282c72ede1f1c92f8037000e44240e692d30cb643cc8838039221500d60038077052a1524041820b01a6190c07b8f6d039a3ec2019c005058e00cc00493d32575002600282c72a5e1f0c41980770386002408c8f771cba196c7b7806b00723de2004c077000a0b1ca9787c724be1f2c3d8803b01e24b4caf281cd25a2002c00480351f823d747ea812307e2289a01ad5671ec23d4c1389454806700a40028e450066395c72786630cb6395401c8e58806701dc01d81cd26821ee4414824d1ca500963329060801f013c0194005801e009407480050116391c074800f00ee3914002802b03fa03c40f580790f721fdc31d8e58800b003c07480071c9a00142a7802501d2003c03b8e450e666074015803b006a21744cc81ef0ad213cc969845b302500d60028077007603a40078e4501e2017cbe980790f721fdc414807f0086139c0f1803505423a4201ac45b077e003c07480350ade3a7a021c0e9001e001403b8e450a9e03c40e18a4b0a7a55847294035801e03a422d84e7077e078c2b7889c800b003c0748e5b001e0094074873300ee39140788547006a00140df955115161dfc5594005806a00143b085490086110c0234035800a1d8401a91b9088601b2002c02501d2003c03b8e450a8e03c43b08733000a26c410380350886009e5598777156100163b080250e66261c4b3854900860012007c00f0ec202d40128733004e5f7c01a804304da259c023c0ef015201240d280250e6600d43b097df016a010c13689670d8e4eec03b802b000e03a404580472e9e1b7c04995dd0cf20adc60780d7009e0772023c1a50d8e011c01580b5004a1ccc15486d725e602ac06280212d2a01841b084ed09c611649ef80fc81570aa4bef80b5004a1ccc0b4960f02a6189c086409381261b7a054c049034a009439980350ec25f7c05a804304da259c03b82ad057a1b8c36f808b012707fc10f4049afbe00d402180b500921234a178065289a0312024c077004a1ccc01a87612fbe02d4021826d12ce001c07481c70092022c2d881808093601cbc086e280871d8401580250e6607f4c4580dc806b5f7c3b0802b004a26c401a804903c607f402184b9011f)))) (q (q (ReplayFast.packedGroup 6 0x3b4488193a3223d01360028033034a61fc348402783d2009c128804d0cbe00143329142809b00a432f866500ee421477190b5072652b41178800804f001400a8761016e007c01182e7033e02d4155807700be009c63482830cee17140d2815502d5009e0028761000e0054bcd819f0bd9008e03b805f003e00540ff82bd057e0acc15b81d503b6075c05a80290046009c00282c70ec2005405b807703fe02d40ed82bd02ba056422e819f038e605494a83b2804f00543b0872f004e18948c0819f22d1009e05a89d702061a2c25f804c80470924314862b0e3a1cbc0819761109e1a4425f8086803f1d8416f8d0903fe01da00ac761003e34241d0801505be486c03b81ff074603444d3816b0bce07a4332865f062e00a416380230c9e17842f1816c804744bc9d98ee2803f034c014802300ee001c332801f1d7200ec00a81e9004e3b1402b8982803f032c1c9801e8107020c08a40d3804601dc6b080cb80ee009c0148007002a07a47229881251a1f1c92f8293004601dc01480591c89008e0028077004e00a400a81e900463914c4093b320c5009e03b80b5002a1d8403480cb12ce02e412d819d004e261a05cc26d02ca02e2065c1bb08f6071a011c0770726007c01480070cca0b1c011401f80ee02d400f80150ec2034c1738cfb0c6a52ec11f805f03fe0adc2f580b90195034e4c3844318421ddc60f40d1856e0aa4101408384a20b1c13e401f8106001400f8029104205140368b0f0efa2c52041c02900da0014221801f0052208428c401f800a020c00f87610aa102b615b82a903fd020e002801f002a1d8403b8029088602b404e838301ce259c0dd81c701ca051c145401f800a007c0148176803f035c00a876100ee261c00f85eb037d007e173924f040619d415b875a8033479c3ab875b022e008412d4015803200544b38987000a1d8400f85510886145c0e4829904e900660548018804f110c28b81a48033020c01380d10ec2074c0b580dd004e02d43b080d1074200640e980c5004212cc0148015047e325496d82c90696010c0be4083804e03443b084b31a1200540e9816b172e110c041813704e225c2068c0190ec200540f194d906120344a5d85db02d9034600287610032078ca6c8015299656dc0be8029007b199cbad4019800a00f400c82c700ee00a4003866501a2447401c8667227903461e8802280df001401b903f20de41cc331956f20e21f0c01c8833266d00f601e80c100de199483d40c1800a00a405f403d800a00a401e80bf810a391201ec019058e01dc0038037007a028c3e3882b0cca521482e403d80ee199400380bf1a0a34047dc8fc5295a1f1c4158167006e11849d1803d077902fe01c8852805f001476f913f210204c41354027804e007c00a844302d9007e06087610a3a007a013c76124360b8400a802f004e03443be80bf094609c460440d1817e03441388c0481a302fc3bb82711805009e013877d0f062af2017c029000a1d841bd8015010600bc06080fd0172182c16381df2b6e2c9c0ce8151072a044c72140cd85c6486a049c25b005e031200ac005002a00a403b802b0d8e1d843338093299652ec0f1860b042e15a405791ed035a0c240dc815107621f7c12882971fe63e1cbe9822d0f8e200cbb7827d07263912057c60b0072601a049c0050cce199400a8029000e024c01c910d1dba44f492b907e81270b1c332802900ee001c011809321ee3ae496b905c8127001c03b80290cca0b1c01180931d8a495c8344093800e01dc0148665058e008c04980c90595024e441807680df358403b4023800a44748808ecf11e641ca00cc6650cbe3f8a00ac005002a006422180af05520adc03b87610aa21b8c066809300d205ac0b2983101a6034200ac005015e0aa43b0801908860adc01480b5002a15449dd86df0dc61aac10f940d00de059414e814101a20d840364015855202d43b081d306f6031400a80232d81006605782b701b61d840e9837d06f605ac03b82a9057200ac36382070dbe19e494a8019026e038c06f8ab281c701dc32f8c3e81bf1d9455a40dd80ee00a400386670cbe3e1c8878edf274644aa06dc0b50ec2035c054826c819300a403b80070ec2011401240af816a1d8405780b90192035e4ba88bc81a71dfc13d8773173d034622180cb98421d9461140c988861d8405780cb0dbe1b8c35585f124fe1d8405780c881974bcc064c44304e902e60ce81510eb102be17183a2815709dc13c8ad88153001402a40a18c1608e40d6855b2321022e2bd908d043a3a1a041c76d12dd02060038e4c80ff001409b87610aa23e9c82c870708c630cc8d88c2480db001400387611cda141c1c7904f08c602ca035c007008a417a027c0050ce619f439a4043800a04844e64041800a390a004c2af1015001603b800900da04f4021804f0242001402095430fca199403f4041801201b409e80411cb601dc027800900d60104090800529e61f1c7f2925f006a00e432d8fe680db010c03b8041009e002409080b50a0e03c403688a129e6116c3e387c924be4a64af29543254a060c0288fdb02920a54a0d80c52b4a0574323979c80db00a4002806d0cca395a036c0411cb501ae020800500da00a40358edd0cca3b82035c04300ee0104036804f00120484035406d808601dc0278009024201b403dc0f100f5) (q (ReplayFast.packedGroup 6 0x13c05b800124360b7c00181c48013001400787610b22002400a833b06a6000411f871d2bee005c2c6957f003a04240f1807102f2113c229855122fa221a00ec005002a1894afb87610b22002464280b5042607042a881370062010447c4017802a003c1a68001047e24b4a708026801f0014000823f002a1cbc38e80e90ec2003c408858d016a18bc306801713861604221819f014a02e415183591369005e0cb804c801f003c000823f002a1d8405a802b003a007c00b86c719f622248f281c10fbe4b6c97981730189005e0028015095a005c03b8703011e31a4299866703de62044ff865f227d007e000823f296e0076000823f001e005c03b80b5002a1cbc0748761003a03f407d898d0c1a067c00f8023257245740628b990292197c0174023800208fc04780e9002a0714691834106b2010c055401f802a000411f800f002e1cbc3b080b5003a26340cf807701d203440e28d2306820d6402188ce802f01dc01580b5002a1d84364921304ca02e406892dd0fbe0072007c005000208fc00a8761117e078c30591910056543c3ef823b12ee154412c89b2800300540008077000e00ac0148017003e008c0f1860b0e3a1cbc43c81ad017a00f4031835b001e16bc02f97d315c61dcc56c400f835a50c4a8780770d22115c0074063800a00f400f80010046182c0d680150e5e00ac0038761232202840d385d900c500f60028001003e008c30581ad002a1cbc01580070ec20d440f680a1034e176c2a895088047007c00080170052005412482c700460d4c0448af30d521dac5774023800a0b1c3b0801502120086167808e803f001400f8761002a0154aeb401f800a1b2400b80290056001c0008077021200543b0806903c6024c010806500ce008cb0682a9007a0d6c00f81408047001430581b90e5e078c00386c900560ec425f8be90a3e626c2ad85af297e07b402f802280d3001400b8029000e000403b80150ec25e6c0fb807d00d2179c05694c9011a263c22181c90c8617b2046c005068e06140a0408b95d21e145774069802a005c03b806906a60d4414d81c301920b1c0788a1e80fb005c0148077002a017cbe9806906a60262034c98506b60b1c061403d8d920b0c0ff837d1309005e0028001002e078ca878015005200ac72181b70079010600281210052008405d81171c85005e00b80290491005e00b82c7000a00040038029002e022c00a870300ee078c256807d2001005e0008761002e0104046808f00d2464430580af23da06b2034c00500d20002046c0050082005c014802b000e000400a87610d921bbc39a81e32322023400f810711ee575c2ee80c3818609ec26d40c396a209cc5aa408d800a46440f180150dde1b241d884bf24420232020c017024200a400080150ec21ad4354835d0082023c04e91e6811f5e3c5e6878517e1005e0028029002e390a046c6671fe5022600280698ec204241418014802f1d8400480150676048401580070002044c00f8087002e1aa40668980802f001400a8001000e00ac3b0800906760484089801f0212005c141401fa32206dc0d38106802f00143b08007002a5e6c19d812102260a6c0808d0900120d3401583050d66005c0ad82c505c2007c5f88be3094229aa00fc01f00d2297c5dd808d17bd007e52b8bb109422ed200bc01506760484089829b02020d340008077060a1d840708021022a076401389a722fa0b1400f808914ae2d4c00b8b3a811301a452f8b59002e2cfa034c6a7100e205c1b78a5909422efa00fcb4514d62d8400bc16f0599000603b80050ec202a40008551037d0006002801500d21cbc38e8001003e031c014800701521d8400b804d026e023c0f582d1010a00140f5865f04ee0224850408f88860054b628b932bee1dac5c74017800a001c333865f1f0e420489f8017221d01a60028029000e02d400f8001002a1d84bcd808700d2023c22182830d52067c1a88d090cde17043888b951f0e21941178edc811f00143b08069010e005405b80a901ba0694061848880d300140438761000e0054bcd80b5003e000414186a90bde01a40cf83f11a121712034c0050002007c054808f0ec2001c00a979b019602d414186a90bde01a404387610b8a3424069406980d2009c069c13703e9009e05a8026811f00143b08007002a5e6c05a82830d5217bc04380b7055a0aac04785c48197001405a80150ec2110c16785f6809b00ac1f8804d2d35031e3b086cb0d8e065c004819f0bea0372013c761004d021e00280150ec2301a013d21b3062031200fc005000200543b086c924261bbc13280a5190a0594bce82b100d200a400f868b0cee1cd4306802313ae0372011c00506b6390c4c2401f8d9200543b0921304ca0ac401486ef003e0924397862904261a4200fc761002a099415b921302ca01a42e282b10552031c6428001003e1cbc5f4801d01ba00543b0961c803f001400380150ec25e6c0fb80c9058e0e4c5aa85ef2fa5000600a8761003e484c1328165056e0aa40ff8000803f008c17381e900ee017c00f80270ec20abc153819f002a1c7439781bf009a021c32f8029000e005438180cb20d643e4b8d8ec68197067c01480cb1c8a0e4c0878c228197001c03b80cb25ae417a065c241261d021e0028761055e0a9c0cf80150e3a1cbc0df804d0052001c03b865f215a) (ReplayFast.packedGroup 6 0x54840e381a5220614cc2db801302d600240158005000e45ec87e905701e25134979963b246a1224bf88679146e59d40a6900c80270024002800720ae05240c487e511364302001c007000a027c0018005006e004c00f802d0f724b4c7e6402d800a1f14414952f077a085c578401f8002001401b90d72282007cab74013847a001400080370026448486b8039043a55bc8a387cb0f8e181412a87b124be5a4c1074013800a002405a85c701e2004c01b802d1af642948658ae5043a55bc874923930121f2c3e387c9025e119c22f87b124be4a640c186072bca0524005805126aa0312016c005001203c41d483f100725a6ca9081c70a6616a401690ad211e42a4302889b04aa10943f288810c824f442828188805b00141f881a508fa5a6c29980f115ca1634442928d0f8e497c42392b525a1007606c8009000e163c7b6400f801e4b5c003800f00b23db2007c007000a0f4404f802d20ae0074c349697001d00b60128007000a5f84016805521f900b60008005006e07343dc88290f8a54bca7983bd2ade085c64485692ac6435a008c02b090a026c0084025804a01840028052804b00a40128027800a02fa012c005000e00a475c8e451d9e016c1528e6a801b0014006401187e2071c2db81a5006600ac24187190021005e0028eb30a123b3a004c00500aa00140048077004a00ec0148021002e0b5cb70823701461f1c92f827b25a100860028084802f009400492570042002403b8017071a03c40028fa515ca59947c14025800a002403b8029000e03c4012982901f100960148080804300a400480210047001402a80848043001401080071f6601dc01b80230012007ca5540238042001c7db4021800a0024010802324ae3f32011c0291caa0086014800900ee005c1c6802301e2008401d93010f7220a401683bd1c96391c2b48654804700140048077007601ec0bd813126024d347ca40219cae3034284401f8f8e497c96940198002396a00bc001002e00a472d4017800a000400b80050002005400480191fa6000404883a92a023f943e196371fce007c3318e5f1fc200e47e4401f80023f943008f9e8033000400a803f0012141c30b8013003e540429c84af0ca634443e189df08d21c0c01080191fce1ba4301832511460842010c001299652ec11f856906923e3200fc001000a3f4a00cc00101220ea44ab8fe6802f01547ed40158002001c7de4011805615342428c46801f001499b906e801300140238029000e000e06780b280030004004809f00da0014004809f002a1d84000873b016a0e840ae91f3002e000c00787cb103a00647d3813504660cc4176801f002212b407e81471155007e3b080010006005c00c83a1000e01fa00cc003001e1f248cf8009002a0004381965d0dea3daa001c005002e000403b800900063e9c837812f03a2091a001c005002e00540008761016a057439c86a924060e844dd801f0032000c909819f0b01000e00280150ec2000439d8017016a0574901800900ee00dc0f191910612085c2d480a30f861f2441992990006203483140038002002404f800300ee14fc951401f800a199c7e64019800a002400b801500021d8405a815d0e721aa41d0803907e2484c611865f21da08cc07a978e802f01dc004809f002e006400ec005000e011482b4019800a00240008c89002e00543b080b50e76057439c86a90742027c32f801903c60ec40a28b13131e1dac2898b16803300140048001191201dc003910321da01cca794017800a00540008761016a1cec0ae87390d520e8403b8009013e1c0c32f80170a8a32244ff84ad03c603f444586290116023c0528144802f001400787cb103a01dc00a876100021cec0038009013e0114035904b076230bc143400f801201dc01b8007013e4a34a5581e503610036025808480130004014804b0181000e00283208003003c000821700ee000c01b80a70f924a64aa1800c80071994002800f001a0054004800106b600a40018ecf072615145848443161d003e002800d000200a40078015068a0d6c72181130109003e00680090cca0014b71400d800a00543b08009001a11740008003001e067c07a400f800a000400480770052391400a87030ec2001c01280c9001a11741ad82170006484c4a9801900de3d3cc32892b1a25003605a815d002900060028009000200543b0800d0d6a1cd416386ef001e270c00b400d8002003ca7080150ec2003400f801d2425007e0028009058e02d400180150ec20082006c00500120b1c05a80030ec200540108005004e007c004802900ee00ac05a8001001e53840018761002a013c37781f702ca1d64a708165038a008c01782e5001a45ac2898163018900be11a829f0405009e002801f005201dc01580b50002003c0e281e929c2000c3b080150012013c221815d08ba067c05c825b2992008c00680ed05ca01e40d587bf100a0e4c041400d804e0d7400680eb22cd009e002808d0282130c0b14023838a53840eb827f011a0a741ae401f80120b1c06480b5002a05740028001001e538400480150ec2117400b8757003b096ca6440178006023a007c005001200543b086b10e6a1bc437980fc8007001400480870ec2005402780b700020d341a880b50056003c00194e1038a269c062400f800a00ac05a801506a20d3400480870ec2))) (q (ReplayFast.packedGroup 5 0xe5c1cc85df18ba00aa002c00f0052002c00380f101aa150c010800d013a1534bb8874d00220094028800500ae12c403980090fce1c0c92f88390f3e08241cb83990bbe317401881b30055004e014800b0006001c0168025012e0132007c00f0052009c0058007000608dc06a8d1f008e001c06a800325521f0c4198e5d00cd003e014854d001e072c009800b00064aa43e182370122001c06a8d1f00d63d3c4f280468027002c00180071c8a00440288025000a007c04a84b10756108403985fb0f0d00460058007007652141528831240e398a007c47d0022003c23e803b000e150cb04400f8022002c0018007001e016c012801f00fa0eac19984210bf611e2008c00b000601140358e450926011a005c0030016004401c80291c8a4aa43e3882b006a001ca428052802300a4008800b000e000c7229519009d004633180028017000c00587e50f8a4aa43f3925f105200440148007290a4b4c00e400b8016004600380d500520fc40cb800700220174009400b801e00a40038073024e002a007c0d5000d002e001802101e2016c734850900a1001e014800b0006185c00b800f1c8a03c400340178036002c0018663046e01ec91c400b8006005c00580370072196c038400b802e008c01e80030052005c02092a90f8e497c3e587b1046e002c00d40238006185c1638039004600a400d801700f2004495480350f961f1c02587b124be002eaf292d1001609c4a29401187e2071c2db81a50042004400640358cb6000a011c017000600fc01c865b00d9006e00b80430006198c02c80390cb601a200bc003002e00a402a940b00dd005e0018017003600a402b80a900ca5c4c954401b802e018c0148044802f00a400b841f00463914c40801a8047603c00bc003005227f40374003800600a40118048800f001c00b4001800200d2002c005000e02c203fc0050341002600491f6805700ac10a405d816a017203ec00701e501ee00296da80f300140cd407380124c32038c00520e901be00280071d6501b60008005228d01a600280072205019e003905880cb00147654063800a41ba030c007220d017e00390f480b3001400390fe80ab0014003905680a7001c82f4051800e3982027c00720b501360038e968097001486a4047800e4152021c005000e43c2020c0051d7d00fe0008005224100f600290ca806f00148314033800e40aa018c0071d0d00be003904a805b001c75a4025800e3ac200fc0071d7500760038eb68027001c0008ebc801f00147664003800a001c0128037001e00740cd800321e2415c00990ff10d64b4a009c001000e0014882905701e20fc401c80332d36) (q (ReplayFast.packedGroup 2 0x182004c013000f0014003948510621f0423180090076002c00692df25a600a473b400d8012002c014807e801303640034005800a000c00780290016001c7228285255208dc3e187c70f92347c419925f233e011c72e930f00ae019c0f58075013a1534bb8874d00663d3c0d98231122e00bc38188390f3e) (ReplayFast.packedGroup 1 0x1dc0058003000e4aa43e3800924be00140004009800a0052003c00500520062002c0a9000a002c00180070012198c954805f140a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37235 : (runProg 6 (evenMask 217) (s37235,get4 s37235 0) p37235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h24 h36 h38 h44 h56 h72 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3546,Z7343,(R u1 Z3 1)⟩,⟨(R Z1037 u88 88),Z4682,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 Z1879 37),Z5552,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2710 37),(R Z6807 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u72 Z174 72),Z3820,(R Z7484 u80 80),(R u72 Z174 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4994,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2179 44),(R Z5970 u80 80),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2937 121),(R Z6944 u80 80),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z618,Z4168,Z7756,Z618⟩,⟨(R Z1498 u85 85),Z5127,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2389,(R (R Z6221 u10 10) u74 74),Z2389,Z2389⟩,⟨Z3155,(R (R Z7052 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z796,Z4440,Z796,Z796⟩,⟨(R u91 Z1591 91),Z5382,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2571,Z6600,Z2571,Z2571⟩,⟨Z3280,(R (R Z7206 u10 10) u74 74),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,Z7388,(R u65 Z25 65)⟩,⟨Z1100,Z4907,Z1100,Z1100⟩,⟨(R u37 Z1970 37),(R Z5715 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2771,Z6854,Z2771,Z2771⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3868,Z7529,(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1358 u74 74),Z5021,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u44 Z2239 44),Z6018,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u57 Z2953 57),(R Z6968 u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z671,Z4242,Z7786,Z671⟩,⟨Z1514,Z5165,Z1514,Z1514⟩,⟨Z2421,(R (R Z6300 u80 80) u85 85),Z2421,Z2421⟩,⟨Z3195,(R Z7096 u85 85),Z3195,Z3195⟩⟩,⟨⟨Z901,Z4524,Z901,Z901⟩,⟨(R (R Z1656 u80 80) u88 88),Z5420,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2590,Z6726,Z2590,Z2590⟩,⟨(R Z3312 u120 120),(R (R Z7238 u10 10) u74 74),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3665,(R (R Z7418 u80 80) u85 85),(R u1 Z45 1)⟩,⟨Z1140,Z4938,Z1140,Z1140⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5761 u36 36),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2832,Z6900,Z2832,Z2832⟩⟩,⟨⟨(R u72 Z335 72),Z4068,(R Z7591 u85 85),(R u72 Z335 72)⟩,⟨(R u91 Z1392 91),Z5059,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),Z6100,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7004,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z4308,Z7839,(R (R Z719 u74 74) u80 80)⟩,⟨Z1533,Z5214,Z1533,Z1533⟩,⟨(R u44 Z2447 44),Z6364,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3211,Z7159,Z3211,Z3211⟩⟩,⟨⟨Z928,(R Z4568 u36 36),Z928,Z928⟩,⟨Z1752,Z5452,Z1752,Z1752⟩,⟨Z2642,(R (R Z6754 u10 10) u74 74),Z2642,Z2642⟩,⟨Z3359,(R (R Z7260 u10 10) u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3753,(R Z7452 u80 80),(R u65 Z117 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4958,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2122,Z5799,Z2122,Z2122⟩,⟨(R u56 Z2870 56),Z6922,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R u91 Z548 91),Z4122,(R Z7632 u85 85),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z5085,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2358,(R (R Z6180 u10 10) u74 74),Z2358,Z2358⟩,⟨(R Z3102 u108 108),Z7033,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z768,Z4368,Z768,Z768⟩,⟨Z1549,Z5326,Z1549,Z1549⟩,⟨(R u121 Z2525 121),Z6525,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,(R (R Z7185 u10 10) u74 74),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z979 91),Z4616,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1812,Z5478,Z1812,Z1812⟩,⟨Z2682,(R Z6779 u80 80),Z2682,Z2682⟩,⟨Z3463,(R (R Z7289 u10 10) u74 74),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3564,Z7352,(R u1 Z9 1)⟩,⟨(R Z1041 u88 88),Z4690,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u101 Z1894 101),Z5584,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 Z2720 37),(R Z6817 u85 85),(R u37 Z2720 37),(R u37 Z2720 37)⟩⟩,⟨⟨(R u72 Z185 72),Z3833,(R Z7488 u80 80),(R u72 Z185 72)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5003,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2219 u108 108),(R Z5977 u85 85),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2941 121),Z6950,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z639,Z4184,Z7760,Z639⟩,⟨Z1502,(R Z5138 u36 36),Z1502,Z1502⟩,⟨Z2403,(R (R Z6226 u10 10) u74 74),Z2403,Z2403⟩,⟨Z3178,(R (R Z7069 u80 80) u85 85),Z3178,Z3178⟩⟩,⟨⟨(R Z802 u8 8),Z4460,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1598 91),Z5394,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2578,Z6698,Z2578,Z2578⟩,⟨(R u56 Z3284 56),(R (R Z7212 u10 10) u74 74),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R (R Z7398 u80 80) u85 85),(R u65 Z29 65)⟩,⟨Z1104,Z4912,Z1104,Z1104⟩,⟨(R u37 Z1974 37),Z5723,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2788,Z6872,Z2788,Z2788⟩⟩,⟨⟨(R u72 Z284 72),Z3876,Z7552,(R u72 Z284 72)⟩,⟨(R u91 Z1379 91),Z5029,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R (R Z6036 u10 10) u74 74),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2973 121),Z6983,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z679,Z4260,Z7791,Z679⟩,⟨Z1518,Z5177,Z1518,Z1518⟩,⟨Z2430,(R Z6314 u80 80),Z2430,Z2430⟩,⟨Z3199,(R Z7103 u85 85),Z3199,Z3199⟩⟩,⟨⟨Z910,Z4532,Z910,Z910⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5428,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,(R (R Z6731 u10 10) u74 74),Z2594,Z2594⟩,⟨(R Z3316 u120 120),(R (R Z7244 u10 10) u74 74),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R (R Z7422 u80 80) u85 85),(R u65 Z67 65)⟩,⟨(R (R Z1144 u85 85) u88 88),Z4944,(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),(R Z5771 u36 36),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2850,(R (R (R Z6904 u10 10) u74 74) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),(R Z4084 u36 36),(R Z7596 u85 85),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u27 Z1396 27),Z5064,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,(R Z6118 u85 85),Z2325,Z2325⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7008,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z724,Z4324,Z7843,Z724⟩,⟨Z1537,(R Z5268 u36 36),Z1537,Z1537⟩,⟨(R u104 Z2463 104),Z6393,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3239,Z7168,Z3239,Z3239⟩⟩,⟨⟨Z933,(R Z4582 u36 36),Z933,Z933⟩,⟨(R Z1759 u102 102),Z5461,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u56 Z2648 56),(R (R Z6760 u10 10) u74 74),(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3376,(R (R Z7264 u10 10) u74 74),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R Z7458 u80 80),(R u65 Z127 65)⟩,⟨(R u24 Z1202 24),Z4964,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2134,Z5851,Z2134,Z2134⟩,⟨(R u56 (R Z2880 u40 40) 56),Z6928,(R u56 (R Z2880 u40 40) 56),(R u56 (R Z2880 u40 40) 56)⟩⟩,⟨⟨(R u91 Z558 91),Z4140,Z7699,(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z5091,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2365,(R (R Z6194 u10 10) u74 74),Z2365,Z2365⟩,⟨(R u57 Z3110 57),(R (R Z7037 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4392,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u27 Z1559 27),(R Z5363 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2541,Z6552,Z2541,Z2541⟩,⟨Z3268,(R (R (R (R Z7189 u10 10) u74 74) u80 80) u85 85),Z3268,Z3268⟩⟩,⟨⟨Z989,Z4632,Z989,Z989⟩,⟨Z1817,Z5487,Z1817,Z1817⟩,⟨Z2689,(R Z6784 u80 80),Z2689,Z2689⟩,⟨Z3472,(R Z7293 u80 80),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3570,Z7358,(R u1 Z17 1)⟩,⟨Z1066,Z4708,Z1066,Z1066⟩,⟨(R u101 Z1898 101),Z5606,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),Z6843,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3841,(R Z7498 u85 85),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1329,Z5010,Z1329,Z1329⟩,⟨(R u44 Z2224 44),Z5992,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u121 Z2945 121),Z6957,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z644,Z4210,Z7765,Z644⟩,⟨Z1506,Z5142,Z1506,Z1506⟩,⟨Z2409,(R (R Z6231 u10 10) u74 74),Z2409,Z2409⟩,⟨Z3182,(R Z7078 u80 80),Z3182,Z3182⟩⟩,⟨⟨(R u1 Z842 1),(R Z4474 u36 36),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1622,Z5401,Z1622,Z1622⟩,⟨Z2582,Z6715,Z2582,Z2582⟩,⟨Z3296,(R (R (R Z7217 u10 10) u74 74) u85 85),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,(R Z7406 u80 80),(R u65 Z33 65)⟩,⟨(R u24 Z1108 24),Z4919,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5735,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R (R Z2803 u102 102) u120 120),Z6877,(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z300,Z3882,Z7559,Z300⟩,⟨(R u91 Z1383 91),Z5039,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2285 37),Z6062,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2977 121),Z6992,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z686,(R Z4276 u36 36),Z7795,Z686⟩,⟨Z1524,Z5192,Z1524,Z1524⟩,⟨Z2434,(R Z6332 u80 80),Z2434,Z2434⟩,⟨Z3203,Z7127,Z3203,Z3203⟩⟩,⟨⟨Z916,Z4546,Z916,Z916⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5434,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2623,Z6743,Z2623,Z2623⟩,⟨Z3326,(R (R Z7248 u10 10) u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3742,(R Z7439 u80 80),Z88⟩,⟨Z1148,Z4949,Z1148,Z1148⟩,⟨(R u121 Z2100 121),(R Z5778 u36 36),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z2855 u120 120),(R (R Z6911 u10 10) u74 74),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z424 1),Z4094,(R Z7618 u85 85),(R u1 Z424 1)⟩,⟨(R u27 Z1402 27),Z5071,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2345,Z6158,Z2345,Z2345⟩,⟨(R u44 Z3069 44),Z7025,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z733,(R Z4332 u36 36),Z7850,Z733⟩,⟨Z1541,Z5313,Z1541,Z1541⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6410 u85 85),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3247,(R (R Z7174 u10 10) u74 74),Z3247,Z3247⟩⟩,⟨⟨(R u27 Z945 27),Z4592,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1765,(R Z5466 u36 36),Z1765,Z1765⟩,⟨(R u56 Z2658 56),(R Z6764 u80 80),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3384,(R (R Z7281 u10 10) u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3780,(R Z7475 u80 80),Z141⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4969 u36 36),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R Z2164 u108 108),Z5910,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2929 57),(R (R Z6933 u80 80) u85 85),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4150 u36 36),Z7735,(R u44 Z583 44)⟩,⟨Z1455,Z5100,Z1455,Z1455⟩,⟨Z2374,(R (R Z6200 u10 10) u74 74),Z2374,Z2374⟩,⟨(R u121 Z3136 121),(R (R Z7042 u10 10) u74 74),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z780,Z4404,Z780,Z780⟩,⟨(R u27 Z1570 27),Z5370,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2558,Z6560,Z2558,Z2558⟩,⟨(R u56 Z3272 56),(R (R (R Z7196 u10 10) u74 74) u80 80),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u24 Z1006 24),Z4650,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u104 Z1850 104),Z5507,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2696 u120 120),(R Z6790 u80 80),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3495,(R Z7302 u80 80),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7383,(R u65 Z21 65)⟩,⟨(R u24 Z1096 24),Z4732,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u101 Z1903 101),(R Z5670 u36 36),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2758,Z6847,Z2758,Z2758⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3861,Z7522,(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1354 u74 74),(R Z5014 u36 36),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u44 Z2230 44),Z6010,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2949 57),(R Z6962 u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z666,Z4224,Z7782,Z666⟩,⟨Z1510,(R Z5151 u36 36),Z1510,Z1510⟩,⟨Z2415,Z6254,Z2415,Z2415⟩,⟨Z3188,Z7085,Z3188,Z3188⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨Z1645,Z5409,Z1645,Z1645⟩,⟨Z2586,Z6720,Z2586,Z2586⟩,⟨Z3303,(R (R (R Z7223 u10 10) u74 74) u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R (R Z7412 u80 80) u85 85),(R u1 Z38 1)⟩,⟨Z1112,(R Z4927 u36 36),Z1112,Z1112⟩,⟨(R u101 Z1998 101),Z5751,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2811 56),Z6881,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R Z324 u8 8),Z4050,(R Z7578 u85 85),(R Z324 u8 8)⟩,⟨(R u91 Z1388 91),Z5044,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z6086,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2981 121),Z6998,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z706,Z4290,Z7835,Z706⟩,⟨Z1529,Z5208,Z1529,Z1529⟩,⟨Z2439,(R Z6348 u80 80),Z2439,Z2439⟩,⟨Z3207,Z7135,Z3207,Z3207⟩⟩,⟨⟨Z924,(R Z4558 u36 36),Z924,Z924⟩,⟨(R (R Z1733 u36 36) u38 38),Z5443,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2632,(R (R (R Z6749 u10 10) u74 74) u80 80),Z2632,Z2632⟩,⟨Z3352,(R (R Z7254 u10 10) u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3747,(R Z7448 u80 80),(R u1 Z101 1)⟩,⟨Z1164,Z4954,Z1164,Z1164⟩,⟨Z2112,(R Z5787 u36 36),Z2112,Z2112⟩,⟨(R u56 Z2860 56),(R (R Z6915 u10 10) u74 74),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨(R u27 Z518 27),Z4104,(R Z7623 u85 85),(R u27 Z518 27)⟩,⟨(R u91 Z1422 91),Z5077,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),(R (R (R Z6174 u10 10) u74 74) u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3096,Z7029,Z3096,Z3096⟩⟩,⟨⟨Z749,Z4348,Z749,Z749⟩,⟨Z1545,Z5318,Z1545,Z1545⟩,⟨(R u57 Z2503 57),(R Z6445 u85 85),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3259,(R (R Z7179 u10 10) u74 74),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z970 91),Z4600,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1789 u36 36),(R Z5472 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2675,Z6774,Z2675,Z2675⟩,⟨Z3441,(R (R Z7285 u10 10) u74 74),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3787,(R Z7479 u80 80),(R (R Z166 u8 8) u36 36)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z4980,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R Z2168 u74 74),(R (R Z5963 u10 10) u74 74),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2933 121),(R Z6940 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4158,Z7739,(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1483,Z5115,Z1483,Z1483⟩,⟨(R Z2380 u102 102),(R (R Z6214 u10 10) u74 74),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z3143 121),(R (R Z7048 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z787,Z4424,Z787,Z787⟩,⟨(R u91 Z1584 91),(R Z5376 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2564,Z6568,Z2564,Z2564⟩,⟨Z3276,(R (R (R Z7200 u10 10) u74 74) u80 80),Z3276,Z3276⟩⟩,⟨⟨Z1030,Z4664,Z1030,Z1030⟩,⟨(R u104 Z1857 104),Z5535,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2700,Z6800,Z2700,Z2700⟩,⟨Z3521,Z7310,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,Z7347,(R u1 Z5 1)⟩,⟨(R Z1038 u88 88),Z4684,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 Z1880 37),Z5569,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2712 37),(R Z6813 u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u72 Z179 72),Z3823,(R Z7485 u80 80),(R u72 Z179 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4995,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,(R Z5972 u80 80),Z2207,Z2207⟩,⟨(R u121 Z2938 121),(R Z6945 u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z621,Z4172,Z7757,Z621⟩,⟨(R Z1499 u85 85),(R Z5128 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2392,(R (R Z6222 u10 10) u74 74),Z2392,Z2392⟩,⟨Z3158,Z7058,Z3158,Z3158⟩⟩,⟨⟨(R Z798 u8 8),Z4446,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1592 91),Z5383,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2573,Z6654,Z2573,Z2573⟩,⟨(R u56 Z3281 56),(R (R Z7209 u10 10) u74 74),(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3619,Z7390,(R u65 Z26 65)⟩,⟨Z1101,Z4909,Z1101,Z1101⟩,⟨(R u37 Z1971 37),(R Z5716 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2778 u38 38),Z6855,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3873,Z7530,(R (R Z270 u8 8) u38 38)⟩,⟨(R u27 Z1368 27),Z5022,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u44 Z2242 44),Z6026,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2954 57),(R Z6969 u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z673,Z4248,Z7787,Z673⟩,⟨Z1515,Z5171,Z1515,Z1515⟩,⟨Z2424,(R Z6305 u80 80),Z2424,Z2424⟩,⟨Z3196,(R Z7097 u85 85),Z3196,Z3196⟩⟩,⟨⟨Z904,Z4526,Z904,Z904⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5421 u36 36),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2591,Z6727,Z2591,Z2591⟩,⟨Z3313,(R (R Z7239 u10 10) u74 74),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3666,(R (R Z7419 u80 80) u85 85),(R u65 Z62 65)⟩,⟨Z1141,Z4941,Z1141,Z1141⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5763 u36 36),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨Z2843,(R (R Z6901 u10 10) u74 74),Z2843,Z2843⟩⟩,⟨⟨(R u72 Z336 72),Z4072,(R Z7593 u85 85),(R u72 Z336 72)⟩,⟨(R u91 Z1393 91),Z5061,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R (R Z6101 u10 10) u74 74),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7005,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z4312,Z7840,(R (R Z720 u74 74) u80 80)⟩,⟨Z1534,Z5215,Z1534,Z1534⟩,⟨(R u44 Z2448 44),Z6377,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3232,Z7162,Z3232,Z3232⟩⟩,⟨⟨Z930,(R Z4572 u36 36),Z930,Z930⟩,⟨Z1753,(R Z5454 u36 36),Z1753,Z1753⟩,⟨Z2644,(R (R Z6755 u10 10) u74 74),Z2644,Z2644⟩,⟨Z3372,(R (R Z7261 u10 10) u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3754,(R Z7455 u80 80),(R u65 Z118 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4959,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u44 Z2128 44),Z5816,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u56 (R u24 Z2872 24) 56),Z6923,(R u56 (R u24 Z2872 24) 56),(R u56 (R u24 Z2872 24) 56)⟩⟩,⟨⟨(R u91 Z550 91),Z4126,Z7691,(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z5087,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2359,(R (R (R Z6181 u10 10) u74 74) u85 85),Z2359,Z2359⟩,⟨(R Z3103 u108 108),Z7034,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z770,Z4372,Z770,Z770⟩,⟨Z1552,(R Z5330 u36 36),Z1552,Z1552⟩,⟨(R u121 Z2529 121),Z6534,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,(R (R Z7186 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨(R u91 Z980 91),Z4624,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1813,Z5480,Z1813,Z1813⟩,⟨Z2683,(R (R Z6780 u80 80) u85 85),Z2683,Z2683⟩,⟨Z3469,(R (R Z7290 u10 10) u74 74),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3566,Z7353,(R u1 Z10 1)⟩,⟨Z1044,Z4692,Z1044,Z1044⟩,⟨(R u101 Z1895 101),Z5587,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),Z6833,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z186 72),Z3835,(R Z7490 u85 85),(R u72 Z186 72)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5005,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2220 u108 108),(R Z5978 u85 85),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2942 121),Z6953,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z640,Z4192,Z7761,Z640⟩,⟨Z1503,Z5139,Z1503,Z1503⟩,⟨Z2404,(R (R Z6228 u10 10) u74 74),Z2404,Z2404⟩,⟨Z3179,(R Z7071 u80 80),Z3179,Z3179⟩⟩,⟨⟨(R Z803 u8 8),Z4464,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1606,Z5397,Z1606,Z1606⟩,⟨Z2579,Z6700,Z2579,Z2579⟩,⟨Z3291,(R (R Z7213 u10 10) u74 74),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,(R Z7401 u80 80),(R u65 Z30 65)⟩,⟨Z1105,Z4914,Z1105,Z1105⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5724,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2797,Z6873,Z2797,Z2797⟩⟩,⟨⟨(R u72 Z285 72),Z3879,Z7554,(R u72 Z285 72)⟩,⟨(R u91 Z1380 91),Z5033,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6042 u80 80),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2974 121),Z6986,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z680,Z4264,Z7792,Z680⟩,⟨Z1519,Z5180,Z1519,Z1519⟩,⟨Z2431,(R Z6325 u80 80),Z2431,Z2431⟩,⟨Z3200,(R Z7106 u85 85),Z3200,Z3200⟩⟩,⟨⟨Z911,Z4536,Z911,Z911⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5431,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2600,Z6734,Z2600,Z2600⟩,⟨Z3317,(R (R Z7245 u10 10) u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R Z7434 u80 80),(R u65 Z68 65)⟩,⟨(R (R Z1145 u85 85) u88 88),Z4945,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨Z2086,(R Z5773 u36 36),Z2086,Z2086⟩,⟨Z2852,(R (R Z6906 u10 10) u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4086,(R Z7599 u85 85),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u27 Z1397 27),Z5065,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,(R Z6120 u85 85),Z2329,Z2329⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7022,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z726,Z4326,Z7844,Z726⟩,⟨Z1538,(R Z5269 u36 36),Z1538,Z1538⟩,⟨Z2464,Z6398,Z2464,Z2464⟩,⟨Z3240,Z7169,Z3240,Z3240⟩⟩,⟨⟨Z934,(R Z4584 u36 36),Z934,Z934⟩,⟨(R Z1760 u102 102),Z5462,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2651,(R (R Z6761 u10 10) u74 74),Z2651,Z2651⟩,⟨Z3378,(R (R Z7278 u10 10) u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3775,(R Z7459 u80 80),(R u65 Z129 65)⟩,⟨(R u24 Z1203 24),Z4965,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R Z2142 u10 10),Z5852,(R Z2142 u10 10),(R Z2142 u10 10)⟩,⟨(R u57 Z2915 57),Z6929,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z560,Z4144,Z7719,Z560⟩,⟨Z1446,(R Z5092 u36 36),Z1446,Z1446⟩,⟨Z2367,(R (R Z6196 u10 10) u74 74),Z2367,Z2367⟩,⟨(R u57 Z3112 57),(R (R (R Z7038 u10 10) u74 74) u80 80),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4396,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1560 27),Z5364,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2547,Z6554,Z2547,Z2547⟩,⟨(R u56 Z3269 56),(R (R (R Z7191 u10 10) u74 74) u80 80),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u24 Z1001 24),Z4640,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u104 Z1845 104),Z5491,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2693,(R Z6787 u80 80),Z2693,Z2693⟩,⟨Z3475,(R Z7296 u80 80),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,Z7360,(R u1 Z18 1)⟩,⟨Z1067,Z4722,Z1067,Z1067⟩,⟨(R u101 Z1899 101),(R Z5615 u36 36),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),Z6844,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3854,Z7512,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1330 u10 10),Z5011,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2226 44),Z5994,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2946,Z6958,Z2946,Z2946⟩⟩,⟨⟨Z647,Z4212,Z7766,Z647⟩,⟨Z1507,Z5145,Z1507,Z1507⟩,⟨Z2411,Z6237,Z2411,Z2411⟩,⟨Z3184,(R Z7081 u80 80),Z3184,Z3184⟩⟩,⟨⟨(R u65 Z859 65),(R Z4476 u36 36),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u24 Z1626 24),Z5402,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2583,(R Z6716 u80 80),Z2583,Z2583⟩,⟨Z3297,(R (R (R Z7218 u10 10) u74 74) u85 85),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,(R Z7408 u80 80),(R u65 Z34 65)⟩,⟨(R u24 Z1109 24),Z4922,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1995 101),Z5736,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2804 u102 102),Z6878,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z321 u8 8),Z3883,Z7560,(R Z321 u8 8)⟩,⟨(R u91 Z1384 91),Z5040,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2290 37),Z6064,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2978 121),Z6995,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z687,Z4280,Z7796,Z687⟩,⟨Z1525,Z5197,Z1525,Z1525⟩,⟨Z2435,(R Z6334 u80 80),Z2435,Z2435⟩,⟨Z3204,Z7132,Z3204,Z3204⟩⟩,⟨⟨Z920,Z4548,Z920,Z920⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5436,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2626,Z6744,Z2626,Z2626⟩,⟨Z3339,(R (R Z7251 u10 10) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3743,(R Z7440 u80 80),(R u1 Z89 1)⟩,⟨(R u24 Z1151 24),Z4950,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u121 Z2102 121),(R Z5780 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2856 u120 120),(R (R Z6912 u10 10) u74 74),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R u65 Z443 65),Z4096,(R Z7620 u85 85),(R u65 Z443 65)⟩,⟨(R u27 Z1403 27),Z5072,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,Z6166,Z2348,Z2348⟩,⟨Z3074,Z7026,Z3074,Z3074⟩⟩,⟨⟨Z739,Z4336,Z7851,Z739⟩,⟨Z1542,Z5314,Z1542,Z1542⟩,⟨(R u57 Z2490 57),(R Z6412 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3252,(R (R (R Z7175 u10 10) u74 74) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u27 Z954 27),Z4594,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1786 u36 36),(R Z5467 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2660 56),Z6768,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3385,(R (R Z7282 u10 10) u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3783,(R Z7476 u80 80),(R Z162 u8 8)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z4970,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R Z2165 u74 74) u108 108),Z5954,(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨(R u121 Z2930 121),(R Z6935 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4152 u36 36),Z7736,(R u44 Z585 44)⟩,⟨Z1469,Z5101,Z1469,Z1469⟩,⟨(R Z2376 u102 102),(R (R Z6209 u10 10) u74 74),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z3137 121),(R (R Z7043 u10 10) u74 74),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z781,Z4412,Z781,Z781⟩,⟨(R u27 Z1571 27),Z5371,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2560,Z6562,Z2560,Z2560⟩,⟨(R u56 Z3273 56),(R (R (R Z7197 u10 10) u74 74) u80 80),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u24 Z1008 24),Z4652,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 Z1851 104),Z5508,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2697,(R Z6792 u80 80),Z2697,Z2697⟩,⟨Z3512,(R Z7303 u80 80),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,Z7384,(R u65 Z22 65)⟩,⟨(R u24 Z1097 24),Z4904,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5671 u36 36),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u56 Z2764 56),Z6850,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3862,Z7525,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1355,(R Z5018 u36 36),Z1355,Z1355⟩,⟨(R u44 Z2233 44),Z6012,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2950 57),(R Z6965 u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z668,Z4226,Z7783,Z668⟩,⟨Z1511,(R Z5154 u36 36),Z1511,Z1511⟩,⟨Z2416,(R Z6293 u80 80),Z2416,Z2416⟩,⟨Z3192,Z7086,Z3192,Z3192⟩⟩,⟨⟨Z894,(R Z4514 u36 36),Z894,Z894⟩,⟨(R (R Z1653 u80 80) u88 88),Z5415,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨Z2587,Z6721,Z2587,Z2587⟩,⟨Z3306,(R (R (R Z7224 u10 10) u74 74) u85 85),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R (R Z7413 u80 80) u85 85),(R u1 Z39 1)⟩,⟨Z1114,Z4928,Z1114,Z1114⟩,⟨(R u101 Z1999 101),Z5752,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u56 Z2813 56),Z6882,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R u72 Z331 72),Z4054,(R Z7582 u85 85),(R u72 Z331 72)⟩,⟨(R u91 Z1389 91),Z5048,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),Z6094,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2982 121),Z6999,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z707,Z4292,Z7836,Z707⟩,⟨Z1530,Z5209,Z1530,Z1530⟩,⟨(R u44 Z2441 44),(R Z6349 u85 85),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3208,Z7136,Z3208,Z3208⟩⟩,⟨⟨Z925,(R Z4560 u36 36),Z925,Z925⟩,⟨(R (R Z1734 u36 36) u38 38),Z5445,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2636,(R (R Z6750 u10 10) u74 74),Z2636,Z2636⟩,⟨Z3353,(R (R Z7255 u10 10) u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3749,(R Z7449 u80 80),(R u1 Z103 1)⟩,⟨Z1193,Z4955,Z1193,Z1193⟩,⟨Z2117,(R Z5788 u36 36),Z2117,Z2117⟩,⟨(R u56 (R u24 Z2863 24) 56),(R (R Z6916 u10 10) u74 74),(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u91 Z541 91),Z4110,(R Z7625 u85 85),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),(R Z5078 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),(R (R (R Z6175 u10 10) u74 74) u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3099 u108 108),Z7030,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z761,Z4352,Z761,Z761⟩,⟨Z1546,Z5320,Z1546,Z1546⟩,⟨(R u121 Z2516 121),Z6494,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,(R (R Z7182 u10 10) u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z971 91),Z4604,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1799,Z5473,Z1799,Z1799⟩,⟨Z2676,Z6775,Z2676,Z2676⟩,⟨Z3443,(R (R Z7286 u10 10) u74 74),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3792,(R Z7480 u80 80),(R (R Z167 u8 8) u36 36)⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z4981 u36 36),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R (R Z2169 u74 74) u108 108),Z5965,(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨(R u121 Z2934 121),(R Z6941 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z4162,Z7740,(R (R Z615 u74 74) u108 108)⟩,⟨(R Z1494 u85 85),Z5116,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2381 u102 102),(R (R Z6217 u10 10) u74 74),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z3144 121),(R (R Z7049 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z789,Z4428,Z789,Z789⟩,⟨(R u91 Z1585 91),(R Z5377 u36 36),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2567,Z6579,Z2567,Z2567⟩,⟨Z3277,(R (R (R Z7201 u10 10) u74 74) u80 80),Z3277,Z3277⟩⟩,⟨⟨Z1031,Z4668,Z1031,Z1031⟩,⟨Z1860,(R Z5542 u36 36),Z1860,Z1860⟩,⟨(R u37 Z2703 37),Z6801,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3524,Z7315,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3550,Z7349,(R u1 Z6 1)⟩,⟨Z1039,Z4686,Z1039,Z1039⟩,⟨(R u37 Z1885 37),Z5570,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2716 37),(R Z6814 u85 85),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u72 Z180 72),Z3829,(R Z7486 u80 80),(R u72 Z180 72)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4999,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2214,Z5973,Z2214,Z2214⟩,⟨(R u121 Z2939 121),(R Z6946 u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z624,Z4178,Z7758,Z624⟩,⟨Z1500,Z5131,Z1500,Z1500⟩,⟨Z2398,(R (R Z6223 u10 10) u74 74),Z2398,Z2398⟩,⟨Z3172,Z7067,Z3172,Z3172⟩⟩,⟨⟨(R Z799 u8 8),Z4448,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1596 91),Z5387,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2574,Z6658,Z2574,Z2574⟩,⟨(R u56 Z3282 56),(R (R Z7210 u10 10) u74 74),(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3620,Z7394,(R u65 Z27 65)⟩,⟨Z1102,Z4910,Z1102,Z1102⟩,⟨(R u37 Z1972 37),Z5718,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2784,Z6869,Z2784,Z2784⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3874,Z7533,(R (R Z271 u8 8) u38 38)⟩,⟨(R u27 Z1377 27),Z5023,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6028,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2955 57),(R Z6970 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z674,Z4252,Z7788,Z674⟩,⟨Z1516,Z5175,Z1516,Z1516⟩,⟨Z2427,(R Z6308 u80 80),Z2427,Z2427⟩,⟨Z3197,(R Z7098 u85 85),Z3197,Z3197⟩⟩,⟨⟨Z906,Z4528,Z906,Z906⟩,⟨(R (R Z1658 u80 80) u88 88),Z5423,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨Z2592,Z6729,Z2592,Z2592⟩,⟨(R Z3314 u120 120),(R (R Z7242 u10 10) u74 74),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R (R Z7420 u80 80) u85 85),(R u65 Z64 65)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z4942 u36 36),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R u104 (R Z2058 u102 102) 104) u120 120),(R Z5765 u36 36),(R (R u104 (R Z2058 u102 102) 104) u120 120),(R (R u104 (R Z2058 u102 102) 104) u120 120)⟩,⟨Z2845,(R (R (R Z6902 u10 10) u74 74) u80 80),Z2845,Z2845⟩⟩,⟨⟨Z352,Z4078,(R Z7594 u85 85),Z352⟩,⟨Z1394,Z5062,Z1394,Z1394⟩,⟨(R u101 Z2320 101),(R (R Z6102 u10 10) u74 74),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7006,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z721 u80 80),Z4316,Z7841,(R Z721 u80 80)⟩,⟨Z1535,Z5221,Z1535,Z1535⟩,⟨Z2451,Z6381,Z2451,Z2451⟩,⟨Z3233,Z7163,Z3233,Z3233⟩⟩,⟨⟨Z931,(R Z4578 u36 36),Z931,Z931⟩,⟨Z1754,Z5456,Z1754,Z1754⟩,⟨Z2646,(R (R Z6758 u10 10) u74 74),Z2646,Z2646⟩,⟨Z3373,(R (R Z7262 u10 10) u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3756,(R Z7456 u80 80),(R u65 Z125 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4960,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u44 Z2129 44),Z5820,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 (R u24 Z2874 24) 56),Z6926,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨(R u91 Z554 91),Z4128,Z7693,(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),Z5089,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2361,(R (R (R Z6184 u10 10) u74 74) u85 85),Z2361,Z2361⟩,⟨Z3105,Z7035,Z3105,Z3105⟩⟩,⟨⟨(R Z771 u80 80),Z4380,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u27 Z1554 27),Z5333,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2532 121),Z6536,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨(R u56 Z3266 56),(R (R Z7187 u10 10) u74 74),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u91 Z982 91),Z4626,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1814,Z5481,Z1814,Z1814⟩,⟨Z2687,(R Z6782 u80 80),Z2687,Z2687⟩,⟨Z3470,(R (R Z7291 u10 10) u74 74),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,Z7356,(R u1 Z15 1)⟩,⟨Z1063,Z4700,Z1063,Z1063⟩,⟨(R u101 Z1896 101),(R Z5588 u36 36),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),Z6835,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z187,Z3837,(R Z7491 u85 85),Z187⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5006,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2221 u108 108),Z5985,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2943 121),Z6954,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z642,Z4198,Z7763,Z642⟩,⟨Z1504,Z5140,Z1504,Z1504⟩,⟨Z2405,(R (R Z6229 u10 10) u74 74),Z2405,Z2405⟩,⟨Z3180,(R Z7072 u80 80),Z3180,Z3180⟩⟩,⟨⟨Z830,Z4468,Z830,Z830⟩,⟨(R u24 Z1620 24),Z5398,(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨Z2580,Z6712,Z2580,Z2580⟩,⟨Z3293,(R (R Z7214 u10 10) u74 74),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R Z7402 u80 80),(R u65 Z31 65)⟩,⟨(R u24 Z1106 24),Z4915,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5727,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R (R Z2800 u102 102) u120 120),Z6874,(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z287 72),Z3880,Z7555,(R u72 Z287 72)⟩,⟨(R u91 Z1381 91),Z5036,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2276,(R Z6044 u80 80),Z2276,Z2276⟩,⟨(R u121 Z2975 121),Z6988,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z681,Z4268,Z7793,Z681⟩,⟨Z1521,Z5190,Z1521,Z1521⟩,⟨Z2432,(R Z6326 u80 80),Z2432,Z2432⟩,⟨Z3201,Z7118,Z3201,Z3201⟩⟩,⟨⟨Z913,Z4542,Z913,Z913⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5432,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2616,(R Z6735 u85 85),Z2616,Z2616⟩,⟨Z3321,(R (R Z7246 u10 10) u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3727,(R Z7435 u80 80),(R u65 Z71 65)⟩,⟨(R Z1146 u85 85),Z4946,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u121 Z2093 121),(R Z5774 u36 36),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R Z2853 u120 120),(R (R Z6907 u10 10) u74 74),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4088,(R Z7602 u85 85),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R u27 Z1398 27),Z5066,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2341,Z6130,Z2341,Z2341⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7023,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z728,Z4328,Z7848,Z728⟩,⟨Z1539,(R Z5276 u36 36),Z1539,Z1539⟩,⟨(R u104 Z2469 104),Z6400,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3245,Z7171,Z3245,Z3245⟩⟩,⟨⟨Z935,(R Z4586 u36 36),Z935,Z935⟩,⟨(R Z1761 u102 102),Z5463,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u56 Z2652 56),(R (R Z6762 u10 10) u74 74),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3380,(R (R Z7279 u10 10) u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3776,(R Z7460 u80 80),(R u65 Z130 65)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z4966,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2148,Z5854,Z2148,Z2148⟩,⟨(R u57 Z2916 57),Z6931,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z565,Z4146,Z7721,Z565⟩,⟨Z1447,Z5096,Z1447,Z1447⟩,⟨Z2368,(R (R Z6197 u10 10) u74 74),Z2368,Z2368⟩,⟨(R u57 Z3118 57),(R (R Z7039 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4398,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1565 27),Z5365,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2553,Z6556,Z2553,Z2553⟩,⟨Z3270,(R (R (R Z7192 u10 10) u74 74) u80 80),Z3270,Z3270⟩⟩,⟨⟨(R u24 Z1002 24),Z4644,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1847,Z5493,Z1847,Z1847⟩,⟨(R Z2694 u120 120),(R Z6788 u80 80),(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3489,(R Z7297 u80 80),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3579,Z7361,(R u65 Z19 65)⟩,⟨Z1068,Z4724,Z1068,Z1068⟩,⟨(R u101 Z1901 101),(R Z5616 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),Z6845,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3858,Z7513,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1331 u10 10),(R Z5012 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u44 Z2227 44),Z6005,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2947 57),(R Z6960 u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z660,(R Z4214 u36 36),Z7767,Z660⟩,⟨Z1508,Z5146,Z1508,Z1508⟩,⟨Z2412,(R Z6241 u85 85),Z2412,Z2412⟩,⟨Z3186,(R Z7082 u85 85),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z866 65),Z4490,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1629,Z5403,Z1629,Z1629⟩,⟨Z2584,Z6717,Z2584,Z2584⟩,⟨Z3300,(R (R (R Z7221 u10 10) u74 74) u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7409 u80 80),Z35⟩,⟨(R u24 Z1110 24),Z4923,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1996 101),Z5737,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2805 u102 102) u120 120),Z6879,(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R Z322 u8 8),Z3884,Z7564,(R Z322 u8 8)⟩,⟨(R u91 Z1385 91),Z5041,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u37 Z2291 37),Z6066,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2979 121),Z6996,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z691,Z4284,Z7833,Z691⟩,⟨Z1527,(R Z5198 u36 36),Z1527,Z1527⟩,⟨(R u44 Z2436 44),(R Z6340 u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3205,Z7133,Z3205,Z3205⟩⟩,⟨⟨Z921,Z4552,Z921,Z921⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5440,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2627,Z6747,Z2627,Z2627⟩,⟨Z3341,(R (R Z7252 u10 10) u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,(R Z7444 u80 80),(R u1 Z91 1)⟩,⟨(R u24 Z1152 24),Z4952,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u121 Z2106 121),(R Z5782 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2857 u120 120),(R (R Z6913 u10 10) u74 74),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4098,(R Z7621 u85 85),(R u65 Z450 65)⟩,⟨(R u27 Z1404 27),Z5073,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2350 u38 38),Z6168,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3089,Z7027,Z3089,Z3089⟩⟩,⟨⟨Z745,Z4344,Z745,Z745⟩,⟨Z1543,Z5316,Z1543,Z1543⟩,⟨(R u57 Z2493 57),(R Z6425 u85 85),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3257,(R (R Z7177 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨(R u91 Z964 91),Z4596,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1787 u36 36),(R Z5470 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2662,Z6770,Z2662,Z2662⟩,⟨Z3386,(R (R Z7283 u10 10) u74 74),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3784,(R Z7477 u80 80),(R (R Z163 u8 8) u36 36)⟩,⟨(R u24 Z1212 24),Z4972,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z5961 u10 10) u74 74),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨(R u121 Z2931 121),(R Z6936 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4154,Z7737,(R (R Z612 u74 74) u80 80)⟩,⟨Z1470,Z5104,Z1470,Z1470⟩,⟨(R Z2377 u102 102),(R (R Z6210 u10 10) u74 74),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z3138 121),(R (R Z7044 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z783,Z4416,Z783,Z783⟩,⟨(R u27 Z1572 27),Z5372,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2562,Z6564,Z2562,Z2562⟩,⟨Z3274,(R (R (R Z7198 u10 10) u74 74) u80 80),Z3274,Z3274⟩⟩,⟨⟨Z1013,Z4656,Z1013,Z1013⟩,⟨Z1854,(R Z5532 u36 36),Z1854,Z1854⟩,⟨(R Z2698 u120 120),(R Z6793 u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3517,(R Z7304 u80 80),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3603,Z7385,(R u65 Z23 65)⟩,⟨(R u24 Z1098 24),Z4905,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1958,(R Z5710 u36 36),Z1958,Z1958⟩,⟨(R u56 Z2766 56),Z6851,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3864,Z7526,(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1356 u74 74),(R Z5019 u36 36),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u44 Z2235 44),Z6014,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2951 57),(R Z6966 u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z669,Z4228,Z7784,Z669⟩,⟨Z1512,(R Z5155 u36 36),Z1512,Z1512⟩,⟨Z2418,(R Z6294 u80 80),Z2418,Z2418⟩,⟨Z3193,Z7089,Z3193,Z3193⟩⟩,⟨⟨Z896,(R Z4516 u36 36),Z896,Z896⟩,⟨(R Z1654 u88 88),Z5416,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2588,Z6722,Z2588,Z2588⟩,⟨Z3309,(R (R (R Z7225 u10 10) u74 74) u85 85),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3661,(R (R Z7414 u80 80) u85 85),(R u1 Z41 1)⟩,⟨Z1138,Z4930,Z1138,Z1138⟩,⟨(R u101 Z2000 101),(R Z5754 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u56 Z2815 56),Z6883,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R u72 Z332 72),Z4056,(R Z7585 u85 85),(R u72 Z332 72)⟩,⟨(R u91 Z1390 91),Z5054,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),Z6096,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z2998,Z7000,Z2998,Z2998⟩⟩,⟨⟨Z717,Z4296,Z7837,Z717⟩,⟨Z1531,(R Z5212 u36 36),Z1531,Z1531⟩,⟨(R u44 Z2442 44),Z6358,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3209,Z7141,Z3209,Z3209⟩⟩,⟨⟨Z926,(R Z4564 u36 36),Z926,Z926⟩,⟨(R (R Z1735 u36 36) u38 38),Z5447,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2639,(R (R (R Z6751 u10 10) u74 74) u85 85),Z2639,Z2639⟩,⟨Z3355,(R (R Z7256 u10 10) u74 74),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3750,(R Z7450 u80 80),(R u1 Z104 1)⟩,⟨Z1194,(R Z4956 u36 36),Z1194,Z1194⟩,⟨(R u44 Z2118 44),Z5789,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u56 (R u24 Z2866 24) 56),(R Z6917 u80 80),(R u56 (R u24 Z2866 24) 56),(R u56 (R u24 Z2866 24) 56)⟩⟩,⟨⟨(R u91 Z544 91),Z4112,(R Z7627 u85 85),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z5079,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2355 u38 38),(R (R Z6177 u10 10) u74 74),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3100,Z7031,Z3100,Z3100⟩⟩,⟨⟨Z764,Z4360,Z764,Z764⟩,⟨Z1547,Z5324,Z1547,Z1547⟩,⟨(R u121 Z2519 121),Z6509,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3262,(R (R Z7183 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨(R u91 Z973 91),Z4610,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1800,Z5474,Z1800,Z1800⟩,⟨Z2677,Z6777,Z2677,Z2677⟩,⟨Z3446,(R (R Z7287 u10 10) u74 74),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3811,(R Z7482 u80 80),(R u72 Z172 72)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4985,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨Z2170,Z5966,Z2170,Z2170⟩,⟨(R u121 Z2935 121),(R Z6942 u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4164,Z7754,(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1495 u85 85),(R Z5117 u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2382,(R (R Z6218 u10 10) u74 74),Z2382,Z2382⟩,⟨(R u121 Z3149 121),(R (R Z7050 u10 10) u74 74),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z790,(R Z4430 u36 36),Z790,Z790⟩,⟨(R u91 Z1586 91),(R Z5379 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2568,Z6580,Z2568,Z2568⟩,⟨(R u56 Z3278 56),(R (R Z7204 u10 10) u74 74),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z1035,Z4672,Z1035,Z1035⟩,⟨(R u104 Z1863 104),(R Z5544 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u37 Z2706 37),Z6804,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3525,Z7317,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,Z7351,(R u1 Z8 1)⟩,⟨(R Z1040 u88 88),Z4688,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5571,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2719 37),(R Z6816 u85 85),(R u37 Z2719 37),(R u37 Z2719 37)⟩⟩,⟨⟨(R u72 Z184 72),Z3830,(R Z7487 u80 80),(R u72 Z184 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5002 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2217 u108 108),Z5974,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2940 121),Z6949,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z631,Z4180,Z7759,Z631⟩,⟨Z1501,Z5136,Z1501,Z1501⟩,⟨Z2401,(R (R Z6225 u10 10) u74 74),Z2401,Z2401⟩,⟨Z3174,(R Z7068 u80 80),Z3174,Z3174⟩⟩,⟨⟨(R Z801 u8 8),Z4452,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1597 91),Z5390,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2577,Z6662,Z2577,Z2577⟩,⟨Z3283,(R (R Z7211 u10 10) u74 74),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7397,(R u65 Z28 65)⟩,⟨Z1103,(R Z4911 u36 36),Z1103,Z1103⟩,⟨(R u37 Z1973 37),Z5720,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2786,Z6870,Z2786,Z2786⟩⟩,⟨⟨(R Z272 u38 38),Z3875,Z7538,(R Z272 u38 38)⟩,⟨(R u91 Z1378 91),Z5026,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R Z6034 u10 10) u74 74),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 Z2956 57),Z6982,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z675,Z4256,Z7790,Z675⟩,⟨Z1517,Z5176,Z1517,Z1517⟩,⟨Z2429,(R Z6310 u80 80),Z2429,Z2429⟩,⟨Z3198,(R Z7101 u85 85),Z3198,Z3198⟩⟩,⟨⟨Z908,Z4530,Z908,Z908⟩,⟨Z1659,Z5424,Z1659,Z1659⟩,⟨Z2593,Z6730,Z2593,Z2593⟩,⟨(R Z3315 u120 120),(R (R Z7243 u10 10) u74 74),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,(R (R Z7421 u80 80) u85 85),(R u65 Z65 65)⟩,⟨(R (R Z1143 u85 85) u88 88),Z4943,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨Z2064,(R Z5767 u36 36),Z2064,Z2064⟩,⟨Z2847,(R (R Z6903 u10 10) u74 74),Z2847,Z2847⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4080,(R Z7595 u85 85),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u27 Z1395 27),(R Z5063 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),(R (R Z6104 u10 10) u74 74),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7007,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4320,Z7842,(R (R Z723 u74 74) u80 80)⟩,⟨Z1536,Z5261,Z1536,Z1536⟩,⟨(R u44 Z2454 44),Z6390,(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3234,Z7166,Z3234,Z3234⟩⟩,⟨⟨Z932,(R Z4580 u36 36),Z932,Z932⟩,⟨Z1758,Z5457,Z1758,Z1758⟩,⟨Z2647,(R (R Z6759 u10 10) u74 74),Z2647,Z2647⟩,⟨Z3375,(R (R Z7263 u10 10) u74 74),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3757,(R Z7457 u80 80),(R u65 Z126 65)⟩,⟨(R Z1199 u88 88),Z4963,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 Z2131 44),Z5850,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u56 (R u24 Z2877 24) 56),Z6927,(R u56 (R u24 Z2877 24) 56),(R u56 (R u24 Z2877 24) 56)⟩⟩,⟨⟨(R u91 Z557 91),Z4136,Z7695,(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),Z5090,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2362,(R (R Z6190 u10 10) u74 74),Z2362,Z2362⟩,⟨(R u57 Z3106 57),Z7036,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4384 u36 36),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u27 Z1558 27),(R Z5353 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2537,Z6550,Z2537,Z2537⟩,⟨Z3267,(R (R (R Z7188 u10 10) u74 74) u80 80),Z3267,Z3267⟩⟩,⟨⟨Z985,Z4628,Z985,Z985⟩,⟨Z1815,Z5485,Z1815,Z1815⟩,⟨Z2688,(R Z6783 u80 80),Z2688,Z2688⟩,⟨Z3471,(R (R Z7292 u10 10) u74 74),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3569,Z7357,(R u1 Z16 1)⟩,⟨Z1065,Z4704,Z1065,Z1065⟩,⟨(R u101 Z1897 101),Z5596,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),Z6837,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z191,Z3839,(R Z7495 u85 85),Z191⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5009,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2222,Z5990,Z2222,Z2222⟩,⟨(R u121 Z2944 121),Z6956,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z643,Z4200,Z7764,Z643⟩,⟨Z1505,Z5141,Z1505,Z1505⟩,⟨Z2406,(R (R Z6230 u10 10) u74 74),Z2406,Z2406⟩,⟨Z3181,(R Z7073 u80 80),Z3181,Z3181⟩⟩,⟨⟨(R u1 Z836 1),Z4472,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u24 Z1621 24),Z5400,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2581,(R (R Z6714 u10 10) u74 74),Z2581,Z2581⟩,⟨Z3294,(R (R (R Z7216 u10 10) u74 74) u85 85),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7405 u80 80),(R u65 Z32 65)⟩,⟨(R u24 Z1107 24),Z4918,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5733,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R (R Z2802 u102 102) u120 120),Z6876,(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R Z298 u102 102),Z3881,Z7558,(R Z298 u102 102)⟩,⟨(R u91 Z1382 91),Z5037,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2278 37),Z6046,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2976 121),Z6990,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z685,Z4272,Z7794,Z685⟩,⟨Z1522,Z5191,Z1522,Z1522⟩,⟨Z2433,(R Z6330 u80 80),Z2433,Z2433⟩,⟨Z3202,Z7124,Z3202,Z3202⟩⟩,⟨⟨Z914,Z4544,Z914,Z914⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5433 u36 36),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2621,Z6738,Z2621,Z2621⟩,⟨Z3322,(R (R Z7247 u10 10) u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3729,(R Z7438 u80 80),(R Z87 u74 74)⟩,⟨(R Z1147 u88 88),Z4947,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2096 121),(R Z5776 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2854 u120 120),(R (R Z6908 u10 10) u74 74),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z406,Z4092,(R Z7604 u85 85),Z406⟩,⟨(R u27 Z1401 27),Z5070,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,Z6154,Z2342,Z2342⟩,⟨Z3052,Z7024,Z3052,Z3052⟩⟩,⟨⟨Z732,(R Z4330 u36 36),Z7849,Z732⟩,⟨Z1540,Z5295,Z1540,Z1540⟩,⟨(R u104 Z2475 104),(R Z6405 u85 85),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3246,(R (R (R Z7173 u10 10) u74 74) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u27 Z941 27),(R Z4588 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1763 u102 102),(R Z5465 u36 36),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2654 56),(R (R Z6763 u10 10) u74 74),(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3382,(R (R Z7280 u10 10) u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z139,Z3778,(R Z7474 u80 80),Z139⟩,⟨(R u24 Z1206 24),Z4968,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2160,Z5872,Z2160,Z2160⟩,⟨(R u57 Z2924 57),(R Z6932 u80 80),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4148,Z7728,(R u44 Z574 44)⟩,⟨Z1449,Z5099,Z1449,Z1449⟩,⟨Z2371,(R (R Z6198 u10 10) u74 74),Z2371,Z2371⟩,⟨(R u121 Z3132 121),(R (R (R Z7040 u10 10) u74 74) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z778,Z4400,Z778,Z778⟩,⟨(R u27 Z1566 27),Z5366,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2557,Z6558,Z2557,Z2557⟩,⟨Z3271,(R (R (R Z7193 u10 10) u74 74) u80 80),Z3271,Z3271⟩⟩,⟨⟨Z1005,Z4648,Z1005,Z1005⟩,⟨Z1848,Z5506,Z1848,Z1848⟩,⟨(R Z2695 u120 120),(R Z6789 u80 80),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3491,(R Z7301 u80 80),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,Z7369,(R u65 Z20 65)⟩,⟨Z1095,Z4728,Z1095,Z1095⟩,⟨(R u101 Z1902 101),Z5661,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,Z6846,Z2753,Z2753⟩⟩,⟨⟨(R u37 (R u1 Z213 1) 37),Z3859,Z7516,(R u37 (R u1 Z213 1) 37)⟩,⟨Z1344,(R Z5013 u36 36),Z1344,Z1344⟩,⟨(R u44 Z2229 44),Z6009,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2948 57),(R Z6961 u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z665,(R Z4216 u36 36),Z7768,Z665⟩,⟨Z1509,Z5147,Z1509,Z1509⟩,⟨Z2414,Z6249,Z2414,Z2414⟩,⟨Z3187,Z7084,Z3187,Z3187⟩⟩,⟨⟨(R Z878 u85 85),Z4496,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1636,Z5405,Z1636,Z1636⟩,⟨Z2585,(R Z6718 u85 85),Z2585,Z2585⟩,⟨Z3302,(R (R (R Z7222 u10 10) u74 74) u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R Z7410 u80 80),(R u1 Z36 1)⟩,⟨(R u24 Z1111 24),Z4926,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1997 101),Z5750,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2806,Z6880,Z2806,Z2806⟩⟩,⟨⟨(R Z323 u8 8),Z3914,Z7566,(R Z323 u8 8)⟩,⟨(R u91 Z1387 91),Z5042,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),Z6082,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2980 121),Z6997,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z705,Z4288,Z7834,Z705⟩,⟨Z1528,Z5201,Z1528,Z1528⟩,⟨Z2438,(R Z6346 u80 80),Z2438,Z2438⟩,⟨Z3206,Z7134,Z3206,Z3206⟩⟩,⟨⟨Z922,(R Z4556 u36 36),Z922,Z922⟩,⟨Z1712,Z5441,Z1712,Z1712⟩,⟨Z2630,(R (R Z6748 u10 10) u74 74),Z2630,Z2630⟩,⟨Z3351,(R (R Z7253 u10 10) u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R Z7447 u80 80),(R u1 Z92 1)⟩,⟨(R u24 Z1158 24),Z4953,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u121 Z2109 121),(R Z5786 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2858,(R (R Z6914 u10 10) u74 74),Z2858,Z2858⟩⟩,⟨⟨(R Z455 u74 74),Z4100,(R Z7622 u85 85),(R Z455 u74 74)⟩,⟨(R u91 Z1421 91),Z5074,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),(R (R (R Z6173 u10 10) u74 74) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3093,Z7028,Z3093,Z3093⟩⟩,⟨⟨Z747,Z4346,Z747,Z747⟩,⟨Z1544,(R Z5317 u36 36),Z1544,Z1544⟩,⟨(R u57 Z2499 57),(R Z6444 u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3258,(R (R Z7178 u10 10) u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u91 Z967 91),Z4598,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1788 u36 36),(R Z5471 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2665 56),Z6773,(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3390,(R (R Z7284 u10 10) u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3786,(R Z7478 u80 80),(R (R Z164 u8 8) u36 36)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z4977,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R Z2167 u74 74) u108 108),(R (R Z5962 u10 10) u74 74),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨(R u121 Z2932 121),(R Z6937 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4156,Z7738,(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1476,(R Z5105 u36 36),Z1476,Z1476⟩,⟨(R Z2379 u102 102),(R (R Z6212 u10 10) u74 74),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z3142 121),(R (R Z7047 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z784,Z4420,Z784,Z784⟩,⟨(R u91 Z1580 91),(R Z5375 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2563,Z6566,Z2563,Z2563⟩,⟨(R u56 Z3275 56),(R (R (R Z7199 u10 10) u74 74) u80 80),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z1019,Z4662,Z1019,Z1019⟩,⟨(R u104 Z1856 104),Z5533,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2699 u120 120),Z6795,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3519,(R Z7306 u80 80),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7387,(R u65 Z24 65)⟩,⟨(R u24 Z1099 24),Z4906,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u37 Z1969 37),(R Z5714 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2768 56),Z6852,(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z247,Z3866,Z7528,Z247⟩,⟨(R Z1357 u74 74),(R Z5020 u36 36),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R u44 Z2236 44),Z6016,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2952 57),(R Z6967 u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z670,Z4230,Z7785,Z670⟩,⟨Z1513,(R Z5156 u36 36),Z1513,Z1513⟩,⟨Z2420,(R (R Z6297 u80 80) u85 85),Z2420,Z2420⟩,⟨Z3194,Z7090,Z3194,Z3194⟩⟩,⟨⟨Z898,Z4520,Z898,Z898⟩,⟨(R Z1655 u80 80),Z5417,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2589,Z6725,Z2589,Z2589⟩,⟨(R Z3311 u120 120),(R (R (R Z7226 u10 10) u74 74) u85 85),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R (R Z7417 u80 80) u85 85),(R u1 Z42 1)⟩,⟨Z1139,Z4937,Z1139,Z1139⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z5760 u36 36),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2824,(R (R Z6884 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨(R u72 Z334 72),Z4064,(R Z7586 u85 85),(R u72 Z334 72)⟩,⟨(R u91 Z1391 91),Z5057,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),Z6098,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7003,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4304,Z7838,(R (R Z718 u74 74) u80 80)⟩,⟨Z1532,Z5213,Z1532,Z1532⟩,⟨Z2445,Z6362,Z2445,Z2445⟩,⟨Z3210,Z7144,Z3210,Z3210⟩⟩,⟨⟨Z927,(R Z4566 u36 36),Z927,Z927⟩,⟨(R Z1737 u38 38),Z5451,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2641,(R (R Z6753 u10 10) u74 74),Z2641,Z2641⟩,⟨Z3357,(R (R Z7259 u10 10) u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3752,(R Z7451 u80 80),(R u65 Z115 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4957,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2119 44),Z5793,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u56 (R u24 Z2868 24) 56),Z6921,(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨(R u91 Z546 91),Z4116,(R Z7628 u85 85),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z5082,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2356,(R (R Z6178 u10 10) u74 74),Z2356,Z2356⟩,⟨(R Z3101 u108 108),Z7032,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z765,Z4364,Z765,Z765⟩,⟨Z1548,Z5325,Z1548,Z1548⟩,⟨(R u121 Z2523 121),Z6510,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,(R (R Z7184 u10 10) u74 74),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z977 91),Z4612,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1811,Z5475,Z1811,Z1811⟩,⟨Z2681,Z6778,Z2681,Z2681⟩,⟨Z3460,(R (R Z7288 u10 10) u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3816,(R Z7483 u80 80),(R u72 Z173 72)⟩,⟨Z1254,Z4991,Z1254,Z1254⟩,⟨(R u44 Z2175 44),(R Z5969 u80 80),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2936 121),(R Z6943 u80 80),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4166,Z7755,(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1496,Z5125,Z1496,Z1496⟩,⟨Z2388,(R (R Z6220 u10 10) u74 74),Z2388,Z2388⟩,⟨(R u121 Z3150 121),(R (R Z7051 u10 10) u74 74),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z793,(R Z4432 u36 36),Z793,Z793⟩,⟨(R u91 Z1590 91),(R Z5381 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2570,Z6598,Z2570,Z2570⟩,⟨(R u56 Z3279 56),(R (R Z7205 u10 10) u74 74),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨(R Z1036 u88 88),Z4676,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1868 u108 108),(R Z5550 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u37 Z2708 37),Z6805,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3545,(R Z7331 u85 85),Z3545,Z3545⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37235 ok37235)
