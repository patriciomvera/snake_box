import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s37704 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3490145) (lf 155655) (lf 155655)) (node (lf 12685025453) (lf 1008916277358231624) (lf 12685025453) (lf 12685025453)) (node (lf 1646665) (lf 129749620252704) (lf 1646665) (lf 1646665)) (node (lf 16174882985) (lf 999883785980477466) (lf 16174882985) (lf 16174882985))) (node (node (lf 96217938911367) (lf 1116999920173121560) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466419) (lf 9371846795140289593372) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 135802974634054) (lf 1745107) (lf 1745107)) (node (lf 8855513644349823500462) (lf 891809488611885104) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 261225272941174802) (lf 131954482987054) (lf 261225272941174802) (lf 261225272941174802)) (node (lf 11585104751532957909018) (lf 9371954898024021098554) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16846135515) (lf 6936768480020026228744) (lf 16846135515) (lf 16846135515)) (node (lf 16712114361) (lf 8707854103567829532742) (lf 16712114361) (lf 16712114361))) (node (node (lf 432363708182921240) (lf 1135030264486920288) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 8523341883) (lf 135798813884424) (lf 8523341883) (lf 8523341883)) (node (lf 53332690051105) (lf 8707655914397899292686) (lf 53332690051105) (lf 53332690051105)) (lf 70926889590849))) (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 16040468655) (lf 1117015862554853472) (lf 16040468655) (lf 16040468655)) (node (lf 13490495625) (lf 96762392371248) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 96765613572128) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237139) (lf 1135014318951071772) (lf 1237139) (lf 1237139)) (node (lf 466995) (lf 9371720695450234617886) (lf 466995) (lf 466995)) (node (lf 12618104422856248672278) (lf 12013535312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023669) (lf 8781650074967428808752) (lf 2023669) (lf 2023669))) (node (node (lf 51129505521691) (lf 900827140340645946) (lf 51129505521691) (lf 51129505521691)) (node (lf 33539064504349) (lf 9371981927318366765128) (lf 33539064504349) (lf 33539064504349)) (node (lf 558499136593936412) (lf 8117450172732132589576) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 16846250171) (lf 129750962896976) (lf 16846250171) (lf 16846250171))) (node (node (lf 54979071410210) (lf 1144052856904466556) (lf 54979071410210) (lf 54979071410210)) (node (lf 35738221944865) (lf 990869989521514510) (lf 35738221944865) (lf 35738221944865)) (node (lf 8634112179769926238370) (lf 8117459183229922230286) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490073))) (node (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622125) (lf 7895918118056491204636) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832738501) (lf 990895278289027123) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639725) (lf 990900775847247904) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087250788484) (lf 878300894658461736) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1564823) (lf 1080966176693501996) (lf 1564823) (lf 1564823)) (node (lf 16711950551) (lf 135804585246814) (lf 16711950551) (lf 16711950551)) (node (lf 8121131093) (lf 103362683600956) (lf 8121131093) (lf 8121131093))) (node (node (lf 18144022454287) (lf 131954483134528) (lf 18144022454287) (lf 18144022454287)) (node (lf 4575080794194715181084) (lf 135799215906830) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 9298167940976811344028) (lf 8191345235418162102280) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 139105067180221)) (node (node (lf 1384489) (lf 1008893187614048286) (lf 1384489) (lf 1384489)) (node (lf 1597507) (lf 84667764465690) (lf 1597507) (lf 1597507)) (node (lf 1099008066820260036) (lf 999877191192526862) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3506485))) (node (node (node (lf 110512261177481) (lf 125357412974692) (lf 110512261177481) (lf 110512261177481)) (node (lf 106114751766697) (lf 9150359765465805717532) (lf 106114751766697) (lf 106114751766697)) (node (lf 5839167571) (lf 107760730431556) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 122054381387808) (lf 1957999) (lf 1957999))) (node (node (lf 31338296188937) (lf 900827139401121836) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526453) (lf 1117024660526923820) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867253227672) (lf 693629114774667272) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16443547829) (lf 107760730112068) (lf 16443547829) (lf 16443547829))) (node (node (lf 122608365592719) (lf 1035944475614822484) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472861) (lf 891811141637423112) (lf 139101174472861) (lf 139101174472861)) (node (lf 140202833862875) (lf 8781343811501069385742) (lf 140202833862875) (lf 140202833862875)) (lf 115457138711704186634616894)) (node (node (lf 102266259734690) (lf 1116987275252531244) (lf 102266259734690) (lf 102266259734690)) (node (lf 7822338331541218279556) (lf 107760126033952) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16711999717) (lf 8117360110635189665818) (lf 16711999717) (lf 16711999717)) (lf 3547567)))) (node (node (node (node (lf 548883) (lf 3457381) (lf 548883) (lf 548883)) (node (lf 129754989985965) (lf 1144024266179592264) (lf 129754989985965) (lf 129754989985965)) (node (lf 44535120437257) (lf 130853897093152) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080990369708572840) (lf 8191345245313766752282) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 927837190414786694) (lf 878294296783290396) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 417811) (lf 8265105201110486532124) (lf 417811) (lf 417811)) (node (lf 16443482325) (lf 135804450734160) (lf 16443482325) (lf 16443482325)) (node (lf 16175194349) (lf 8781541988576371720240) (lf 16175194349) (lf 16175194349))) (node (node (lf 405355854314037266) (lf 878307492533633076) (lf 405355854314037266) (lf 405355854314037266)) (node (lf 12685107355) (lf 9298167925027583557696) (lf 12685107355) (lf 12685107355)) (node (lf 14967070875) (lf 8117360100739585015816) (lf 14967070875) (lf 14967070875)) (node (lf 8389615723) (lf 8781650087062056714310) (lf 8389615723) (lf 8389615723))) (node (node (lf 811043) (lf 1117018065000661092) (lf 811043) (lf 811043)) (node (lf 12953575611) (lf 135799215751182) (lf 12953575611) (lf 12953575611)) (node (lf 70925010313297) (lf 8117414147233648443406) (lf 70925010313297) (lf 70925010313297)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3449251) (lf 1105927) (lf 1105927)) (node (lf 131404458762415) (lf 1117018061578109028) (lf 131404458762415) (lf 131404458762415)) (node (lf 7114276930) (lf 990888681219186736) (lf 7114276930) (lf 7114276930)) (node (lf 1958123) (lf 990895278289027104) (lf 1958123) (lf 1958123))) (node (node (lf 14161240211) (lf 878300893987373086) (lf 14161240211) (lf 14161240211)) (node (lf 417831) (lf 7084360464600666636328) (lf 417831) (lf 417831)) (node (lf 14430134471) (lf 1112511168515915868) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 7305793462074738245692) (lf 2007219) (lf 2007219))) (node (node (lf 4093911069) (lf 1026927929907249210) (lf 4093911069) (lf 4093911069)) (node (lf 68723570860061) (lf 9298185950421209350228) (lf 68723570860061) (lf 68723570860061)) (node (lf 121510733455517) (lf 882780302345797640) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889607277) (lf 8781713149551467921500) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 6912548903) (lf 774704907478728732) (lf 6912548903) (lf 6912548903)) (node (lf 70922862534689) (lf 999897533097164814) (lf 70922862534689) (lf 70922862534689)) (node (lf 6778806341) (lf 891790800135438350) (lf 6778806341) (lf 6778806341)) (lf 3490079))) (node (node (node (lf 7305658333200028598407) (lf 107212988088350) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941122248744) (lf 6862945485923151052828) (lf 26941122248744) (lf 26941122248744)) (node (lf 14966972615) (lf 103362683920444) (lf 14966972615) (lf 14966972615)) (node (lf 139104396091565) (lf 108860241657888) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2080579607) (lf 954870334661230632) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 9298023798844391161900) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101239497) (lf 639585916024897544) (lf 15101239497) (lf 15101239497)) (node (lf 8389566517) (lf 1062952874743267388) (lf 8389566517) (lf 8389566517))) (node (node (lf 34636831121423) (lf 954873085252239432) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472891) (lf 135804450734131) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826911) (lf 8707863076682223829000) (lf 1826911) (lf 1826911)) (lf 139104664395965)) (node (node (lf 97318121824393) (lf 774711504548495400) (lf 97318121824393) (lf 97318121824393)) (node (lf 811075) (lf 990890334647713818) (lf 811075) (lf 811075)) (node (lf 13208400242012121219110) (lf 846761396367786010) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424567))) (node (node (node (lf 7379454317793297612932) (lf 139651064135806) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132504104607917) (lf 7379535384781250838556) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 135802974240838) (lf 14430134419) (lf 14430134419)) (node (lf 69276682502246) (lf 7231970450385677025328) (lf 69276682502246) (lf 69276682502246))) (node (node (lf 10268893321) (lf 1026927928967725100) (lf 10268893321) (lf 10268893321)) (node (lf 12953526441) (lf 9372062976718496792620) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 8781343808202534502408) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 990899678751719492) (lf 1040503) (lf 1040503))) (node (node (lf 999903581552459918) (lf 1144030866671910996) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100905906333) (lf 74774777298952) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202833862815) (lf 78070694543374) (lf 140202833862815) (lf 140202833862815)) (lf 1148555360443678942)) (node (node (lf 128655344124066) (lf 864790094165835828) (lf 128655344124066) (lf 128655344124066)) (node (lf 1630279) (lf 108859637678112) (lf 1630279) (lf 1630279)) (node (lf 16175128777) (lf 7305793443383040573466) (lf 16175128777) (lf 16175128777)) (lf 3490121)))) (node (node (node (node (lf 1335429) (lf 3506535) (lf 1335429) (lf 1335429)) (node (lf 61026184060943) (lf 1117009265485086804) (lf 61026184060943) (lf 61026184060943)) (node (lf 1477224663142137864) (lf 16576938016) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1925227) (lf 846773490995822624) (lf 1925227) (lf 1925227))) (node (node (lf 9731948680) (lf 878307490923020316) (lf 9731948680) (lf 9731948680)) (node (lf 1466515) (lf 9371954881531346681884) (lf 1466515) (lf 1466515)) (node (lf 2007253) (lf 129749620490291) (lf 2007253) (lf 2007253)) (node (lf 132507124990128) (lf 1062946276331094064) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 837756402579759250) (lf 1008913530995081268) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16845856923) (lf 1135039060378615872) (lf 16845856923) (lf 16845856923)) (node (lf 1810525) (lf 792708309798223880) (lf 1810525) (lf 1810525)) (node (lf 8255266875) (lf 999920069864292432) (lf 8255266875) (lf 8255266875))) (node (node (lf 6778429475) (lf 1117019164512288870) (lf 6778429475) (lf 6778429475)) (node (lf 12819325103) (lf 1112492471583473678) (lf 12819325103) (lf 12819325103)) (node (lf 12987084341976450695200) (lf 7305793436785970806798) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3424519))) (node (node (node (lf 2617368583) (lf 3375485) (lf 2617368583) (lf 2617368583)) (node (lf 12819226767) (lf 139654084034686) (lf 12819226767) (lf 12819226767)) (node (lf 1925325) (lf 882808885621522483) (lf 1925325) (lf 1925325)) (node (lf 68726792478821) (lf 891820483057057824) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 12147990681) (lf 963877533244899358) (lf 12147990681) (lf 12147990681)) (node (lf 1564857) (lf 9298023796645367906344) (lf 1564857) (lf 1564857)) (node (lf 122609976631495) (lf 1071977669606621276) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 882808889648119868) (lf 2056403) (lf 2056403))) (node (node (lf 10478164998020239958042) (lf 1135014320964337722) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723839311901) (lf 9298194964217533874272) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218701) (lf 8707754990291166740488) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492541) (lf 1062971566440939614) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 11342766215) (lf 1008892088102420508) (lf 11342766215) (lf 11342766215)) (node (lf 106115691421873) (lf 84665818152986) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604257418382426180) (lf 1071934784022380558) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3506473))) (node (node (node (lf 39584029286406) (lf 107214464483380) (lf 39584029286406) (lf 39584029286406)) (node (lf 97318524526737) (lf 9297915703657241051164) (lf 97318524526737) (lf 97318524526737)) (node (lf 14966972559) (lf 135802840023108) (lf 14966972559) (lf 14966972559)) (node (lf 130307497500845) (lf 130849266335776) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671562903) (lf 1035935127954047016) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 1080980470344876076) (lf 3825639449) (lf 3825639449)) (node (lf 14295834777) (lf 639585919246123016) (lf 14295834777) (lf 14295834777)) (node (lf 16980582645) (lf 8191246189211708604484) (lf 16980582645) (lf 16980582645))) (node (node (lf 86441664369572614550765582) (lf 1035937878545055816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 103916399599773) (lf 74770213502984) (lf 103916399599773) (lf 103916399599773)) (node (lf 53332690001951) (lf 1062924287440945160) (lf 53332690001951) (lf 53332690001951)) (lf 1139548161054572732)) (node (node (lf 12416589993) (lf 837764098355052588) (lf 12416589993) (lf 12416589993)) (node (lf 1859779) (lf 1062947928685772826) (lf 1859779) (lf 1859779)) (node (lf 15504007367) (lf 990876586591125530) (lf 15504007367) (lf 15504007367)) (lf 3359035))) (node (node (node (lf 2013388806) (lf 878297595049787416) (lf 2013388806) (lf 2013388806)) (node (lf 132503030800529) (lf 9150422815860589019164) (lf 132503030800529) (lf 132503030800529)) (node (lf 64327672045637) (lf 999907980940656710) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735783) (lf 8707709976285125509168) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253513) (lf 1144021519279570988) (lf 1253513) (lf 1253513)) (node (lf 16711622825) (lf 9298167915131978907694) (lf 16711622825) (lf 16711622825)) (node (lf 6241869851) (lf 882780298318970888) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 1062957272789778500) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793629) (lf 1117010368419266646) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298010295745849426076) (lf 1112510063367127048) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8265145767599913156766) (lf 1071934784021987342) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9408965512754617893054)) (node (node (lf 7315267629) (lf 1026922979286351930) (lf 7315267629) (lf 7315267629)) (node (lf 3763523140191886262278) (lf 7986610208) (lf 3763523140191886262278) (lf 3763523140191886262278)) (node (lf 16712081637) (lf 882790197950447642) (lf 16712081637) (lf 16712081637)) (lf 3490133)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (node (lf 91277957943850287122137102) (lf 1144031962760986710) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646791) (lf 891809487940640816) (lf 1646791) (lf 1646791)) (node (lf 8255299691) (lf 990888681219162144) (lf 8255299691) (lf 8255299691))) (node (node (lf 11812348040) (lf 1026927927893983260) (lf 11812348040) (lf 11812348040)) (node (lf 134702859493557) (lf 1135039057962696732) (lf 134702859493557) (lf 134702859493557)) (node (lf 16443416773) (lf 130849266335795) (lf 16443416773) (lf 16443416773)) (node (lf 958515) (lf 8707854091473201627184) (lf 958515) (lf 958515))) (node (node (lf 981886983952621714) (lf 1116999922052169780) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026797) (lf 1080987069293789256) (lf 35738222026797) (lf 35738222026797)) (node (lf 68725987057693) (lf 8707709954294892953608) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 1062971565098647632) (lf 16980598971) (lf 16980598971))) (node (node (lf 6778429485) (lf 138554572824700) (lf 6778429485) (lf 6778429485)) (node (lf 17114325167) (lf 1112497969141694478) (lf 17114325167) (lf 17114325167)) (node (lf 7181492323) (lf 8707745986390446866446) (lf 7181492323) (lf 7181492323)) (lf 3490067))) (node (node (node (lf 10134560903) (lf 3473789) (lf 10134560903) (lf 10134560903)) (node (lf 131404458745999) (lf 7084252369413516525592) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794243) (lf 103359462211635) (lf 1794243) (lf 1794243)) (node (lf 68177036656684) (lf 1062957271447273504) (lf 68177036656684) (lf 68177036656684))) (node (node (lf 14295670941) (lf 1116999920575774750) (lf 14295670941) (lf 14295670941)) (node (lf 1564851) (lf 1080987067146305576) (lf 1564851) (lf 1564851)) (node (lf 14430150857) (lf 1112518865231642718) (lf 14430150857) (lf 14430150857)) (node (lf 9224480056518695862450) (lf 990895278289190972) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607389) (lf 963877535526600768) (lf 14832607389) (lf 14832607389)) (node (lf 4575080794195117899820) (lf 1135043461646352504) (lf 4575080794195117899820) (lf 4575080794195117899820)) (node (lf 139103053717661) (lf 999873890375827464) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658419772)) (node (node (lf 11745419399) (lf 1144000076923781148) (lf 11745419399) (lf 11745419399)) (node (lf 106115624304824) (lf 846761396367941658) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 8781641049076476379150) (lf 16443613413) (lf 16443613413)) (lf 3457327))) (node (node (node (lf 110511187370119) (lf 116561319952468) (lf 110511187370119) (lf 110511187370119)) (node (lf 132503030849705) (lf 8264916049926136627228) (lf 132503030849705) (lf 132503030849705)) (node (lf 6443114568) (lf 1071964470836232243) (lf 6443114568) (lf 6443114568)) (node (lf 8855504637150434525356) (lf 1071977664975962144) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642887) (lf 1144021519011135528) (lf 14429642887) (lf 14429642887)) (node (lf 8120705081) (lf 1080987067414741036) (lf 8120705081) (lf 8120705081)) (node (lf 16711950489) (lf 8781289765007005958152) (lf 16711950489) (lf 16711950489)) (node (lf 16980549861) (lf 990899676335702084) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014032031887) (lf 1144024269602144328) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138589) (lf 806241099449761800) (lf 106115557138589) (lf 106115557138589)) (node (lf 432397797070389278) (lf 7305604285601620901902) (lf 432397797070389278) (lf 432397797070389278)) (lf 70927023726687)) (node (node (lf 12550791341) (lf 963864887921655852) (lf 12550791341) (lf 12550791341)) (node (lf 54980413792322) (lf 103366105989152) (lf 54980413792322) (lf 54980413792322)) (node (lf 15503777959) (lf 84670985535514) (lf 15503777959) (lf 15503777959)) (lf 3506491))) (node (node (node (lf 87420906365063) (lf 954870333587488792) (lf 87420906365063) (lf 87420906365063)) (node (lf 8855234388183685070992) (lf 9298023790048298139676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1531287650685304900) (lf 1112519963132674118) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140203773485287) (lf 8191237171017337569328) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 32437673631771) (lf 954870335063883822) (lf 32437673631771) (lf 32437673631771)) (node (lf 67624059232283) (lf 9371954894725486215220) (lf 67624059232283) (lf 67624059232283)) (node (lf 6107586587) (lf 999873890375434248) (lf 6107586587) (lf 6107586587)) (node (lf 1693423836756623476) (lf 1062958370958999622) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 35736342732825) (lf 1035951072684589152) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592287) (lf 1071955126732570632) (lf 4362592287) (lf 4362592287)) (node (lf 9371950412022486253726) (lf 7305703364793423233038) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023808609)) (node (node (lf 499757) (lf 1135012668878323776) (lf 499757) (lf 499757)) (node (lf 7896134315035445444742) (lf 135804450734112) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711983273) (lf 8707755000186771390490) (lf 16711983273) (lf 16711983273)) (lf 3424599))))) (node (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 15906250925) (lf 131954818285640) (lf 15906250925) (lf 15906250925)) (node (lf 44535120453701) (lf 129754385448992) (lf 44535120453701) (lf 44535120453701)) (node (lf 16711753897) (lf 1062934181703188506) (lf 16711753897) (lf 16711753897))) (node (node (lf 113811198828687) (lf 1135014318682636312) (lf 113811198828687) (lf 113811198828687)) (node (lf 434227) (lf 8412670146501176623132) (lf 434227) (lf 434227)) (node (lf 121510330785989) (lf 120952453726259) (lf 121510330785989) (lf 121510330785989)) (node (lf 9372026984762365821102) (lf 8117459201921619902512) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 405340461017030674) (lf 1116999921649516590) (lf 405340461017030674) (lf 405340461017030674)) (node (lf 12819341499) (lf 1135039059975962682) (lf 12819341499) (lf 12819341499)) (node (lf 14832853147) (lf 7231916385199915925512) (lf 14832853147) (lf 14832853147)) (node (lf 2039993) (lf 8781641079862801956934) (lf 2039993) (lf 2039993))) (node (node (lf 432380750814494748) (lf 1144037463741677664) (lf 432380750814494748) (lf 432380750814494748)) (node (lf 4228243487) (lf 693632411363393550) (lf 4228243487) (lf 4228243487)) (node (lf 70925010329681) (lf 7231970431693979353102) (lf 70925010329681) (lf 70925010329681)) (lf 70926889394241))) (node (node (node (lf 1122437) (lf 3375481) (lf 1122437) (lf 1122437)) (node (lf 97318524477583) (lf 1135030261064368224) (lf 97318524477583) (lf 97318524477583)) (node (lf 13490495625) (lf 98418102501424) (lf 13490495625) (lf 13490495625)) (node (lf 1941739) (lf 882808885621522464) (lf 1941739) (lf 1941739))) (node (node (lf 1269907) (lf 1144021518205829148) (lf 1269907) (lf 1269907)) (node (lf 516153) (lf 8265006123018195828766) (lf 516153) (lf 516153)) (node (lf 12618104419007622332438) (lf 16576938064) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 999895882890199088) (lf 2056437) (lf 2056437))) (node (node (lf 4093878299) (lf 954870335869190202) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 1144046260170244168) (lf 68723570860085) (lf 68723570860085)) (node (lf 558497487125119004) (lf 8191237149027105013768) (lf 558497487125119004) (lf 558497487125119004)) (node (lf 16846119099) (lf 130850474541136) (lf 16846119099) (lf 16846119099))) (node (node (lf 54979071410216) (lf 774702708455473176) (lf 54979071410216) (lf 54979071410216)) (node (lf 70922862567473) (lf 990890333842407438) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876069) (lf 8191246159524894654478) (lf 1876069) (lf 1876069)) (lf 3490077))) (node (node (node (lf 13355835527) (lf 107212585435160) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622121) (lf 8264852999531353325596) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 1112510066856788028) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091621) (lf 999907975236206624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087519223940) (lf 878304193193394216) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 2023615) (lf 9371783753541599313964) (lf 2023615) (lf 2023615)) (node (lf 15101255833) (lf 1071986465699643500) (lf 15101255833) (lf 15101255833)) (node (lf 8121131061) (lf 8707854098070271393852) (lf 8121131061) (lf 8121131061))) (node (node (lf 34636831121435) (lf 1116999922857476160) (lf 34636831121435) (lf 34636831121435)) (node (lf 106115557187765) (lf 16576307232) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811278492) (lf 8707854069482969071624) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 139105067049149)) (node (node (lf 2751782921) (lf 1026907586123563038) (lf 2751782921) (lf 2751782921)) (node (lf 565315) (lf 98416626106394) (lf 565315) (lf 565315)) (node (lf 1892455) (lf 1062927585975828494) (lf 1892455) (lf 1892455)) (lf 3522869))) (node (node (node (lf 6198790635083801870468) (lf 16107724944) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318390276241) (lf 9297933718055750565916) (lf 97318390276241) (lf 97318390276241)) (node (lf 6107603027) (lf 135802840416324) (lf 6107603027) (lf 6107603027)) (node (lf 69826438324327) (lf 1071986461069115424) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1261038684137005078) (lf 954870334929666092) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12416622761) (lf 1135039059036438572) (lf 12416622761) (lf 12416622761)) (node (lf 1117010369560772760) (lf 8117261021547782684680) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16443416757) (lf 8191345268403510935620) (lf 16443416757) (lf 16443416757))) (node (node (lf 855771350710796430) (lf 131955624009812) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 103915996946589) (lf 891787500996575240) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862871) (lf 846754799298019342) (lf 140202833862871) (lf 140202833862871)) (lf 140204578824415)) (node (node (lf 128654538801314) (lf 1135001673762045996) (lf 128654538801314) (lf 128654538801314)) (node (lf 8412634141899923931268) (lf 135802839924768) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504023753) (lf 7231970438291049119770) (lf 15504023753) (lf 15504023753)) (lf 3375433)))) (node (node (node (node (lf 36286165565446) (lf 3359079) (lf 36286165565446) (lf 36286165565446)) (node (lf 1433647) (lf 1008922874427998292) (lf 1433647) (lf 1433647)) (node (lf 1477224663142154308) (lf 8590352416) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1117019166727536808) (lf 8707854079378573721626) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 927837191354318991) (lf 878297595318222876) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1482931) (lf 9371909845535072895004) (lf 1482931) (lf 1482931)) (node (lf 1810645) (lf 122052099571763) (lf 1810645) (lf 1810645)) (node (lf 132507192107185) (lf 891809491833110576) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008792731) (lf 900827139937992756) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845873339) (lf 9371954901322555981888) (lf 16845873339) (lf 16845873339)) (node (lf 14698569883) (lf 8191147077034557440008) (lf 14698569883) (lf 14698569883)) (node (lf 8389615707) (lf 999907977518104646) (lf 8389615707) (lf 8389615707))) (node (node (lf 1368227) (lf 1135032463510175844) (lf 1368227) (lf 1368227)) (node (lf 12953575599) (lf 792711603165724686) (lf 12953575599) (lf 12953575599)) (node (lf 53332555735073) (lf 8707709957593427836942) (lf 53332555735073) (lf 53332555735073)) (lf 3547567))) (node (node (node (lf 1006706695) (lf 3473785) (lf 1006706695) (lf 1006706695)) (node (lf 131403519221903) (lf 1135032460087623780) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695949) (lf 1112510066051481648) (lf 1695949) (lf 1695949)) (node (lf 1925347) (lf 999902477677985824) (lf 1925347) (lf 1925347))) (node (node (lf 10537345171) (lf 878304192522305566) (lf 10537345171) (lf 10537345171)) (node (lf 417815) (lf 7379508369780556333096) (lf 417815) (lf 417815)) (node (lf 14967038151) (lf 1062970470351863900) (lf 14967038151) (lf 14967038151)) (node (lf 2056439) (lf 882808886426894396) (lf 2056439) (lf 2056439))) (node (node (lf 6241394717) (lf 1035935129162006586) (lf 6241394717) (lf 6241394717)) (node (lf 35738221977645) (lf 9298167937122211463254) (lf 35738221977645) (lf 35738221977645)) (node (lf 123709890928845) (lf 891787498379329544) (lf 123709890928845) (lf 123709890928845)) (node (lf 70926889607261) (lf 1062970466929311836) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 3154436131) (lf 864776900026302492) (lf 3154436131) (lf 3154436131)) (node (lf 70922862469153) (lf 1062947927880466446) (lf 70922862469153) (lf 70922862469153)) (node (lf 7852630117) (lf 990869989521752078) (lf 7852630117) (lf 7852630117)) (lf 3375401))) (node (node (node (lf 1122313) (lf 107213659177000) (lf 1122313) (lf 1122313)) (node (lf 35187660800044) (lf 7379454319987958022172) (lf 35187660800044) (lf 35187660800044)) (node (lf 16040714439) (lf 891820490371940420) (lf 16040714439) (lf 16040714439)) (node (lf 132507057627309) (lf 120952453726240) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838675991) (lf 963877533915988008) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 9371810775139363586092) (lf 1515577) (lf 1515577)) (node (lf 16711950549) (lf 6493893499862860808200) (lf 16711950549) (lf 16711950549)) (node (lf 7852564565) (lf 1071960073998024764) (lf 7852564565) (lf 7852564565))) (node (node (lf 52229017165839) (lf 963880284506996808) (lf 52229017165839) (lf 52229017165839)) (node (lf 103916399665325) (lf 806222407751811080) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825498701915) (lf 8781650052977196253192) (lf 69825498701915) (lf 69825498701915)) (lf 139104127525053)) (node (node (lf 11879653543) (lf 1008898685172187176) (lf 11879653543) (lf 11879653543)) (node (lf 1614019) (lf 1112510064575086618) (lf 1614019) (lf 1614019)) (node (lf 13208400238163494748198) (lf 882790193923620890) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3473719))) (node (node (node (lf 7379454317793767399558) (lf 878287699444989976) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 132503030833297) (lf 7822257242551085383708) (lf 132503030833297) (lf 132503030833297)) (node (lf 8043744303020015894674) (lf 990900775847247923) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 61030009716782) (lf 7305757426680649449520) (lf 61030009716782) (lf 61030009716782))) (node (node (lf 1253527) (lf 131954482970668) (lf 1253527) (lf 1253527)) (node (lf 12953526425) (lf 9372080991117006307372) (lf 12953526425) (lf 12953526425)) (node (lf 6376104027) (lf 693629117995892744) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 8707863109667572662340) (lf 974951) (lf 974951))) (node (node (lf 999903581552427150) (lf 1008923977362178134) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 7084401006900703232156) (lf 135798813491208) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202699579551) (lf 990869989521358862) (lf 140202699579551) (lf 140202699579551)) (lf 1148555360443678910)) (node (node (lf 1417261) (lf 131953476108340) (lf 1417261) (lf 1417261)) (node (lf 56630687899719) (lf 135802974158880) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175128745) (lf 882790194729222170) (lf 16175128745) (lf 16175128745)) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (node (lf 61027123585039) (lf 1135023663994601556) (lf 61027123585039) (lf 61027123585039)) (node (lf 13490512069) (lf 846773490995847216) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 882802288551657504) (lf 7449976939) (lf 7449976939))) (node (node (lf 96766755192968) (lf 954870333855924252) (lf 96766755192968) (lf 96766755192968)) (node (lf 1482805) (lf 1080989265364287516) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 129754385449040) (lf 134705007206597) (lf 134705007206597)) (node (lf 1007733) (lf 1071953475720052784) (lf 1007733) (lf 1007733))) (node (node (lf 981871590655615122) (lf 1026927929504596020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9224227824150620029082) (lf 1144046259633373248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725987057755) (lf 7231970428395444469768) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114833147) (lf 1062970465587003472) (lf 17114833147) (lf 17114833147))) (node (node (lf 3557138473) (lf 1135033563021803622) (lf 3557138473) (lf 3557138473)) (node (lf 12819325087) (lf 882803942785318926) (lf 12819325087) (lf 12819325087)) (node (lf 15101321437) (lf 882783597659455502) (lf 15101321437) (lf 15101321437)) (lf 3490055))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (node (lf 16040583343) (lf 1135043455203901560) (lf 16040583343) (lf 16040583343)) (node (lf 1695939) (lf 882808893070671932) (lf 1695939) (lf 1695939)) (node (lf 68726792429613) (lf 107757508788256) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14295474329) (lf 1008913529518686238) (lf 14295474329) (lf 14295474329)) (node (lf 1515687) (lf 9371846801737359360040) (lf 1515687) (lf 1515687)) (node (lf 118211661586583) (lf 1112519964609069148) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 891816085681651772) (lf 2056371) (lf 2056371))) (node (node (lf 12684861595) (lf 1144021520219095098) (lf 12684861595) (lf 12684861595)) (node (lf 68723570810925) (lf 1117024664016584800) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890863261) (lf 8781541966586139164680) (lf 123709890863261) (lf 123709890863261)) (node (lf 70926889361469) (lf 1071978765695696990) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 15503532199) (lf 1026906486611935260) (lf 15503532199) (lf 15503532199)) (node (lf 106115557171377) (lf 98416625713178) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676963) (lf 78073916162062) (lf 15906676963) (lf 15906676963)) (lf 3522857))) (node (node (node (lf 39585103028230) (lf 107214867136570) (lf 39585103028230) (lf 39585103028230)) (node (lf 132503030849709) (lf 6420241642551826022428) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714383) (lf 990899682174271556) (lf 16040714383) (lf 16040714383)) (node (lf 139104127393965) (lf 8590589984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671546515) (lf 131954482937896) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 9298113870836938735660) (lf 8120639541) (lf 8120639541)) (node (lf 16711852185) (lf 8117206978352254140424) (lf 16711852185) (lf 16711852185)) (node (lf 16712114405) (lf 8707755023276515573828) (lf 16712114405) (lf 16712114405))) (node (node (lf 86441664369572064459407374) (lf 131954818703432) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 139100906021037) (lf 98415417753608) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701855) (lf 1071931486695702536) (lf 69825498701855) (lf 69825498701855)) (lf 1139548160517701820)) (node (node (lf 11879653513) (lf 864785696119324716) (lf 11879653513) (lf 11879653513)) (node (lf 1613893) (lf 96760446189600) (lf 1613893) (lf 1613893)) (node (lf 15504007335) (lf 999883785980084250) (lf 15504007335) (lf 15504007335)) (lf 3391803))) (node (node (node (lf 3087130630) (lf 878300893584719896) (lf 3087130630) (lf 3087130630)) (node (lf 132504104607889) (lf 7822284264148849655836) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308438262509879364) (lf 1062958375723958342) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507192058031) (lf 7305793455477668479024) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1515673) (lf 878300895061114926) (lf 1515673) (lf 1515673)) (node (lf 16711622809) (lf 1080969475765305396) (lf 16711622809) (lf 16711622809)) (node (lf 6376087635) (lf 891787497707929608) (lf 6376087635) (lf 6376087635)) (node (lf 2023655) (lf 1071964472044535876) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749209) (lf 1135024766928781398) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808193998979228) (lf 999897532694511624) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161194654) (lf 78073915768846) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70927023841401)) (node (node (lf 4094042157) (lf 963875883037933632) (lf 4094042157) (lf 4094042157)) (node (lf 459414445757054982) (lf 16576544800) (lf 459414445757054982) (lf 459414445757054982)) (node (lf 16175112393) (lf 891797393983979546) (lf 16175112393) (lf 16175112393)) (lf 3539285)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 1026943870007279712) (lf 11879702695) (lf 11879702695)) (node (lf 13490512009) (lf 891811144321777712) (lf 13490512009) (lf 13490512009)) (node (lf 13355992209000642732130) (lf 999895880608120864) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1204243) (lf 1035935127148740636) (lf 1204243) (lf 1204243)) (node (lf 16443187381) (lf 1144046257217454108) (lf 16443187381) (lf 16443187381)) (node (lf 1761367) (lf 130853897093200) (lf 1761367) (lf 1761367)) (node (lf 1007667) (lf 8781641067768174051376) (lf 1007667) (lf 1007667))) (node (node (lf 1286173) (lf 1135014320561684532) (lf 1286173) (lf 1286173)) (node (lf 35738222026781) (lf 9298167929425630068808) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725718556701) (lf 846751505326768136) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816747) (lf 1071978764487606352) (lf 17114816747) (lf 17114816747))) (node (node (lf 28590255439906) (lf 139654084452478) (lf 28590255439906) (lf 28590255439906)) (node (lf 17114325151) (lf 78070694699022) (lf 17114325151) (lf 17114325151)) (node (lf 3911169165770642440226) (lf 8781532962685419290638) (lf 3911169165770642440226) (lf 3911169165770642440226)) (lf 3522835))) (node (node (node (lf 11208302727) (lf 3506557) (lf 11208302727) (lf 11208302727)) (node (lf 8781505959783715618958) (lf 8264843990133075312664) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925315) (lf 103366106153020) (lf 1925315) (lf 1925315)) (node (lf 558506284292014124) (lf 1071964470836232224) (lf 558506284292014124) (lf 558506284292014124))) (node (node (lf 810733705035399300) (lf 1135014319085289502) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 1466535) (lf 9298167911833444024360) (lf 1466535) (lf 1466535)) (node (lf 16711868629) (lf 1071978764487606323) (lf 16711868629) (lf 16711868629)) (node (lf 2007157) (lf 999902477678149692) (lf 2007157) (lf 2007157))) (node (node (lf 120958896808090) (lf 1008913531800387648) (lf 120958896808090) (lf 120958896808090)) (node (lf 4575080794195117899804) (lf 1144050660901109880) (lf 4575080794195117899804) (lf 4575080794195117899804)) (node (lf 139103053652125) (lf 1062924286098538504) (lf 139103053652125) (lf 139103053652125)) (lf 114852675792889672658288700)) (node (node (lf 15503581351) (lf 774706006990356510) (lf 15503581351) (lf 15503581351)) (node (lf 106115624304816) (lf 882803943590625306) (lf 106115624304816) (lf 106115624304816)) (node (lf 15906676933) (lf 990869991937769486) (lf 15906676933) (lf 15906676933)) (lf 3375413))) (node (node (node (lf 92918464454789) (lf 117657408553027) (lf 92918464454789) (lf 92918464454789)) (node (lf 106114751783057) (lf 8412490002516081475612) (lf 106114751783057) (lf 106114751783057)) (node (lf 663624) (lf 1071964475467087940) (lf 663624) (lf 663624)) (node (lf 9298240007368015970476) (lf 120954869743648) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7895918115861830975622) (lf 878297596391964716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 9298167914032467279916) (lf 3825541145) (lf 3825541145)) (node (lf 16711753881) (lf 639585922467348488) (lf 16711753881) (lf 16711753881)) (node (lf 16980549845) (lf 999906875724660804) (lf 16980549845) (lf 16980549845))) (node (node (lf 122606218076303) (lf 963886881576763476) (lf 122606218076303) (lf 122606218076303)) (node (lf 139101174472885) (lf 846751500763291656) (lf 139101174472885) (lf 139101174472885)) (node (lf 567506335982895134) (lf 693632413309550606) (lf 567506335982895134) (lf 567506335982895134)) (lf 70927023726655)) (node (node (lf 15772016813) (lf 1008900884195442732) (lf 15772016813) (lf 15772016813)) (node (lf 54981219098690) (lf 135802302988320) (lf 54981219098690) (lf 54981219098690)) (node (lf 131407143297191) (lf 6936768489915630878746) (lf 131407143297191) (lf 131407143297191)) (lf 3522875))) (node (node (node (lf 96216999387271) (lf 1008913529116033048) (lf 96216999387271) (lf 96216999387271)) (node (lf 8855301943827497320592) (lf 9371810766343270563868) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531287651155091524) (lf 108860241657907) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 140203773452463) (lf 8707746005082144538672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 32437673615379) (lf 1008913530592428078) (lf 32437673615379) (lf 32437673615379)) (node (lf 67624193450011) (lf 1080969476167958586) (lf 67624193450011) (lf 67624193450011)) (node (lf 8255135771) (lf 1062924286098145288) (lf 8255135771) (lf 8255135771)) (node (lf 13872528070710259515448) (lf 1071965570347958342) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 53328528777241) (lf 131956428505155) (lf 53328528777241) (lf 53328528777241)) (node (lf 8523358271) (lf 1112519958971924488) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 792711605111881742) (lf 1843297) (lf 1843297)) (lf 70927023808577)) (node (node (lf 7315365933) (lf 1144019868133081152) (lf 7315365933) (lf 7315365933)) (node (lf 8486430125394151096454) (lf 122052099334176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369576617) (lf 8781541976481743814682) (lf 15369576617) (lf 15369576617)) (lf 3473751))))) (node (node (node (node (node (lf 548871) (lf 3375461) (lf 548871) (lf 548871)) (node (lf 15906349229) (lf 1117002668415320136) (lf 15906349229) (lf 15906349229)) (node (lf 40136939708425) (lf 129750358917152) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664420122824) (lf 1071941381092147226) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 783713206245908614) (lf 1144021517937393688) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 483379) (lf 1080980469271134236) (lf 483379) (lf 483379)) (node (lf 14832804051) (lf 120958292295760) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762097385646) (lf 8191246178216592326704) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 405355854314045467) (lf 1135014320159031342) (lf 405355854314045467) (lf 405355854314045467)) (node (lf 105016045559963) (lf 8265042170506912530496) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070931) (lf 7305703361494888349704) (lf 14967070931) (lf 14967070931)) (node (lf 2056315) (lf 990900778263347270) (lf 2056315) (lf 2056315))) (node (node (lf 432380750814478360) (lf 1035953271707844708) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 8523341871) (lf 78068748386318) (lf 8523341871) (lf 8523341871)) (node (lf 53332689952801) (lf 7305757407988951777294) (lf 53332689952801) (lf 53332689952801)) (lf 70926620958785))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 131403519221927) (lf 1144037460319125600) (lf 131403519221927) (lf 131403519221927)) (node (lf 1646729) (lf 96765009854512) (lf 1646729) (lf 1646729)) (node (lf 16040943843) (lf 891816085010481184) (lf 16040943843) (lf 16040943843))) (node (node (lf 1728659) (lf 878294296917508126) (lf 1728659) (lf 1728659)) (node (lf 466983) (lf 9371846796239801221150) (lf 466983) (lf 466983)) (node (lf 12618104422856248573974) (lf 999920069864292403) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007267) (lf 1062946277673500720) (lf 2007267) (lf 2007267))) (node (node (lf 6241361947) (lf 963877535123947578) (lf 6241361947) (lf 6241361947)) (node (lf 33539064438813) (lf 9372081006510169096264) (lf 33539064438813) (lf 33539064438813)) (node (lf 558499136593887260) (lf 8707745983091911983112) (lf 558499136593887260) (lf 558499136593887260)) (node (lf 9372081034554964132026) (lf 8707863122861712195676) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1368103) (lf 131951597060120) (lf 1368103) (lf 1368103)) (node (lf 70922862567457) (lf 1112510063769780238) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930162520133) (lf 8707754993589701623822) (lf 59930162520133) (lf 59930162520133)) (lf 3359007))) (node (node (node (lf 13355901063) (lf 107212853870620) (lf 13355901063) (lf 13355901063)) (node (lf 35737416605737) (lf 9371657643955939688476) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906611405) (lf 999902477677985843) (lf 15906611405) (lf 15906611405)) (node (lf 132507057823917) (lf 1062958370958917664) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 954862087519273092) (lf 878307491728326696) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1368215) (lf 1080969475228434476) (lf 1368215) (lf 1368215)) (node (lf 14430052505) (lf 130850474541107) (lf 14430052505) (lf 14430052505)) (node (lf 8389566565) (lf 990895280705208380) (lf 8389566565) (lf 8389566565))) (node (node (lf 52229017165851) (lf 1135014321366990912) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557187757) (lf 135802974158899) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298154428528259072156) (lf 8781641045777941495816) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 139104664527069)) (node (node (lf 3288670217) (lf 131951999713310) (lf 3288670217) (lf 3288670217)) (node (lf 581699) (lf 135800021450778) (lf 581699) (lf 581699)) (node (lf 61029808365639) (lf 1071934785230585870) (lf 61029808365639) (lf 61029808365639)) (lf 3359031))) (node (node (node (lf 7379382255801213173892) (lf 136352529252472) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 132503030833321) (lf 9371720694350722990108) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933395) (lf 108857020432435) (lf 5704933395) (lf 5704933395)) (node (lf 69826438324271) (lf 129750962896928) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1261038683667218440) (lf 963877534184423468) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12416622745) (lf 1144046258291195948) (lf 12416622745) (lf 12416622745)) (node (lf 1117015867253129368) (lf 8191047997842755108872) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 9298276040562678857908) (lf 8707854102468317904964) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 999886538786652302) (lf 1117009268907638868) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 139100905971885) (lf 74772159815688) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025162911) (lf 882783596853854222) (lf 123710025162911) (lf 123710025162911)) (lf 140204578824383)) (node (node (lf 128655344124076) (lf 1144008873016803372) (lf 128655344124076) (lf 128655344124076)) (node (lf 8412670170696942895236) (lf 108856349188128) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504023721) (lf 846761397710192666) (lf 15504023721) (lf 15504023721)) (lf 3408201)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 26941189316623) (lf 1026937272937513044) (lf 26941189316623) (lf 26941189316623)) (node (lf 1477220814650114056) (lf 12013535264) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1117024664419893416) (lf 8707863086577828479002) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 927837191354310790) (lf 878300893853155356) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1532083) (lf 8412724189696705167388) (lf 1532083) (lf 1532083)) (node (lf 16443416773) (lf 122057803939920) (lf 16443416773) (lf 16443416773)) (node (lf 16175194289) (lf 990888681219424304) (lf 16175194289) (lf 16175194289))) (node (node (lf 102815008776339) (lf 954870335466537012) (lf 102815008776339) (lf 102815008776339)) (node (lf 138001394393243) (lf 1080989267780206656) (lf 138001394393243) (lf 138001394393243)) (node (lf 16846119067) (lf 8707655911099364409352) (lf 16846119067) (lf 16846119067)) (node (lf 8389615675) (lf 1062958372301406278) (lf 8389615675) (lf 8389615675))) (node (node (lf 1859747) (lf 1144039662764933220) (lf 1859747) (lf 1859747)) (node (lf 12953575583) (lf 846754799298174990) (lf 12953575583) (lf 12953575583)) (node (lf 70925010313249) (lf 8781496933888400261134) (lf 70925010313249) (lf 70925010313249)) (lf 3358983))) (node (node (node (lf 4764803079) (lf 3506553) (lf 4764803079) (lf 4764803079)) (node (lf 11745419407) (lf 136355549151352) (lf 11745419407) (lf 11745419407)) (node (lf 1679555) (lf 999895880608145456) (lf 1679555) (lf 1679555)) (node (lf 2056427) (lf 1062952873400696864) (lf 2056427) (lf 2056427))) (node (node (lf 12147957907) (lf 878307491057238046) (lf 12147957907) (lf 12147957907)) (node (lf 93696104730989123072213014) (lf 7084387486198430908456) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967038103) (lf 1112518865097424988) (lf 14967038103) (lf 14967038103)) (node (lf 2023651) (lf 8117450201319434911804) (lf 2023651) (lf 2023651))) (node (node (lf 51131384602653) (lf 131954483085370) (lf 51131384602653) (lf 51131384602653)) (node (lf 35738221977629) (lf 9150621006130030886998) (lf 35738221977629) (lf 35738221977629)) (node (lf 139103322218709) (lf 8117459179931387346952) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727732019293) (lf 1071977666184069212) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6912598055) (lf 900805697045331996) (lf 6912598055) (lf 6912598055)) (node (lf 96716463925156082222497824) (lf 1071955127135223822) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 7315693637) (lf 999877188910710798) (lf 7315693637) (lf 7315693637)) (lf 3424553))) (node (node (node (lf 40134926082057) (lf 94567664214060) (lf 40134926082057) (lf 40134926082057)) (node (lf 35187660783656) (lf 7822176177757792567324) (lf 35187660783656) (lf 35187660783656)) (node (lf 13893165199) (lf 1112497972765573188) (lf 13893165199) (lf 13893165199)) (node (lf 139104127590605) (lf 122052099571744) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5838659603) (lf 1008913530189774888) (lf 5838659603) (lf 5838659603)) (node (lf 4362543157) (lf 9371846803936382615596) (lf 4362543157) (lf 4362543157)) (node (lf 15101239449) (lf 7231763262812585050120) (lf 15101239449) (lf 15101239449)) (node (lf 7852564533) (lf 891820483728162884) (lf 7852564533) (lf 7852564533))) (node (node (lf 52231030448159) (lf 1008916280780783688) (lf 52231030448159) (lf 52231030448159)) (node (lf 103916399665309) (lf 693629112828510216) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690034719) (lf 999873892657643528) (lf 53332690034719) (lf 53332690034719)) (lf 1139548161054703836)) (node (node (lf 11342766217) (lf 131952670801960) (lf 11342766217) (lf 11342766217)) (node (lf 1630403) (lf 999883785980239898) (lf 1630403) (lf 1630403)) (node (lf 13208400242012120989734) (lf 891797393312579610) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3506487))) (node (node (node (lf 7379454317793767399556) (lf 878294296514854936) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 106114751733905) (lf 8264979100320919928860) (lf 106114751733905) (lf 106114751733905)) (node (lf 1744981) (lf 990900781685899334) (lf 1744981) (lf 1744981)) (node (lf 69276682502190) (lf 846773492338098224) (lf 69276682502190) (lf 69276682502190))) (node (node (lf 10268893321) (lf 1116999921515298860) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 9150422825756193669166) (lf 16711688377) (lf 16711688377)) (node (lf 6241869907) (lf 792708304429383688) (lf 6241869907) (lf 6241869907)) (node (lf 974935) (lf 8781650085962545086532) (lf 974935) (lf 974935))) (node (node (lf 18144022470681) (lf 1026938375871692886) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298023808194401697964) (lf 990866690986631176) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699514015) (lf 999877188910317582) (lf 140202699514015) (lf 140202699514015)) (lf 1148555360443547838)) (node (node (lf 4094042157) (lf 900822189719748666) (lf 4094042157) (lf 4094042157)) (node (lf 387349155137732614) (lf 5369126944) (lf 387349155137732614) (lf 387349155137732614)) (node (lf 16711999689) (lf 8117450182627737239578) (lf 16711999689) (lf 16711999689)) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3441003) (lf 1204359) (lf 1204359)) (node (lf 11142112670088899641358) (lf 1144030863249358932) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13490512069) (lf 882803945067020336) (lf 13490512069) (lf 13490512069)) (node (lf 8255283307) (lf 891809487940616224) (lf 8255283307) (lf 8255283307))) (node (node (lf 11812348046) (lf 963877533110681628) (lf 11812348046) (lf 11812348046)) (node (lf 11363716799950966136882) (lf 9298185919634883772444) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14832804037) (lf 129750358917200) (lf 14832804037) (lf 14832804037)) (node (lf 958563) (lf 96765613834288) (lf 958563) (lf 958563))) (node (node (lf 981886983952629915) (lf 1035935128759353396) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548349) (lf 9371900862525073948744) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 7305757404690416893960) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 1071977664975962192) (lf 16980599019) (lf 16980599019))) (node (node (lf 6778363945) (lf 1144040762276560998) (lf 6778363945) (lf 6778363945)) (node (lf 17114325179) (lf 891790796242968590) (lf 17114325179) (lf 17114325179)) (node (lf 15101313244) (lf 8117450176030667472910) (lf 15101313244) (lf 15101313244)) (lf 3358995))) (node (node (node (lf 79187223900077411688054791) (lf 3416479) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 16040452239) (lf 1144050654458658936) (lf 16040452239) (lf 16040452239)) (node (lf 1794255) (lf 1112496872717058108) (lf 1794255) (lf 1794255)) (node (lf 68177036656740) (lf 990899676335603744) (lf 68177036656740) (lf 68177036656740))) (node (node (lf 12147957893) (lf 1026927928028200990) (lf 12147957893) (lf 12147957893)) (node (lf 1515671) (lf 8265096200508301541416) (lf 1515671) (lf 1515671)) (node (lf 9076798001593970114710) (lf 135804451029084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 8707755018878469062716) (lf 1859795) (lf 1859795))) (node (node (lf 14832345243) (lf 900827140743299136) (lf 14832345243) (lf 14832345243)) (node (lf 68723570745373) (lf 1135039062526099552) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218653) (lf 891787501600555016) (lf 139103322218653) (lf 139103322218653)) (lf 68726792364093)) (node (node (lf 11745419427) (lf 131951865495580) (lf 11745419427) (lf 11745419427)) (node (lf 869299194305118384) (lf 135800021057562) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369789637) (lf 8191345238716696985614) (lf 15369789637) (lf 15369789637)) (lf 3408175))) (node (node (node (lf 39585103151113) (lf 107215269789760) (lf 39585103151113) (lf 39585103151113)) (node (lf 106114751783081) (lf 7379472334386467536924) (lf 106114751783081) (lf 106114751783081)) (node (lf 1071978770998018190) (lf 999906881429028932) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9298240007368016167116) (lf 999920069864292384) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429642899) (lf 1116999921246863400) (lf 14429642899) (lf 14429642899)) (node (lf 4362543145) (lf 8265105209906579554348) (lf 4362543145) (lf 4362543145)) (node (lf 16711950537) (lf 8190993954647226564616) (lf 16711950537) (lf 16711950537)) (node (lf 16712114389) (lf 8781541999571487998020) (lf 16712114389) (lf 16712114389))) (node (node (lf 87421577519247) (lf 1117002671837872200) (lf 87421577519247) (lf 87421577519247)) (node (lf 139100906021021) (lf 135798813097992) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825364418591) (lf 693632410088325134) (lf 69825364418591) (lf 69825364418591)) (lf 1139544861982818492)) (node (node (lf 12416524425) (lf 900814493138354220) (lf 12416524425) (lf 12416524425)) (node (lf 55531042054213) (lf 98418102239264) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911047) (lf 1062934181702795290) (lf 16040911047) (lf 16040911047)) (lf 3440955))) (node (node (node (lf 3087253519) (lf 878307490654584856) (lf 3087253519) (lf 3087253519)) (node (lf 7084346957107568115856) (lf 8265006121918684200988) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1531274456545771588) (lf 1071965570347876403) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 140203907735727) (lf 882802289357127728) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12416393353) (lf 878307492130979886) (lf 12416393353) (lf 12416393353)) (node (lf 9150449853405299277976) (lf 9371846808334429126708) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8255168603) (lf 74772159660040) (lf 8255168603) (lf 8255168603)) (node (lf 2023639) (lf 990900775847329862) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793625) (lf 1144031966183538774) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592315) (lf 1062947927477813256) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161129118) (lf 6936768483318561112078) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023841377)) (node (node (lf 59927477755949) (lf 131954281414720) (lf 59927477755949) (lf 59927477755949)) (node (lf 127008023060679) (lf 120952453488672) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175112361) (lf 8117459189826991996954) (lf 16175112361) (lf 16175112361)) (lf 3359063)))) (node (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 1035951069262037088) (lf 12819243183) (lf 12819243183)) (node (lf 13490512009) (lf 891809491229130800) (lf 13490512009) (lf 13490512009)) (node (lf 16040960235) (lf 1062946276330831904) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570256915) (lf 131954482839580) (lf 5570256915) (lf 5570256915)) (node (lf 16443220149) (lf 7895981169550786134046) (lf 16443220149) (lf 16443220149)) (node (lf 52232641372183) (lf 130849870561360) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 990888683635441712) (lf 679987) (lf 679987))) (node (node (lf 2214830107) (lf 1144021519816441908) (lf 2214830107) (lf 2214830107)) (node (lf 68723839311931) (lf 9371954905720602493000) (lf 68723839311931) (lf 68723839311931)) (node (lf 558499136593936468) (lf 7305793433487435923464) (lf 558499136593936468) (lf 558499136593936468)) (node (lf 17114816731) (lf 122054381387856) (lf 17114816731) (lf 17114816731))) (node (node (lf 54978534506530) (lf 1135043458626453624) (lf 54978534506530) (lf 54978534506530)) (node (lf 1581121) (lf 98415820800014) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 882783600880680974) (lf 15504023779) (lf 15504023779)) (lf 3375385))) (node (node (node (lf 13355786375) (lf 3539325) (lf 13355786375) (lf 13355786375)) (node (lf 1450033) (lf 8265006119719660945432) (lf 1450033) (lf 1450033)) (node (lf 1925339) (lf 103362079621180) (lf 1925339) (lf 1925339)) (node (lf 68177036607532) (lf 107760730013728) (lf 68177036607532) (lf 68177036607532))) (node (node (lf 954848893111255172) (lf 1144021518340046878) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1466519) (lf 9371954888128416448552) (lf 1466519) (lf 1466519)) (node (lf 14430150809) (lf 122054381387827) (lf 14430150809) (lf 14430150809)) (node (lf 8389599349) (lf 1062952873400860732) (lf 8389599349) (lf 8389599349))) (node (node (lf 1302559) (lf 1026927930309902400) (lf 1302559) (lf 1302559)) (node (lf 4575080794195117834268) (lf 1144052859924365436) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 9298167940976811344076) (lf 1071931485487497224) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 114852565098911132447113276)) (node (node (lf 15503515783) (lf 864777999537930270) (lf 15503515783) (lf 15503515783)) (node (lf 106115624272048) (lf 891797393312735258) (lf 106115624272048) (lf 106115624272048)) (node (lf 16443547845) (lf 8707863079980758712334) (lf 16443547845) (lf 16443547845)) (lf 3391797))) (node (node (node (lf 92919001391241) (lf 117660831580246) (lf 92919001391241) (lf 92919001391241)) (node (lf 132504104607919) (lf 8486276978811053899804) (lf 132504104607919) (lf 132504104607919)) (node (lf 786513) (lf 107760730013747) (lf 786513) (lf 786513)) (node (lf 9298226494919463764140) (lf 1062971565098647584) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 9371954890327439704108) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867253227720) (lf 693629111553441800) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980549813) (lf 1062957271447371844) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365592731) (lf 1008922877850550356) (lf 122608365592731) (lf 122608365592731)) (node (lf 106115557073053) (lf 882803942382665736) (lf 106115557073053) (lf 106115557073053)) (node (lf 567505785891504158) (lf 8117261024846317568014) (lf 567505785891504158) (lf 567505785891504158)) (lf 70927023595583)) (node (node (lf 12550774947) (lf 1026915282704957484) (lf 12550774947) (lf 12550774947)) (node (lf 125908377247941) (lf 107756703342624) (lf 125908377247941) (lf 125908377247941)) (node (lf 9076870067985174806694) (lf 7305703371390492999706) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375425))) (node (node (node (lf 96217938927759) (lf 1026927927625547800) (lf 96217938927759) (lf 96217938927759)) (node (lf 8855301943827497287824) (lf 1080973872201269276) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14832804051) (lf 108863664685126) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762366017742) (lf 8781532981377116962864) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 50029859659795) (lf 1026927929101942830) (lf 50029859659795) (lf 50029859659795)) (node (lf 11585104751533025091634) (lf 9371846811632964010042) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14967087323) (lf 1071931485487104008) (lf 14967087323) (lf 14967087323)) (node (lf 1693419988264583224) (lf 108860241739846) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 53330676293657) (lf 131956429316192) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341807) (lf 74775381041160) (lf 4228341807) (lf 4228341807)) (node (lf 53332690051153) (lf 8117360104038119899150) (lf 53332690051153) (lf 53332690051153)) (lf 70927023611969)) (node (node (lf 892973) (lf 954873081829687368) (lf 892973) (lf 892973)) (node (lf 8486466154191170060422) (lf 122057803939872) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712081609) (lf 891797397205205018) (lf 16712081609) (lf 16712081609)) (lf 3490135))))) (node (node (node (node (node (lf 286739) (lf 3391845) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 1135017066924834888) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535120453641) (lf 135805524607008) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117024664420122792) (lf 84670985928730) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 927828394321764486) (lf 878288799225069596) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 417827) (lf 9298113862040845713436) (lf 417827) (lf 417827)) (node (lf 14832804037) (lf 120954265763920) (lf 14832804037) (lf 14832804037)) (node (lf 9372022478413690945710) (lf 8707755012281399296048) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 405355854179819538) (lf 1144021519413788718) (lf 405355854179819538) (lf 405355854179819538)) (node (lf 138001528627387) (lf 1080987068756918336) (lf 138001528627387) (lf 138001528627387)) (node (lf 16846151899) (lf 792708306576998408) (lf 16846151899) (lf 16846151899)) (node (lf 8523849851) (lf 8707863110767084290118) (lf 8523849851) (lf 8523849851))) (node (node (lf 1335331) (lf 131956697751652) (lf 1335331) (lf 1335331)) (node (lf 8523341855) (lf 98415820406798) (lf 8523341855) (lf 8523341855)) (node (lf 70925010329633) (lf 846754800640425998) (lf 70925010329633) (lf 70925010329633)) (lf 3416479))) (node (node (node (lf 1613957) (lf 3424633) (lf 1613957) (lf 1613957)) (node (lf 105015240155279) (lf 131956697333860) (lf 105015240155279) (lf 105015240155279)) (node (lf 876635) (lf 135801497845808) (lf 876635) (lf 876635)) (node (lf 16846282987) (lf 103359462211616) (lf 16846282987) (lf 16846282987))) (node (node (lf 10403111059) (lf 878296495940796446) (lf 10403111059) (lf 10403111059)) (node (lf 516147) (lf 9371954882630858309662) (lf 516147) (lf 516147)) (node (lf 14967038163) (lf 999920075568562268) (lf 14967038163) (lf 14967038163)) (node (lf 2007251) (lf 1071953476928258096) (lf 2007251) (lf 2007251))) (node (node (lf 51131384569883) (lf 1008913531397734458) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860077) (lf 8412724220483030745172) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890978005) (lf 8781532959386884407304) (lf 123709890978005) (lf 123709890978005)) (node (lf 2072701) (lf 999920072146010204) (lf 2072701) (lf 2072701))) (node (node (lf 3154452519) (lf 711654512695427100) (lf 3154452519) (lf 3154452519)) (node (lf 35737953509409) (lf 999877188910473230) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315693667) (lf 8781541969884674048014) (lf 7315693667) (lf 7315693667)) (lf 3440927))) (node (node (node (lf 13356032135) (lf 86871082819614) (lf 13356032135) (lf 13356032135)) (node (lf 288257317273960488) (lf 6346436651858344083484) (lf 288257317273960488) (lf 288257317273960488)) (node (lf 129757137707204) (lf 103362683437107) (lf 129757137707204) (lf 129757137707204)) (node (lf 139104396091597) (lf 1071965570347876384) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 900827139132686376) (lf 1237015) (lf 1237015)) (node (lf 2023575) (lf 9150449846254446313516) (lf 2023575) (lf 2023575)) (node (lf 16711868569) (lf 5682236760618164142088) (lf 16711868569) (lf 16711868569)) (node (lf 8389566549) (lf 999902479959965756) (lf 8389566549) (lf 8389566549))) (node (node (lf 18144022421519) (lf 1144021520621748288) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115557187741) (lf 12013461584) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976408625308) (lf 990866693402886152) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 139104664527037)) (node (node (lf 10920724719606218145800) (lf 1144001176435408926) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 680003) (lf 990876586591281178) (lf 680003) (lf 680003)) (node (lf 13208400242012121219142) (lf 792718200034033690) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408183))) (node (node (node (lf 7379454313395251101828) (lf 138551552508028) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751766673) (lf 1080962877084827676) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 108863664291910) (lf 14430150867) (lf 14430150867)) (node (lf 69826438291503) (lf 130850474541088) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10330428900450345598984) (lf 1008913530458210348) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622837) (lf 9298276000423524368428) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867118911640) (lf 8707556831907562078216) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 991351) (lf 8781641078763290329156) (lf 991351) (lf 991351))) (node (node (lf 999903581552459926) (lf 1135023667417153620) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100905971869) (lf 98415418146824) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862863) (lf 891790796242812942) (lf 140202833862863) (lf 140202833862863)) (lf 140203773386943)) (node (node (lf 128655344107682) (lf 131953073455150) (lf 128655344107682) (lf 128655344107682)) (node (lf 8412670172895966150788) (lf 108863664209952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712081639) (lf 8117414153830718210074) (lf 16712081639) (lf 16712081639)) (lf 3457353)))) (node (node (node (node (lf 1204357) (lf 3457383) (lf 1204357) (lf 1204357)) (node (lf 34637904994319) (lf 131955623592020) (lf 34637904994319) (lf 34637904994319)) (node (lf 1477224663142154248) (lf 8590909472) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 1117024664285675688) (lf 1071941382300352538) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 97316511015049) (lf 878304192388087836) (lf 97316511015049) (lf 97316511015049)) (node (lf 1466531) (lf 1080987066340999196) (lf 1466531) (lf 1466531)) (node (lf 1745093) (lf 135804584968272) (lf 1745093) (lf 1745093)) (node (lf 16175177905) (lf 999895880608383024) (lf 16175177905) (lf 16175177905))) (node (node (lf 120409073901723) (lf 963877534721294388) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325083) (lf 1117024661869101120) (lf 12819325083) (lf 12819325083)) (node (lf 9224371956933029675162) (lf 8781442887394336833544) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523833403) (lf 1071965571556163654) (lf 8523833403) (lf 8523833403))) (node (node (lf 6778331171) (lf 131956831969382) (lf 6778331171) (lf 6778331171)) (node (lf 17114341567) (lf 846775145766289422) (lf 17114341567) (lf 17114341567)) (node (lf 70925010214945) (lf 846754803861651470) (lf 70925010214945) (lf 70925010214945)) (lf 3383707))) (node (node (node (lf 1543626759) (lf 3539321) (lf 1543626759) (lf 1543626759)) (node (lf 16040452263) (lf 138554572406908) (lf 16040452263) (lf 16040452263)) (node (lf 1794253) (lf 98418102894640) (lf 1794253) (lf 1794253)) (node (lf 1941613) (lf 103362683437088) (lf 1941613) (lf 1941613))) (node (node (lf 10537345157) (lf 954870333990141982) (lf 10537345157) (lf 10537345157)) (node (lf 1515699) (lf 9297996775047603634216) (lf 1515699) (lf 1515699)) (node (lf 14430036119) (lf 1071977664975962163) (lf 14430036119) (lf 14430036119)) (node (lf 2056419) (lf 8707746011679214305340) (lf 2056419) (lf 2056419))) (node (node (lf 6241624093) (lf 1116999922454822970) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311925) (lf 9298185957018279116896) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890928797) (lf 8191246156226359771144) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492573) (lf 8781713150650979549278) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11745435815) (lf 954848892573876252) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288241712) (lf 98415821193230) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852564549) (lf 1062927584633421838) (lf 7852564549) (lf 7852564549)) (lf 3457321))) (node (node (node (lf 21991843241990) (lf 107213927612460) (lf 21991843241990) (lf 21991843241990)) (node (lf 106114751783085) (lf 8264898035527627112476) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 107764152664132) (lf 16040845519) (lf 16040845519)) (node (lf 139104127590573) (lf 129749620490272) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5838725143) (lf 1026927928699289640) (lf 5838725143) (lf 5838725143)) (node (lf 3825639465) (lf 8265096202707324796972) (lf 3825639465) (lf 3825639465)) (node (lf 16711852233) (lf 7305550239107557474312) (lf 16711852233) (lf 16711852233)) (node (lf 7852433461) (lf 8117459212916736180292) (lf 7852433461) (lf 7852433461))) (node (node (lf 52228882915343) (lf 1026930679290298440) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100906021045) (lf 806229004821676040) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701911) (lf 8781713103371979554824) (lf 69825498701911) (lf 69825498701911)) (lf 1139548161054703804)) (node (node (lf 101716705222793) (lf 810742500590780460) (lf 101716705222793) (lf 101716705222793)) (node (lf 1728707) (lf 999897533902471194) (lf 1728707) (lf 1728707)) (node (lf 16040911075) (lf 84667764310042) (lf 16040911075) (lf 16040911075)) (lf 3522871))) (node (node (node (lf 1171471) (lf 878296495538143256) (lf 1171471) (lf 1171471)) (node (lf 132504104607913) (lf 8412553052910864777244) (lf 132504104607913) (lf 132504104607913)) (node (lf 51132995625029) (lf 1112510067527876678) (lf 51132995625029) (lf 51132995625029)) (node (lf 69276682469422) (lf 8117414165925346115632) (lf 69276682469422) (lf 69276682469422))) (node (node (lf 12416393353) (lf 1135014320024813612) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 9371846805035894243374) (lf 12416524441) (lf 12416524441)) (node (lf 8255152219) (lf 846751500763136008) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 999906878006476868) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749213) (lf 131955758227542) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808194401632412) (lf 990890333439754248) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918371161194702) (lf 1062927584633028622) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 1148553160883421374)) (node (node (lf 401453) (lf 954865385248292922) (lf 401453) (lf 401453)) (node (lf 459406749175660550) (lf 12013142048) (lf 459406749175660550) (lf 459406749175660550)) (node (lf 16711999657) (lf 8191237158922709663770) (lf 16711999657) (lf 16711999657)) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (node (lf 11142328850567662002214) (lf 1008923973939626070) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 110514274869385) (lf 1112496871911751728) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960547) (lf 96762392346656) (lf 7449960547) (lf 7449960547))) (node (node (lf 96766755192968) (lf 1008913529384468508) (lf 96766755192968) (lf 96766755192968)) (node (lf 12685090997) (lf 1117024659453181980) (lf 12685090997) (lf 12685090997)) (node (lf 16443482325) (lf 135805524607056) (lf 16443482325) (lf 16443482325)) (node (lf 958547) (lf 8191345257408394657840) (lf 958547) (lf 958547))) (node (node (lf 981886983818403986) (lf 131954483036212) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026805) (lf 9371909869724328706120) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 846751502105542664) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 120954869743696) (lf 16980599003) (lf 16980599003))) (node (node (lf 6778429481) (lf 136355549569144) (lf 6778429481) (lf 6778429481)) (node (lf 12819226783) (lf 891811142040076302) (lf 12819226783) (lf 12819226783)) (node (lf 6913040483) (lf 8191237152325639897102) (lf 6913040483) (lf 6913040483)) (lf 3391763))) (node (node (node (lf 9597689991) (lf 3441021) (lf 9597689991) (lf 9597689991)) (node (lf 131403384938639) (lf 1144052853481914492) (lf 131403384938639) (lf 131403384938639)) (node (lf 1925327) (lf 891816085010481203) (lf 1925327) (lf 1925327)) (node (lf 59930498072620) (lf 999906875724562464) (lf 59930498072620) (lf 59930498072620))) (node (node (lf 14295670937) (lf 131954482855966) (lf 14295670937) (lf 14295670937)) (node (lf 2023609) (lf 9298113868637915480104) (lf 2023609) (lf 2023609)) (node (lf 15101255893) (lf 1062971569863491678) (lf 15101255893) (lf 15101255893)) (node (lf 1859763) (lf 891816088902877244) (lf 1859763) (lf 1859763))) (node (node (lf 121508719730843) (lf 954870336271843392) (lf 121508719730843) (lf 121508719730843)) (node (lf 2361457992901419434012) (lf 1144046261780856928) (lf 2361457992901419434012) (lf 2361457992901419434012)) (node (lf 121510330736797) (lf 990866690986868744) (lf 121510330736797) (lf 121510330736797)) (lf 114852675792889672658419804)) (node (node (lf 15503515811) (lf 1134992877669023772) (lf 15503515811) (lf 15503515811)) (node (lf 869299194305118384) (lf 792718200235491354) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 130307497681093) (lf 8707854072781503954958) (lf 130307497681093) (lf 130307497681093)) (lf 3440943))) (node (node (node (lf 84122371432583) (lf 109964250185800) (lf 84122371432583) (lf 84122371432583)) (node (lf 97318524493969) (lf 7822194192156302082076) (lf 97318524493969) (lf 97318524493969)) (node (lf 6443114568) (lf 1062957276212330564) (lf 6443114568) (lf 6443114568)) (node (lf 9298240007368016167084) (lf 1062970465587003424) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429708439) (lf 1135014319756378152) (lf 14429708439) (lf 14429708439)) (node (lf 4362543129) (lf 9371909854331165917228) (lf 4362543129) (lf 4362543129)) (node (lf 15101141145) (lf 8707502788712033533960) (lf 15101141145) (lf 15101141145)) (node (lf 16712114357) (lf 891820486949388356) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606218076311) (lf 1135017070347386952) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115557138605) (lf 792708304630841352) (lf 106115557138605) (lf 106115557138605)) (node (lf 567506335982895190) (lf 7231817309306648477710) (lf 567506335982895190) (lf 567506335982895190)) (lf 2089087)) (node (node (lf 828759099802173576) (lf 954857688666898476) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 46184320770114) (lf 103358119960608) (lf 46184320770114) (lf 46184320770114)) (node (lf 16040911015) (lf 1071941381091754010) (lf 16040911015) (lf 16040911015)) (lf 3473723))) (node (node (node (lf 25290780827654) (lf 900827138058944536) (lf 25290780827654) (lf 25290780827654)) (node (lf 8855301943827497320616) (lf 9150449837458353291292) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1531287651155091538) (lf 1071965574978715718) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 132507191861423) (lf 8117450194722365145136) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1269787) (lf 900827139535339566) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 1080987067951611956) (lf 1531963) (lf 1531963)) (node (lf 6376087579) (lf 990866690986475528) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 999907975236288582) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293663) (lf 1026943873429831776) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592303) (lf 1071931485487259656) (lf 4362592303) (lf 4362592303)) (node (lf 9371954918370892693662) (lf 7231916388498450808846) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023841345)) (node (node (lf 7315267629) (lf 1116998270368809024) (lf 7315267629) (lf 7315267629)) (node (lf 8486466157489772093634) (lf 120958292295712) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16711983305) (lf 8191246166121964421146) (lf 16711983305) (lf 16711983305)) (lf 3408215)))) (node (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (node (lf 11879702671) (lf 131956428898400) (lf 11879702671) (lf 11879702671)) (node (lf 1646789) (lf 1112497971423395888) (lf 1646789) (lf 1646789)) (node (lf 15906726115) (lf 1071953475719790624) (lf 15906726115) (lf 15906726115))) (node (node (lf 10109185075051814371347) (lf 1116999920441557020) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 1098981675520925874) (lf 8264916051025648255006) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 12618104422856248672326) (lf 135805658841168) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 111830139851395718072385586) (lf 8707863098672456384560) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 33537319477275) (lf 878307492936286266) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504365) (lf 9371972920119112007752) (lf 33539064504365) (lf 33539064504365)) (node (lf 432396697558745116) (lf 882780299124572168) (lf 432396697558745116) (lf 432396697558745116)) (node (lf 17114816699) (lf 1071986461069115472) (lf 17114816699) (lf 17114816699))) (node (node (lf 54979071377442) (lf 1144050657881211000) (lf 54979071377442) (lf 54979071377442)) (node (lf 35738356162593) (lf 135799216144398) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 891790796914212878) (lf 15504007331) (lf 15504007331)) (lf 3424537))) (node (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 26941189365801) (lf 9371846792941266337816) (lf 26941189365801) (lf 26941189365801)) (node (lf 1053962173398220994) (lf 135802303152188) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 139104396091627) (lf 108857020432416) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 954862087519273106) (lf 878296496611885096) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1564839) (lf 9371756731943835041836) (lf 1564839) (lf 1564839)) (node (lf 15101255881) (lf 122054381592670) (lf 15101255881) (lf 15101255881)) (node (lf 8121131109) (lf 1071960072789819452) (lf 8121131109) (lf 8121131109))) (node (node (lf 18144022454295) (lf 1035935129564659776) (lf 18144022454295) (lf 18144022454295)) (node (lf 4575067281746565627932) (lf 135798813253640) (lf 4575067281746565627932) (lf 4575067281746565627932)) (node (lf 8265136760400524181660) (lf 74775381278728) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 139105067180253)) (node (node (lf 8486285992611741450374) (lf 963857191340261406) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115490054320) (lf 891811142845382682) (lf 106115490054320) (lf 106115490054320)) (node (lf 134706081079493) (lf 8781650056275731136526) (lf 134706081079493) (lf 134706081079493)) (lf 3424565))) (node (node (node (lf 110511187435657) (lf 123158389719136) (lf 110511187435657) (lf 110511187435657)) (node (lf 132503030849681) (lf 1080958479038251036) (lf 132503030849681) (lf 132503030849681)) (node (lf 6443114568) (lf 107764153057348) (lf 6443114568) (lf 6443114568)) (node (lf 9298240007367613317292) (lf 1071978764487606304) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 18143619768329) (lf 878307491996762156) (lf 18143619768329) (lf 18143619768329)) (node (lf 8120639513) (lf 1080989266438029356) (lf 8120639513) (lf 8120639513)) (node (lf 1008923978503880856) (lf 7305604282303086018568) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16443547861) (lf 1071964470836330564) (lf 16443547861) (lf 16443547861))) (node (node (lf 122606218043535) (lf 1026937276360065108) (lf 122606218043535) (lf 122606218043535)) (node (lf 139101174472877) (lf 891787497708085256) (lf 139101174472877) (lf 139101174472877)) (node (lf 123710025195735) (lf 8707556835206096961550) (lf 123710025195735) (lf 123710025195735)) (lf 69827243663455)) (node (node (lf 12550791331) (lf 131952939237420) (lf 12550791331) (lf 12550791331)) (node (lf 8412670172896167502018) (lf 107764152565792) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175128805) (lf 792718202181648410) (lf 16175128805) (lf 16175128805)) (lf 3408193))) (node (node (node (lf 113811198713999) (lf 131954482806808) (lf 113811198713999) (lf 113811198713999)) (node (lf 8855301943827363070096) (lf 9298059818845317169180) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14295916741) (lf 108860242059334) (lf 14295916741) (lf 14295916741)) (node (lf 9372026984762366017710) (lf 882802292578353200) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 50031738740763) (lf 1035935128356700206) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665754) (lf 1080987068354265146) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853203) (lf 74775380885512) (lf 14832853203) (lf 14832853203)) (node (lf 2040053) (lf 8191345269503022563398) (lf 2040053) (lf 2040053))) (node (node (lf 288248520107065368) (lf 1117015865977405536) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 4228341791) (lf 98415418540040) (lf 4228341791) (lf 4228341791)) (node (lf 70925010329693) (lf 8191147080333092323342) (lf 70925010329693) (lf 70925010329693)) (lf 70926889590881)) (node (node (lf 7315365933) (lf 963880281084444744) (lf 7315365933) (lf 7315365933)) (node (lf 8486466157489704943750) (lf 135804584968224) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081577) (lf 990876586591518746) (lf 16712081577) (lf 16712081577)) (lf 3539287))))))
set_option maxRecDepth 524288 in
private def p37704 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf442d043df87960f7a1f3c3cb07cd0f961e583e487c70f2c1f14f4b88963d2a25ac6f5096942ae22990aa965b1b9c59641dd8036077408b50d9827a01c286bc5d10d714356225843ea13f140484f50d3829e01c27e7c3cd08263f3a868c3110d713e162208f84a19f11247df50cd885610d429f4f73880a3dca865c223059143262da85bd0d71431e1e5848707cd431622990c384561a02860c3cb083e3f3a7fdc4531ff542fe38c81e6a17700e485d50bd8382170c30450bb80760b227b9c3c51ee51ede15687c910521edc10b50b98e4e13a429e50b78806116a85ac3cb1f9d42ce203845aa163160c22e406d8416078a035c06b001a01b2857c6290442078a856c7350a413d3e156869f1e9e1f1a855c041046e0222854c2e10175429e17580baa14b0b8c05d50a380460302850c1550591427e27f86b8a13b1094032509b827626a284cc1d50591425e09481231b9d1f3e15687e10f9d4256240909389221ae281bc62b206d42461648041045a02327bcc4e70c1e3de4302508f8c1e18342ce85dca11b1b443a74de7a11a04740958de6a11b38a40928dc8a1170f3c21f50899d5a1cbc7584f3f851a3cfa843c93b128e1de44a15085802a021a704c123025e3822841c71d0ed9420639a8638a0ff08c4164507d806e008c031505b8a8614fc38c86db20b50c4e1468393062541e60949078a0f708d479e5079825e048c6e848db917e237c12188daa0ef1cd44fc50758b1a1482839c28d062541c611a862903c541be39887351cb541b614980c0a0d70e8412550698c5a1ae2833c62903c9206e40d869ea0cb005408c50638e6a3c5a824c2350c524122830c3a31ca5417e11a90148f53200c3d4505d8796108c7e7505b890a415682a86b8a00b056c80250598416092a82bc441079614f42498483209d1fe641487f8a0ab0f44315843ea0a718b431586b8a0a308d480d504f887e413631386250d71412e1d08182a09307a400b808ca08f0bdc0f450458796009421083e2a0870eec4d550418496060c105813d011940fe2838627087d40f600e843ea077037405e50398a12045281bc18d03d140d63b38574a06710fc818c3d10d7140be2bf8520a05b0304815c293034540a600b9006a04f10f40f4502588da148a811c5090231408606e80baa03f005c044501d8c5208240f2501b8c521a0a80cc629087d405e27e8574a02b022c809c08d202300dc04c500f819e1fd2806c0a30ea5402e24580bca0130bdc803c62903d1401605185090225400e37a86f10af1400637a86f10add3ffe34686809ffb040c00080529ff708ac0444ff9861204527fbc0bd06b203027fac48b027215027f9c02500d13fc601e841707f53fbe24780bc9fdb1cd40ff86389fd70a4414780209fd307140cd4fe78baa10541fd4fe5846a02227f1c1d501de01a27e7c02708823f3a7b7c4451edd3cd60d48f348aef162c22f45738aee10d42b94fe1886e10f42b84fa38de20e547d1476d8de21db27efc02508420f927eec38f076d3f6e236853c9f4f3e9c14a4fd98bfe139217fc28501f20bfa7ebc28505fd3f5615a82b102c520fe420883e9fa713dc0a781029fa30b041de4fcf890e0f827e6c6eb1e693f2e07880648f7f20a43df47d190821f427e4c12519b91ef62bc85948f0f1e1c3de82949f8f16cc35c4fc5819e11842514fad9f5a0a527e1c3690cb13f0637885630eda0b0425a4fbf895615c27dec47d0d713eee1c683bc9f6f0e6434047f58dce1b047a186fd0f873edc3fa478b8f161f0a14ac28305293ee637887130ed11fb641a87ec9f673ecc07247c5855a1bf43e28fb79082208a7d7c2dd0dce3eba3d7c8170f5d3ed632483be904f20a44134fb38f1220b27d8c7130e9d3ebe0e386fd0f5e205c4154fad9f4a20927d5c39b02c505a624580c282cb0594160816890330e3c1de479f90521e7a407c817101d1e3e3c788190d3d3ea67c4879c9f4f1f7c7d2c8350f793e8e38f876c9f431e3c3e282ac8f5b20a43d6480b9082202a7cfc0e31e9b0ab47a6879c9f3b175c16447dd8fba0eb27cdc6f107321db43b786b3044a0b227ccc40316c11e86389874d040e1d423c4c7890f413e5e14686f10e3e1ae214fc28b053d3e5673d872f1ced3e4e07880689f230df47c7c70d05fb0a1417e4f8d884a01a27c5c3eb1a393e2642087f48eab1c4c3b547538a06044a1dfc7550d461d4a1ddc3bf05620eea7c3cb0f16721ddc59d4f85892a14fa7c1c0a302253e061c7876c9eff12ac1fc4f7d857e0eda252c6ed0949086610c82ad0f6e20a43e443fb879a0fea3dcc8170f713dee0f782489ef30bbc7a04f7784421a027bac3c31ee716b41ec4f718db21ae27b7c623087d3db630e843e9ed7063435c4f698a0a1ae27b3c0331ecb08440394f638a1210fa7b0c1c103393d7e39a863a9ebb07147adc4051eb300b40294f57843e02227aac0170022074c0334f5385d60ef27a8c4a10d3e1fdc7a7c83510353d3642087c49e97007c00b85d507f53d2601980729e8f0e6c38980ae9003200c4004f4586ea0a1418c82fc9e87118425040af8de215a43b640ab815602bc0104f418de606cc1644f3f872a1c7c1894f3d88a6023279dc6f10cf63ce60dd85dc84c7098c1044f3783a2072c1644b2d8dd61bb45964aed86ea0ddc57643af859a0c5c1d74f358b2e172237cc6e70df1) (ReplayFast.packedGroup 6 0x47ae7d087ab038d47a618790baa3cf41347b151e581e2008c0258c3b187230f461f83d3225e123c21583e501821b848f2849b07da0fcc0d684110fc60a7c1658fa0a3cb138c2bc85f905ce0e5485d8ff2a1a30c3c188876a93fb389c8e08de50066473c75d850900e205240a3813d1e9245141e2806f187230f468b8091014604648688eab080a27f423683d6a1a3028c75d8509187630fc013848f07ca16d42de91af21a1478e34185df0d0d47860fe80a3187630fc0c381a105260304187818b23bf03cc8eec0eb059127f61f683ef00a247744fe5145880200cc1e28e27187230f420f8eab07ae109468b914500e2473c1f683ef00a2051c0a491dd902e06b407091b78f9e1ffa259c0210a06028c08b8753072646ec1e68f6f2302063422486b902d61214259846aa1ab0f3486a51798b760f7a82dc0f120b543be8db90ef1d66389c1e691790052207475d814b0056345c03a91671d7e084473691db83a63e4e0118f92a3b304d482d51d78146471a8eac0e90591474e02382c8a2f3389c8e78ebb089245e42c984ab21b215c28e8d0b51d55473e0a58070a39b028c8e5c023238f122c8e351c98046471e07880bca38b1a3c32c51c387a245aa8d7c4a708d543be8d7803321dd470601991bf828201c28dbc419236d46f6242846aa37711143a284970a8946e630e8f62a36f3acc01990ef1d6646be0198e27235e01c28dac4191d6546ce0158050a1df389c8bc8071027a050487751b18c523d8a8d7c141026a37928d6c1e303ce06bc8d5c391047546a62ea8608a34f17641fe51a58036026c05181e91bca0bdc2788125020d468e0c685a0a343126c23684e2a33f086c0f1519d829e01d28cdc0bb0dc602f28ccc38b076d3f962298fe4a32f122c05f51958c42464e30f86b8a1f702ec87d80bca3230fbc10585c30d011476393851ca31f11b41ea918da05602fa8c5c6210c3e45328c4d09f0d72188421f5187846a07a28c2c3cb088610fa8c1c6d10ea146062868311022d45fe340917d84163efa7f7c0271fdd45ee1018658a2a7110c8a950eb8c3a112c34490eaa2f313f42818ebb21a637928bbc0a508d5435630e90d4818b126c1f640bf818a003c05f5175838a014a8b9c6230406078a8b8c003033945be09e90e6a2db142c35c516b888a1954845c7450e7e427c84586b8a2d3170c1f7516788963f8a3e4c20303a61a3c13c461b8f92186a8a0c6230406450289fc025227d45961058f7aa2c71c9c32a51618416457e0e28f7aa2bb3f1c32e4771872a1c7c3b84fc78b723f1a8adc3cd0786106440e90f91d75456621584370cb1455e40787c6a2ab082c12451538b76123c1ef51518c3a1a2432c514f8136041a8a6c47f091a1ae28a5c4f1020d4526275851ea28f0e4483951459f7e345a897c025091e44ba8a1c6db0ea14506221868f0b76196289fc417007a0192391c723062544f6397863ca277005403251399f461a1a89bc5d507ed44d61f183e108fe1b7c2da86b89ec7113c7b15127a24e041a899c48f07c144c61058072a25f10841f0512d807a0082895c72f0c7144a625583f6a24f061c8235125880242d2891c2e5053d4486202881aa23f16b431b511da176018a88dc1c5049144660158f64a22f088434151158ece0b22889c6ff2099444610e82c8a21f1a1c2b9910d8b86442e24d83f2a213087c0455107878a43e2882c4f10209440e2eb8680a203109c29050ff8022078a87ec41f07bd43ce27890f3020543ee371829ea1f313ac21450f78eb23b0287ac4f1020e43ce0048428a1e3170c3ab866880db01b47a450ef9f063792863c441004e431a876c44b21d7175434050e984360b22873cd1721cb00ac03850e388960fe2870c44d00863f9286fc42b0119437622680430119416e05180bca0a30b24824c5d7037d3f4e0a78fd30003000403850358c2608443364fe788320fea7f1c5d507f5073e02187e0839307240e782c89f8b113402180869f7f00ac0394f3588923cd27bfc44121b53d0e22990489e6b13f47df4841851a416a41ac28d20a920ce0118fe29053113c81a48218dda3f1240fc6eb1e6920762248f7e8b971bac2e545cd8dd617322e3c6eb0b8d172637585c890370f0c1eb43db87860f6a1ecc3c307b10c061428300893f1bb424f44a18dda128240bc6ed1e851bee37386fa8dfb1b9c37e44a38dda128a3b0c6e90ec10fce1e283f287e30f141f843ef878a0fba1f6c3c507d90ebe1ba83ae9007114c82847e188963f9a3cbc7e10f2d1f6e3f087da8f671f843d947c990521f223cdc8290f351e4641487908fdf20a43f7479990061e623c9c8030f251ff640187fc8fe3200c3f847e990061fa23d1c8030f45202640b88088fcf205c3f34815906a206a3c6c8350f19201e41a88328fa720d440347cd906a1f4a04fc841013d00d642080348f4b21043d2469f90421a7a3e5c81f0d3d1f2640e869e8c37205430d42ad8f9a0ab23e3c7cb05591e6e3e482ac8f2b1f1c156409f8f2a027a3ccc799013d1e5e3cd809e8f1b1e5c04f40358f1a00d23c8c79100691e4e3c98034a1b700941f14fdf87963f7a3aac6f10ea93e063788f8087ff0f341ff43f7879a0fda3b4c6f10ed11dc637887708ed71bc43b5446b879e11aa1f0c3cb07c11dbe378876e9e731bcc79c45dd8de617721fec3cd07f90fe61e683f88b43)) (q (ReplayFast.packedGroup 6 0x480e6f280a31d7f04d48e34ebd8356361c2288ebb078a027c01b8e271d7e3af43e48e6d03de43dc04d80072403008c078848b23ff109403480c1038241f6149819a839300dc047821f010a05540ac81c9059203bc83e51fd8356361c04f84fb806e13ea61ec1ab1b0e027c01b8c3b187e05540ac8c3d23f7426406e8068a133073484c51d581ea47528fcc0f501da41fa8fbc5c30cd11f2604787c8a0671cfc8ca90328f93087c3e451f589fa3dba7abc0871eae02228f8c3d5127908de11b82390591456e2c9853ea293109404f507f845a41fa865c15f02c20b227abc39721953afe0d58d8708a2114c75d8ebf1d5713dc68bc613085115762c0914889f7023c7ab44b1826a028c08b40c5896211aa04fcd171c4e06ac6c3809f09f603142ae8eab080a3acc1e6915aa3c316048c6c4eb0ab115760628d171c4e13ec04f81ab1b0e0f2c2ae8eb322b71134021881d07f23aec24d858109d6456c09e8558a2b706ac6c38043089a3f14046821f013115761e58e27025606ac6c38c3b187e00b42ae848f004e028c1f083e523e610ac21784310b463af40fe915b004200fc020902d009e30f40e081c5023239b418782c901e61c0c271849b043e078c045826b0c1a170c1f9502d81ba0134816515b83fa028c713812b0356361c0c391e1033a04640268c3d9c4e04f40ad81810b023aea2aec02d078a389c09585110356361c6f2813b09e2123c01391f307c20f9475e84310b4607f42ae804f038a39b461c800b020e061c17b821f03d130e604d800701860a4c0d0455d81ba01348c640c59a2e389c27d812b013e06ac6c38c39187a0314755881b07b23dd4238846f0b52157475983cd089a010c40e83f922ce3aec24d8ebf0b0213ac8ad85210c32155c3c78759102320c439c455d9a2e027c27d8811018b389c09581ab1b0e0f2c0628eb30086207475d858109d6147c236802723e60f841f28ebd085e168c0fe855d014600840c391e103420464149813d018247a606e81808abb389c09585111bca04ec2ae40c58a2200b47ac8051038a0374736848f004e47cc1f083e51d7a10c42de81fd23d204ec05180c1053e0b9c06284e2a3d3389c09589ad017a295412891a4a1430b24381860e8abb389c2c0814521ee060404d903a89f7345c04f90a11d660f340d58d870086207475d844d07f2126c75c90b51d56459c75f855d1bca140c27d91d18b5a46d60fe916f8c2618da8b4c2b102cd43de0a284f702051576713814509ee43dc2ae50a19d72428420291d0a1433ae485a88119d563d747ba8e6d1d7a1a3c0168f5907b207042d191690c11027e8da809f1a2e107c75584011c4e0f0c1eb846f08e20f6461c8c3d005a3d6402880df214203dc2d4818f00161e6440887cb09de0fbc40f91458c3210a2877c239202942868508e271a2e04ac016805101ba3d641ec85a307860f5c23685110356361c6f2813b09e23d740c78e6d00161a3c04d80bd001a0044877821f011a04f408282f704060782877c42b086e45ea850cf751d7927f601f8041059120d60ac90a0813f027c8da44fb9ede3af227cc4f909f6185623b85a58fe21f2a17dd195087d027e75c8d170356361c7138c3f0b4a111404f811b023a379428180a31f06122c8dd853f0c2a045c2a284d7097e3aac39f80bd08d620d431180110106078c7ae82031cd9027e68b802d078a10047138c39187a107c75583d71eb201441ec82db01be1b2c2d481c3031e002c23284770fd61e3c04f8fa109f6050c17d81048c2b122c0138f8509ae02f22d2cebd005a0f142008e27187230f402880df083e3aac1eb83d90d9616941f68461094211dc3f5878f0c2a13d627a84288943118425084770fda1fda1c2c443225d06ae8778eb91c4e04ac4fe8c39187a10940d58eb3079a0e120d5d14513fa1094713806f187630fc01991c11e9201c48e78de5027a051c0a48ebb0a12008c07880a323e6046475590e70356168c8f4870303aa183c035868f012906ae1ed846d13fa45140378c3b187230f461f80230146030487380170416188c18781e3217607ac14d81aaa1cf01948f6806893fb389c68b802b21de3ae48e78ebb21ce47c44fe8eb3079a1124255881d07ee00548b784ab0892142408c8579072a1c7c2ea876aa3e7110c89951f19c4e00ac0958c39187a1004028805301be03848da91cf1e920fb403881a7029205d43e787ff0942205c276851ea1cf389c6f2814121cd451671390ef1d7204ac8a28eb308320f3461c8c3d23e20e1601e881d1d76052c2c084eb239e15642ad80750302060c28f8031005e0e1416b84610f9e1ffc25151f1a3e2389c87791451d6610641e68c3b187e345c01591cf1d76112428484ab103a0fdc00a800d008e01148f98447087e1754038813d0c5a04642bc830f0ed547ce24783e50b3a47cc0ae82c901e6030417384e2a3e714248d781190af20e547cb82c90dc203cc06051f19c4e43bc75c812b1bca13c40a08001020547b60e98094a3cb03bc85d41ab80960304149829f0342068c16581d503563e8403587ab012a08f40e351459d7a45140198e27238237947a48071239e04f40a381491d7614244fe80a30232479475591ed08da47be2d683daa3db03c401180a3009601bc61d8c39187a30fc060829303fa16b40d081a303560704034806b061e025485d823d0596) (q (ReplayFast.packedGroup 6 0x4cee71c8edd1de24ce62c7845ca66f13c40a08104a66b1ccc19e504b825a412a999c04322cd4cc60999004a65f028407480c0a65b1144043532b8afa117291fc42f247d4ca601283e4a64f1cd4992c6130c714c8e142837f0f9d4c860d4931f8b2e172a7ffc45304563ffa0a4c14921c94c7618481e4a07b1434186903ca6371874222924f210610fa8c8c033232201ca98cc3a104994c5e278812102054c56096858109d642b2989c487259d480e2758581239e052c0149202a52f00cc945807109364a5a31fc445087a18fc2a243ef805a0fba31ac7270c694c460958520a61f02a4235530d801a207234bc3cd0826207223dc3b304ed11d623d869708e94c2e16880e2a613033c40b53078a2a1b1c23d53058036029c958816aa34f011c8d351d3808a474a981c6d705ce0a7a97dd2fb1cba160c72753018736046297fc15b02314bf641786fca5f7163c2c38f18a5f313f4224856ea57f1024015807300e2014c95f80c90706069c97bc2db1f3d4bd607884e6a5e700b42028050a5e3006c00880c0a5df0f5422f52ed84e60eea975c46108ed3d3e2cb8f4ea5d3010c22683f8a5cf033c2505137889644da972c26d0c1d4b8e17583b8a5c31bf43e98824a5bf06540cb8340a07b40f408b52dd88260f7a96dc40908b14b66204845aa5af099c1dd4f8d818200547c652d5823602fa969c21104914b460a790e4a59f11041ef52cd935a26bc1ea89b2a597280450583d514354b2609c80be8df71b0437d52c78a5a1b6c3a652c58ad20e6c3b752c38dce0b7c064879a82d30a2c1488168a58308240f352bf8812014295ec02b005a2e5a95dc22f04660b2295cc5b50b9e468a904c70d06fe482441152b78b66427a95ac6f50dde138206ac0d500414ace147818d213d39c60f781f91ce101de0158076a5630e5c1c99006a55f122484f52ad8f161a7a8a4c6c322914aae3e88830a55310f421a92a78de61bc433e52a5806600ac68252a38056014a950c01103cd4a7e85d8068a53b003c00680da87eb12d41fa84e6a53710042d183e4a53307dc31c5297827a15c294ac04310394a4e09284f10205151e01983ee8a8315042178546a52310f408781e8a51f019403381af23a94a363ac855aa51700cc1f652898c46079a943c4030aed4a160779283852e02ea940c431085e49fe184927d822e49ee00d81e6a4f300b41f65277814649d618481168cbf1afc37c46578cae10c432f5273809a3eba38bc0211fd606d416447158e2a1c5c21f5271804e49be20991f2a4db107401e9166a4d7100c22c52698796110421f52678e261d32932c6c30df9498e1c49072a4c30d641dc525f80861134044432f8d8e0b5c1978294a4bb38d43978e38a4b70e6433a8754a4b31b7438c907305620a7a92bc6710edd495608583128c8f191c29883bea4a7187432d52518e261db2817c4eb205d493e27e844f087d493634584530d01492e2be84eb0aad115e2be84568f5b1eb441b52498b12115a923c7270a7949162359194a4873f842b7839b0ed5470e30e91c3087d481e01684eb240d30fe61f8f82a48300b41e1805107da116406f858507ae128436583d8a47f10f432c523d887a14fa91dc47d0912465291cc7270af614f291bc12509e2147a91ac6ef0c0d464e32f86590e2a464a919c5bb218d45462dd9150a463188430f849309061ae2917d19b0d7148b60a58074a457005403452298a1205aa913c61d0d054896370829ea44718a48c3522181e602f290fc13d02fd4276078909ca43b168c393865ca4371c64839521981ba030290bc1f11cd948561be8218a42700540604c3d8a0e30f2908c5070a0a16da907c507087d48360198070a41712bc1fc503b903640ec028520789de13b420283ed00a2032c903503b88da40ea904c7d105f9481e40d83d907da0fbc23885971ea1481620f9132813f123c04f52038ab2126c1fc5201842201d28fec03d079a106c40e51d78e5e1634292514985a61bea3d6c7ad038d3afe2a1853f0db61c5435c4ebb8832459a75cc0431d670f3420c881c9c4f1c7c1ca876a9bcb04f48724d87823243442bc4c3f8726045a2dbc5b70b7e1ae261ec62d087d30ee0a090e48357121c04fc41307c101fe713809f004601fc08d811d025637948eb8eb880ff027c01181ab1b0e01fc2268037187630fc75d8eb922920fe47598833187a0234257907e9d6706ac6c3809f006e01fc2268ebb23fa45246f288330276008c0788eb29d77027c01192030356361c03f844d1d7539b62d6916e80ff027c713807f023604740958de5239a3ae203fc07f013e008c0d58d87006e47f473681ef24023afc75c80f1084a30f4034808d0382455275fc0a3013e008c75f5201a3fa027c01181ab1b0e00dc6f28ebb027603c421288331d673acc87d4ebba3fa39b40f7809f004606ac6c380371c4e03c4245842510663acc90080c1000e061c14f90f700421b7475d842d087246962c9853c9d6706ac6c3809f006e1094419802301e201a47138c3b187e026c05090f720fe3acc84c4ebd888a1962759cebb02c240520e4c13d1f0501fe0d58d8708a23aec219809f004600dc7138c3b187e3acc75c807f014600840c3818b039239b40f780f10aba11b48ff407f8356361c7598eb9086e027c0118037027603c42128065106601fc8d290fa9d67027c0118eb31d7a) (ReplayFast.packedGroup 6 0x4f541448285198a30b251bc287050630640f781a0946b0ce41028623036a11143a5865b0cba3edc2ef85f50b7216cc2f983c3277a00a451a83fb07fa008c09c843500d212f42a24a3585022d145de909f026e49fa0dac4b3266e30a40da8fb718d600f49368b77042246747598ca4836b12cc99b8339040a188c0378bc706124c740f3820b036a3d24635926d04760e5c099939293f728d44fd8781146d12ce19c82050c461a3c25987ad888a4dca259d3371f6e2fd463584b305120a1408e93e28967107401e83cd266e2d240e98339040a188c5e38309263a008c41980a302664e4c10e806901a21c5a19ccfb706724fc422293e927922fec1e18289050e4f1c0fc800b00562d5c5a6850321aa2ddc108824b07462df219cc04b1f6e4fc49e48bfb0c5e4cdc1e1806f05120a1c19c81eb001600a43d684b317c91eb6150869b05521a641428287050604a49dc833f066e0e940cd87ad0e6d0ce67db862327e211149f493c917f60f0c0378289050e48740058029067212ce01183cd05022d0c5d88135014612ca19cc1f9050a0a0c60c93c50b4619743938c7b07460ce290ec285050604a40fc93c5243a0cfa9f8d3e927924cdc9f7cc2927722fd29f4c20327d14f1e1e18289050e4f1c5af53e9a7924fa45b684450d1e4fba5b6d33707860a2414393c716d94fa61018fb703a64fa4222868f27924fbe311865927db168c9f5c1f927894fa699b93e518d54f269e4802b16b64cdc6208bfb1772473609a91cca7cf03440b553e5807a31d2662c14f19892fee9f08bfaa7c7050408053e1823a048c5eb4bfb9f6e4cdc14482851fa604040a08bf517f62f949efc449079a47d29eec3ab04954f6e1c5823aa7b31d2c88553d78c461d2c32e51c58b4647129eac1ef27894f4e222874b27a3188c32d53cd8c2619aa9e5c6650ab54cde9e5802300de3edc07893cd266e439a8f6c03d08363e4c078802300ca01bc8f653cba7962d949ad8b50a51b15fc946509d80464272941c0f325054ee60f993b8a79f07ac857481d879a20729e6c3c300524ef29e5c3c305120a1c9e353c987864ef29e3c02b00154c36092930ca0b7008c82d53c388da206a9dfc22126394cde20093370aee106c632533788362f92986c289050a452a7dbc3c300664ef27b5cfb70cf92dde5bb8c98998b13dc0844cbb82564cda657d2770612196c32c91810a16079c36c8f6a98eb106c7c94c598b1211725bbc45b195e3164204840316ee31d48fe8cbb27861172657d3bf0796116c2008cc508ba16242c18caf19764c340d553c5850e0a0c0d053c38b063312899c02722654f060129329097a01a2806c1352019436e20b90da9fd30a1c1418fe8a77f31d401983c5277b0a24143800aa7770a1c141819aa7730a141418129276f0e8419b51c7880e0fba8d2c4fd2349442e28181370a893b1e1008303043a0782760c6231d6f0c0c0f24eb18b86442c2b84e2f84223dea24fcec11c5e116c24f8eb108063b1c75b4ec5a3aa01a268dc0f1238d127e717849f1a3641749ad8ec49d8f3b1c22e53b5904e1f529d9c01f03c53b1e24f8d1b0b0a47f476353b1889210fa9d7c4031ee94eb62048f74893f127c75893ad08123b029d6c45b1d814eae05680209d7b188c75e53a38956106489b539580863aea894c02b239d43c62758520a09f13cc818c78f10621cea765c3cf20613b2636e91229b1f116c03f45278796120c293904e9893168c8b7449f80fe4eac75b845d093e363c0218e2f0d2e1614763449f893e012c0378090988f1124255912921e215ca42dc0430d2d127e20f807f27524eac75b849f1d96112c9998f4b0c521f842ea87cb1b1e00a410493948f9718a43468f76893f4ea476481fd1d6e311c62486130c6e18e42d185ab0b4e431c9d18ec508524cac39683c71d8e1f2c25587fd093e216a9d1c6370c7211742d1851327454eae859807ea75316ec24793a4a74f170c1f753a5888643f29d1d0c71d894e86221841322f14e7e31181e28e47009420b83e0835711040d5410f821e1c8a9cec1eb03c54e6e2c28458a73310149455397814604629cad13103c51a162d190c68cff1a1421b867ea727028c0885391895a15c29c7c70d0e751b3636682949bcf41e46f3538d8aa24c229c5c51725d54e2606580e2a70f1f447c75385809a071a9c1c6c905294e06170937f8dba0a7a9bec70d1fad4dee1cc876ea6f3201c41247618802206a387c70f0ec14dde2d183d8a6eb0e341dc53738e96196a9b8c85f00413f761768fdca51f0e5c947536f887a49da7e5c0231f954db61ae83baa38f008c91591c6a6d7161422e536983823dea835c24905aa092a0f6c1ed20d5018e032860100c51fbe3f787d4a4eb140c93a53678e921ae27fcc503026e3fe2582c04d02ea2c129b2c1c503de09329b1c2950d9e1b242915277826649da970d2e10b614d8641286fca6bf010c010535da272401a9adc58b08b94d6621d8686a29f0bdc8a753578cea1a4299ac3a326694d5622680431f8a0fe409e849b0ab14d4e3148686a6a31124894534f89564be26c3c4ab0a1200546c3534588ba38e49a28edca69b00f4033534b8862079a97bcfbf034e00ac038805101920e0c97b53498876008294ac3cd25294d1e017814700e14d162c78ef0a68703c403553418af6117a99fc1e10036045a99ec0dd00a9)))) (q (q (ReplayFast.packedGroup 6 0x10c1ff463f888a195c31f865c970b15f42c48d4c97071d2c32b4b5b99fe162467b4b578c4645ea5a4c409080633ca5a1c5690ad613823d8c03f02be12b405080eb01b51e4e73385831cbd1e462be85891cc11cde37983fe8d3b081c3d6469b888a46221b8c12b0ab90ce62158338855713dc21442a989e213ac70042a789ee051408242a18c46087c0f24289a5de1492143c623043e4c720eec28b051a0dc20dac291051a045a0cfc5850b1e3c9a01ac1b5033e2e14154819f006a06d49dc82051719067e0cf82a9188200d40f582850506077439b926517ad077601a81eb1fd20a9c1e182870512002c01482a10502046c9f082ab27722d0c5d88503014646ec01181dd23023b2c01042ab82362f5c5dc936b200a3112154c035055200d41018ca48553080c61042a796b64ee45a842a18542067c620823d054e1a6c154803503d60a1434e42a9a6b62f5a150c0350542080c5de42a1806a1e445a48c2117a64a1c60c82a10096102404c84571f8a056c61642a187860a1c144800b006a07ac0da82ab05521e4c3d882a10552071c9dd4b49840600d2420c13d0eae156a3c8c2031851067e1028035833e06d401a8b8b170a4ee45c68791174221045cd4791836a00d40cf8b8b170a02543c84841888a06d401a874b0d322e0c95c8145174e13f4311865d0b4611741ed857b1fb51e46986812b17064ee45c6813303de26a239bd3b9264d1a769dc933518151a6e0978b4917ad1a66281927682a714348b640358e6e00d42d1819f02a500d601a87370b46067c5ab874b088a168c0cf86990b464f5234cc3c317a61a645db92b9277a0f640a280290802100c6458c2c8d33122c88540358e6e067c01a85a302a74f542d193eb182500d639b819f062a21045de9259249a00d4641930d178100d62d183db07b20f0c9de81b505560aa4317840908061e4401a88370f3a1fac34e82ab05421a6c34c847701ca162c0a981850e730eac39c48418e6e168c0cf884116af4f5461048418b46067c9ea80a302660f6420483db16ae11b48e447a783ce451c0f1473797ea1e9c0cf8c6b0a22067c0da82ab05121a6c1548699050a0a1c141862f078632944208bb903e6002c9dc8bb127c20cdc19f83a30e6e116c85b883708121e425dcc3c317ae2ee495c93bd028a00a4622845b216e100440e8c36a64f0cdc1d18c0aa4cb4ce424f48418a06067c6528445014604d408b900524ca4ee45a1845d08b615ec2018841089a2f92932cbd726d63112652c3c317a64ef4014936b185a116c85b84011917207460c4c7582b640325fac7a7033e2fd4635cc21188301fc9dc8bec97eb067c3d382a708ba16242c58c0a979b006c0884bbd976e4c3461447a78f4e11149eb47a78f4e320c5f6930d02562f0409990051916160427585210e4e49dc5a0c42f087a19723d3c3c30f4e4c345a08bb1277a00a4943932b0aee2ef45e68bc7880220725a0c19f16820a14099862306124c749c9807d03de27425a0c133200a4cac61647a787862fd43d38bc725724ef40a28029194a116c85b8401103a31aa3d3c133200a4dac65242a7a7de31020a9d265261a0aac15082a9054e0f0c095858b277a148494384eb0f2200d43d3879d02a603940c0419f8d1e06d40cf8b41171a4fb40da819f18ea3af45d04c75836a067c63a8b418d1e067c0da8b410502188c3d68ba1261a2e0c982c133195f4a0465752b985120a1408e8100a50b1144046527f885610dc32e52618dea035c164437386da042c1b952358de648d259fc1551e6d299e170937489f71754760419f8c46087c0f180170d1e49840f284fb167e067c13b8a670b464fac5ad921d88120f62533c2830cb2195c21584450e3228d4046925514ce2d245eb812f17e92d26094812b18812cfe5f6921d00fd067e0e08b3f0b46067a59fc21f0d1e498431181e3002e079427d82810cb2195c21584450e3202341c9831302aa3cdc59f8b43169249962048576a4c3188c0f2931d24ca168c93082770382067a930c28306920d1c1a1865b14ce111493052658506196432b8445069e0d545339261a49a49665d8930d17e94936095811d178d067e1438283033d48760949258972b179413b47c9876609fa27dc68f036a1f2427d8b8d24b204a45c244fb8d1e4f4c3478b9509f606d43e48c75a4c22e325cac1b5174249342268c83216e31aa27dc4fb24ca1a3c0da921d0786074c5c293bd00522e6c9438c75172932be05181330c4632ba90ec08f2439499634781b51742023c27d921d8c46087c32d81e5069209ea27dc1b50856487492684fb171a1a3c930c12f24b30a1414181f927d60cfc2d187270cad493627d8ba0a43b06d4217842b09f62e84986927717052c160b98b04a40b07fc9935135883e44d28d7c6cf2715468e9828164a33b1afc37e50d580464a127dbc2e124c13b06115924c8b370f242cd479985121e623cbc2890f2d1e36144878c998b08147604bfb871a4b8a5bec023265d1c3e1c0870e8c5718ac95c4b6d804e48125a6c34f24b12d161699264946f14148d7409f804e027a51ac35b270112ce31591a2867310dc32d41b5836a0ce41028623146a12cc222874b0cba168c9ea8b5725b2308251ac339040a188c34787ad09672db40dac4b30672081431181b5088a1d2c32d865d0be6168c2ef8fb7146a28dc01e83fb0892) (ReplayFast.packedGroup 6 0x114c5b58b67046a18a480381e3202a0e4c10482c9052e0d1438180f305e9053602d80991fc9043602d8c131a763d7477c4109906a437202dcc1300b6043408492171ca10426078810d1826016c01b814d1c9a16b42128bf317de07dc1ed82350c5211b479e8c2d027a373c27b810900464abc06081c12055053601b81f7046a053479e430187560612086c0f100b607dc01b8c13021a16b48b7940d1e450436180805b0b5a0f6c2368453006e15240fb8023255e07040ce81a3030e0a4c0608b7d02190c06609805b060207dc9c0861b08a2405410593dd242e3c8a180c0f1084a016c01b8c130602186c0af8161242e326c64f8c368c37485c78d4301806e016c0fb814d0046427495785ad23de01f40e0819d034611b40c38293200e2f5c060414d82be058495c81c10b5a47bc0d1846d05264d4c84c82912145016e60983c31c9e016c78f861b257207040e681d509ea008c07881ef192a32441e18e9f1e260dc487c846f08e211b430b869f0f1e1f6c418812b09d616042908739029a051470183010146030405e829302664edc03f4739a0961ce40c14e9f992e324c842937289eb186427a461b9826186c78c4d0f8dfe1ae230dc451006e186c80a820b26d24aba30dcc131a1d016e74f861b01e2304c229805b20bd4f36281811880b700dc02d807d2139016e72781ef08a6325c64980370112016c95c81c1039a07540ce8835000e4bec701405b9c9e07bc64b8c93006e0f549578371038207340ea805b1e2620d49b9ce0325f6026c003848b20fa030230dcc130786206c1ec85a90d96114c82f8e4f0cc2325c6498c95192200dc95781cd03aa20d430d52fb823a43da30dce03023a43dc15582a708ca1c4430d4e9f98263c64609845320be343e64b8c9326e5304e1e1845b080210242018c131d3e34146868043089a0fec40e93950b86342c2a58d0e9d3f116c2008c1325f64f341e18e9f27ae113401b83fb0b86500c2a58e1ea807304c9e6936b27af47f470d93d708b93a7e8fe8e9f26d638729e6cc1308b6100c9e4ce15280a117297dd39508b6100c6098e1525f64dac74252fb88b6100c6098e15279219842d681fd0c6e47bc308845d08da5042932c6d90b81152e3098d170a9611727f1c44d0802010c7f15147a2ca497a609c45b0812100497d8c130132451c021844d07f6497c9ca85c304164f3467e936b2805451e609845b0812100c9324c13a5f6116c20083c3006e304c22691fd07f6170c9ca9413282a11748a3939523fa1e4aa0ad2171cbd504e9b5845d0b1e485c9ca91fd1e65451e3098d170a97152c3344c1388b6100c60991471826116c2019401a6d6500422e51479c8611742c18e4898274bec0fb845b080610042d68c13242e47bc31e861108da1c9c22e857b0a2a50447238e41228e13f43988ff51c4950462bd845b080610042c78f0f228f114401b8c7d046a3cf40b080f1228d4fce07893f2a81b0eaca0652fb88b6100c20492fb1a62503e67d8eb928134dac6a452fba81247f422e92fb281e1614732540fa81247f422e92fb1e61502622d840328123912a06c24d28170704957540988ba163c78654078b8619aa33dc67b25f150162c78e8aa8073ae46a554018b1e3c2a9ffc2e105914ff6146828f200d4fee38184e4a7f34aa480153f7852e02fa8c6c49b027a46329fac6f50de215ca0fac1f50e6a18f29f9c48b09cd4fc611a8680824f1cd409385209fcf11347f353ef8dde13929f6c61321f14fae39385408c2b380c17cc13d2019047e08f90f7054e0be404e8614a7d3037405f53e38786481c2144f5188e211bc7a84a3193ea28c49f0c38f0edd4f1e24093c6a7af163c75153d5894e1ae29e9c14509ee156a9e4d3951d0d4f1e0528a368fff4c8c3ff484188a608d4401884101194f1683f81e28ab3126c2ac4105827a04129dec2f70679169623085a525d5203640a880d103d4eee40588230df948660c0809b24314d4e22986f10de608d49a941098036026c08453b989e2345a9cbc291051603029c5c02301d2028405e5381806e41ea9b9c03702be058499bd099255d4cbe077829725914c9e8268682a5df04cc08b52b9806e4aba762c4251d894abe2128f9281b703a405080da97af034c5eb5085906a40325c5c44d17153fa67f48405242e3bea840c1f521014026228815b210a04627f4d2171a7904268048108985b114c11a9015006e3fa40ac81550412426418481e90022062c61652659692496622e858f1a6947e627891f8a49b163477e51f98242147a8ddcd07080a3a028c4c23902c23cf28bdc18b2091451e27384df0e0615ac93085d70d0d43be1d585870305419600890069fd300dc22982350c523cf40f1815502b200440c59099185b30b40344fdb804603c47abc0a31d7f04cc05e4ca58bae1832645c0a7023131ae8fc8068988b140c2a24c41806e427261bd0991f2530b607a91d5106a43ba5e9c48b17a515660a284f70ab130a63e68794983314249cb4c138b5a07c431b4bf59d7e10fa086c235200e405408692b102cd2f5e1c9810d02cd2f4e5e9853f0e92427a5e9c543255e15025e0c129030513ee30e84fa8963140c2584bbd8b1a2ee61d28182976f04a40978e4a97634e5c09d4ba789e204942904ba182b6419479e4b9b9a6a160c6974b8d885e10f432d404180823d5a5c5c6f30dea)) (q (ReplayFast.packedGroup 6 0x3efc038800b0426032423282ad0f2a1e6440a80fd2289357e7ba845b1b5d346e2c18dc297231ccc292405583f2015213fd2a728a509d672b81251ba903a60c680d1245d015602a827f04ea03a45c8807e995f4ddc5ab40e983a6008c0f583c301d21a3c65783d707b211b42d1865706ce3e32657c68f03d60f6440d85a308da48fc32b927701e2515a074cf7501d2046c09981391496380c8e08fd31df247f478c4a4b8aee11642c78f2a81d3074c0f58f75195e03a452583d881d3008c08e812b1c1632ac65680a324ee50b4184918121aa10f4285821d0436079c164818d01d248ba657c1d3084a346a13ac27500a92e9610e8cc49557142493b427584ea01fc555868f07b2168c22c946928ce38a25c7c02900e52aae7ba8e2c84eb074c01181eb1eea116c727868f17de2fcc311869d1c9609d45f98bef023604946578dce949706542128a4a84ff01546af827f171e01fa13fc1d3004607ac7ba845b1b5e2e7c5ce868f174a09d6555827f04f209d46c54aab83d60f0c1ec83d70b4606640ca846d247e195c93b86231b120d9c1aa8aab03ce017c9784d89a8ae017c5254ba583d6046c34786230d3a2e926afcd6303d63dd46b48d5f1b11362e1d9911d01d243a26c4cf7507b2168c6b7868f1706195c6b58727051216246b94d5f83d635bc347946080ab516402a8d8e972311642c7849e971f07ac7ba8d8b0d1e2e3c1ec85a30cae2d5c39384451abe36225c7cf751b162e3c5c8811b02564d046c44055812207ac7ba805508b64cf434793e90c461a7469b83d90b4648fc32b92770e4e338469f858d174d4fa634781eb07860f641eb92a30b4611b40e0865704fe46cc1b0835b27d14cf6a2e83d89ffb04740958e030d323c4a6aec58f1a8d015604881eb1eea116c6688daf1aba1a3c08d813302720f646ad8dab0b46065427886571ffa1c9c02a81750a414a062d186570e4e0a226afc58b051135767ba8d5f0d1e07ac1ec85a316ae195c940819526792e9608e812b1aba2e945d18cae9abf357c1ec89ad032a3d6420c8da49abf04740958d5f0d3236daa2cd4591b1d4d06347844516ae16cc2dc9340a8d3162424f5467888a2d5a9a0c623088a427c32d873f0d7212149a0853ea8cb1d2c222865ca8b351641ec54638bf2195aa30cb89170e188c34e94611ad648fc5c681250b6616e43a0916d1aa9517e34786230d3951660f585a328be51645c18195254633fc67b924919e951667ba94589f933f2467b545fa8be168c34781eb0cae1c9c5c1923f24ee35546b48d6b1ae616245d3533d87860f5c236933d28ad51866b5812524ee3552a2fcf751add517669d8195254545663479158a8b30654a2c545ba78e1ae2a2bc623017e2d340f3801b28ad5166951845b1a75515e00880bc97071a3c5c1463f8e9618faa2ac14b2419479603391e500d5514e1648c4104fa0e3c3415343884a4d0aa28c39302d53e360788f8ca87f4c0c0604c41844a50fa047c08f1881513e0998f82a89b0ec485d544b8de61bbc306544983a64f92a23c45102b6021aa22d00d288704f49064275843a0ec413a4f778c523ddaa20c20b00e950fe11482c8a87b1a341108278a4eb04dc93a543b86860ee2a1cc2012859428679b90a0a7ff0a2c9ff54378442401aa1ad1b321ca05d422c501b8442406aa19d0af002e3cf2a18c347017550be14e8297264e0b22a16d277087a4c72a15c21f21b90c4e18990aea64f1d9c9e39326a85350a477e84051a7d50a620184091a690c4e11590071006080438f8312a84f1bbc2e08604a84b0a3414781e8a8471c9c1b654218e624c92a0fc1fd223d50763979324a83708841008276a833080485754178b82182aa0ac01700220192a09c03d07f950461e190f8a80f1ac43a650cd8e861d2484f86b908fa12a4866846b002a0fe2259c5d109655016378867ea8070a5c16453d78e06474a1b5c28b051a0daa8d4c41923514f0e3988638a76f474c40e53738b4618ea9b4c15302314d3620e934ca43343c436c860ea37717bc3e550f18c1e18342ce85c0a1c3112c2ea87caa14703cc24884e69f7b12247de507580860fe2834c12b2059417e08e814521dd40b63979074a0574bec0a29218a02b4f0c29e4fe98dd21bac3344e9f971631ba736c1e9206e41a2616cf3f1e85304e2d68e4e8fb7160487847398a122e82086c1390a81016e609805b1d2207f4609805b1c2e043402183cd1d2216b47ba8401103a3a3c39c80991fca45bc749473980463e4c0e0819d000e061c97d80210146377a27cc4f50f1d0436609805b1d2207f4609805b021a3a4c7368e90821b304c02d8e9103fa13e411a810c89f3304c02d8e91006e46ec7ba410d88a6405409e8c1300b63a4470b8c271846308461280890132109495788330382073441a85ad23de377c0ce81a3023a001c0c486cf252613e4081405b821a016c609809924be082c39c87db0c26010ca038fe68fb7304c02d810d01321ce40fb925f04161f6c72893dd1e451f6e02d810d0132438239ccd3b029b07bc92f820b22350436086814d00b6304c7f48f748c370a4c00a800d01810bbe38182f4829b016c04c90ab029a075c17782e3046a18a47f28015001a005c05d900703c60d44104414d821a07dc0a68015001a005c014803f0c363dd42d681c523de013c236902c8c37304c02d80992156) (q (ReplayFast.packedGroup 6 0x15141ad923f014a030aa35d00502b60c445d851dd886a151208fd179023d198e00d80110cc516be100911d03ca006c008818b0606030c05e829723b9047e08f840507a63dd42d7946a823f45e420283d300fe3dd408f946b992e0772819c4fd0b26400427e844509164f1c8d287452065519e2c7858b1a8d51760478b6b03b946f605491bca8af15d425b8578a7c7056c0465243886e164c2539242a4ab02a451b5247a13e491a8bcd28721ff100c92046358b4618d286fc3df07ca10c487f503b811a095c043501f8a2a3c5a76ec623230932be0078a36992b0bdc1504c9188a247d25c1c309263a078421b901e969b4ce46a84b3f83fa1a16342916e94bf0bdc08c4795888616ec3478a5308fe1e5252ec46d14a7110c20f91788ccb31440ee44f9a67234a21ebc58f1a510776332945703ba0f5c27c466387b2156c2d183550cad156e1ec881b0b4611b432b8b4d01850f5e1eb85af0ab5171688283d9027a168c8ac808c8b5f081c01684050d1e0a849a0801b00220f642d1865706aa40ea2adc02d080a0f642d1868f043e0a849a082030036005c00891590cae023438c92552075047e20283d90b5e206c93c846107de17143758035005a0f142ad811e87af00b420283c51c9e324464a8f1307b20f5c2d785a908de0fbc93c855b80a2014c9f192070cc6037c0c786191ea2002c34f85810f2e05142ad44f9811e33d469d8d37025613e4103821f05424d0414382f7002e338415391051a7204f494244f9811e33d469b812b16ce0fa4330807f03f21a3c10f82a12682080c00b818b031a177452984f908020f642d191590cae0234393815b0fb634e2529c2f719ea34dc0958ce102763cfc87a8a5d0cc6299227cd341031a062c2ee8017030e006c10182a1043e1a3c187831109f2168c2dc819d03420f6c35c81c1052611b4285846b211e131c97844f98d1e45643048b3f01190776332945714a6297c09c84f9040e1d2c0ee848489f300b42028511078a393c6488c9507b20f5c2d785a924f2014423092eb01be1fac27c84a094bf144452f868f088a1014657411f805a10141e2803507ae0f642d785a907de49e402880530dd6047a52fc07f005a10141e28e4f192232541eb83d90b5e16a493c805100a6047e23092eb01be063c3f984a10016047c3cb4a53a8ae023c67a8d3b14a6517c03f44858e9604e410384450d1e2e0c34e8b8d067216cc2dc843b0a8a121434d4a53825207e43478445011e0a84101862305ee196c393833d074a34fa332ce3328ae3b74347945d1db204ac3328207043e50b415093411bd60bdc1858017031a4414a33813d21bd1996719868f28ba3b64095807f03f2087c150820305ee297c6f5813b1e7e43d4529866514c9297e9a0818d002e080c150821f0d1e0c44a33842b011a495452f54678c46080c3478c4f16ae196c2dc87270d721f6c9e38edaa8c3056c60c545d888a122ca2e844500fe07e409482a10406188c17b865b0e4e0cf41d28ee0a8bb04e434e874b0425516605192eea8af4744a2b412189e20484816459b83fa18da0c4c1890b35515e0fe94571db25074770545783fa0f1468b84e9078a515c76d85931dc25084992807f0e4e3fd2a2bc613055637ac93b807f28423b827fec7311ff9514e10f82012639505e39a8524980b140c09b8c04a7d30f2c0128fea8543080c15053a788423f2a9cdc8dd032e23a23e4c2070f914dde21787570add4d9e10081e4a683087c8b951cb8272472a99fcc03180e0b2299ec11d025637fa98bd22526fe195a041c43501060462945c719169a41cc1aa80baa47f1d0c9b3522f8dde1bcc35086ad282d067e2c5819ea28b1634788511d8402078a874ca4b00fd3f267e4812b023a338a85fc30f200d3ff61d2833c9f1b48a408b4e2b86c603026c5c14100024c5a6c4cffd1c9d357e0fc807e982736fc9368da2980b0c2499f49ad861204623d3c1251fa503f685f87a680ab01544d680fc80ab03f434780550122300610189de83870b6c0158fbf00e2069c0e14b85970a35042c18d469497127c2c785831c5527fe101865a935b206c23683d90b4626b40e9868f0046109407892af0c1e0054a1f49ad903611b41ec85a303a61a3c1038657004603c4957801501820d9c05e4795840e195c3a391928f1b04bc2a346158b121ccc14445478e6640ba23bc1451ab5119698184e6842710f42a240fd81fa357c0e980231eea206c236821307b2168c2328a4b084a4abc0788015007a030405e8ef92382151c70185c302664c0c30544659eea1192109c1d31eea119423b8213255e00f477c447787b21b2c2888f7508b24e6c9a3858f09424a2ca248f0c88cb116c7274213a382185490641c381920e0c7cf40fd9abe01547ba809101fa34ec67d84590aee206c2c28d49268e0f6436584a1251634c420c84ab13fd03f67ba83c3236600ac06e881b08da4a8c1ec81c105b6168c3658c01239e50d406f8c951922070c0cb818f01fa002c7df8465041609f413c839d180a084c288847706ba04ec03f80f7066e1e341be879488ef02fc4d6835708324c0c77c93a70c0d084e6488c951e32128423b928b0fd63be47d093a304263c7a602c11b025202fc1ab807e980330046098c05257d1e660c581e881fb206c1ec86cb23664a8c16d802b1eea0f0c346845b1e3e32540e1818f0b52) (ReplayFast.packedGroup 6 0x4e8c21e8bfd0232053c5d94c5398a62d4c65bc40900a9314e02a840328922f9a5d0cbd51742023c5a98cb717be10241478f7518a532de0478b531f320034014804317ce101c65b4f99879631de147829118ed314e9a08c0297432f549b58c5307960a3c1488ba1008631de013802097433e642008fe3080e31c45d090b518d92e868a98c7303ba31dc1158ba120d231f25d0c28d09d213c45d08bbe9f333e647f1d411283d3e661e580271fd600a4760c027196f0a2c148848f018203740284cab99562d742038c4a995710247cc4c53a6d62f546298cab18963ae462a4cab811e2d7420384590b1e317a629cc53196e023c2888fe319563b027f1d3ad1f323dd2760cc7321fe2dd265bcec1051e3ae49a08cb69d83023c0ee93ad1eea3f8c5bc4cab851e4d02629c08f19562d7462a8c530b163ae4a108c4a995751740478cab16e62dbc9438eb916c132ae2048577194e32ac7608eb928593b0630e8ec10b86471c27d8c6ca8bb023c0ee945d18a64eb45b7545d851a517462a946102562eec278902d18bd517604793ad1eea4a1c5bc840126662d82a16ccb1019a31b2a08c28f051a5042a10c40708b1507e0478b79019a2d82a0bc22b08a618743458680a82308ac803533d8b2a137a896c28f05220f3489652ef879a0a3c148802322594b262459192a3e7101c2bb50098a1240227d3c03727d10ebe16683171f4e0eba8dec13d2045464e01180f1272d43e601e93e8985f00f47e542a385460bf23dfc7bf05292f565ea845d0b1e30ba866c44523261d1432b46658b721a6a0eec11f03ba19943cb90cd011e4962866d3ad0bf5421615982bf077119960ee866500863acc20a90b520eb067c22e46658cca0772831c59509cd19960218eb30cca023c802466588b64ce49b584091ddd077608f81dd20ea047c6338c6920c601fc3328ef503fa507477e5075a3a23b32831d3c31df91c862d1846d07c91716051830d25dd0dae096941683bb3ae40ee8413091e009c1f283078b4646d20eec6130c5e0c1c22381dd267a418c7008f1109e240b48de41dd860e184c2e2859500863f9c2ec8b8b089a106483a84af03ba1c0c25485d101460f3485186b90a1a10fc39092ef00fe4f0c1b55063a3e6418c87c8dfea0c747cc15545c5991a313ca088c8486d73c5c98a8f1c860f184c1838129023a01fc2e2941f1bd50c1e83190850916010c2268b8b0c263f9c20c85d90ba241d425784a906d6130c8de93c300fe04e4964828b052e0a7491f82c90d72427c2a28227060e10c486e839b0e490dae0218fe70ba210645c5861306d601fc9e191bc86d7122c09c8a8f13621504866827304d60daa9e1c1ff284142162458613026a403409e81810306037405f8b8b09620a340218fe70bb2421414b807f03fe0e9431b85ad1dc147ce1e1800921ee37aa831c613091615ec8f9844d083241d425480431fce17442bd848b1716184c8318c8d237a4ee403f8139247e15029dcc1ff2785418e2c39062a3e704d42a0872703fa18e28decf1d20c73b8470383c3055518d622084870c6a4692802d33926d6353231ac635259d3f2691f853c980b1b8435c4b499e3a160478b45fba6723b5a2e2c21f090b08046024287895246f20eec8350592089c046411f811e033408f8cf516a62d541e283e903ba0a1c678879519f6199467b821f040250b49dc8cdc850f023c5a98b5516923dd467d8485040e33dc10f82a126820a1c17b801719ba3f242e241dd811e033408f8cef03ba33ec9d480cd011e047c67a84f987d233c45a4845a83bb023c066811f19ea0fa40ee8cf1240a430467b41dd96923dd208fd0b3023e03341e28bef17e6087c8a08e4f09f201fc10085fb1c96077468b44f983fa184c8608e4b0e6a0fb6276863a83bb13ac2788e4d2662373a08fd0b3019a2fcc0ee40cd823e13e406683ed0f2e30e42dd808f16991e5e0fe869fa2de13b62d18c3887db1004013808f07da47cc69d43ed83fa184c04790b51a6e0f1461c85a31a2e441c31d84f11a721cd4670933100fd033622d80cc832304e42a240cd811e047c27c87971a6e04ac06691411a7503360478b6516d20f1430981fd1a2e441c27484ed09de13c469c8ce108a2028c802815b0266046403f82f70e6a087c31d833f011a16ac2d3819100521a7c00580cd07d91e5e86084f88cc70a843319340819b03343cb44f9823e13e483152b78b724ada27cc08f08b6100c27c5063823e5172819c4512065362610f94389873009c247841f07c9199610f82010bf5047e859811f187245043324c39a8da30e41e290c120c63624789821f040250b470184f1085218445b6911d03ca10ac00b82f7011a449e09e9104a0c7184c01383c516da123c20f842f08620f942da85bd043e080493b942503ca4cf417b830b20c643d48838bc528b63802831cc891bfe1ae415593c71e2130e603f812928da009c01683c5043e43048318d5f16da123c20f842f08620f942d185b50b7a51bc213946b1c0604ec61c9127001551aea36802700fe4304831848f083e0f942de85b516da10bc7898c97192604a4a38946b1e3151c62a38f20a8df3c4c64b8c93078a10a488384f11e32380ca35d3c728d61ae2831c1ff2842184c013848f083e0f942d190630c7551b608f86648bf7009c09c90b5092a431c22085f30b6a16f42fd909f04ee))))) (q (q (q (ReplayFast.packedGroup 6 0x105c012913f00ce12f42f29412a79b026492f53bf8eae4f328e1c2352865428e38090a2a2f70f14155510f845e45ea3c8c58b0f2130fe0518c3e850f142c1434fe7889e4fe206dc03901b53b0e0218fe69d6b18a49df4bef857a2fba649c2bd192514ae227910e8a4f14ac2934eaf888a470a68ccd1900fd38b60e2819d0006013a68ccd191d864d6c7164d19a9063abc220809f1d6a520c7578e2d290e34648f990c11d8552262618578a90f38b4a418eaf20ba4d6c7615241a50e4902a41d48328ee3462a42c41b1f95520e22d84031d6a52068fe8a4a800b10a400291cea1f744ec87d547f878a345a879c125028243ca337c15d061e3062336c23502b631ca2e5c77d0cde19b42cc85ca949701fc525845c8ccb16cc332547d838a4a8aa3dc627226951a6a34845ca8f3144c22e5477a5b201faa3ac7e1001a49baa39c3ab093d4a663099298a8e310148c8546f88fe0f82a36c1fd283951ae245935ea8bb011405383f901ae1d4a9dfc201277d511e3978735093d44ee007913aa88307fc0f98ea4a86f19d41cc876aa85b07f4738541f802e0044033541183fa4cea9e6cf87279a2cf63bd8b3ca79b1dcc5884b3d8f022cf29d8c25505d246629afc503026a14fa2e2c50d0b894bf69128654a5df12d4270451d88da1472944c05b012548c65dd86110c6940e65d89038a37b14241e693b0a25748c49345101806e511a87cc03d07f617940335023878613c42144ec188a2056c80481d90115330e34b800d035532c60fb912b084e41a2655c46d06e131de1dd89d298e700dc9424c5ba20218ea62bc08f00a93036064932325f920363758597101930260f781f91cd12ff619c868297ef2a6c54b8779151d2f9e3b989f8979f187c2d04bc9846a43aa5ddc3cb0882493a2b3c089072e021a2b0c5670ac210fa180c58d06012eb615e8c4e9757010c22683fa970f03748cb4b75883217543064b6f851e0a441e6935e96bb1874222924e96a7023c02d4b4f8c2250925a5c623284919ee10593fc857b0af411e8bcf0cf6016c5a58c57079631dc5e78b4b0cf60af411e805b18ae3e9c5ba8029008631cc2038ec096970af433d823d16962d3c04c925f16ba116c2008b87216611745a9858b26d62dbc5b984fd0c6a11443089268970f2d2c33d82bd047a2d3c04c925f03ee2f9c5dd824d075631f25aeccab08b52d3e15e823d179e19ec02d8fa717be4ce462f4b4b857a07dc11e8bcf0cf6016c1058b4b1f4e2f7c9ee8c5e96970af41058f7b038a08f45e7867b00b62d4c5ae823517924d6c59f8b6e93cf0a3c14692228cf719ec4f38b8726d62ea49d18b9721662d3c5a5467b857a2f3c4f38bab03ee2e1c33d820b175a5094218843d22de4c949ad845d0e4e2e8c2bd853d090e16b45c949e78cf6082c5e782bd051e0a3410889e703ee401ca128c090c2210c421e86370c724d6c22e8727196215ec29e84870b5a316a4f3c28f051a401c661467b857a08f451e81eb012a2f3c15d82b9204609240e0845b08ba2fdc5f3867b04761a444f34bf7a1664d0c5a9467ba04619ec5fb857d27462ff233dc4010af60a3c1469007204630342c18bfd095619ec9a8502388ba0af411e8a3d03d6408c2c78baea04701d4125901182ee11725e7cc03179d3e662298f3d2022022a636cf3b0c19315622185bb0ca92f3e6298bcf057a0a3c146862303d2082c62a93dd093d315615e8bcf07420a3c311828d03d2082c1258c5383d62f525e7cbcf180708145eac28f051a4a225e7cbd9057a2f3c1d18c0c97a3274c32489f4979f0af45ec81f3051e0a34311905903d129d61d088de947b0aec15c828f051a07840f38629047505c60b8817502da29d20b8ca3d02e228e25e4c1c516f12eee0e28b609743109c29142bd97aa2e84601941f05792d3e22d935b28222e8a453c1d3255d0af615e9339175d0af65a78141057a07ac147828d2882078215ecb4f17760504038802905720af407b816300460a3c14888a7179209ac45b8020979321247f548a7914e3faa5ddcb4f028204740388029241a3f4c8728b611d662dca5a7cbbb00662f245a7840728692d3e5e78b4e97932eec019807117762f440198c55179e41745e44bd1880601525e7cc5300e12efe0999228977731b47cc8bd1169e2efc9d68bbb0056473c5e78697001a06ac5e44f9998da0ae415e902316c23e6401490f91d6605aa87cd3cd26b62dba7ccc28d05223e62811c02b21ca314e8e7813d279a4d6c6294c6d98da408c97793cd21f22eec8de8054a79b0a3414893cca5df0ae415e91fd02d5408e636828d09622efa636d2ef26b631b401990232419409e813811897934d6c5e45421851e0a34a1b541fa1da2f529cbc495272d5046201905d172548a615c82bd051a0a440889229036946f614684b1080242d45dd840925922d3a87fc13d1831408e8e7813d18a531561468291027a05040a58bbb204631527ccd1cf00e246f45b94c53851a0a445e49023194d012620c804898072e845c38bd518a62f7c6018f98a1db0a3c14682032511300e1c28c0303fa0a3c1468c390b4645bc604926d17ce3d247f1c20b200d3e665ea8ba118a62f7c5c38b5308b6101c5f3802b1f7e01c41058fe318121a347cc4fe39f7e082c147828d2282078460181eb04024c948b78bd90b461cd48638bf69f3304f4146829121da) (ReplayFast.packedGroup 6 0x97475145538aa626ba52ac42d087619721f3c44307cd291e17282bf0779286654a8a830a2a2a3217fc37f05fd282e194938e938f017c04c483f88664d62387c83f0e1d26fe03f8d13080e3aa24d8c01b03d1167e21591dc8aab155428b851916511556593851b165d010602083ba8aa7046c5058e6e8aa32ad428d8aba866b10ac217857484c3155413089c70a9e26fa192ce09149509862a8855314310106172832509b64894020825d04aa06ec303404194ae0cd45ed8431148e2f6c19a8431008209840f24041955e0cd4218842b0d060c9421682e50082489426d8e110c0e0c9e2cf84190bb901261c681668083296419284db136202c452a804117b602dc1729225146a012413383268093295c172829f0d42296c1928059066a10ac5fd808b0091296e1c581b927fd296600b833508622f6c87d4a4784d2079219aca5b04de09a41728a35260648940588a5500820c945ed80b709ae0c9e2a08bfb098a4b8c1c7926314de0cd45238a6314c229b41938a5894c706545314a618ae6290453085151539296e05b82e5244a43f498180b100820c942008bfb09ae131407892e3071e0e2c5fb8a410ae6296c7308d4d1dde437478591791e39296e520857300aa3bba52bc2bf25c529565ed80b117f64e4a50bc43103c9010608d8041142e2f6c5fd93931bce097405b89b122b60792521c1290246372a50bca4305ca489450b4a49885a10e429f4a4382360c945ed80b705ca0a2c7c3829f09ae1a842a08a491e6d285e1928a1709b6181a50bd23500820c945ed81bb04f2017c50b80ad02360b941458de701224e4c08b8835087206f2020c11b17b601042178a43015a045a020c2671d920104521cde7142f3b2408d8325016e135c2a04041823602dc622811b17b60b9414580ad1492290c02093fe9363135c1924475823e33ca192c2e5053e11d419286a50dae1b8450b826904e602c4137825d17b61a343058bfb2726379c97182bf03c2177400b8eb30b2a43a44d84475864a1a8436e86e1142e02d41348273016202dc1f280ad04ba2f6c172828b08ea29249ff8a5500834e4c08b804125ed295619286dd0dc2285c5ed80b1016e02d41f2827304d209746f3847594aa11d44d48ea32821285e05b86dd064a09741348bdb01620794109c431042511d652d83d506690c965ed80b722461aec36e86d70dc202c450b8511064a2a5c53e8a8515262a641ea84750fda209437c877325c60e3c54d433594ae29ac1938a86864b150430782610b26292c192833506522b02192cae3064a2c0a844d09700fd285e89186e10dae4b9450b4a699e6e183a50bd1230dc202dc05a83e501621b5c36e86a117b60a2c30782611e6e195c52492cd14d115565128a170aaa2702534c3bf14d22a6453fca7f2112346253fc7330e623b92534c3bf093e3ba45458ef0808310d40204a5594fe29a41938a54a48b196c5c69244a5ef0e3453852638ae6292a3dec3e1216a10ac21787bca0f311ac39286b8955f1bc41c793fe953b1dfc79341bb87161bcc0dd93fe94e33e340b14a49871a4e4c6f34a4794e229245288327148d29c62b98e09153a0cd41928aae94c315cc5308a71064e292a7c6cf8d022129be83c8a5b952a29bc1938a5a837b06dc0de50fb84aa07a2621c43b003e07a20dec1bd1c21282e28d851914152f6e1c492e2951707fc39a8a62951307fc39a8c5a9487290c621812917f1290e095812f17b529065208a43151215545484a438aa615445454a41948629042a78a44a14b1c6493149af9cde26c428a89ae9cdf26dc5098517144539ae52c8a630a2a295a708c0b527551ed63e687b49bb74bdc9514d8f985e38426bac42b0d013406035913b214a43ea617cc2f1cd63404734948f28ee363c6ed8d75006e3f2a6edcd011cd230bc735948f2936376c73754779a0239a46178e6b084a523a680c41f293642d47374c2fa93639bc6178fcf1cd130bea3b8d010836363c617549ba6b601faa40d09923c9363e03f8d8f28d239ba817c72f205d363e04c905d1b1d376e8e08dda9b1f39a403f94811cd6100c6c74ddba39a376aa4cc5e709cd525e2f884e6a91f340403f840508b551060958184a5f3052c90052f58442419a190c3210d990b1611e82b5058a075c4e6523d8e361da231fc1390c7d484624792f4835f06bc11d4f6d88a63db27d5c59309fa12ac40e90cf25f201147d5515b886248f2841cfa3073605940b5908301a6045a752c53506c20efa751c62303c93a7635186af0b813a560688e7f8ad2059a710c2bf0562075a17dc3cb24220bea688d48f1d463a547108e7f1a22116c74a4e219d2a3a9474e935b1c413a9e30e844f23093a96a478ea3092a13f42208ea50272456a752d2331d4a523c75190c70b46127ca20916f1d4e51763148bbaa8a34034258813528ba5142a4ac11d1fa5524e0a2811d0301524601c9098a91f3a549b58e20a91b12cc8a649ad827a26b2745d04d177534462048e8b1a21311e86c8c469d17100c745548b89124692a43c42f241d520e0f4947b80360462a19d1d5211e504e381929ea41f0f2c9079134a77f10c4a3d4e8ba3fa3a2a8a4c2391e793e1e171937e95af0a2c17182c895ab0c447364a9f8d863eb48a44a9d953a2b5454f855515b92a7656b8a9d0a9e2a8256bc5510aa62b5a59ed3bf1f0e2cf458953f9807a)) (q (ReplayFast.packedGroup 6 0x1dcc51247eb808202d4056811503731b841ab8343051606e49ff838b198a40dc0f285c10f7b10c431691348e2f4ed437e4339837626ba0dec7251d9506ee07881bd05ca29040e582e5037a010408a8a410762095405a83570686135c0dd84cd0dc24ffc3568806837701041ad835906ae13341728115037a17d438b8b8d06720d0c0dd83bd04aa3a8a2cecbf91966033463741bd85ca01041ab81bd0df216741a18ea28b3b02d4020835705ca13340de86f9022a1b841a184d7206e201a2a8c50928b106f626b80b5099a045437082e5289606f41de838d071e1fac2ce85510b82130c3de455185ca0104a258a63037b0104056828b06b60d5c08a86e1099a0ec426193ff0aa206f43f548278d1e1702403c1e50b8210c41f047eb8aaa183238bc2130f591c3e411865e8df70e2c12d83bc8df30e2c12e83bc8cbf0b7437e463f86fa0bf22e9c6c10df115562aa804106ae045405b80ad098e02d426d8343142e0d6c37085f10dde0d5c1a1828b248a0f8481b85c08aab0a2c020835b06ae045437086ef0be202dc05684c70aa202d4172838b14b61c5a2a8c3cb07a210b492285c085472a145478515153109d630e8bfc822b02dc08a426183ee3cc20ddc38d071e29820d8c09916a6025208ac11504c2154431f804106ae0d0c17280b5015a06ec02e826d036106ee1ab834304ea182c30781bb20ce1a4213ac28b076209cc52c41158aa2174c31f804106ae0d641a1835b073a0b9406e81150af60a8c2aa80b5015a0f9432f812b04ea4e4c1c681fd03724cfa32fc9b713664b3431981851c7109d609581fd04e915564f189a90a36275a151c11504c21544020835706b20d0c1ad831505ca155415189b303fa174c31f804106b20d0c72b870f023a0e349c98e0a85470b94020831506b60d0c1ab855104c204542aa85d30c7e197c5028a1114660f5431982a28cbf0b94020831506b60d0c1ab855104c204542aa85d30c7e1fac35f86fb0cbd1fae1728041062a0d6c1a183570aa2098408a855503fa154408a82e500820c541ad834306ae09842aa87eb0ba618fc1518a6b07aa1c3c3b9838f14291fae020835b140e18cc3b9870f071e282237dc825100e209c37d8a070fd627b2413c9ef14261fae38686330e791bee1ea86fa8aab27844ea89dd13c6275c35f83d50aaa1dcc4f289df098620644ec826f08c2272423982dd0fda4d8208ac26100820d5c1ac834306b60c5408a8a4d13c227744f189db0efe1fac537411580820d641ad855302291fae9bc865e822b15442e9863f00820d5c1a181150df707f4151cee507ca0f7c008934a822b09842a885d30c7e01041ac834306b60c5496592cd14d604541c6870f0c6628a450689f10efe1af43868a0b106e20c441387d105461bea387c5d30c7e01041ab8343195a4ffc05a8a18822b0d5c1ac8343062a1c3c31987eb022a044421e927a8fd7382c08e8e568e1f28a44f889c30efe1af438682ff2556282a130c04106b60d642a884d90e1e154c26386ef0ba618fc1ab8343016a0f9413089d513b227744f189d113ae276c37684610d8a0a1438683d5260e3b942b9c7eb0b4e1e3a130c041015a02d42e98357068607bc0dc8aaf27fe0e341d8857304c23a5a387c6ef00820d5c1a180b5015a1c3c1d889c68e1f03c404c455189b601041ac835b09ae291c2a98551016a291c26284d7008202b41ab83b10ba618fc1a1835b062a06e455793ff0e1e07f46564a478aa202d40208357015a0d0c1d8826d04e648d44e3c1b927fd15464e38550943302b40dc455180820c541ad834306ae135c26283590aa6291c557870f03de1542387c9d913c627444ed8a8714de2794418854f0e1d15564f189e114de1b1441b88270df1154605a804106b6135c20085d30c7e0d5c1ac834305ca286402580ad0aa23a6420f8f751ced15465268555032a06c42a84a199432135c02d84251a12025c2a94a1989ae107c6818e7700be154a2aac555143106e6527818b037207820d8c1d70362293a526ce6b149a29f456d4a4d8a361464567455194a2154428c85151499294655b8abb0a2e2942543c77f0eea2ba2541d4590b8a45b2527c18b2692079a2a8c551149d29f628b8ad294df278c4e889e10d7a4e3a536c4390041296652c860e94d7284c51583d5140d174e0208357135e135c26c834306b60d6426682130ba629ac536860a94d70b940e98a6a94db06ec0f24a6b877a0e2c0f245d380820d6c1ac89af099a084c31f834305ca0a2c26b80ad053a13642618a6b0ba60ef4161838f14da183c30585cf0d2129b684f90788ba70a2c1728041135e0d6c1ac84cd09ae02b486384d90986164c1a18a6b053a084c31f83b10c1e182c917925727fe06f42e9843920f129ae52083b104de29667a08604948338841de49af80820d641ad80b70a8118fe078863e80af025402b808c8c7f01041ad83570cae0d6405b863f148226bc2a98a5784e602624d7ca57155e01041ad83570cae0d0c1728a59135e0ef252ccb4124fe29aa520ca41008202dc1ab863f14ae2abc1ad8b4124fe2964535c38d14c12966172804106b60d5c32b868f07792906020834306b60d5c5a09459016e18fc52b8aaf24fe0d6452c93ff0dea2fe45e59001023a01245208ca894c729641de4a61a912165252cc38b1989295e020835b06ae291c32b8343135f) (q (ReplayFast.packedGroup 6 0x1dcc5634a518ef61ddc5734a4f95d62b2c3c08ae8949b38ac05e4a4789fe10d43324a418876007c1c48a3d871607a2514c7410cb5288e1a681e694330b4c54f4a178c9225023a0c7410e8e3b2a50ac18b045a4e7a509c1ad0cce3f323d4c7a90fb128461c6816a941b07dc8b74a0b826a140c8068c3f02d5282601e841d00d1281e07e865a940b0c3c10e902693e31c3417f49ef86ba0ee24f6c1e303ca0634185914c815302a49b449db89524ba24eccb8917162faa30dc30903ce0634541455b8c36156c0f78dc6938f159c0b345db808e176c1fd452988a614a2331c5132531186e6e786631bae186c6ea89c71b9a116c203840319ba0e146e549c78ab6371ca3a926d1d76372c66e8029038a102402946638c3637542ad8dc70cc607144e38cdc8cc7198c66e861b1baa271e1c28dcb1b9e42dc6e6845d23fa374c2c18dd88cc7373c33190b31b99198e2ad8dc7223235540258099228d186e2ad8dc70cc633740e289c71bae186c7ba80531eb2372c01487e11b99186e4e38dd70ab6371c3318cdd038a10044ec8dcb1eb616b41ed8dcd1c5a068c236916701ba186a4ecccdd1b9e10048598dcd22ce4e8c0068dd303564cac6e849c78ab6371c3318cdd038a44646aa8f7b0416373c04c90b324be3732331c66308b6373a331c401138e375c9368dcd0cc6372c2018dce8cc7373c82e845d0cc637424e3c61313b2372c6e7863922de11742d18f7f1ba215f42898dd328fe271a4ecc55b242e371a294c52f0a5214e482b46638b123762293c4930a4d156e6e789d919ba198c6e4855b1baa4eb40ff8dcb08b6100420390b51b9a37448708735264a375a2adcdcf13b233743318bb51766188c8a0868f0406372c204805526820a8400d8011031a3cfc4018dd7023e37341ec855b089a168c8b5813a93b3074c4ec91411b96315c20189da93b3074c6ea89d91b964ebc4edd3e51b9927664ec87971bad27660e9868d24da08843148dcd275e372c89792af0856005c80d89d5a00e447479f46638cc637540fe93ad1b96116c2038dcd21c230e46248dd68cc708048a0868f1b9610243318054938f47f46e647eba1aa432a35bd28f010d015e02b80988d531b0423088148aab141c2b740e78196039a06cc35914cd035606c80d4892b032c23084a31f520392231c3552435103e91e8fb90cb50aee3938520851f168c1ed4281880a01520c4c18913b220da0f0c40507dd062605582bd16ce20dc5f78f75080210146338189193607845ce90e5187604f44e38bc283134ccc9d18b9d22523232055c0590d6e1aa441b90ed0b820a3c64980ab0c260f0c330808f009601d415d828100aa100415e8b4703fa16b40e983db0c1210a42e185dd0c76118c0c483e90d8e1c2c40a87e5081d0a3e02c8bac815720dc15e855480b320dc4ea82bd011e0164642802501562f0c27890ed284244b46498c9b28fe319a055cb9d004a0a348968bef18ce1fac90690ff1919016601283cb051e0a2c14890b5092a4e5c0618059015527668768c928fd71fac8e749d5906e275415e90ed2842324c0f08c9a93af0a34148850925fd275615e8bef173a27545e189d723823f3c63349d797de0af45e18c8509e247046339271192641a465049d5857a2e745b3802b17de43644e3c02b051a0a4408c8509239e3232418c11d0282269a2aad42119350ce60d5800d1d7501d619c883100ea07ac2aa86909063314c03a4339a1da324c0fe807483c307745f74075857a01d419c90ed1926184c147828d0516271c03f820103c2097441849c780ea184c31c8731194101d603a89c3857a326a4d7c773128d0ce64d782bd184601d464d833903824b4c5ce49af857a308c03a83390d660ae415789af0aa600dc0118feb17de17fc3b58ca1077a0eac4a388df128626ce3248773128926be15d82af03ad1fae01493e8867320dc3f58075057a326c0e28b6700464ae419c809526990ce65ce8211067120de15e8c229063508c31c47eb80ea1a4415e8ca118460ae4157828d0516300c5ea83b700fe19241d18aa9155a0c8c558467787460eac5ec462790d216763bd88648aab279c51e455396a63e9c62740758d1a01d44f3855316ce2e74015828f051a189a2a9c5531a222d642aa92d908b6305420087e1226e117400684ab0b12160c0d58ca68aa70a3c146859d0aa64af48598b970c4f3f8c0394553851e0a345b090b70c52401c10585528b3b0a3c14690070416446c5bf845b08ba10042c1913709562dca2aacc1b21662d6203ac02324da0a3c1468629200e279c10586770cea0ce414782910aaa31f45cb807300ea1174014813d0af6160c536857518e1155685b85539e9211745d78b930b12160c5d18bbb17510ce663382fb9e922e72151c3db08da4fac31e41bb8ad60e6c06b876d0d6212d20dcc7e1001a105489b84310c4e0f841f18467219104561c180c91f4102d62df82fa815b16242c68e3280830b940208115016a02b40dd81b905860ef20ddc553016e0ce40dd804106b20d6c13985550fd6304465a812b054515562a9825b04e601041d880ad016e02d419c81bb0aaa04541ab835906860d6c0dc86f30de219fc5fb883117f204745e58f8d17161672418ca4d025607f47518c06900f2cd43b98b368aa70ce40dd855500820d641ad80b70aa61fac3788bf9196a32242c78a211446) (ReplayFast.packedGroup 6 0x642198b930f4226b46ce8b251be2050c4228ba9073e023444381451dde05d42ba857b08ba3b820bac3990ac6225c0ba817710d63d4c448439f91360f2c1e6807d0376222c451883f0cce3bca0a1c3cb00ce26b46ce8b930802318c1e68ed718be004c00c843306a2050c621807d0d6e34a42038ee08287019c1a8835d06c60da41e587a11a2238f418a8143127e24544958993073e0e9c557414387962e4c3d08d1100ce125c4d68d9d164a37c409c8ee903d638f400c8433011a082c1b183cd1dae318462e831507d616644588143121d16665c983cb00321e846888067092e26b46ce8433011a082c1a8835d06c60da45928df11c7a318462e831503d60f0409c8ee909e210a42cc8711028624240b9817710e6130c4884143849604fc0a184f1074e4d8c3dd8fa103520922388c8a9115a22ac45d9293059a1b249c18711013a4ab2592c3cb00ce125c1e68b251dad2ea644d83eb11292c9621c83cf079a04cca279331113605541f584b51129125e1e58c631c7a317c216812b023a2ea47748df11d962c9424b910a935b0f341e58ed7006638f40338439003a470403889ad1be12ea61e58e3d087610b4219811b023a40f46f84b9387962e4622d8ee08f430804033425185f237c20d9c1b30bb9019e3d08b93165e0f345d48da907963b5c9a38c7b18fe2e4468880130032116c96c84012852074c03392d704d609444a088d3153224025d4c7a1216e1e845c98b2f172234441e580130032367422d90b3080234a40e9920d08ba019c0bb92d704d62502597cb2f08b52e4e3d083cb079a2e4c7248ba3a16e38f25c9c7a1093e04a45c983bb1a220e8442a809903d6004c00c843308b64c6412584010382082c034808d01ba487a5c9c43b079610cc1e6808f17462e4c76b8d29019a471c77985c321852e4e1e6942907b23dd45c94ba3803210cc129826b01112e4e2d1843b085a0f345c9858b250e0a248b18f0c97270af45d1917917022e4a5d1c43b07a210cc1e68c811e1a45ac7824b9388760f442198d5122d6351a3d0c3cb1dc2394c3d08b911a22015472987a1172234441e58ee1079a006420091db28512e4624f823d07420eec04a88548f43127c72981291942328c21d801f0026006421987a11a220eec1d0885501322e442008b93011a04f40bf80dd00d207540e68835219607a47038f1d172f0bdc1534b9383d6004c00c820b048e07046354b9183d6127c72987a1077634441d090591ca60f2c77087a11a220e8440d846d00b610e421680190866023409e8bc1128215ec324853d203e25123d0c3cb1dc2328465183cd1dfa10ec21c842d00260064219801d011e047c69f94291e4600b440d83d91eea01447fd822b08da168c79080dd04d6030432a8eaf244e1b743d04b8986aa079a5b9cf0d080a35425b0d1f1126d2c7e21d8b1e968f2144430819710952cbe1e583cd1c92100c71e4b29a16e36ca514c43b085a081c5144b2587a20f2c1e78c5f18c648fa194c891123e0ca44a24003800646fa591c451207d02d622180b496430ad47e84a9b8882121c96e449389fa0f2c249848315352c7e00f81e6963b0074089835102312c5e184820524f92c56006800f095211ac21a83f889bb1bbc26e4b03893e07cc6884afd8182293498149b19362045a57ac1f725a52bbe119862903d2078c1818208959b1c4c8464ac78a72450a559c2e904de2062552c9050f02240a51fc2df1f6628fa540c0d1073615a40b38fa30962165251fc6c10df9145606483791f410c8616d919c849f0bb4563832115de0e2c12783bc86432b1c28a8a3f05da2ca455982db164617c42f38269163e2c841dd83bd26da0d141ab838d15022bf457a8aa5050a0c8455a87ba958f2ca45634255871609541de4ac7959a2acc59185f1032a2c7a3ffc0f9158d145628a8af501d6010228ac7ff16522acc16784d9163a0bb426983b9098e2c5418a8b170d9e0a543e087f1235e4bac540851506c22c923ffcb2915660b3c26c8b1d07160e341c48aef154a2bf40d384d3098e2c0c58a8b17271a1bb43ff4b298bfe2c8a593c0cb26152c0e06480cf147e131c58b446382160e4c2314ae980463402573c5351f690ed61c5835f049e0ed256dc4211fe52b1e563937c955b2ab42b64ad3a3a60ffa567c6ed055a1ff42524ac78fb21e8c0984ac185be4672558d099084a4a7a4fec9fd01191e7e3cf80e28adb0b449c1407984e601e496b8095156e19d47cc407984e602542b68675071e09cc1de92d7068a1bc403c809920ca0ba415980751d8915b61c782731ea64b5c1ae8a9d0ed62ac42b6464b8036401a2b6c71b0e3a09cc9f0856d0c952ade1028690956b1bac0d681149563007400980ba8c9710fc3258690955f4e0c556d3870f752aa63618a9f9f5a2d1254ec2e106ae0eda54dcc3d20a92a661bb81a705aa47aa33ec61d0d1219f254bc4e709be1bfc9ea4a9586a207a2549c58d17210126068804894a3443c7624a4f94a2293a546c6f527dd2a1e5238f6c950b4a547d54a7d94fa3382280c5010e2a151253ec55b267233aa537c68f0cad29b65998b350f022c1a535c68924a50a3e236828e94cf188c10287ac94c7427c5fa43f78dea1bcc1fb4a61840a188c7b78a4728c9296e86490c694b3110427f850121920f7c2498435087a427c2e885a1002e0fea528ca511592)))) (q (q (ReplayFast.packedGroup 6 0x20147c484a4965f20e45d788c50876007c0f181e9165e2fe432488d297f3019c58e8f3f11a62fde34490d097eb1bbc21d842d07a210cc38c908b23052ebe21d83d1003e10cca1281e9165e2ebc37785ff0bf22f2c8b5871923052ebe597843b003e07a40f1883900ce2ebc4d98f3f21a21a244a049b39286251c4d98940975f10ec00f81e300ce2ebc5ed899f132e1ddc324899c97b71e043bd89a10c92266a5d7cb2f0876007c0f4806707a20f3c79f8fa31f2e43442a48689175e3e1c36d8917132e258c3c2897d168a3d1c2b18823116e25bc7c493088eab0e6c3aa4bd980ce2e4c3c08777258a267a5e9c067128a250c3b9877f128e4b1449d4bcb887610b42ff85f90ca92ed65208bb39cd20eac7114a4187460e94709483988be10ec00f883905d22dfc41c8a41040a2ea25d7c43b085a10cc34486810bca19525d4c43b085a196c2fa8a54948320e4174845f0876007c52083b717030d24461c35f03cd222621d842d0bfe17e432c48399072234c3248643117e233c51a8199118120e622f806711ae234c344883911aa1dcc3bf88d9119a0e3c3b592c50e3e2294461881905c223041919209168920e622f88d311ae18bc21d842d0bce17c417688d10cba233c2cb86c50b62202441c8b81062a0d741a2888911861c3439e85190a36233426588c89747234c174894097271e043c1897e972322043c08874970310ec00f8b7fa3322ca41db4b73840a0eda597c43b003e08140f14b29871207a2592c2b31ef92c7646b877711b12c0e4c58aaf832e235a552c6f10e263b2a54ac43b085a1d04102865c94eb10ec219868795660ba437c8686935b25544ab877312b122c655288f4915722a446b489b9136264a454c8c50f02235244dc9910f0224fa435c93512aa1e044ab445f80ce1a3c22f886b180628a2435c43b085a081c32d86ef0de221ac445c99b132e1dec4a0486b8692125a22fc68f00ce117c15b82c30dde1bc44cd89970ef60ee44a0483f84ce218a056c0ad1db2163c71a47a19332265c3c089408e231c444be445f8d1e10ec216845f13fd1c464cc877f132d117e1e58bad08bd16664cd877b132d127e488877d1239117e22f84978876007c10181e688bf1a3c21683cf0e323f1c5ab417593361ddc4cc406d809a220a033c3cb00ce01b4694849702e9019e1e6806d08be019c5b981751cca35449208f2080cf01b4033849f0d1e344404c81ef109d127e0368067087610b41e686590b4650a41ec445f82ea01b41e5845f1a52125e8598ee088bf01b41e694291ee905d61e683cb1dae019c21d842d02ea344422f8f7507b24714786445f879a0f2c76b806d285105d60f7823d00da019c04c884e80db019c1e883cb079a01b47248ed708be34440ba831503de125c78685ad11d2170437086d311ba28644764497879a01b472483cb1dae117c0ba8c8118fa019c21d842d0e8219742d183db08da3bf42cc845c88bf0f3403683cb1dae023c3d0805480db0f2c24f845f092e05d4047806d01e220fc774858b08b2117c24b8175011e10043884175960605d241fc3cb239a127c6f884972382367224fd0b700d9125e24b806c88bf01b422f849787962e8a22fc06d216e01b41e5801d23960e9e9ad8ee880db019c1e58ee100da394c68881ef109e06c46518ca102ea1d0452a85a3087610b432d801907b210040c8c5f51f2505d6688806702ea127a036c0670876007c047806d1b6505d61dd8a7482870ba412a406780ce050c1d3846d0872004c00e945902660d2c061414382ea064424b814282eb05d423683a78286206c1d38067079a50a41028b5282eb050c0c88013003a019c52680dd25e610e421683d1079e05d422f8b811a8e2dfc41f445f8026007403380f1149905d6078814302ea0e9c0c880dd25e621ac2bd8433087204742c0845f200210ec00f801901d603cc445808d027a411c882488b96fe41fa435c11d01ba10e400c84330302524c09e808d08be400c0788b7f01d603cc83f445f81e235320c8c14300ce004c00e83cd08be06442368a4d01e250a20c8c175079a0644782812b074e019c1b88f0b10d637f4278851f0b163bf2435c15b073d0646245806707a20f3c1e68c7d190248fc21c842d032120fe91f819088bf0f3477e8143103611b40ba806708be16661e68c8118fa10e421683d1079e15ec2c58fc91e090e9e0a18067087210b41e883cf079a0e9c63e8c811dfa1664782923f107e11642bd9014907f0f340a194290f4310040788711802600648734599879a0e9c6d48efd190231f40ba814300ce004c00c85770256162c2cc8d8b080250a47858dfd073e04f40ab815d23f606022ccc17502560f341d38da900ce004c00e814b0b0252541b881811bfa11b406e8ebe874f05d40a18067074e4704906813d073e125e85b8e06874f2ca40a1439f88722c720bacb2f1ca5050e1e58143135a36720a1c3cb1722019c20081430796318c1e68ed718be3b842038d2902ea0e7c22e83cb18c638f462f842d07a215ec2c58bd31dd10e7e033843b003e2a520bac013003210cc03e86b68287050c03383cb1c7a0f341e88019086605d41ae89ad1b3a023479c86731dc222dc808894082eb050c0338497079638f421c83d1003210cc00e83cd0226221c6f881411b3a023479c86731139050e0338497079638f41e68ed70872) (q (ReplayFast.packedGroup 6 0x136400e8013099602f2443c3170b7222440ec806705b21e043c2877b1142225c45192671e8e1b6c44388930b2a15242b1900f11290c5e2dc889100ce10e41e883cb079e0064219801d165e2dfc44f87850ef6225c451889d0de2496c7a3871300ea02340898887247e3b2c79f86dd111e223418b8de31b0605047114b7f8b72224459781d900ce0f441e786ef16fe225c3be889d11462e4e03a923f15992dfe2dc8891165e004c00e852d09b202f2597c067087210b42a188a10a8a1e04265889e942f265c4cd8773133120fe3bc89968b7310ec00f883f03c616e450b825b10c520fe50b85b9107d2ca61338348947b04cc09a83b926ea0e245d84a17802600741dd8a1726da0d5c1a28a3d214e0ef251ec43b003e28f250bc43b003e285c1de838b03c5285e1dd82e105d610ec00f8013003a50c40f345b98026007422f8a170df20bac17085b9142e1be417082eb03b22ca422f83bb00ce2cbc4768b7f11de1dcc9ab88f096ff004c00e8b92942f117c00c8433142e0224046838d077a0adc15982e916fd2e4e1b080ba96ff01d400980191d8a02625b9c34503d1285e594845f0776019c592936d06ae0d7c04a8a16965310ec00f82ed0df22ca413481e296530bb437c843b003e2ca41de4b2f87965042592c43b27652a5651a80ba94ab19d40f44a178026007443288670ee621a44d9c0bb135f0bac40c48098ad23e8a2d8c013003a02ec26680c288bf09a421d801f04ba078a1a4c6fb03c50a96033843b003e078c0f386fb0cea0d24176892a83b3202415285b100ea076422f83cf135e0d141c48a55077a0adc1858fc6935f202421d801f040a079a495c92b135e260c3b98980935f1de43bf89a0925726744cf877512fd202622f83bb03b10a962d881d9054a19243218a350bed16c621d842d0b62195432d81d908be0f3c40489af12563f1c1618b72925724ac1dd49af87962eb2495c43b085a196c1a2843910321c92404c43b085a196c0ec845f0026007417582e10b730eec1ae80ba8b6316c40ec8a35054a23ac0c989168b63076422f843b003e0d7c2d882ed16fd16c622f81d906be2c9415281c10c9e0f4421983cd0c0e16c42ee922707162a7448b8197130d16c615281c10c9e48d40ec835f08be10ec21683d1002610cc00e838f0e262a741db82af05d6422c8a180c08aab22b40dd893883b307641028555054a019c46f89410876007c0f385b1032a24f20ecc1d90796117c2aa8c0911bd16c61e883cf0be2190c2dc8943128a3e5c4d741d9952a285c9818b2f0aaa019c4a289430efe24ec35e82a505ba1b9c495893d13661e8431781d90ce60e6433a891f127e1dbc5e982850352165c2b188ad0b6224e41bf8809019e1f1a597c55500ce285c54a930313661e8421d801f03d22fdc79f467387a20f343398f38942f155450b4a958aaa24242aa82a51256065c49e492b8aaa19144a0492581f2378a2fbd39b032606544894599926a16642fb87a08c0716643d085f712a516662f985f110d515561e5845f0aaa019c70993391ce901b603689568aab15541ce82a50382117c03383d10796004c1e7801907460eac1228e230b32180c49285b91f2e0714678892b0f4226642fb878300d213644be492b802600642f9864500d20db4058836e924b0f2c5ef8a948c070eac1e58bdf0746388c0ba860317f617c454a48a5911226843be898091131e0c3bb89828fa72e4c4ce87851301180e3bd8bdb11e1155622f8067079615542cc8741182a0eac5ef4599982e0eac5f1455588be019c1e58bb308be019c1e58a40854b117c03383cb08662cbc45282a50b321bbc36888390c06132c25d84cf175a1d047658bf50e26127c2aa88890fa62332444c5ef1112292a301c60310731bbc14587412605180e37789250da20f2c41c85ff0c0617bc4958baf1d961c4c4cd8953131e1df41f5897d098225ba5d7cc15074630ca495cc030e8124961e583cd18961d045d74889862a0c5c5d7892112560fac4924839802600743e988cd100b136406047d38efa234c92d88d88b330a944528b2f00ce0f441e685990fa6496c79d83990c0a49442a4899705b21e144be8f470ac622dc4b780cf0fea13244b147d38b320a944528b2f0c5e019c1e883cd0fa601d434486491e72201446a898911da2644300895510721d040cc8f87123120e61e583cd0dea31341f58970900b0b643bd898d132a1afc2cb92e08fa710ec216865917b6265a2ccc2a5114a019c3218599114a193c2dc843b07a2007c1e78f9703cd0a964528b2f1072019c21d842d079e23145e58889054a1bc492d87130cb22f547e342a5928618bc4a389410ef2190c30085eb127624f449a893f0d7e165c2d888050fa6202c41286bf0dfa0a9416f931f10ea0fac2618938979720e450b88a497530fac49c48a5965e20e43178067114a2ea45e587a10d1217d430085eb10d6226c5fc8943136624f44a28bd326f61b142cb877f115a15242d8893b100a158c7c4893907d6033c2524bf980ce22945e58ba917f22f6c5fdc99f0eee26725fcc45f165e2294033883917961e842fa807504160f2c3788a9514823dec7344baf87960f3473983a31d51229659788390c5e019c1e883cd118a235c4558b1d0f063cec46988cd11a21a242fe85f1258a4dec46388cf114a15242b186c50b2e232c2d883eb019e) (ReplayFast.packedGroup 6 0x6bc13180ff062e16e40ec80670876007c13287810ef60cbc3d08a41180e2682197c0670a6a0d9c1b64265835e098c07f831703b2019c19782650a6a0db636e8fb108e50cbe21d801f111d099603381d9079616e43d08263062e10ec00f886517ea2ed412f81e2835f098c07f83170b72076403383d107960f3c1e085a3065e102c3d087d3267614bc3728265133a24645fd86331f2e23b45fa8bf9032e22ac21d801f035d099619783c10b46102c18b80ff00ce098c3e9852f0dca16e43d081d907a20f3c3c0877b123626847cb857317ee0db20d7c265035e07a22b9c1970332235c2b988ee88170cbc13180ff062e019c29a840b0c6325f4214c785132d102e0338263065e0c5c07f853508e61bc41e081d907a20f3c03a923f08521e1448c81970332102c476857384ca0822214c06708e624444bf8429032e2332214d25b11f601d437887131d961aec0ec85eb12f206b42f58979059a1bf4411880b1f9a0664330842911cd11ce23989830ef625fa239c7850efa267a205c8cd0f0a2352197c26301fe0c5c0ec8067065e14d42058473159a15cc2ff88cd0efa23622b9c1d908e62b3418b80ff0a6a098c033849f93361df44be44738dde03fc1e883cb079e2eb491f440b865e1b4418b80ff0a6a0f042d1826303b2019c20586b30e9e0da42fb440b8dde0f441e7923f159a065c24f432f87820cbc48d8bdf155d0cbe1e0832f081607641e5933b078218cc18b819711ba2fd4428440b832e245a197c3c10d8a098c033878301fe144418b840b122e25f4260852f12de258c23084730fe61e2c19784d910fd102e1e086c504c6019c3c180ff0a220c5c0ec83cb26761ca42ff88c1119a0a0c29784c11192232c37684610ae611ca1e0c26301fe0c5c2dc81d900ce004c00e840b078218c45e5898b0f0625dc29788048c631e8445585f513161e044c4440b87a20f2c29a840b24ca25dc3c2898888170f441e786ef179625dc3be8987172626321e0c31703b20f044c3886117ea17da1e0c3170b7207640338bcb0f420f0448c819311da2fd443243c180ce07641318bcb062e1e0448d8bf7032623ba131c0ff0b7207640338439085a0f441e582630b822f2c36c86e10dbe16644a189450f42242429e87730efe17d42ef8b45128e24fc41589150fce1174205426381fe0c5c2dc81d900ce0f441e7893d11a201d413189450a6a24ec1e088c50bd617fc49f89430ef2251c378925b247e23d431881ad12122d14411880b03323f3446f86610853099434843c18b7224f4131894503b20f2c99d831708520da41e085f6885316e418b80ff04c6251429a893b085218c62dc81d900ce1b74981874f12861c4c2aac779128d098e0ec83cb11a24cec07f83170b72019c1e686c50e621ca431988df0c62250c37387730efe251c49d852f126e098c4628bfd05ba23d40d381391862169c0cb8909016221d437e8823104a0454354855484c70c5c0ec843b003e0994131835117ea07a45fc81af873219d40d742638b72076413188548c6316e446880ff062e18c42ff88c48c6304e49818429832e24221e0c36706c6251431988de81ff0c5c443843b0b7203fc5c4894481ff0f2c03381d914fe16e407f8bcb127a0f044628197032a288a1e0c5ff128103fe1e5806703b2243c53f87270b720f041e689430f421dcc99d89470e5e22a42f586010bea24fc49a893d07d618cc318893911be06ec1a8839f115a247c6f680ff085122a62dc806712861dfc49d8773128e07641e587270f424cec4548bb3127a16642ef8915127d2ece31981971447237c1b18908922b10042dc81d907960f3c1e685c307d6182c49c8e9d1f8123462dc8940911f0d8c5114887862e0f2c03381d9111e29fc443836311a2221c1e5806703b21e0439385b90f4224547ca826b10c9245603381d907960eac92e48d180ce07644878783179623444be8987122e13044b7819711a613542f7895307d6263a487c3cb079a3b4c3978ece91a307645e580670f060f2c1e6933b0e5e3b3c2ff8bb30bce17f44878197119a234446383eb0982232a487c911122a242c1f584c1121d2ece1e683cb1d9e25dc2f385fd130a253c1f584c112d9221e033878303b230545d985ff179623ac4c38633110d2ece0ec8bcb1766234c4758195130d2ece0ec8bcb00ce0f2c99d872f18362ecc31985f7119d306e1e58019117e239c26c92af0bfa21bc690804d11c1305e0268f8a982b019c3c087270b7210ec00f87a1180e2fea447c43b111e0c5c5c4c1d9077e0da400f8b88911f223c18b8067133a1dec4d085b90f4210ec00f8bf7180f301c0f14c0987a20f2c0c981951236262c37085c0980f10ec00f94370e3e079a5fec25326ad2fe600c8433010e022433a92c497eb10ec00f8bf497ef019c2dc87a103b210ec00f886717eb09ac10480950d220d448c34a418f420d8c52083ab074a2ebc6174a418796388c5208baf84d6219a447c317111e2ebc5fa836326052fd65ef891b03b22c0c5e5c3d107962f2a5efc5ff13312f6e2f88998975f0c5c0ec83d107962ecc5d78bcb8da617025d9c43b003e288c9814baf911e262c4778b7f8332246a447c31703b210ec00f83bf0da21d3438c836903cd221e1e5933a862f16e40ec806711220c5c443889f111e1e0c3be88a111462cbe3689266911f221c44f8897111b))) (q (ReplayFast.packedGroup 6 0x1fec43e87af27090afe15f83d504b10afe0ca88c684b30654464425381c6019c1e883cf02ea240445b84cb09820ddc4b1896f0dda094c4c385f90da6234c26c8f9705aa069c121887f125a05cc142831d0a2a1f72129c0ff07aa085626a895282f302dc07184d5003210cc04681790bfe08520bcc8e102f2215a10ac4cb01fe085442c83d50be2218210ac4d501fe085413582178be2132c47483d511c50856009801908e6025a0a8c8b507aa22ba0a3c9510bd6231a071c0670f020e7400c8433113e1e8414f80e3028e24bc38f9437011a0544476886502f309ac04a41518876007c9ce414781c6019c1ce87810e1a0c740bc8b91028e0b340588918828f019c10b87d3050a0bdc1ce829f057e22e41bc87a1028e4dec2b18971019e0854476825305fa1f543cd815107562adc61742158876007c0f581e6828f085c14288b906f20e743d083d108660f34458886504b223b4120863f0faa1f5c3e687b90fbe0eb40a381a5035a177444d41478f36051c10a421791720de414f839d0f4210cc33086710cea226c45881ad10ca096447682410c7e1ed410b425984d6015a0bcc31d0e1a0a141ce80670f021f4c14f82bf01c622e41bc87a105ae05cc06481790f3608ee0a886710cea226c0d688b082a3069403387a107a20f342ee889b035a06a445888ab07324dec12c8549047601bc0a887a905f90afe03387a107a20f3437586ed113625c433885dd0ac60afc3b7417980ce1e0407188b9063a0de43ea8f8e81c7019c14f87d3073a1e841cd8bd90ad2495c33a889b11620e6c2b480670f0220244978bd90cea2bb41e681bb24ae2cb44b88a8100ce1e040d6831d050a220416b80cb0ae502de03387830f020e74009801d02360cc407187a10fa60a7c18d80b70176220405e836d05ae05e4497828506ea155445c839b17b212dc2b492570cea25c444d8b2d1162032c0d68f9e8aab03244f8879f0fa902de08d80670f06038c3e9829f06360e743d083310f02127c45c816f0b720de405b84bd123215544b88283059a4e0c49786ed019e1eec7d2871f1f463e843d287df286e15240a883ad041a22c22dcc16f0662046c009801d018625941b6851b125e0dd43ff40e381c6134c26c84db08522532071c11b00ce0f4400983cf003a466c05e84cb099e12ec452852f10f63f644b58f970bce0b5c0bc88cd0dda032c49389790352038c14283751e9915ce3cd87d51f211556198811b0026007448c80bb059a4e0c3dd87d113e222e424fc39b1d2902be1cd80ae88e71364034442981fe019c297895d0be20d3e1ea8976862f03fc2fc85ff03b3261c1ea8962835f22944a389450eea24ea0b4c49f128103fe2aa81d90876007c0b4834f01fe0c5c1df40ff835e03fc08d8439085a004c00e848b017a136429f41698852019c0b48473035e05d42ff8b1d0bce17f41e5801300320f344d0895713261df44c084d9098201a40368f8b12e510a6033816908e610a4444447382d216e40338947128a1dd4214893a82d306bc07f811b0b7207640338439085a0f441e583cf003a0f340b48473128a155436b8f97022e247c214893b0a8614644878ded128203e42fe85e7115a24d449f81bb175115560d780ff0236145e009801d0186134c05d4169835e03fc08d81d900261b443898aa502d21d32239c1af01fe046c0ec8067087210b41e58013003200741e684290a8614bc2ff85e70bfa145c03480bd097611cc441897312ae235c60b89928a2f03fc08d8439085a150c0d781d900ce0f2c1e684d3098e11cc4b9896712ae26044c983eb0a2e3b3a297c9990f0625f2239c783121e25ac4a683eb12f110a60d780ff02362232131c473210d06be07f811b0b72019c21d801f035e1e841318943128a1dcc3bf894712760c6c214871f1e7e50dc0f1834b0b6110a607f811b0b72098c03381af128a250c3bf893b0ee6251c18d81d907961e8499d872f0e521cc421d801f085222b452a8bd28853247c08d8439085a0f2c07c82ff1bda1f642a287a3026205b4205c4cd10e9098e07f811b00ce06bc3e985b101fe046c03381af0fa60a7c18d85b90f4207641b6826306de2ff414f836d18850f0621d801f14a9098e07f811b00ce06bc3e9829f063616e43d083cb04c64b143468bb484c70f2c1e08781125e098c45c43c1879624c413188ba86db0f441e78f3f053a3e5a18dc439003a045c4048112853f2fec3c0877b134106be0d7831b03b20d3c07f85b900ce0a7c132c265077d0a7e14586dd154a007408d843b003e004c14f89470ef224ec29680bd062e448a14fc28b0dba2a9400e811b002611cc29680bd05ca0a7a18dc0ff0236004c00e80c309160c6a197c6f10e2601d4765431b81fe046c009801d01861b6c2dc81d900ce1d342d8871308e6155449d4263863624920d7c0ff023616e40338013003a250c13181af0a5a030c03380ff0b72250c131852d03b20d3c08d8013003a0cbc05e434f8dba1c641a7874e865f0b9436e829f853e099621d801f062d06be03380ff0b72250c131811b03b210ec00f83bf035e4b1c38c83170b6106be0ec83bf01fe10ec00f81af0e32099418bc36503cd099608d8013003a030a0d7c1d901fe046c009801d035e1d32131c11b00260074239897f0de21c4c21480751d961b6c0d7c6dd018503fe07f8317035e098c09c930284c7) (q (ReplayFast.packedGroup 6 0xdb606588b912e215940b342d1835e02dc033806d0ee6250c3ab8a170876007c17086f904a607a2166c27310c9094e1708389287501b603381af0eae285c05b894500da094c1ac82cd0775094e1b68067035e1d5c50b80b7128a01b417086f912560b441298439085a0064219801d0a8a165425f8579071a4dd41de834304e60224538436d80ce06bc3ab8a17016e25141668b2085a3094c4b380b7128a01b41708067035e1d5c50b807501fe0f441e589ad07aa262c3708241104e0ef2129c1af016e25140338757142e094c166c27310cd094e3ab8067035e285c03a80b7128a01b4371824105c20ef2120c43b08720b0c1c481bc838f0e34a2b406d835e267405b894500ce1d5c50b891b05a61b0c03685eb132617d44c5919d104620944058fa5142624149d88315052901b646b891b160601b44b381af133a246c36182d30506019c3ab8a171256177c2f98993135a06a437484cd096e1bf444189731046032c1f5880b1f421d6c2e6406d835e267448d86c305a602dc4a280670eae285c07f824113261bf4411880b04a6235c0d48b030be626b40e3840500da219c2e682eb0df6199c482425380ce06bc3ab8a1701fe17d4300898b07aa26b2120c1af00ce1d5c50b80ff0bbe262c1ea85e912ad071e0d7899d0d86197c4128fa503520b4c0338757142e3ebc0c9823d11de191414a8315041106be3ab8067035e090412982cd09960a2c0e342cd80ce090412984cb12c603fc48b84c109aa13644b7895310fe076416885f90bc2234c4c7804d07d61252129c9990eea25f2120c5fd0be209044c5875701fe10e4009801908660f344ab83d512ce094c2f385ff09a612ec4c0899311ae01a403689730ade153c1f58d2e848317c403a81af0eae019c3ba824112ee132c0e384d909960a7e009801d018109062fe80670eea1d5c37484390026006421983cd0482090c129895d09a612ec43d85ff12d615bc2f388cd00d2032c4bc804d05b60fac0d4932116be34bc409875d0f9d094e03a81af0eae132c0e384cb121a065c2ff88c88487253426589488483019c3ba8075035e1d5c07f846d07aa25342ff88c7038e08560cb890a838f1bbc21d84390026007426c86d71d961c941c48fb7017906be3ab80b701fe019c0d784cb128224dc2f884d5127a05d61ea8934816f03fc033839d016e1d5c3bb81af053e05d426a84cb0be2039e4ab80e392ce0f544c540b7816e268403380e3073a267416c80e713161afc0e393bb02a1071e05b89a100ce038c3e9839d133a0b64073898b038e21ac25f89730d7e1b9c9628e27117624c41bc8285019e1f1403387a102f2180445541c7933a03fc03383d512ce4674411882f10163e240a892c51176389c49881c7096e25ca0e3c6e7019e4c8c0d2c06707a20f340d285dd113606b41f588b1094a15249bd41518f42198433a86711162226c0d68fcc81cf071c033839d01c602dc4d087a10bbe226c3e9899d05b2039c0a888ab02f221ac1cc8675286e1dbc962871f0a92158c45d893112e60de414283eb019e2b3a0e3c067073a038c05b89a10f42177c44d899d05b2039c0a888ab02f221ac07f88b1048609044778253038e0b343308214859b1ecc41787ab1016172434a86fc84a70f34204840510ce09ac740424184860b641e68241038e10242028c090d1e3a02120c2d90f561ecc3e8882f0dfa0f441e786930d763d147cb8930842b19145d7869082f31e840d481a7113619cc458415180ce17d43d040e781c6019c1ce85f30f41038e05b8bdb016e03fc033898b01c6039c29740e3816e262c07f80e31302039e26a895707aa132c4b340e3816e26842f38993131603fc1e883cf0bfe17f446b895707aa259c26986d511063e5c0be893103521bac1ba828509a6220c16b804d097625cc0658f4d01cd02de0338783016e038c0a888970a5e17c44bb85ff119a17f44a68429032e02e4488415182f202dc07180ff0996090410a84d50ce60afc26083990cea50dc962876f0e0a1c7c2a484d90bfe094c0a8837905aa23244b0887912b60b3449142d587aa233c4c2887d12da24a4166c2d50352032c1f58285159d094e4638949129e21dc4a5892112a20b540d486c701961bb4230828506ea3d3a10ac24101fe076410a424180ce0e741e883cf0bf21b4c2f084d90be205d44b188d310fe263c2608f9705aa1bac0d4896f125a1184065828506ea0ab43fe84a307d6180a0bcc0b701c6019c07f817904a6132c166824102ea13542f882be848303fc21d84330982202496280af0e0a136426a8241066317842f88680848319841208953118e25244a7894b124219c43638461050a0c5e406895084830764338831707aa23f4467898510fa25b41208928862f23e4464896110f2256c491824184861bac02680cb04810b3626a85ff062e254a15fc959131a0f544b4425380ce1e0c1e688a50a5e23ec0dd896b0bfe019c29788cd05aa069c12185e70be217f44bc8977129a10a41f584d3263e21ec40987b3270905e605b80e300ce1e0c0bc852f11f622cc2ff88cd0486019c29788a507a20f3c2f385fd12f22534375842909a61b5443d8f97019201344938241850a2a620bcc0b701c6094c2ff80b701c6132c12981790be2135407f85e7057e257c47e88b5129e233c4c284c104820b540d3896d019e11841f584a309b2) (ReplayFast.packedGroup 6 0x69406380af00da019c4cf89ad11b21af416e81bd123a093c483825d0df20eec1758315110a0a5637e8283904a3e942b6424f80da069403380c7135a23640de891d133e1af405781a7049e0bac14183bd04d2064c478428385ba1b9c1c68389117a24cc26189750cbe033c991882e849f23640d38013003222140349273047a026443441bd80da031c4cf86bd00ea02bc21d843905c2094c37086f90e4a09044838ecb077a069c163823d008249cc44241a580ea031c057806d01fe019c0d2899f057e26344d688d90d7a06f437c8907034e065c48e86e3099a090444283bd047a49ca10cc4cd110906f64c688d905c2065c48e41a5837a004c00c80af034a0bac0348099034a0b845a341bd88be02ba0d2c81904d209cc4258861032a213a0bcc5f7119e23040cc88be82eb064c485414f90c2215c1ea8858818f031c057806d13360bb41c783b9029e134c36a8175079e0f447cb843b003e004c00e80bb13de079a0bac3cf07a21b547cb843b003e0d5c0f3414f818e053c4a980af05da01b44cd88190dde0e3c1dc80ff047a06245148bcb03b203fa0a8c34f12b9053e26d80af05da133c03680c713360e3c1dc8013003a053c48b83590179053e149829e818f02bc0368013003a053c0a8829302ea093c26d80c682eb0bb440c82730bfa215a0a8c0af05da05442fe8174829f02bc1768401029e05440bac5f100ea1bbc057806d01fe10ec21c82bf123a1b5412981bc82a302bc37c843b003e0e3c40c911d0771053e05782ed0be201b42ff814f032e263440c819304d223a20a7c8d9103204c6139884a8163069c0d488fe815f02dc0578909026202c2063c4cf018102c605b80af12121b24141806d128e019c1e783cd0f42250c3bf82d3127602c47d1891f0646031c49c81bb096a130c45682c110ea1dbc92b82950cea226c3dd8ab51161031e03380b700da251c05789090d921e844a182d30efe24ec0588fa3123e0c8c386814f018e2f4c24f867501ee22c41be87171fad031e0a780b71286019c0368947015e242436487a105a61dfc49d80b11f46247c19180c710d603fc45684cd126e0f5449e85df11360fac41087c30df9053e03380b700da251c05789090d92250c169877f127602c47d1891f0646031c8d0893709161652064c14f0ab5031e25f8595127214442648937052a4bac3f887c0816302dc03389430efe24ec057890905a61b24141806d128e15242b18569127222b406780c7123e0c8c0588875019221ac0ba881702a105d605b894305a61e1c3fb4151899224da064c0b712860a0c16980c7123e03243fe882d1689032605b8943019e1b9c03387a100da251c25283eb127e303433881a4818f033c05b89430dce019c3d0806d128e0f441e7871f1f2e389ca1b86610ce222c444d8383035a1f1c156880f0ffa3f3440b893d0dbe24da058c0b700da251c03389430efe24ec2b189390ad222b40678549015e242416984cd0fea24da057c06d016e251c378806707a20f3c145817512861af43bf893b016222440578ecb1f2e1c1448f832902a224e406385490ad222b406482ff019e05b43ea88750ff2133440b8936818f02dc1e783d100da251c0578f97123e0a140ba89430d7a019c3bf893b01620ca4378828b1d961c1418d86e70f4203fc0bc88ad17a60e6c24f81650cc219d4338816710ea01bc458889b018e0b7c1be81ad0f9e165410c883d0a2208f439e862f00b505e61e783d100da02dc4a380af1f2e05d44a186bd00ce1dfc49d80b1112210e4216813d019205b443a84cd0a8a16520a8c3cf07a201b405b8947015e3e5c0ba89430d7a019c3bf893b016222441e681bb098622b4064816d10e902be05b817512861af4033877f127602c4448806d128e03fc21c842d0d461b8c37080af126e151449e88ad0a360f5443584bf0b2a24e42a492e6816302dc033806d128e02e449b80b110d612fc49c81790d461b84057893d115a033c05b894300ce1e8403689470c0222ac16e86fd0fea208c2a4880b02a21da20bcc94310d612fc49c86e70f420a2c37883d1079e3b2c7cb8705123e0a142cc86010bd224f4455889b0b2e0b743549360816302dc05c8937016e0a2c03689470de203fc1e883cf07aa24f43708ecb1f2e247c0bc80b110e905e603387a10bea22ac0bc80b712860b7437383cb181a22b45e986891d3905d605b82cf128203fc2f885fd017205d449e42cf816e25042fe8935080202dc44880ff087210b400980190be208ec2ff893d10ea231403483d5009a24dc265893b0a8614640bd8cf682eb05d449b423b8be224f407f84d3126e0f5426d8934826325042f8893d0bfe065c46240c9816e22b448f870d00ce1dfc49d889106520bfc07c87d50fb21e8c098851b126e102c1bf828500da02dc4a380670f42032411d92c2822b045479f41af87120b841a183b6822b10ec00f871f068a50dc0f1406d816e019c3ab81af1256285c036877312860b440338773059a04541c48013003a0eec1de8347214d0456033877312321c1c374843b0872007c00e892f07020b341dd8b1f06ba227c08b811511aa0ba437c81e8822b2c8419186c9059e0e2c48181a7022a0ef41c688b905fe1efc3ea411585060ac4175888127061eec08a836d1f410e2e167832305060e2c33986f913220bac0d4888127061eec3e88fa105fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4652b80c6828f051c2ff8954828f17ac063827100ea02bc4ab8269129e051c49a82e9077629d41de869105861d020a3c6bf015e255c03381c1028e031c138807505b21dec37e89591046496c552880b11ee1b740d6890b1f9a066433088e10c921a42134c6d9069d053e1688964818f218c13482d7029e21644318075018e1b6c552839f0c4e019a16bc4cb06ad0b464aa83d51311053e23680ff05a209a416b84d9065e053a16bc2d104d20b5c2608429065e11b41cf80ff00ce218415f83d50ef62552214c269018e0f3c1e687131f810cbe1cf80670b3a218c06386d9065d0b5e168846d10c609a41ab84e285a30e7c13484d5097e135c16882d705b22202168c0c705a210a436c886088530e7c431806708521dec2f989888853218c03a80c7154a17cc4c643ad8db21b7448942d190c601d406382d110ca10a41d68aa48853019c1cf877b10d10b4643286cb073e218c0338269018e1bf4412882d1f4a1fb43c481990d9a0c541d2832d05a2225415288e485a3218c06382d1164e14447da886e87333f0c2d8438385161b7435c437b8f0a019a134c26900cd0dd61bd837512650d3e1e883cb069d09a6134839910aa0e0c42f440b8c6225021ccc0c70da20e6442f43ad8dba21421cfc26910a90e661348855018e1df4431832f865e21a21c1c78510c909a606382690876007c1becb81077509a611e80c701fe06241be86db154a21a41c180c706fa019c0098269003a1de443284d315290e0e1c1885e871b20fc4be438b8da22a921c1c269018e28d42d84269818e0e0c1348ea50d1e218a134c26910bd0e0e063837f86c20eea166c361087610e421683d108660b0c1c4838d21162ec2134c269018e0d841be853902760d8421c8067077628f43bc82ed059a265a134c0c706c209a44348713158e21621bec26910b10db636d8aa486bb101469c426990c6031c1e883cb04d21b641a7c6430b8109a61a78861018e0654427826906be0eea1abc0ff0be213540a7434f88da212c43185f501fe18040a74343880a100c683433387a20f3c1458c0483670f441e681b286530b7c16b8942864f1adc04442fd8e1a0dd418e82fc816f02dc057894480db02bc03689a082db13fc0b642ff8c462c5a168c6c125d50b3e2109210855b0b7c9c442a586d22b9a14fc2ed103106de0db8326852b164c79a428388864542137c1891759095622585da849f02ac5ac40af8e4e02ba120c28b285d086608e902a834b50942d7417585864c9a0b6c6b1248504c6a25908e822b04b45de40c790ce02be0578067018e0454388813104e605b2098c13100ce031c08a8711125602bc21d801f077605d41528e2703cd05d603380c7022a05b600f801300320074432877f26e104c60578067018e0454495838f0e22004c00e826926da2a744d941158262135c0b680af00da004c00e81a502ea0eec08a82532861045603680af022a0694442816d02ea2c7c1dd813d26da0d141cf88a301f224ca0d2c115027a04c40b680af034a0eec10c936d00f20d141cf884310a603e44224219815e05b409881a5049e2c920d2cab304d209cc425884f0be60654430411582da02bc08a81a5071e2acc18d8fb7043209a4139884b109e064c428421986360eec127834718850696098816d015e01b445e8175071a0ef417482e111b224742f98197131904560b680af00da03fc009801d022a22f41c6817516420ef40b1805b215202bc1de82b7077605b403a843b087210b41e7936d068e1c948ae417584e621a208ac16d015e05d408a824f188505d613988490d1a4b120b6c131015e01b400c899b071e12fc10c86e712de069411e8175122e094c7db892d113a0c6c14284d710fe0b7c06580f9116e4b142b48661210601bc7fd822b04da240446981a7242903e60b680f90ab505d6098817509ae21fa0bac21900da266c057838f04820ee418a8174848308640d280af05d60b841d9887f122e2d144128fa50ada0ccc47592d710c506f621d801f037d04c609881bd0433031c4cb41bf84ce078a0dec0af00da031c098899b071e02dc1e883cd0d7a254c0d2823d037a0ee418a81bf11a60b7437e88230fa2086463689008433218c13388eb03263e4448b8253125906fe057806d13360e3c05b86bd12a6069411e81bd077210ec00f8255223906f61e883cd05d62e8c43f9273034e06a44808f3b131d0696057806d13360e3c1dd83bd062a0bac170887f122e05d61418b448263031c057806d01fe01d409882e904de2acc2f58255077a267c4ca8907071a0e2412086e70d7a06b445e89330bea0afc371891d05a6303410c4131818e02bc0d281bd02ea235409886bd10320eec16582eb05c20c544368295118105d60df885704e601e440c88e105c205d20dfc5df071e1bc403a80ff003e006414f82eb09861be440c81bf047a09cc16480d110ca1af426680b1055a3e2438742ad9f5e101442e88491042216214fc5df053e0b3421d801f10320eec12782e11232064c5b988ec853f004c00c80690d7a0b7414f81a7055a20641dd82e1059e1bf44128fa501320c542b68850859f0b84439819310de01e442142ad847a09cc9398842853f1af414f823d04ba21c447f81a924e50a7e16e86bd10320eec1708315049e23cc14a8870849f2064159843b003e50dc33a871f27b6079c03c8bf8837b) (ReplayFast.packedGroup 6 0x38e33b8188816700640a384d301c602cc072864f0c920762072c0c700da02dc133829e81670544071801905e6033c21d842d016603941b082cd077106be0d78403081234ba0d7c35d1ded0546071801909a6019c06780b70da213645ea8aa5029e17c40b440e38032134c0d780e303660542071c01909a602bc377814707a20f3c07286b917961b4407141b38032051c10a8bcb03b106be00c84d3015e051c35986a302a22a945e580e282a3006426c84d3019e2f2c0a7c06d00ce051c06382bf02a21df40ec8b6106c24bb2067c0cf029d06660b484cb0635053e28b80188287019c21c818901ca0af45f781b517860eac08e8890822f1bbc36883d1079e1ae438c8741092e0eea067c019018e10ec00f82e7019e01b405b8b29053d033e00c8013003a20e4067900b0dde0a2c1e883cf0dae1ae438c8264819f006421c842d09a6136429f80190dde0a2c1e883cf0dae1ae43898067028e0efc1ad81690be208ec0a8877d057d02ce32e85f10cb5006600c80cf018e0f441e5806700da1b64059888b01ca050c13682e9077a0eec16181168287033c03380b31116039400c8067018e222c036843b08660f34a2581430776096c8f190850261050e36c83d10796045e3a085c081cb0abc15c824281670064067826900d9006606780b300ce222c03a814f035e1b6c1e7801907a2039430586f30ce61ae438c8c4281cb222c0638271013102ce00c80cf087610cc168860f0332050c341405d818e019c52b8049871a266a00cc1b3019e051c00c86f3056e0b0c30581d3077a031c379860b00ba1bd402580e500cd006606781c70032098c0334019838e06bc0a786db07a20f3c14686b90e32033c06384390866007400c84bd01660174175856f022e183c02482730df2015a00cc1af002600640348a3503a600741bf80ba838f012c0d9814f035e051c0678439003210cc29684b7099a20cc7c981d3062e17ac03380e5077a071c2ca40e585be0b644cf888112e2264419480cb07d6165c072879d10163e242e3875909490b6635f82d90ef61bf44ba832f11090b7e4a1893910ea032c16f8fb315810c5e00c8833019e031c21d843303321a0c37d888b00cd0a360a781af0e4e11b406780c70876004c219801d051601d4307819900ba1a0c146857b0a5a02ec08d82bd0a4a3212146c075055e0a3418b843b003e0ed40f341b3829e06bc06789890366019a197c82d01961e2407241b3931a031c21c801908661dec3bc893d12ee261c168852d0b2a09cc4198fbb28ad06be067806c829f033c03681470636033c15f814f018e10ec00f81af16c209cc1be41af8ef6019a0ccc60f03661812067c1af0332033c30780c7016e0cbc1c7826d07790cbe05b82e90c1d0cb61968405080634ea196cd3108123be2195d0990c1d033e0d781990de210ec216871305a6033c19586db0a5a4b1c1cc8750865706bc0cc831b83b2051a067c0cf073a066418bc40b00cd033e378871305a6066418b80cf122d0b4e1e883cf0705033e0d78199028e033c1b681d8819f0b4c3618189047a0ae4157828d0332051c21d801f00ce033c46183b6835f066437881af0e260c6419982af0572062411e8317122e0b4c18d8941076e0c54554431b835e0c640c4806707562fba067c2b90e26102c3b68f470ac615244568939019e1bf43fa8823105a24dc7c48789094a133420280e510e90c5e0cc899685af3cec0f1425784ae078a07cc0af018e0e3c133936d068a3d4c59088a1063624c444180f91cfe22ea159c71100cd06be05781ae850b0acc1718130835f26640ccc0c700ea066413980af035e0c64142891b05c22062142c0750632031c03c80af11de2acc0c988d6835f066405780c700f20a14477898b16fe031c03c82730876007c0d781e6850b031c0cc8079035b10ec00f925b03c5066603a8147018e0a1405b925b154a0db418c86bb0dba053c5b082d905ae24344af88f90332238c13586490d2219843388961035a4eec7e642d7828e0b5c16c86bb07aa2a7c1d642d78dba0c5c1ea890d06560cb416b88e2862f0eb4195832d11d20b5e152889307aa2262142c075050a0c6405b4285850a051c03a893d07aa0b5c49b428580ea051c142831700ce1f4c18cc6d915490c5e03a897707aa257416bc36d016d0a1603a80670fa61e1455286db0db2053a10ac075062d051e4a98075042a051c14282d7062f0e2c05b42d7828e085449a894d06f62552142c935129a25643be8066842b051c14281bd042a0e3c7a9895300ea2a9436d86d109cd08561428147129a25644a980670ef225542ff85f1042a0d6c9814215929e085446341bd837a031a0dfc25b037d06f612d81bd018d051e0a38952850b02bc4ab4243831208f41de4147828e231c1218955018e019c057895704d2253c16b82850c921a44305867112b21dec49a82db86be4b5a142c8c7050a253a16bc0c704d60a160ca88e08487231c06380750af60f4400983cf00321bbc26c85f10982090c057887700d2253c4a586cb12ae0b6c06586ed08c21b4455286b912b21c1438c8921050a0e04168893505ae097c13588f711c2069c6148f4485af02bc4ab86ef00ea0f441e786d10d721c6449082d70c921d0447082450632363a16bc0af12ae1bbc03a83d1079e1b4435c871912420a1438285f1129e1a4433085e7062d)) (q (ReplayFast.packedGroup 6 0x1d2c0b48e3b040a29aa0b4c01302d109b622d8403035b06b422e42698806050c073805482d33d9c22e8d65192205a20b7c0130d1218742228f6d02de291c35285cf2566168211dc23b216e38e40a18cf117c6099615e868f0c46080c122425984b233ea131c01316b909662018c56848b074c2128f93002e00ec0f190af043a04c438190ba8477004c0a18245047607ac104845b080633c47098e231c7a0e8c22e824d0b06070471b93431922025211dc013048a08ec0fc845b0806384c71c83bb1c7a0e8c22e89d30b0602546488e36848b050c15e82450046116c200840317c6384c0788259012a359484e8ae9282a3d9c7a48039027638ec10590bf2901096671a803710664abc0e081cd17c60af47bd932b041638dc8658c7284af006c05093c4848b33c4121c40316b6116211fcde7213508ee85b8e22842f316467f42158b06390a0ecd09914a105e60bc845c838f3164688403f8456114c0458ffb002e4ac431481e9007e1a3479b901b062609f438f815b1f0106fe2e190c4837b188c50341b78de650120dac5c30f9506ce806855a835b02b471e4199a5e242ba0bdcd6d0b0635ca0bcc5891c7905c686589fc82d338dc0a3c5831c79050e85981431c62051c20080ff216a39020a7c12f2159051e0a38143218238c20a3c14f1c81050e0a381690d1a2fac15e84091eea015472294170b9e05bc0a18e4082df004c30e8453088a2a1c8b5414388123dd472281690286081c712812f07b2185472441438812051c7ba8e4502d20154a0b85d70b9e1a34229822b244e2fac15e881b08da0f640a184570cae390c3938713278e1ec43b38e490d720b242c4829b01e64b5414441479c8e05a422d84091c62450472281fd028e03fc8638e4082d32fac15e8e1508b6102471881ef2752391407f8e4102a3110486384870b4616f42da863d213e48e422e414fa49239220a3c5a3028645bc72241438b4616ec90e8e30822f390407fcc591c9103e60db934081cf023c23a8cfc81cb02444d440cf889e406a063c62303d102e61b2937e816f05c40bb817302de28ea059c46d265102c63bb877b146502be1a18e810812341204bc2e3244901e6809809480db198c68b40679f260186014807080bf140c4d8405d882e4ba2024cbcd03d1007e0f4834b03c500760478e7280331bd426e401381fe012405b80af0026012400c899d099e02ca00cc049003a260400986f70032007c30084d111ae220c2f9898b064220b43c4805d0172228425c817b055a25ca02ec04911ae262c0cb891a803f1bdc00f801d8026132c264801880270e74024801d071e01740de801300be0ef405788ef05c22e8c0c9891a803f012415940138026012402e82b280270074063843b003e06fc1c78fdd1ea6004a02ec01d0092031c03c80af00ba17c42fe80e680bb02bc024843b085a006430085f30cba017202fc0f90775017646b8c0911dd0076024806c8027004c00e8ff6809302cc02f80610092025c033404980920d840de83ba80930174030805f0166004c00e80670092133c26d80bc80bb02cc2fe805d00c2017c063806704c609cc0d8405d816202cc030805f00ce098c212805c816302cc2fe806100be02c40338143022e05a2058c06100be0124033409782d217f413140618166135403084c909ae017c0638013003a019c05e82a505b6222a030c01d00c202cc26b8013099202f2030c05f00ce02cc29a80c709aa033c05c8439086612fc2ca857901b20184445854906ce0efc26b857b084a18042f4868f012e4dfc03e82cb01ca363c0a380b1029e0e944a1887512721b047d780df0fe9053e1e68e1724d638520a3c8d9029e2352072c8db01ca051c46c814f8ef623120a3c245047e23d2072c943048a2352067c0b309ae004c00e84c9018101864b489650ef624da02fc05f016603940638061019e4a24063843b003e095a072c0cf0166031c07286d1154a062411e84252511039602f80cf028e039421d83d1003e0f3416b8606828f0f441e5926481cb06b402fc0cf018e017c1358691018e09ac1e083530411017e06787130166017c3688acd0e9a0da426784d51491017e06780b3018e03940a3805f04120da400e80130de21c4c16980ba828f033c072805b0126031a072c0670de21c4c16980b3018e004c00e823d04ce0624205836d09ae0302067c42d019e08f4347818906322d5a067c0b3019e10941b682bd079a319c0c480e39eba2d9a067c0b3087210cc06784db098a135c07186891f721d542b840e380ce26bc20540cf803a1bc438982d300260302059c019018e02bc059806d016e0a7c13989988167033c00c80c70876007c07180b305da0d22059c0cf01c60064368843b085a03940598713042a19640d985390e9902ce00c806701ca051c2ff85e70165051e0cc80188167039406780e3028e006436880b30dde0f441e7860900ea1ae438c815116c2053c1ba8217098214d42ca854905aa09644af415181ca033c07180b902f1039606780e30166019c00c85f102a206d40b484cb01c906d63688aa517aa2b320a8c6ef17962f543a040e580ce05a429a8013003a0efc41c80c081c7019c00c80c706d24b5c07280e30c9e17c41df8acd0a6a05a2072c36900ce132c56385390e263ed40b440e3818e0da496b80190da2019c0a38b6101c62a940a782a50635) (q (ReplayFast.packedGroup 6 0x8cc1178356868702541a1421b8612080498e81e704363d521aec03720f608d49a984530846057c0b09099221e20cc0b8407d86124c740f3807d28f50d6e09e8c7286af4754a0a4327806e0c9a124c24908b90d4e11581b6869f113c9549000869303c499e40db8d02170c1f9849b01b503fe007922a81b7109406d80fe866b31646944265889e0afc132432b804600dc05180210316188c10281ad02660c1a194c12d15250c2e2e78bce860f4e2c16480ef27ed0bb61d09472854b08d40f14113868e044a132c44f254e3da414542498b1e3ba2122c5951631085601b8425255e20cc0e682bd0f620ca20b4c20b27b9050e99c8d10822f163c79640e781ce050c679811702d2039c10a8e450b5a09240738031048a085472281fd0d1a392422e863d0b061cc43bf8e431c4a113c3e582010bc22b82124c0e70062091410a8e4503fa1a34724845d0c7a2b7c513878304ce2c32122c11701ce050c6798e47048a38c41c284231efe0c1c722424581ce391c10a91d11c8908560738031028633cc5f5826481ff187422793c7244e1a043b187670b9e3f1c35c86ff065500c607380311c8e039c70a8117028633cc82e8e31084a03fc04a81ef08ba15ec10a8e450b5a47bc31e846d0e4e150472486290f061cc4126824b1c4a0704105941f03c60d44803421581ce045c22e861d088a0adc10a8e488063039c70a80ff1ace07bc5f48be504223d94900845d20d6092c018802f06f21f3c40985cb1c9108ee22782b2822f039c08b4169a0ba38c207fc14301ce33cc5f582bd02d22d4c7188025084608ec22980ff1c8211047bf83e10b7a16d424185290a4e0bb211dc14301ce33cc0b48b531c62108c7228e1503de391c11d8e4118923dfa11dc0e71c8e05a470a8e4501ce07bca0e8e48834b01e4957416981ce117407f8e411c92160c16f8e4281ff039c07f407988a200dc15e81c103aa073412490cb041601e404340e78476039c0b481a5057a108c0e98f9300520094346842303a6512c9df912f091e03c47c982450856005457e8f77221a138a136c1eb03f24bd4857826d1a3106960b4841f216a050c11d8169228233ec0fe80e7047605a45b681a508561f2a0d2c143047605a48a08cfb01ce08843148b550d1a30e424785a30bca0a94677941b040206941a392f4854b33dc097873516b6316a136c303002e09b2138c30b03cd039e13881690692417411d814301ce0d3c0fe920d1e92082c19a82a505190cd609e905d1cb251fc8b7932508ba15342d1857b1caa4114218833520de389c9b38e28869f35c41528d6a84e305a413883488437074c12f821b043a50ca1a4c14302d233f41a48cfb0c260a940fe8cf708ba18e4220848728fe15ec85c4349847645040b44333884203c489d8fee863704f4105852a847705a4860831b012a08ec0b4814306660d0e012841f16da123c61c80f1274e4d0c2158431227600e401d85f50bca03049538f6b15ad0cce5ad845c865f0afc2874329846e096218dc169028608ec18d8321884200dc229912f18723e4c21885f50bca4fc218dc45316aa0af422e8b5b0882431c2de85b5213e0b4218cc1c12685004e0098b22862f004c53042f380261402176c01314c5035600980d485c3004c8dc42df8026324216dc0130ac10b66009866485af004c34d42d5802647d2169c01326350b460099018859b004c8d842cb80263faa15fc0130e290ade009924e8567004c61e42af8026479a156c0131ec50a7e0098f6e8517004c21f40218026008211dc23b053e387c0a181690516417470c82a58c2607f431c947928fd0a7e0a1816904760a2c0f7869f20ba3964146cc591ccd0a2e6768cfd078a07bc22e916f00da168c8638cf6847705a40a1827104750a26092855a84e341741c28e5718b23992121c1c11d8908ee9d48cfa835b0c0c11881e482d3050c0b481ad04764ebc67882431c764ebc0478d65006648347a4813d0416074c22d840108ba1a3471e857b17c60af405685831c6e113c27e85710936129c1f985c30c1a444c3404243a75e184c0fe845d0c7215ec393947f09d2144c7fa8e34847705a40a181ad275e33c411d8e1308ba090c0e08f7b041638f40ea81cd0af62f8c15e80ad0b0638dc22784fd04b23594906813d10524e4484c4259857a432c7cc4243828605a40d6862f275e33c411d845b08022f8c15e82431aca02547a4941f00d6082c57780f523aa42ec8244243806e3e4a11dc45b08020c5471d86131c2607bc5ee8be1078a117431c947f22de01b438585ab0b4e08ec0e0824d0f0640c439d84f3107620042c8423b9c2607bc71d916f0b4618bc309863908ba38ec71e86910eea47dc30441ad89f2116c20084031c4606b411d41b3827a06ca0d6c08f1aca074c906813d1c7a06b471d868d03fe2f8c15e873108ba18f42bd8583015a168c71b860f0c12113c06784fd0e06175c9c891148477116c2018e130c5e388c0ff820908ba08ec71d8243012a0eec71e83a313a5090e7118e3d1c2607fc39883a30b0618f41268e3725be19b4521423b8806388c0d6d3c31c7905a60a18169035a096471c41ad848605a40d6823a84db074c857801114a106b634786230d3a06b2121c40302d208ec62b824284d31e4472d4243828609a4345861d0d3a090a0b4c169216e38e20b4c23b08b6100c709826d088a) (ReplayFast.packedGroup 6 0x32140788425255e135c41985ef1e22498427284f70af6210226cc037255e1ec484c44d7806e462421284530d1218743409227011a175c2b490cb0ad647549fd44d5a1323b12268c72709a1133e17b84ce89a3297429144cfa66a01fa266c3ab0b1a060a265c61d040a0c2411744c98066015c8e791c11c01130693b861b0b8a142424884c0898b0eac82044c18d4e0a7428784bf814604cc06144bb8146008225cc07f06f6418470b44b78276030a0bac44f02e9129622082cc893f123c07880be891b0eec4fa43bda0960e8409e83bd048d122622293d887d31424753412789e2049a1efcf3f0af10ed631183688713005c1524369840a4c72185c5b707bd09b622182ac83bf51840ef8c7284cb0ed46dc421b873645220d2c5bb0886107c1f1801114a6123430e830b04ca315202bd0b700ad02b693b8d1880af42cc0568057071206941f4836901ce47049ad81f903fa107c11e8059080e0e140128cad1a32382c3de826d04350da605680570712069421c935b22820e9c906813d1e92082c11e80590912127c3468fe706d1127e24f84a3a6723cb224fd3390d3e3caa244d45526723c9a239c57d09d6117a235ceb10d0102b60d280ac88c31424a2743b985d20ee2203d1411a850e2685981a5071210e49ad8406887f11440e581d102e1101e02b808f074f4ce46a34399814a2db4217846a871306941c4843886d3113c01293bf083e0da21c4d35b267236ea1abcc591aa10cc60e9868f040608848b992f504ee005c008838914a109461cc8ebc834b43041f480e7034a48348e0933904a1096699c8eee834b0fa4073805708b6101c99c8d29011e367208bcc2d100501a625684de80af42dc02b83e90661015e21f8f6700d2015c1f480ad022e0af407a80e726723bc46ce838b1ddd045e034843f06ae11742bd81ef08b610047b38057078a18bc3098d1722de4c9427485a304b2045c7778d9d006e114480081a4815b11741f480e7015a0e9a1abc06906ad10ce2198d22887f01a402b83e908ba039c2c78ef282a33b9c62c8ef280d301a40a8905d02a207bc859868507d248cc201cb4d01cd05461f48403070a054424b835d81ce085699c8f2a82a307bc34f41178d221e0c3ba824d217a19a2034c05703de42cc034905d022e48cc6a7411796f62de40a8406987d2039c22e935b022d015e034805707d20d74073835726d611742c78eef18c608521aec3e901ce0c8622e858f1b3909661f480f5a6d6039a03ccd9518b23672034d0c100ae01e415e806901ea09641c283211b0109661f480e723e6118207ac41f185635f407a8e98846f0afc8a6406980ae01e420f83e9046e0e1401281ef01ce127c6db8cad26d601a4792423780ae01e411b90b3057a107c22e8589087e354211bc2bd083e42cc6a18b7119a603d630e868914a6110c2dd8c5508a611ca03cc07901ea08dc0e38d7d1d2e20dc1ae423781ea0c849958d7c81eb071c8598d0880f3107c1f481f70806009422e80e726b6163c6dd819f26a601a601b82bd00f201a407a80ed046e443c12c448398b2336a239c2bf07c64534008830a80af11cc02b8483094641741f480e7267611148e093391dde0b846f8448387d2120c198cd1106621172241c05708e641740fe862f084a01bc1f480e7057a025422e920d02ee09340e0922f08ff01aca0f80f501da2bbc95d90bb20a111ce02b90c106af0fa4859845d1a520cc62c780e680af127c1ab805708ba02b4774431ba162344202bc03300e6082c9fe920d027a108c012845d0af60cc422793f5277e11cc18d80ed00ae1d9ca404473a41a04f49fa844f006601cc1058025277e0c6c24187670ec611fc239914d21924e44244433188ba15ec01980730416128c0128ca9194e4efc19844838846120a251c3e928aa039a241d329292e120a1b4c6830d021d8c2e7836881b71874344844f01b5127e1f48497a6b6039a24ac20b1e9112262e785a12132005c56d44838846009499483e109ce17846ba4331a25e30e4167842b066101261848048863700cc039831b241902ce2d180b288eb08244ef4473885e1414864904488c34ea4686445f888616ec62a851d07bd10fe344861d088616ec62a83df07c61b6c008830b04ca2e1221dd14d14a5100e85983e908ba100c6ae80e688070fa41e7435786ae10ec690840308b50d5e1f4843b01ce0af401991cf26b62dc46a08b6d18724f1c8e0842f21920d5c671443b880e50d421cc3e901cd10ce2c18d28885b160c73c43b7876e36da214c7670d05100e20184070669102e1df89b686af0c441ab41bd8c461eb40de43d185ee4bd21e7c58b01cd0f3611092f51e7e19fa1e5ca7f1dd10f0622893e2871711441c543bd84163e621dbc05b1dc90ed60478d4485a3114c16843ad88a60e062208380873f114c30e8689254e05ba1ccd2b7053d0bfe28182fe871f140c14f438d8c460814a3242ff826e0bfa1c5c59309fa40042228383851605b6222836d02d90e0627e82d086ff18a415b437d88fa1224829437b85da34441d28d8e86f3163c66d4163858e0b0c0b193f486eb163c2c28f3286db1d14a45416d82da46521a1c06f06850da68a68fdf089e1a048f185d70bc21d9c8ea84e30ac6139a1b2c0f1014604cc7f7435f827a30e49e38c19062243221abd20d1e9204f410582338c960462117d06703ce)))) (q (q (ReplayFast.packedGroup 6 0x144c0d28d908a2700ac038814101cd134676884d118a9143e6f481a51bed140615e8d2f034a347225dce731d0a0fa634481a484db01941f4826d1a5a32dc741426d8afa4b6c13643e980ca0fa46968da125a237d21f4c06508ae10041f48d791bba4a9486943e989d615f430e868b07d204947e9845f1b210fa68a98de884db337c3d38cce846f0194136823707d23a0c057857701cd0fa6032850100ca015420484bb0c3a06bc15684090d16019404880e70b1604ac1f48d15040e04cc4d443e987d24a044ee94290c9a1ccc4f143e98ca2194ca1487330c2a28aa11bc06507d2341411b8e8287d301941f48501996e34b21f4c3e900a912ee0fc84ba87d3019420483e909773ad468a43e98f1a50a2136c0650c3a12ec1f48e7304da3a121f4c06507d245046c88d1d0a1e3b44015850900e204f4a278ed71d5204bc39980e7074a080c9de92f48977019430e85011d0639cc2be84eb0d1212ea280c0650a2614040738d9122523472289d1411d9d143e0fc8eb51d511406275857d0d16187425dc4590802117a11bc40908ad08be93684bb045e01946338236810f271c04344cb8802115a0b4c1691e0912ee11782bd046f0e7c11b448d81e21372117d26d045d0d2601e9484856f008c25d422f845e019471f8d9f056e098c77b814b292a37cc17f807f025209d477e42b780ca367c71f8c6918ce3bd40958349084a0adc74080951dfa132c26681411be50d260328d9f1c7e3bd4095834918ce01fc0fc82b71d02025425c83bb1dfa4cd44d5811505ee43fc09d43499dea38fc77b814b0aba4784236849b084a0d22117c2bd00ca18742808b99084a0adc04a848d040a08bc181909d29224d0a246c2bd056e35e40738689091a3612280c06501ce0af4344861d084a0adc04a8501040a1eb4287844f254e132c11782f7267213fc65d8dfc8a1f081407382bd00ca143c0f789de8a1f307c74284cb292a3772280c2bd056e039c34483bb06f627d2246c3a1091913fe99c8f0489f3163c2c28f0a89e70e845e044dd87b60684236906c87d33bfc1f48ece89af15dc74144c9a5ea3cfc80d43e7817a463c0e080fe87733b3c1c4cc591dad0bbe0fc82ee866304946ee42ef83de363a138c20504e105be0b7823510063f9479f902884f31b84307426f852e0bba032c06504de3ad4032861d0d1609bc1038283047a093c02b82790712113c9538331077208aca0b92270bae1d9c21f847b02e10e2603282070506015c1c4427980ca1874345826f040e08f4127806f006648347a4820b07ce04f40db844f23221a0491384010b86175c2e787630ece0fcc24d84c9012209e42f286570e8e516a264c1d323aa09dc1d9929f253a0b221f3d20d0192015c2648e4c84df01948a0826e851f133c1e6426f80ae0a3c137806507ce133c19883b8899f056c10191c286631a2c30e844f254e08f4127833087cf015c147806507130e241dc83cd8d16080c97a8fa310050ee66c9828119a10e2611e824f056f1a2c0e9842528960cc2147c26f00ca01bc11e824f0d16088410181b725ea0cc41878091287a0ee413d42758b0e2ee2137c06503671a2c1108203079a4bd479f901b04ea06cc8ac424f80b209ba0d9d0a5172905be30e8fe5040a0e22064c14b0191038e2228655051e14f206dd1cd1bd501960b780e301b6019402b824f056e35a4019920d21a606ca15bd1cd056d0bee222874b09120a3c32a42b78a92015c2648d5b20be36ca127d2c9073d05be06d806500ae05bc7268c8d073e36b48e684c882df036c131806481c7015c06d80650096093c70b861d088a0adc747839f28aa35ea06dc05701c6187470b80db088a0adc7478d07005a309c41b816f239e35ea06dc0e300ae385c68393a91cea10140168c251842198406d812b10360f642378471240e3d6497980df0b520bec74787db220e0fbc384880c85f719842a482fb1a220e562c6872b0a410bee238846f1ea220341f840e380ae18741ca80db088a0bec1e98f5d01c633d41cf8cd10066473c15b8d3885f70e5406d805707ce00b41ca80db088a015c30e9233175a0e7c6c982b705f50f9e9198d1e872b0e540f793a900ae133c6c98e331a3e00cc61d920d02560bec6f5813d1832142493b83e6899f07bc02b8f5d19a233d4019920d025647048e7813d19c234e428492771832133c69f429b89220a6c06040e381c6313a1cac0990d1218740f793a900ae3f9400b83951c6604ac11a82a503d208141f3c2f700fe4cd47704395802e187402b8f5d19ea200c11a82a503d21c7c7cc8205072a41cc09e807f02b6412c2c08d3885f738cc8e78eda80cb1094078823700461a2430e8057012a01ac032941503aa00e417d8b4b03c607a41028ae902760c3c85d8f4128090bee10582fb1e922e7a17dc20b05f64aea11bc023006e0b2c344861d08a64a9c0788425255e08dc41981cd046a1a04913808d0bde0e6c930859509c908de01180370596462426c40db80ae3a3411b8dab00ae036c69b8f5d27523b6206dc03300ae483409e80db1e22473c72540db990a32247a4820b0066036a11bc0571912321474686890c3a114c26b8d37046a1a047ae85cf1db2110c01385bb18aa08dc1f344d780ae321464480370d12200c9c0839b09ae37fc0aa933689af015c344861d08a608d434085d710064e041cd80371912) (q (ReplayFast.packedGroup 6 0x165408280031ca21d6426b8b370ede1dc47dc937b15fe2cd418e8cc500fd145e1dd837b160d14569b4801b0859144e3998520845f3ee415892fd045d143e02b8e728a0b103c57245018ede4dec66244fb85f24392277c4091a81135e59b93e1160d09461018250873f1ccc1cf44d18ee24dec75144cf83f2300225dc51b1369124e6e0857d1b75066e0cd84930f0a1df459d449383362c4c3bc8b0e841b10641068246885316242c18ee28473114c11c842882132e2c08440658a2201921cac4ef072906f622281bc807f4d4c01f428585ce0a12216c6b1085911ee1ba87928507003c1414399891e0e62062c505018909c6316827086db11141b6410d8916043223bc6f515610906227824088e74ad454b44698dda169222fd42513d911663768f5088af1104249443f83e64c62216c6ab15a90fa61918aac862f300c18b43cd882a29621dec12f15150e7e0978520872312048bb43899f460e4433f436981ce38fa117c3a3045d0a0e23480d581aa12d2082c10504da0a0c8a28e4c858b032423b8d68854b0a946cb8e37028237ba152c0c91aca05146ab428f900e2cca082c1051692394a141c5870afe392a136c58f0f22160c72a426984d215fc2c48e8e84d33a5c2c18e8c84c72cdc59a8777160d091e8e9920b059108be57d8af306462c420b7c25502dd02c64fd80b117ce27da107c491017d083637a8736836710b4688419f87360e5c341419b966e2ccc3bd8b0682df49848e990e2820b067c13440658b162d6a018c39b24a1000e018822f00ca0e246958c6700060e7c6cf82631dee44a471f4003806208bc03283891a563bd40cd8e81020a367c049816f040a06cc14180031d9906ce032812b1c7d000e03281ef040a071495189a91c7e04cc6f981b300060f540ce416f80ca0e24018822f1a5604146cf819b1d0207140f7802b009e4a8c2008093045e01946958e8100fe00ac3448c6918ce319430e8e3f239e0e8406f80e11dee091c22793c70416083c1068681244e2b3c2e787670ec60eec4f986b9058a3f1c1e686ff09223de2082c03100ca0e2477a861d02de08d41028369054a07946f9801705ee0494278810520f506ce92691f882df00c41178065071234ac0cd8e811dea07bc0e2868900fe08d40328e811c7e02647cc826d02de056c77b419b80ca00c41c48ef5045e18741478d9f0336081c97a822106d20bdc6f98cbb1c7d066e0328d2b1b3e00ac03f81f904064bd485781b3062206340cd81c1012250f20cdc18718d2319c0cd804f0526037484a92f0851f0e2401880651dea38fc095820325ea470c17b813d220a0a3c6f9438997920ef430e8031045e438404983e903d607bc6838d7b0712377c18481e7002e3aea1c4c02b21a60e221f4c689040a277a1dec03100fe1a24225861d0baa3dac95390eb041651d41178bc921c20ef41f481c1038a2d9c68f91a90b460f64200916727ae18321f4c1f922a90ef66838fbf1af50e269d18e8e84db16041de41a58e6604541d2813d14be0cf2018c031045e09b40d2806504c60cc65cd845c85a7052c094827484db00c415e81a5073e09b4919806505a642c476b42d3881232dc22c85831b5251f4688426d80ca00c40d2826d04c648cc768426d857a0e7c2048cb704c6368ca3e8e84834b00c4225861d0d12175433e8f6b05a5014e8b88052806308bc01881a504da112c87585d50416116c200933307f62e3c669426d806209b48be90ea84db0694018826d17920fa2136c1a500621024198826d071235f21f4d4751b290cc627d8cb6834b06941368031045e0fa4875820b066201ca1f4c44b0baa19f43ab8419274644dc66a849b24950f362b18594834b00c422581a50afa13ac2ea867d0eae116420082bb226d06961368031034a43aca3a820b07d210247df93a307990fa67df93a31b2d0f366bf8389a2ea0cc60148eba85c315ac1ff42bb8936155a136cbc900610696870803082d33aec02291d31e6e1c0c5ba4031845e01940d28453057634b41368e83038a07bc1708ecf0812014c0148031013205a404442e18576019415e82e107d23bfa170c45d0b063c12136ce9f08a60af430e868b0456505c341826d1dfe1d9c2eb843f02e211ec26781b2857708bc0d283cd09760aec204857700610aee11781a5079a01941c482bb0b124ea476b42bb845e12ec22980650c3a1a2415d81c503de116420082e11dae09341d580e685c34614274845e85771a2430e8e731d0a110c15d82e106610e26032861d0d12115c2008473071112ee0328236879b1a2c1e6932b09761024073858b02560f64101928089771874229868b04561a0c0db9417057a01942eb80e70b1604ac15d8ed10ece3b5c21f817108f63aa42678733174e37a223dc20708f50aee8c28c5509d20aea1e6c61d08a61a2c1158683036e505c15e8065265634bc3b3876301ce175c0b882b50e0615dc2008a69278e3f1a136c549079906961178065034a09b46968da128fa100420491531d9d09b61178065046e09b4204947d249236a2136c065045e08dc15e932b04da36441f48da284db3164a3e840122a63b5a0d2c22f00ca06946968e83228232dc76741a5845e01940d2803504da34146bc8c1d015e135c95f426d80aa102411bcc591a6906961178065046e09b415e84bb00ca0af430e868b0a02143c09284f109a2) (ReplayFast.packedGroup 6 0xa74107440988ba38bc24943fd80d650548d64363826a0d8a1c3c0b91a21091689f803d082e091217dc1fd05f64a4a180c6f307f9076e5c58c4c81730e1c18080b903b64dac71e42a582ca0a944e243f987f23fe21c3c0b906023b821a2ce7108e90c06180838706890fe68d1927487d333240a28cc6870f0c040ed838708ba4b642c28cfe870f0c0402d81db08ba16140bd80e71816303c017926d08f50c06790805b1b660c040ed8e53225234fa180c1db00b636cc72985ad28aa28341808efc86c73e0c61f938b02d5035627384e508ce03521b0c4011ee90d6604a8348863b015c78640b9863a02e41a2c1db26d63992192c57d0b0a395a191c09f085630e49f285e51fe10c7605c81db063a03d2122c24527f20c8a18ec31d004a06ac0ed80b926564dac72d4323897a436c21583f8863b02e402b831d063f5004073431d83b602e404c81f713be104c15e845d0af616140828c11088206ac2438a9b079a16d458a8fc904110a0e974918d21b902e605c8f20848b1c8c2158025082e43e41f240b98172091469f81f105061a7c7914283994632849ca844b0baa06e48bf8db28173123c61c824521820a0c0f8809913be283c18e8a2d04120c5450c89eb052e02e41b184bb145d0c762fc89cd038a34fa141c1f1083e3bd469b802d038a013c06e80271872123c2d1933d03460a0c8364301a4da3c8a0cfc681033e3e7217dc0070339091682e8f1700960f4c17d8411020a108c12242fb85f6041493681db09d61654791897b1a2d0bee0ed82fb1b66394ca2a8efc85f704140f882fb0412165456c42fb8fd220b40f88037004a108c9578c39091e03c42fc933d0506293457085d315a10a0e00d828285f33bbc2048d4c84c3165450f41db9a223c747988cbd197e398402b8f0b03b637049ad8f2704c23bbc96c8d4d24da00bc799426180ae3f3c78541db9e3a015c7858e611982098415e805b089a3bbc9ad8f2720ba0f3404c926924be076c4ef42c589de3b8a017c1f70c2608445068af51eca40d47b3920120d619ac0d49321005e0e1c8ab428f88264ba2117c61f0c4210ea0dec23d00b216ec3ca841f030b1bcc377860482234ea405b40e3879a4e84226912a81b32b8c3b98ae0816f036405b80e31c9a3a3c0888a67149610fc0e08e4d1d1e0eac1dd89f501324ae404a4111816e038c72680d91d1e0eac0018f1b020a1654788851709ae2c1c095875b151e0d841ac8347166a2bdc57f83e90309038e99c82bd01b202dc0018e1b17fe039c0f7845d0af604142228a6714960eec1d189f5158a08bc04a87570eea1134761819b162217442f0864122d5036606c8445016e038c726811114960e940de82f90af651aa0dec0b701c63b6c7268111149604a41d280031e360364700828f02fe03741018ebd037a168c00d8187002207e426e428f9c9a04f40a08dad023e50ac77b40e3816e4ce4071411194ce0362071ce3701ce116c204944919f1036608280b701b2038c0888f1102560a3c52587330a4213a405181f903490a3e1038c8f047a093c9824193820a1172088d33901c702dc7268c591ca9036ea2480e681b3165408280b701b20c9409d8a8e81b302dc06c8595020a4ce478882a90256036c00193e1040e2b64547836106b2195c1478af70bf2064c55c40db8006081c28d812b160e1ddc29040d9820a117472640b781b6036405b831d0b0e42c4162875905f6299c03f812906f60eec281800301c604441dd813514f5038e00180e285f742c418e80b701b2036c1628a6706f601fc3ac858700060b4c9e98ddf1ab628c421f809903824ae2071cb0b247a3ee407142c580063a4c82f8e050756327c64d8587058a01fc17cc2f917810b16244923b05f5036e06c80b7063a42c40018e7507563b7c3ac8a310132417c06d41118ee248f49bd92c52905036610180b721620c7416281110006299c03f8301088a000c207875914ce01fc1d2858702520be406c831f02b2357c5658a651f6e14d40858abf15d60c8c561431f9abe2a8206cc40f0a322c2c5488aa702160364580831f15f104461018a67000601fc180811f0eb208f4127858727a62f146f9844d008610641fc811109524332162d0b1063a02dc1018345058a000c5338445081e000c03f83010eb204a48e68135012226e2162c00314ce01fc180875921120b140b28203088a103c522853527a10d16101800314ce01fc1808759088a161c20783450b0e04a409a8a90868b0b140b28aa686030e942c38bc1027a05148068e0482232f146f982d90832276a05bc31d0b0e165405b8517063a42c405b807f074a16542c3800306021d640888129068a023c08f8d371dea11340218bc1030a04f47e290dd207610649bd825b160a2af21a2c2d31b550c062c380031e2a13ac0968512822304b42a340b7a1620c742ca851d000602dc3ac85870a022cda05bc58700063c5474984eb02564c44393905f099a0c04702813d01ba04cc051944f016e04441a28b8c8a3b165418e85872162000c103851b0eb23c5427587590b0e04ac54785210eee04cc0c181451c09146e26b8b37073a3ee49bd8a6d28c609da282c41925d10c7685880031ca21d6418e84450a0a385c533807f077612e4117cb130ede1dc491e822e8a0b42c40018e510eb20c74533820300fe111400181f90a0914662078adc863b))) (q (ReplayFast.packedGroup 6 0x5a407a8d770a1e027c73b82b31cf64f7c73c91291c250ace6bb8e7d083200ac15983df1c25076e99c838681eb101c0b481db039e015c07a840703b60eb422b4407880e115a28ec53924d1115e0ed8169013e015c74181cf004e05a404f8e9b0f2e3a6402b926f1d05076e0b481db08ae0ce402b945d01eb03d4742445783b6101e0b4805708ae3f3c203445780ae3f3c59f8e88880f48cc74341db82d2027c0ed840706363a5a203c05727463a0a0edc169013e35f40ed840704d311741348d10880f3a6c02b8e831afa14242248edd1d32015c741845b08020aca0edcde1187638620b4c16903b60f5e22e83d719e105a604f81db02d2430402b8d2c82d3093c0ed809f1f9e05a2152ccc31a9505a60b484070f2e35120edc1db054a115c9ca80570a390a9602b81db049e115c28e80910d1a149c9d182a488af076c04f824f218205a41e5c0e700ae13fa124c441042b140c16841db813e093c10a81db0491043e226942b0542043c14f41db8796015c0ed8ed501ce0774769868f0716115a0edc1db1c763ae49b58eec83b70f2c2a1805703b61134128c68f04a1150e75c934503ba38dc8588e3c88af02dc76b43cb9dce38d40ee8ee50d1e115c02b8eb91d9d092610a809f049e09241c1c0571dce366c76a8e3b21ca04f40a582951dd909261c182491b2a0b1602b8d9108323594251936b1b2d09261c18091058a1a3c1e58a67049105b62c9900102d90f2e3478a671c690b1622d83cb058a00ac8e784010a8611742c782f88a87015c2a18ed309473acc2518a848a87015c15985fa858b100401580571d9e3b948e782b305890f2e22d8401062a38e410083ca899f164c9a743cb8c26039c5ee8be103fa0acc8b7884d08ba18e471b86c50b4e345c2c184f5209d0e0e04883cb08b6133c75689bf186a111452584fd08920e0a1e5c3cb06430c846b243cb8796116c20085431a3226fc1598a4a8a8700ac038813d0a860a542a28e3922523baa2a2d3c31c7a44a4777454380ae3b4c9e18ed687973ab477281ff0c260f2c31c44899b2e122422e4457816e3ba210ac09f042a115c860914106ba015c78181dd1c81115e10a8457049e11345c583cd24d210549748539953612a42de905288af216c0c94215813e093c29c821508ae150c2a28057228236922a2c54300ae2cfc6d345438056164c038813d27ea3efc105848708824694863841f0b7a0f840078011146e39b438c8a5a8a7f184c29ec41f0c69115e02b8f0300ae1e5c8a08f00842b027c29c8cc308ae450410a8e5688af330c22b44a3802a49d222bc79709463962159c613005611742bd8c46818b112420a83f7082a1104224845705660f84967800f018a432229cc09f0a72430402b8da11dfe00ac8e78e4081a73fe493a821d01a514e67e7819286031bd418040d381a605aa1f4cdb71e4a4b4470543dfa39e39e2185c4430c42462c185409f813e071a1ccc0571a65027e04f806580ca1172146c0c907d106f639a840a82f3188c4ff409f82f2027c0de828d10b61e4422e41bd837a0e641ef920526b6358a1efc39918b245046e14399837a0e649029468873300ac127828d037a01c47df820b027a104c33083990892148c34b84ab07ee003400b87bd241e07a421783de8733450409e85392252050465c8e0d1872028c2de85b526d20c4486484a9073114e69958e5c8a5f06340f1452d882651ba265c57d1e6106f63cb81bd18b24d6c732431da6720c72146c7970519125e61c85a30b3506f634781bc851b015c9d48c591e19027e0bc809f092e0a342658c5910b64dac79944cb90b6397c10f84ca851b0a3424bc179092e027a295c45304560234294c0172831125e0e78496899715f42658282879f432461c435f843e08045c1409f813e05e2146c05718b23c3a0dccfe1290d027e127809f26b606e4731927101cd06e60b480e6813f093c1e781b9051a00ac02b8c3b013e37ec63c91291e120d7c038409f9876162c015812b00e2316409e8e0f0a46027c61c842f0b46513c5448a4a837306e424b43cf8a5213c41e78d71024a14b21e7c52909e2015c0dc83cf024a14aa296c58b0a421cbc6e2452b8a421cbc6d441b9849e05a6225841307ee1a342ea81b91ed605a2294c0570a5235846b88da70b1604ac013841503fa14ac6c6873506d61c8462d452b83fa04cc10080e48a53015c87080e7079e3564095802703fa14a439a836b18b615dc236929a8a53015c75a8d848a4f4e8c2934087889a010c25784ab010d09de34782768a47112429141c9885e0722002c4eb0009149e225822908320fda1c4d0e101cd08a634685d508963aec0b4801504520e247b5867f087a4c02291cd871d650b8611590dd0086114c34685d505c219fa267c68f099d14762fd80e68a37005c7594179a6b605e228cc309014604cc9c990d51069145e880850900f9144e0a2846d267a140624d91e083bf00dc0ad81df056d13be284903889cb18f431c85a3084e40941f244d788920aca25ecfed084e053a25dc735174242020d9c1b308b90a8e0fe82a2892747f473c44898b06367223ac4751e1911ee0f981f71a3111de2c485831e4911d602b8c591e01119e0e08e2e87cf11b41f342a38b5a0a8a21dc3bf0b8a1d32208c0291ec9103e27384df0e0612b423b92bb21760b2484c8011209100060009292841f) (q (ReplayFast.packedGroup 6 0x1ce03980790806015c039807900ca347404992331a59024e03c8073046d01e603c8065013e015c03981ef038a3b4c04990c70b464494029409380ae01e4039847480f301e4001806500ae01cc04992331da9024e03c923300ca027c03c807300ae071422e8e2f1b220b7c76885831dad01e69d4806500ae0ee4039c09300ca01cc03c8fcf1a49024e039807906ae350a039c07900e648cc9ef80651a4601948588d2880e701e4049800324e2019404f8ccd1a4e3484108845d0afa348c2878072812701e4a07927100ca11740498d2127be10ca049c065066901e6032809f047a01e40378093015a4cec7e780c501721054037911901c63ca41f48f4b0612458480340e388ba11dc26540c5847a44647df820b0172031419c80e2818b08f4062844b0baa18a489c901c818b3ca49958f2e8173446415e80c527463ca49ad8e62815b49c4056800300de02e42889119070502e688c8eed26563b9a056d3df000644640a8407980ca02b403c82bd017203e40e381cf1b7a346c22e41cf998636dc9ad8d6e838f019404f823d028f457c10593cc81f30af403c80b900ca4cea05cc0b9082a49bc2dd93a1001a0044259830104e2453205cc0b900ca03e46cb82c52656365207ccb8b089a0c5c07c80b980ca027c11e8eb9008e3aca03cc06500f202b6001933b039e0ce46db93a3265636f203cc065013e08f403c80ad08b6100405c809301c71a441a240b9a5d211345c58065057a4cec1e6851c815b02b403c845b01720194919848881730af45c580e300ca117452580b926d6051a05cc065013e071c17c40ad80f20af406293df015901e603c826500ca027c11e845d08ee1a4405c426580f249c407c41c787464d9207cc45d00ca10a477480650afa3bba03cc2bd00f202b422e885b1ade162c6db40ad80ca3ae46cc40798892116c20083f700f23b742dd93a10a0e523203cc0651d7201e2032c05725b2071c19881c7015a03e403241c7815a015c96c93a324b20c6a07cc419024502b696c80ad01f202b496c806500ae34cc0e382950a723aca091c44b0c523aec2ea8f4b005201cc105935c80cb048c96c8065047a016c1328cd52162336a132c12325b2019411e805b00ae333c05693a319b1019696c806501ce015c92c417b82f6101c2c78dc083db104440e40ad8246099411e805b25b202b40fb861308ba3fa40f68211005e4804125817716a107b61bc8cc8815b048c132823d00b64b6467d8cd726b608446a1828d19ce140c0f680ac851b0504900426580ae4b64091806523a234c2091d2d900ae048c2a14217841607b2091c1c7057a116c200812325b2401410b845c8247048c5424217a5b233e42c18cfe808f081402341c7a5b211740b4d46716b503e61c48d4a808f188c00b804703ce46ac9cf406580ca071c0b4809f049e03e410b945f04ca024402a840105ae0c141ce844b07ee08a43468165051a27121cec40108960fdc66a82290d1a33940b2814113890c169b58304871342c46a943059a9247446a542d7a8be33ec8e8838919f90996a2f826526d635240ee93951a95099667d8f7508024ccc8e88cfc842f093c04f8169038e03e416b83c304ca0c149ad8b711a82334c6a1949519c608a410b430596aa33dc6648cf909d615141148ebb051a0182132c04300de027c0b481c701f20b5c182935b1a86077475d8264860b0f0c67b8cfb19f23dd427584011a2e2eac2ea8cfc85af0f4c26083d326b61a3c05b8cfe81f301940e3809f01f23ae402a8401094503e603281c702d2027c12780f8842f47446a240f9873a03e410b8401048f2074023800d002a11241fb855102660c149418246842f03e410b8401252a4ce42418d8b19d503e607c82d71eea15dc67d40f980aa000c255844900864a5407c83fe85af3dd46a1410f8b06354a032c05702d2150c032810f038e093c293406580ae05a42a1816900ca401467c90b119fd01960878065026a028c33791810ed6133a091c445237a187c22484cf050e0db437882d6821f015c0e38169021e048c1d390e101ce337c66794951a5d0e9e02b8169074e150a091c05702d2048c2a1d25901cd048e087806502d2027c09183a7078640142a743a7813e071c032810f074e0152091d3df1496048c8028cc90ab63f4c67c410f80ae071c0b4809f021e150c87083308a87015c2a382e124b1043e03281c702d2027c2a6805706620f0c087854f0a8633a46a78d4b1eea1614200855925d1153e67e855b19f63aac67c454d80ae01940e3816905be3ae42a680e6874f1004542406582d201941cec3a719ed01960b4806484f7082c1ce827a8a9b0e640ee8d3089bb477c26e4547800633ec0738f7500862f1a2a2ccfb1a2e33f22a1c1dd2811143e0148eb28247048c53e41fb83f6447a260c68f016e351a0e3c16919da143c0b484c1013e016c66581c71a12015c682845b0802207414a853980524362260c16919da1304287d36b1a1513060b481c71a12015c9ef8d04875b1114267829509160eb222bc4c106124a82203c58502f50f7e9ef80e6875b1d548d2416d888a112427e841902da46f4542431ba746039a159ceb301cd05a696c809e81eb12ac2bc409f82d203d404f831b1a15027e0b480f500ae3414681809f1986342207ac16901ea143c15993a303650ace0b480f50a1e0acc75c81b28567) (ReplayFast.packedGroup 6 0x7477a417b803a3a020bcc01d18d105a600e8efc82a3007469b414d803a34fa0a1c01d19e9048e00e8d06821f00745b440e7803a36c2071c01d1ad1036e00e8dac818b00746d540ad803a2e7204fc01d1b3d024e00e8cd080cb00746d7405d803a36ca02bc01d1af500f670b801d80ca007401e805723fa41d202bc03d26b6015c00e84fe807b019400e80e708ba47f4082401d803a0af401e805d089a0194212803706022eac2e892e909520b64311916b0bd64f9202ec03d003a000c15e838b00ba015ca00405d80ca00f4073841d17561744226843900ba276400e82bd08ba15ec14f909f0dfe4fca01ec09f0126019402e803d00ae4d6c6da91fd1b4100f603280e7007a01741598d6c8127024c04fc54900ba02b2049c01d00ba024c04f93df015b05ec22e409f80ae0174087409380ba00741ef8d6c80f3079c8a7802080bb01e402e801d0006024c1ba845c812701e402e8057003a000c03291fd08ba163c787407980f201740a1845d03de02b203cc06500ba015c03c935b289213fa03cc07900ba015c22e801d088a080c15e858f09f232041b682d50d1e45640bc85b30e7e516a02ec0e301ce019401e841d00de02547e5401d80ca024c5a9801d013e08f402b81231b4a036c02e841d26b603149b583b7094636f2091c14d01b60074032809f024649b40f7845d0b0a02b4797414d80ca47f4091c0db003a0c72062c0db013e08f404981b1003a346423d80c481b7019400e80e7007a0acc72e90b11cc9027e0328093003a015c04f81b106923a1a04fc09f00ca512406d806501262d4c02a840100ae00746d281d31f2600a48e780711e0e04f40a084611bf1036e049806516a6015c00e80db1b4a47f49b58dbc81b70194a248093003a3464094806516a60154200805703f2074c0788f9301fe00a48e791bf1e0e37e428491cd06ba0694786409f80ca036c00e8e1c812701749a2801d80ca024c00e8b53013e015c9b5812323fa47446094123813e015c00e806516a6024c087d3391b51027e032801d16a6024c0738065007a3aec8e88d70803b0074032805d013e47f49b58258813f043c00ec05d00ca007407391fd1c6e106c049809f006e11341fd85c317ba2f8402b804b08b63aec2068e3b0fc6184c8da854b0cd216ac2d383c70ebe1e3a04fc05700ca08f402e83591b21007602e8065003a47f404f808f0365027e02e809306410076049805700ba019400e8d90812701bc04f823d00ca02541a4809f08ba01bc11e8065012a07dc073909d268600a40e08092818b0e841048c76815b084490081770495027e0568065018a048c936814d23a2027c9b58ea0829b474470f412380ca0314056805d1c264dac24940c580f202b602b93c9018a019402b80e7267202b47859495239a37f2062c0650156039c02b935b09fe039c087805723a211742c78f0f018a0192087c05700ba17ea07cc61303f5038e06d8064819f1a8435685c124690316212868d089e13f42c990010f96033c2eb85cf0ec61d9c7de91d5081d027e032805723fa3a22049c24d02ee01c2039c20106064bd202ec06520ba01cc02e83ca80e74d6c02e80e680db0ecca26405d80ca0e1404f807900da01cc72b809300ba076a04fc065070a4d6c03680731cba0c9422e407380e6024e03c8095048a019203cc065007a074c957806480e701cc0368065011e09a2039c065047a01cc04a824480e701b4317823d00ba0e1c136845c80bb019420b8bab00ba00f42f585df278101b68fe806580ca01b403c83d680db01b402b807900e6024c696845d28ba2e6a049c05700f208dc039c06d0672117403c816880db01b4032809f00ae01cc03c809316be2d8c1cc802f199d024e049841300da11740398065013e031454d85a314190316032809f00f22e140f68cc926b6334a049c07919fa117403c935b0b0a0a946a2406d88ba024c0628065013e015c03981f700f2116c8b784010b4601b4697857d262634b2036c07300ca027c0fb916f0c2618e4362845b080201e402b8b6316be18d4696806d0e5a0f241e388150fca1032062cfcf10b6117403c8b84812701e402b8d3308ba216c0878d4a80f3024c03c8057063d02b602b80ad18b242c477f40ad80ae3c149958f0a80f3019404f809300ae02b41b4807926ca0eac787407980ca027c03980790126015c1b4841f24624d6c78280b987564d92056c07300ca027c0fb869f00f1024e0398065013e01e40e38093015a02e43f0800d0356064a05cc41503ee11748af857b041602e42208a9b090e168c2da85bd003218dc31e8b4f248d02e69b280b921ca05dc72f932b1cb102e66dc932b1b7d02b604981c700f2019404f807303ee45bc2d1845d25322a6c0e293650f061022049c1c700f2024c20a844907ee330c34b93a30956003415e80ad08ba43942bd813d0372433a056cdb926b635c2049c41500e6019404f81f70c2645bc22e85a30af6112434b84ab26a200342e183e326ee19a203cc065013e01e49b280e700ae0eac76b407980f2019404f823d0132053405693a308b610040498488815b38ec9ad838281274e8c091407980e6184c032809f03e2015c03c845d0c724d943c18ed680f301cc3098065013e07c403c911908ba18e49b287831b3901e603986130cc2019404f81f10c5e08f422e86391d724d943c18691070d))))) (q (q (q (ReplayFast.packedGroup 6 0x473c0a140d5804603c4212934302ae50542ff80d480d3000c034417582560a22067c0eb01e6477c620910280db02bc7ba4069819e01a416b831709fe0b342a3844680d3033c034806f012a01b42238175041250b4166823e84c30eec00e89d282eb0b340ba824189260de20bac44f02ea1564107851d044b050c0a88cb1029905d60378095004603c49a1909d039a075400a8039059a15641078f49041619ec0db8241217603042488174841f15341b4406d819e01a40e5806d0b2604e415141cb86f213e424940cf80d201bc04a8387019e0b5c1b683010756052c2a240cf80de0254067806f012a055c03681cb08023dd41ce83991eba0dd20e5c06f012a280c0378095035e03244e283f902c9055e84e91cd005215a2067c10504c101b60378095077600744fa4069847a093c03482d726760b1418b81fd006613fc05191cf241a0c0409e846b0a120c14a2782f9034a01fa034c06f00aa1004239806d00d2072c0e0844f047a093c2c9848b069e11ac0d8802b009e03748dd84e680d301bc02a840108e601b40348091047a093c06781570397111c166856a82af4f1c27e85930916055c07580f3188209f497193751051055e22784e709be1c0c37f84ad209a3104881827e80d301bc02a840108e601b411e824f041e07440e58069088e15ac2848133289e0ab461f81570c4a3cdc7a086a1284d01a69e3844f09fa164c2458139021a40048ad923f0b9e1a047b58068841f01bc02a840108e601b49e3823d049e033c11284470ad6142409982af187e083c37f8ca523bd15ae2b581b106d230ec0e7456b880a09e60a191c114f9083e9e38133041e0aba112c0cf278e113c2c9848b027204348ad9219247e1c0c2e786811ed60894034cc4123be01a2036d3c7047a093c01180f103a603fc067806d04de111c2b58279027515ae8cd80bb260643c2137c0f10046164c245943f27e501b60e992af0072033c078806d0ad609bc620456ba55e00e401d80cf01e203fc0118241018212440ba941321e111ce037805508e606bc2b5802b080a473c1b4447380de0154200823d049e03c40e992af01fe033c00b8029007215a48e68071027a165450284728ad7050ca2a81b08ad3116c038456588da0f6a2acc559007915869d1817a8ab315540bd4557899a0e0a2aad1c1038d11ce078802321324a7c38190a321e10e46849847284f30abc24886ff04f20302163c133245210f4a278c3f02d64f9c16380d7041e0e4482642b781e204cc10782b681ab165406a45538b2a04144e045518b0e0eac551446b89fa510c23541b5836a07822a7c01d137911ae227859308d620a49c88f3688d7113c27e8593252e1004346846a8a9b064c65881688a970c941348cb1064111ae906813d2896113c27e85930aea11ac2b887630c4a19e425386b90dfe18322a3c431085e10ac2c9846a8a8b27142a289f488d700cc9068f49027a082c2354545964228422a1c3a10e6a0cf229cd0bb1d8911760a590ee88b7116c22e45278d4e501a291c1ff0971147631494708a1f0c24119432f8a060a2a161c32f05150ade051813321aa48a418482c327261ab40c69037072e0ada285c13b1bce26aa283c11d03d913fe12591c1062d13e6806813d241a0e62265d20d039d130634c807e89733ad403f44b3834a0e0a251d1c103710dae099807e81672a24059836a890b07ec33782b2856f42ec15b42c3814604cc184922915060b1c1618f8c88b7050422d40e984020c2493b8133087a48a40f3801101d1034e069848481d308040519277287217140998309087a142c10e8f8d2726079c16380e884ef080c13b4499840645641284493873212268e08236890704f417b84ee88f749dc03f419f836e067a114d3a304511186876846084a343b41284477a746148a088c549022100fe4f3803e885b1acc21644578316467a195c50b261d069609681a4848306dc12042b98d32115a148cc030655095e148825682e311440b84175857205d21f4d11928da34421f1c5bf09324e92017c3e307d20d64017833888eb048c087841b005e0e72230c62304064e7c8cf9110819304f480680c888bb032418f445b829607c21b1c50306c5007600e84b8855300741544439803a4222219c01d0aa510a600e8bb6883b007464e441b803a2d9220bc01d16cd103e00e8f1e881b00745b54409803a2f12203c01d192d100e00e8c8880ff007403f43ff803a32321f4c01d190d0f8e00e8c8287bf007472843d7803a32821e6c01d19310f2e00e8bec879300745f843c7803a328a1dcc01d193d0ede00e8c8e874f00745f943a3803a2e7a1cec01d1a750e6600e8ef88713007478c4383803a3c821bcc01d1c9d0dd600e8e9086db007473a435d803a3a4a1acc01d1d190d5e00e8c20868b00746134339803a3c4a19ac01d19090cc600e8f16864b00747884321803a3c7218fc01d1c990c7600e8d388637007468f4317803a3b32182c01d1db10c0600e8eda85f3007477042d7803a38ca16ac01d1b250b1600e8c50857b007476f42b3803a3c6a152c01d1a790a3600e8f1484db00747914269803a3a3a132c01d1ca5096600e8e4a849700746f54245803a356a11bc01d1c0507ee00e8e0483e3007470041ed803a37fa0edc01d1c0d073e00e8df2838f00746ef41b9803a3bea0d9c01d1ded06c600e8d2a8327) (ReplayFast.packedGroup 6 0x104034816b028600ac03784a504b2142400183791d6a01fc09781ff0e6a48340cc813d1762009c24780a305ee0cfc14980c101ba014420084e482d702cc0208069094a09640018379004a1084132872f1d6a01fc09781ff09c902ce0208069000608f402c806f016605ac0fa8511027608ec1298091037a101c11b83991062104c34b8fd502de005c95841bd8a2204ec21c809100fe000c0de4253a3fa073c0a09293013603c47f7423b80d202cc0fa8003238208ec11b41f5808207d412981eb83d60504872825484df113c1c0819284ab054466181b084a7010411e80592382102423581ec83eb47f482e8193039347040f6416b816601040348003039208dc8e0816b0731072603480b3039201040fa823b04a605040b581ce84a707241298121008205ac0b44253a1ca29f211dc0412382076c3979069084e07f41f641f580d202cc0e491fd03ea073c090816883eb01a405981c9238204ac02081db0e5e41a48eb842708da3f7c2d181fd0c7507260e48041241a07d40b5819283eb164c27e81391f0907ae0f68cc3039d0726020823d00b2113c09e8141081207b4220859309fa121c8d285710e92129c74540b3808201a4001850903923ad403f80b303d60e6434b8015002e0e0c9e781a483d701a475a807f039204ac28881ff03ea0f1c0598041047a0164114816883330244001840a816701bc03480b301223ad403f81c902561444001823b073a439409e84ef05ee0efc1c1858d074a1ccc194944113f20cf423680dd04a607ac0cc423b8066010403480b31d6a01fc0e4812b0a2207fc39a920d027a13bc17b8ffd067a05340bb817315120144013848f253502ce0348eb500fe07240958511000647f4059839903fe05a40facffd09060452059c041084200940348eb500fe07240958511000602cc1c183a50e66483409e848f014603c427780c105ee0a4c19d40b3825614440ff8735241a04f427782f7067a05dc05941c9808201a411e80591d6a072420181ab027a48340fa41ab80fe000c19c81ff035507d611481928393129402041ab89de0cc417b826e83130244205416b8a521a5a075c20107a1035638e913480d3035422d806901d600042ad40eb81aa116c034804104b241740b540d5800601a41bc8041091e009c03780a301d609640c4814301aa046c7f780dd2366100487281c922650356034806f0082000c1bc8027091e03ac12c80d5063d062605180f11fde046c0c440698082009c037806903ea024411d816508b607c48e081b30356154a11dc06903ea0ffc0018389076e0104247802700de028c0758325025608ec09e825500fe1cd40ff8c390b6a16f42d19369151209f617b81770679095605181332726030c1a581fd01c908ee03481f521ca0c720fac06900060e24020848f20ba3f7c19285a30256062422d81f1238206cc9f281c105f506262478fdf0b4641741b2807f020a2a22034c0030082052c034818903ea05ae024816a83eb052c894800114f90626247802700de03ac0c4812b225205420c4c0a3029605ac89484eb0b020e740a7807f026647a47f7416ba1ca0542034c04120ba05ac034812b0a0d01a6020905d0296062403487a7099506267e981ec82d701042478fdf084203c401380a306ca030404b8f930052473a06ad02f04c901a6020802508420dc423683e10856480a024d0c1008301a49d1804100920b5c89483008093035418d804181aa01a40208003073a00ac02493a30711012600191cf06f10106034841900d24e8c020804901aa01bc048816508b6154a020c04901aa01a4542845b02d601048728142808301a4542845b00de059424580d501223aec89b8015001a011402081390776153a020c831017a030c0f881db038e130c020855082d74384034404980d21064001806f00d209f4223844b07ee09540248509095646f49a8881d0cf20034022857902ba05ac1eb8189066a32c45f7416ba78e028c15782c923be0a6a024c06f00d2035413e804900fe10a40b5827f07920f2c12c8143007a376c11d81f484ff000c2a59129044905ae22583f7047a0624114404980de035409982c702d6050c7df90e5041604f4024416b800601bc034827d088e112c163828b177e09fc037806901aa09f40488ebb1e96152c0828595008a052c4e0816b072e4a4213fc44b07ee08a213ec419026a140c61f9229201a122c22583f704aa51440b791df099e2d0c173919681ab49b4034407580064cea034c07505ae01a4001933b0d1a0db417c8cb109fe0c1480691cd027a439418d407581aa01a41b4807503621a340bd80b902d109be0948ffc80eb0354034800307320da413781b3089e01bc346809500e909be0788023292a073c05191cd03260dc42c0846d097a0dac05e423b87aa12ea06ac0690006198434680d5089e198403480030d1a0354037809500ea072c1128f5d00db01b41ba4225824608941ce41cb89fa164c94b8405028602c68e0944514f901d600180f1084a4d0c89d941502ae111c314823b0bfe17d42f593c700ea16840588a8d072102c611d93c7000601d414585a10d0e0b6c2af84e309224b1c35c80b1078d055e8e5826e81ab01bc04a80d5039604142ca8157140218042fe85e90be6272c5108a1d14361afc16e93bb103d072e0e581571ee903ae8ec80eb1415055e01981af080a)) (q (ReplayFast.packedGroup 6 0x184759806f06ba07140238067887e01fa030c04907bd00ce02483df009200cc0fd8061051a3f3c2514061809200cc0fd91c1037249c42078041824209b2019c005019201249e382a50772270c7df90e5041604f411d83ce800b01bc0248005004603c48f681b900660af4210905d091e454c1468fdf081e0f7c09591c10b4607ec05182b7018201fc9818a890af60b3a019c049000a47b40dc8033008201bc0e9842500aa0f7c04b91c1051a07ec0958153239e0adc038840f056601fc09e81fd0b5a3064544873504f900160209449000a02ac0028041084a0632002c06100ce064c00283688157019c03080330156473c12c40ab80ce13ac002947f06f1019e0308067064a01848fe8193278e100c07880230092010411e80ab00de09640998305238207b415b866f03a61094453807f253e00ec38181310d1e03e419c4133806601842018041047a02ac2478fdf238207b445390c90b7a005c898842c80cf0104a248067084a01240208133031b074c0a9c0411f26005c24a91728267080c311845702f2074c34788a70262005c01c870308c1019e033839928da05a2033c06f00ce0c7c1c491c1240a07c415b807e80cf01bc033807f056e09040fe947f283a13c40ed406783f248141bc849301461424259406180825124020905d00de018416b8369012e0152030d1cd008201bc03080550802025c0e781d30282019a04bc40100824734078803303a603fc04b4061a0ba473427f404180c20f4c020806f012a0d2484e8029026606e47b2817a826701bc04a8061213a00a49a181d5026602ac1a2803d217647048e781c70cde09a2099c02907a601047b389c307720f7c85d91c1239e121204bc1570ad101ae2b280c080c304cc037809500c20db41a482111e920c5a030c06f012a04cc0308421012e09a4078846700d5025e0378095004a1084078848f066644bc9e3806b2276464c7ef80c1085e10c42fc8097069a0d9c27384e30dea158c39290c882670124030806f0566025415e91fd07be4e9c01180f10842123c0dc801500d63f7c06091c1012e0d940fd406180de012404a806102660b5c1ef8411274d04ce030806f012a1524099826f04a5052e08e812b04964734182413381e2008c2a4912f0842123c19983e5088601ac08d845d0bea0e1a030c06f012a00f41b6814b00c24e9a034c48100d103a69b782b8819303a4064845b21c9032607480c900fe04cc1848de52725032606482ab064a03a4145806f21ca04f47df9119041609a41db83ff0cc20abc1308153071213b41444153814645cc1f1818d02a5098618082ad04c20e22157c011004e45cc1808389055b16b414442ab89f603a2064c0e901920aac074912904b10aae0749129055601fc3c68264855703a4145866100de0aac3ac857f012216542e2876914490aae8948264853713ac94640e9863a050c074807f05a60532074c31d028601bc14d812301d2525453e42a38f1a053214dc14305164be418e40c981924392086c74b0219070e97991c103863d6a145c28b009200ac15991cf07bd0a2e02482a48513184c0ff8f5e84ff11f492a426f85ae4be418040058b0213ac0a58005279648b212fc201004a107c3de825f043b087475b425f8402115c0e991e50a72475476283b30e06282417a80170262097c00f418980fe1cd4288806f00960622130c68f04ab02dc1904153888608ec0a9914d0d723b742968a3708a9094e02082bc84771a8c35783110a290886051821f04060a849a0942b142a042408580112441083e207811f073107d6047839d03ba0a920f5cd8900fd072604782a5023e06c20dec3df023e0da20b3c08f14fa05d4150942b05ee449a066c31f056603340d940d79716113410182a1268250ac5eb80110726059c15a80d101ae4a2c9748ad30bc629ba0ccd2fb00120aaa0b7c31b062e0714016804e82d70eac1d08a18824b081403c40b384024bd202cc23d00b2107c346862b2192343c534406989520caa024c00301660de4024803d03de05ac2ad8069008218a420f8bbb04ca09643978125004e1392059c16b0092000c034804102de02cc11b83750732050408e8cc30aae0ce2059c16f037a06640b7816b016601a40f58040837b05bc0b5804900d201040e3817b19860d640908d1082df05ac001848902d6012403480410aaa47043148bbb037a07220b5c06902d605bc9d1836882df05ac001806902de4e8c1cc416f82d601a4024816f0ac206666588069274605a20b7c16b00d201049d1826e82d701a428480b3009201bc04a800302d600f40a181ef1f7e082c906813d033105ae0348509016601240378095000605ac1ce90e5027a3d24105850f285a05ba0b5c16b0a2201a4284804900de0254001920d027a3d24105850f00fe00741dd83bf20ed05ae0348509016601043148bbb02a23efc105816b241906f665881da8357083c1cc41998a1e05be104826082d704f428781aa816701041a18049816605ac2ad804904b20494001837900de05bc0de809100060de4100826525ea1cbc0fe80e506aa278a0b7c0b302d6156c020804904b213c4092800306f20e9c132872f03fa14842bd816f0276127c98182ce82df08843148421047a016403994190402117c0c380170316437c8ea85a31ec23fca0b5c0b3008208f402c83a702d608a41b4416b8166) (q (ReplayFast.packedGroup 6 0x111c03980971b1201fc39a82d109d20414290407387a618bc223807b01760b4427480c9205a0b8403940c99eea4384a1440bb9eea10042029295037a02c60ee81b8812f0f0c04b80ab016202d69f683de81633dd40ee85810aba07eca4983d5028a013417d40ab863e07741594097812e3dd49ca81ae812f4d4c10f90e100e64c54017807f027a14aa039cf7306d100be314823d049e160498a855d030201fc23680dd04024474059807308ae0044978834d005d01ee00081510126025c18d807b00b60e74223814303ea04ac16884e9205a0532050c50902b6114400185791c4e0264804407b8002050c04980a1063a02ac091807b040a01fc04c83a11d820eec2854081802a003405d407b8002024c050831d0156048c311814302a2103420b8a150162005c9cf81e7046201ec04091df025607bc4d189a9137605cc4e98347077502c6000809301420c7405580010246050c050831d0126054404c812b265a04f4266814c8157000c9a0851b039102860008003012e0c6c2068093082e054405082a10406087c0e4816700d301a41108311092200aa050c003054a13ac317840d021e106c20b8123054601fc10280e914fa050c2c0931120be408c91b86c70c32185c408846f08e21e3a04bc09702a20c7405080ab01620004049821f09d6050c0e4858100060e740a7807f287202cc5cb8a7c8163000404980a100861134209927107f6050c2ea81f4814302ac0508003073a0c74817814c815704ac0a140a1854a4ea41ce84ed141a048a04bc0010126103420b815108a2025c152848f278e02841ce80b527490286000809310b606c430980a114fa13c4a3f40a18002024c0ad8509289e02aa04bc0970006089204bc00100060e740498151045607f40a1812b012e1ce41e0814d05ee005c7fe941900fd025e0a8814300060e7453e8121029901c603883590002054404780c480e30004062815103de4ae412c81c1049a0eac198406f80020312036c1d301e203fc0ab4061a3be02f2024c623065d00ce15a82c1008a0832017c0bd017e0284a01402ba0a614bc35c4005880a0f62000c02f0066198400280c9000200ac0a883ad088a164c24581b126be09e2015c02b005e00cc3308005019201241d684450b26122c9af91190ab101260158001006644641ac402b8056000401780330cc200140648049075a09648df81ed1bca11da024c001005e01bc9d4804903260a041824049805e08f4127800501924f1c03784450b26122c9af91a502c61cfc7e3849880030014024806114fa00040a0814280c3012400280c900c204f4038920d00523acc0d84061800a0324555807f0a1200cc3308c1900da389c030406d800a012401981b11ece048c0178203000a01bc04881f90d1e277a030c44901e90126015806d00e204f40378005019200bc02480611f7e082c04b8509289e01fc05181f9034a02c49d482f881630a048b980171d6605a204bd173002e3acc9d481cf0502092a036c3cb0792012401780050192376c7df84010416454c8b982d7002e1014759836880c30124015802f000a032403881411f7e4c3410583c922e6376c00b84011d66454c1b481c305ad0126030802b0092071c03881410079012600280610056032428480a3007a01c409e944f00fe0bbc0d28d10805f012404b802f000a03240378375073a01b4860933a80db324c14080550732100400c4049805e430404b80050092048c127802f019201bc18d80550286100400c80b10361012600280c9005e00cc30980490a7a439409e900d0496050416b404986c20014064802f012e093c037801900920a040364049805600bc1b490e5237e04f480681ce8033164c245801909fa433c542815d0091025e01982111f7e08f404b4061a23200ca017c02f00c200cc04bc00508e900be0308033012e0fa4017409780c200cc002837522320e7203bc70314d101860198061000a054419c8613019201bc24b83390c264f1c201823d049e0c142238055050210040c984ab103a4d4426b91a7002e174435c84910dfe138c19891df1d8e4ee403f406180660014064806100ee184c04b8aab01573fb403f4097800a00cc03b861314fa43cc0a14077800a0e72030c005019201bc03093c71926101c1bc90e5027a050411b8c19062201dc1e7933a80ef015423b832c80c308f412780330c2601840ba8fbf041601dc100809721ea30ec81182f7074e0b5c0f280270f79025ea3681da80ef05d409d818880c3001401980c91556481403f40498956469c9db91df27f500ce0028049054a10745bb803304a601840dc8077080a376a030c00501920124030828d0b26122c1dc89c30956133c14a839b0832469c8ef84de80ef0014064804900c20a342c9848b0066094c0dc91c103f64d7c21581ca80c300cc1298049000a0a945bb841d01921524030807703721014906939925e63d6c0a4934703c2206c98480e1035246da03bc00501920124152802b00c201dc2078eb3002a025c03f81ff237e07ec28481a504d9025e024800500c201dc20780c90832270c123804103f501de0248005054a018403780910256270c0648419012e1a3c0558207048e09b40fd858d0282060c13d8076815701840958097000a0324037851100fe07e475980170122080c31181e7047e03940858476812f012400280c9054a) (ReplayFast.packedGroup 6 0xe45a991c90136006c82d803700460b2c9c582df018a0e9c18f855b019213dc21c810705ee02cc06340c98c4608149978256818b00e4057803720b6472404d80c525f607bca0681da818b02bc01c8b530046416c8e4809b05be188c00d802503e203142cf874b01fa192412a40c5823a00e43118037053e13a40818079027a0814046821700fd02be01c808f007a02bc062826901920bbc0788039006e008c010818723fd032604d80a325f6071a062c039011e00941b6803d015e01fc1a28b53004604a4127804b05be077c03881c7027603c43d884f1017a026c081813d017702d463940af80720094047836d16a6188c10281ad068a093c26c804b0072023c012836d16a6081450a8345049e188c0d68307027201c414881c7007a09a42c080f1084a144c91b406d82ea10a47ed807e80770de42c08388804b02bc01d802508460f841f2842b0862168c211838500723e9c012808f006e01b41a2837503fa02ec11a91e30436076205dc039011e0e141ba916f06b901b62d181ef00da02ec1ef916f06f102ee01c8037025602ec061c58d098902ee2d18039006e02ec8b783b9016a023461b8039006e023c06140bb807200dc0478407016a023405d80c382c206441c340bb8072101c01b8c36816b00dc059c231045a1352036c039006e08d49c0935300da478a057d05d009601c2036c39b03b100ee82e8039006e3f7c21080ed15b617e4831842101da12b42714039800201b416a803b00ca00e402b80e320ba0314658805c80db000401c80950076019402b81f7074602b42d691ef242e11b4073806d038206740d1818705262bbc5be909880db109423f403b800200ec03f803900ae02540718319087d01ae0b2811d028a04e44d3403b800600e43118205084a03c404a83fc807300040368065070a000403680650d1e074c01d85a305aa0154200860f0e060e8c45380170072118201dc00105aa0154200806d00ca1a3c0e980030746008c07888a727ca03fc00b803b007204c403582e708c101b603680ae8143080422b821d059101b6078800101660b547ba80a103fa01b408d80c323dd01b60008023016618bc22382d50b5a07f48f7846d23b2091405d80db014201b2057c00101660b547ba85ad014207f404e80b50a2247bc07880c3015e04ec03f93150512036c16680e6815f000405982d5013a47bc078802308da3d5c05740c380460f9a05ac001013a031405a811d0252130412240bb8186027205ac00103fa02cc16a80c50b5a027405a80db01760914061d0f70136001c011848c8177000405982d523de11b41b140b5800245bc1bf80e681670004059905d018902ce00080a103fa027409580b300fe1cd402e8329205a11b42139373265102ce00083a3015a097c000809d1d6a02be122812100b90286000840100aa108416a409d8002038a04bc08f0a22002a034c1fb023e073a017c08f0a22002c002823d00c201a404b840f005e08dc882838305ee0454059807e812f047c1cc885b051e14041c4402f811e14440058005047a00bc0304069811e144403d800b000a08f4030813d00d250ac1cc811f005f103c0178073071101a609e942b043e012c00580690732047c20784532386022c100826b022d01a6025800b000a077401781dd027a012c002800b047a01842478027049e087c04b807f0402470c1dc80ab00d211443d883032122023414b80f32425025e025800b062a1cd409d8097074a0efc53c89b704ce0ef204bc31502761cd409e804b000a002c11e8061004e07fc04b8177174e076a04bc21f067a0d0417b82931e86030c0558015250901ce9a9821f0f624f1c39c866f06220162034c201043e02cc0f283b90f7900be2c087db06e21b1c017840f262a01fc6c481fb25f60a9c0a2809d030611e43f782fc805f1f6c017807f0e6a1e341c1402fa6a6087c6c482010166470c17b813d054e00bc11b406185ae4cec1b68097088e077415e82d109d240b417c400b800a000c9d48bad05ae0af4005836d2682047c00b83171d66035c1808cab0441002e03d800527520b5c11e81c5013201a2002c061000a01ec00583691eba00f2005c00500b601ec04c800b038a01a60f7803500cf08140334035942a27240eb82e305d20bc44e789d302d62782005c07b000a0264095805b006a018400183c3106e0d14057835d02f60f6440d8f5924f200b497985a908da065c0ca818f0936032c00580dd00d208144d480e9139e34440e3834d072a274422c80fb053501a604c806926060eec00e89e880d30264270859507760074050850a80c3001403d8099028e00f475c841904d213ac2c093548057021c282400580e600140218b8b047a093c10f802b0542080c759806901ad00ae10f83791d7210641c4858105050016039807b000a000c22981b50731001611e824f043e00141cc817926820a84101801b002e00440c5868f00c2100405a846d092212041ed802b0b461c6432b40b58d1e062c008801b040602d407991df174a0c3c98b84b6816b004400d92f1017a0a141a6931680c31a3c1ec881b0b4611b48ac8657011a0e4c2318060800b087c202811f25e63d6c002881b081e03740e085a308da4d0410192f10d1e09dc51a865680e701cc04bc12f03d605d2039c07b078601cc04b8d8900fe02ec0559315016902ee03d83d30c5e)))) (q (q (ReplayFast.packedGroup 6 0x1f603e80608103007c03ec48f004101ee2018371076d01e600f82ff16a501860308079005201fc03d805d03ea103420b8081063a00a403f807b00fa1a6453e4081891604e42c993c722b615047ff85cf247d01f6030807900ba00a403f81f5023a03ac153407980c2017402d801f218201ea030c07b088a00a403f874b00f2442c53e80610246026408e820503de04e44d44079805201fc03d838d08da01ec24385a307b6007a030c06100f501b65c5817880c3000c206805d03921134128402980c2122c010841700ba00a4036800320660724226838f01ad01b6030848b004201b4030848b004204a40fc807914fa12c4806813505ee04f419b817f05262e1a03cc061091600841ce805d005207d407b848b00420174229822b03f2103420b831521821a3400f85ad0f96406c08b85d7017e0e6c00d818700221372014c0610916008402e8099005229f403c848b0042048c02e841720660c7482f814c80f3016c03ad0c1003d01b61d2814c80c30184038406396a6123c00f406180f600e40478021091e007c01b846d103610047c98329038210fc68840298252473420b805d081a01840318003088a07242268029065e08bc00f4063881a017420b81f50456114c8558ffb011620d400a800d091604d49104061862a048c1d08051826a410a014c503089a4e5414f81f500b5007e028801f047a122c030401f803e082c1b682d703de021200fc36d05ae01d4028846d015a007c21e8029008600dc0b7831b26ca49dc0be824b091648dc1824029803e188c99d843d0c2210dc16b8075005201441628bad015a022404c927704960664180837d00f1007e03a82d706da02bc00f806303ca081499d81e900361e64014806d013201f2036c2bd0c260b145d680ad0a32092c0cc830100f231cc09c87ea80c70b5c03a80af015a0bdc184824b054e0c042288089011a026409e8062803f0db40568015001a005c021803703c607a400f816f06a24082014c36d00ea014416b80ad046a18a4036831b038a02647f28017005241c4911801f009e0d4406e808080db01b4057c11d0256092c34c830480db02b49c0813d091601b418282f7061244141254061860a02b41b6809700c101d603f805109160b5c182805108da0ca417c405180a20db405782d680a30b14056805105ae047c0ee83172676113404b82510609014615e8021063602b4229822b000608f41628bad05ae018403a80b304960474870868d0f96175c18b8803005a014420080bf0036005c0088f3d043604f48ef92f1030202f42bd813908c902fe31489d4816708f415e8003015a018416b8eb5201a31d403f813d060204a413a82f880eb08f415e800300ea02b4030868d100602cc63a80b59f4612c2030c0ad00c20c12059c68d015a02cc2958116816702b422987cb0b861a34870831700420c6c06e8313016601341f7407583fa01d201ac23d006902169ee82f880fb02b40428089027a114403e40af80420c6c9b283ab05f1000600083a2815b000416a40a58002091204fc00101cd026e00080da8127000405640658002027a02ec0010125015e0008064804b000402e40238002015a010c025007200840018b5305ae052c01280390042000c5a99381027a008c03f806d05ee0c24031824a80db00e49c0813d0c5208d4047800316a60db416b82c50866488c3cc801100da01f618090ef05f101b601b918902be1352031d10502020c1404d91ca804700e40109381027a08d4012800316a6023c1b6933b03ee0b5c18a83a109e640740bf857b05ee03742a1833d066e0c1439382930a82042c12580230182026c0804021804202bc0f78039011e00dc95781c1003a0932010c06d027201b408d80af004a00e401b80b503de018c125802301e20084a0580b28043012c03884f100720b5c01b80c700424cec04d807925f60c02031c0af00da046c01280b5057a012c03880a5061207bc162803905ae2eb401b8623040a285428b81ad03ce0c048ea818700221f6c39380630b46090c0ce40638c460c2410281e7002200e401b8b410cae01f403140bb80722d4c311820500fa145c2748b410e4e041498840b580722d4c07880af006e10947c981c1040a07bc0599155273d02ce0c3907d25e1029699d946d05f101e615e804b00e247f4278947f062d01b60128039006e008c9c582cb2392006c052806d058a02cc07880bf053a414c03c40b3804a01b401c82d720b6092c08e80af058a472404d801b006e008c165938b009601fc1d080b300e202d405f80dd01de41fc87b817f06b60c0205ac293004a00e404782d700fe0e840f9811d06820cdc87b872705ee0c0410982df258102ce01c82d7058a00dc01182cb252604f40a280bb060101e614b80b480db00e405980f1017e012c0388b532392006c82d803700460b2c9c5806d00f20a5c06284f100722d4c01b8023018f188c09240c58812188c05ad07f003d01e60598039009601c403680f1017e0a4c5a991c90136006c82d803700460b2c9c580af00fe07cc06283a1066e0bdc03c8409016901e602580b300e201fc0578039011e01b407880bf2716416c8e4801b013603141d08b53004600dc2789293027e07cc149833705ee188c0638079260608c454e8a3914e628fc53b40c580722d4c01b802305960e9c2ad914b05ee02d605a80c68167) (q (ReplayFast.packedGroup 6 0xe0a04fc00100d61a3404f8802814705a40418382813f3e8c01f826725e900fe01f8000812b047c0b4406b800201ac346868f020a024402a84eb012a09940de83df08324ba43ac82ba812b0004035868d0d1e015404880950b2a027c1b88ec3083211b4a4c409f800202440498057023e027a035c06b064a0c7c190812b0142000c1c4872f205a109c291863881430004190823d049e03340488ec308324ba425780b70bb216ec04d803880d7000402880950b2a08f4127806b272a3b0c20c92e9095e176404d876f05921c0c273846d03360cc41b882648137000411e824f0562089c084406b8002041404d833104ca05a4275811f00d5026e0288095020a165411e824f0222026c0cd8a6d1f72149c9288713010a0b0436d92ee813700040888051047a093c37f80a11f46026c3b4876d010a056435a80a881372cbc7d1870300a21ac4286871b00de3e6c25a80a5000201140de823d0146077404d40a580021c6c11e824f08a643143b285d700c5028e000841f0bda007c862808d0379028637f85950222041421d8262812b000410f8094813b07741c14095820a0254346868f01220274136828d07be103c275872f2621027e207807707bd027604a868d0d1e000408f809c80ab015419c409d800201b411e824f013e000404981bc812b000402880a10146131c04a84db25d206f40668057013a044408f80770089028e00081050b2a29b40cd80311f721c4c79e80030e9a00341df86db0dba12fa050c1050662099419084eb014201ae1368003070604ac03540a1800208f4127811f02d2027e86e8ec302b217648ef409d800206f40b481110125026e00092e9020a165414683df081e0f3420e82b304da1cbc5788b0916562c6c0dc83a906ee0fac24e87b71662069c2f78aba812b000426984c70656014411e824f08a61bfc82680850d061d940674093800202c40224091800202ac1c4408d800201140ee80830371022e000828721ae3b0a042c0010d7241342e790c4810700040478f7300f501e600082b5058205544fe403b80020ce40228389007610641414077800204ac2758581215a01fc0dc91070c22514a014c0011f8a03340de8057008a01e4275812b215a00a403f4071812e0112037c00102aa322a035d0ad0971019630881be80c7000441a89fc80bb025c02bc001051a047c0c94055800209640ee828c80a30004036811f06a60ee2023c06d023e0ee2022c20f000100e60c290a080530d7c0004025888e0b42011c21f0001006e000815b08a2442200cc62f0a220efca23820907760dec5644001804a027402e8001015a00a405c8022800300e400080190036517403740298072000400c805d05024e8c0324001803601bc0228023000201fc01480d3014900a6000807f01ee011a000c0450046000404f8029013a026c02880a502ca13dc0a288471a2e015c0fc82031375014600d806f013a000404f81290052026c25881350ee226e43ac8024808b00a404e801b00de08f4022807f074204a4028809d0136029482f8024808b011402b801b00de0bfc023c029013a026c00d806f00d60292022c001013e07dc8b785a3003601bc90b804480030004023405383fa014a000c0250136006c0378001218202b2000c00300ae07f402e85ad00aa000404e80a50b0e4beca498007009a0672000c09300020174140822900c9011e001805703fa009402e8023038a09341d5809c808b431c056401b804a0274022858d0072006c00180570e5e04ac6588521004613c475a80a4808b01fc096858d0072006c00180570e5e14840ff812709d2029405181a48033006c03d806f008a006402b8093246605b40384019808a01ec04f801b00de024c29f80ad00aa0a04200801900c9011604f801b005201bc02280ad008e015c90b8022808f008c04e84450b260434245807f05da0eec8d281f317a1011604f801b00de01149198056808b008c0fb86848037027c00d946d0049006e02b93a9015a006c2a48057013e01143478095004600943c6875900fe081426881ef13c901161e980570036152405b80248037015c00d807b008a4ea405640458502018a00dc09b00ca01ec0488eb3008a005c20c80930036020c9e38085008e07bc011868f0c4609c476380a11f8e01da023c0930036011400b804704023b1c79b89c8810b07040e280230d1e1f24230408380fe07e404e8511010608fc1018023038a10fa041c07f1d66005404e8509034a009203ec2bf1ee101ee007814280bb00e402e407180e20192014c0950052024203cc0cd0b0206f2038c2810159018e202802d22ea008a030c1c5007900a6047803880372e2c000400f80c200a403f807d003600e4228850902b6400c01b83c113ae0c24118822d1916046400784d4803701f4030802108da00e4014807f061201e403880630c46300c1da820503ce006c0088083070a007c40d83db0802168c05d807b064d018e030802100c600e203cc03920ba01e203ec061004201f4245807080fb04ac030802108da01f4154851f0a22041203ec08502560184010846d007200a4228807d003e022c8fc858d00722d4c03f90230c2200e41eb83c709b208140d6408b80c200e401b81ef0186076a042c0610042123c0308039011e02141348345049e00a403f801f16a6081431181ad09b102160308cab0041) (ReplayFast.packedGroup 6 0x11b400b83a717de4abc24584910902073412c919500b2081402a855b00ae041491b4007800e0062000c06d0001016e00380608017002c0004035806a0002002c0050001016628c8000803b001c00e405789b2000202ac1ad000101460038d10808f2eac000404596de0002021c56700010106000800700b500fe7618000807b3ae4000403ba4be000201cc089000100de00380988067001c1ba4031800e0d72017c00706b100ae00383568053001c1344025800e00f2011c007038d006e003817a802f00dc0004013889a0002004c0430001001e000800700120c7c0098eb90379002600080070a9200241bc80030d1e06f401c8011816e0992006c02b00010026000862f001a001c2ad8011037a0f7ca15813d1d560f0c004801f25263f3c02a40118002087c2a4800d000e0e9c11e824f08a61a349ca87cb0c52406c1b485d7017e020c00b8011003e3cf410d8025083e006c0678441091e498499e40078002001c006802303f6000c11b9395039e020c00f841f002607c4047807b005a1a341158453081208f412786290f96406c2e180bf07e6005c008849b1e7a006c0cf80d1004a11040f68cab2679009600080d505a1001e011823d049e001c001802905664ea401240298002001c08e8028800f00040189395000200c400980070712023c03d8399005e007c8bd868d00ca0782017c0070002047401790c10671001e018811d00760a9c97d8007028a07f4019801f004e123c0098c392182168c0d08293020a086201dc0130076007c860832502420c8201dc00101064e540d9403180020474011823d049e103c0188025003e02ac0a292fb054e001c019c0011eea023c03d823d03fa16b48f781a1033a1b3c026818102fe161c1d74031a182008c207804100a9008e000800d0cc207740118031007200cc11b40398002104c006828f010e12a442d844d008e08f41278443061646142dd8a9b058619541358b408067000408e81dd0cc200cc0178054806700c47e78022806300040ee823d049e00340128031071208dc0198382806308f412780250046000400680d680533254153402380021984014805703ba0114011811f02d200c406680338eb2161c9e94031800208f412790328053000433081dd00e100960008eb90002007c00981bd011a40cc02e40138d1a0004028823d049e08ac0098629047243142eb81708027014411e824f056a0ac438181d10052009420f860d14d2173c0094025805211b400f8761004900a600081d10e063ae4028823d049e000c2a4800d011e01ec018801f004a10047ba83d910360de411b83990b461b2c08e802d25e6181c06f85c307e200bc250402580020744014801f0e060ac415a8eb9047a093c0288003011e01ec006860d14d2173c2d183d9065a50a420281cf06d204840c9859324ca0092018c0010e060ac415a8451083e29a42de8031222e4efc657904c80630ac415a8763278e0162009c001229a0f74009402980020ecc228803f04ce0034264402380020034034401b856a45a2006c00d0036008c014868f006500a600d80230052003411e824f006200ce02280330372020c03a40338002006c01181bd023e024a018c001071648cc05b40298002025413640238002006c023800d047a093c22682871d8610642ec809b0066008c02f868f05b200e2011c0010046497c01d823d049e3b0c2ec8043089a026c10687031d72006c3b7803308324ba42e8800d050e011c014803900d60ecc175826700de0fd403180d915c900a6000803b047a093c76185d90086113404d820d0e06006c02380331e6e0034014803100e6477c17a407380020a1c76185d1247e1c0c22685d9006610649748eb905ca1b741fa808b0a6a191c17940318002006c011925f04d600a486e823d049e3b0c2ec8043089a026c10687031d721dbc0068047149e01bc018837280df07e403f4031853200c4045406b967a066c031c53100f9017e0008265013a09b201dc48b001900c609b830d0e860dba014c00104ba09cc92f401b80024e54000868d04560034281801b0052200c7d18031046500a6000801b047a093c115868d036e114c03c800d0a0600ec014805f08621a0c8628fa30bae17842f6823302b200e202fc001042a003201dc001001a000c0518249003d00a6000800d0a060b44000801b005208ac34681b708a6003428184310d063e8c7c08233014a06ec175803b00be14dc270403b800210c411585030a6626c2014c68d001a02d459e401b800208ac34681b7001a000c2298503047a093c0ad801b0b26405c13f803b078220a43b18085003e00544fe870101461d4c16691c30a76099c012ca6d004a1e0c3bf8b0e804b2c443c28b38801b00040148509001a000c012803b80e60002006c00100523ae402b803b00023ae402281bd02560774046826d003e1cbc2c6841f0a4a11b40fe8c5b0b46087c1f2800d078100ee00080291d720172014c001013e00a434780a10222025c19840298002027c023806b020a08f4127809100aa13ac054807f07620ecc01d802900c601bc2ec8ec280df000404881bd03ba01da031c00100c60b2441a8435014e044c0374047808e0002014c001020a015404884eb015201fc1d9823d049e088c12d825d0052014441a403b800208f41278045007611340218223041902a609790ad073e))) (q (ReplayFast.packedGroup 3 0x280c8ef804d1349000e00b800f000600147ae801e800b005c007802d0006071402780dd03de009c025803716da123c61c842b0b46068c14980c1002a459401c40038056005c00783c5000e000c9d48031003e1014979912107b249e406f86cb0b52001428884a109ea11a2002c00f009600140174007802e0104019801f03fa43045b6802f085e0064011800700524c5423d40079556001a00cc0330242014200bc025002e007c0f7801900f6007412c93a918720de42d1913d04c9007602d90c7216a168c20080530b760de200cc081002f005c03d8f5d0049005e0208025002e00640f792af0382007412640198042) (q (ReplayFast.packedGroup 2 0x7140338034800b0004001801b21824ea40d540018002007c0208005088a004c2458021006e01240064005800a00fc01e8001003e0104004807b001e4abc2f58010800b000400f8041009600dc01d820b0016457c01740018012004c0018001082a009c02380450bb20c8c61c807b006e17942ef8043139a) (ReplayFast.packedGroup 0 0x8003000a0c5c0208369001e012c01b801b03de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37704 : (runProg 6 (evenMask 217) (s37704,get4 s37704 0) p37704).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h18 h38 h39 h56 h74 h80 h85 h104 h108 h116 h128 h134
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u134 := posOk (f:=f) (i:=134) ((endpointIff z 5 (by decide)).mpr h134)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u18 (R u6 (R u1 Z41 1) 6) 18)
  have u70 := (R u6 Z247 6)
  have u10 := (R u74 Z459 74)
  have u82 := (R u18 Z883 18)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u194 := (R u134 Z3372 134)
  have u195 := (R u134 Z3373 134)
  have u198 := (R u134 Z3375 134)
  have u199 := (R u134 Z3376 134)
  have u201 := (R u134 Z3378 134)
  have u203 := (R u134 Z3380 134)
  have u204 := (R u203 Z3613 203)
  have u162 := (R Z3641 u204 204)
  have u163 := (R Z3651 u204 204)
  have u165 := (R Z3670 u204 204)
  have u168 := (R Z3696 u204 204)
  have u174 := (R Z3749 u204 204)
  have u202 := (R u201 Z3756 201)
  have u175 := (R Z3757 u204 204)
  have u177 := (R Z3773 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u197 := (R u198 Z3854 198)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u135 := (R Z3382 u193 193)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3491 u197 197)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3602 u200 200)
  have good : Claims4 f s37704 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3762,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u85 Z1123 85),(R Z4861 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1818,(R Z6337 u80 80),Z1818,Z1818⟩,⟨(R u116 Z2692 116),(R Z7372 u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z343,Z4112,Z343,Z343⟩,⟨Z1254,Z5156,Z1254,Z1254⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6600 u128 128),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨Z2855,(R Z7652 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R (R Z639 u5 5) u141 141),(R Z4408 u56 56),(R (R Z639 u5 5) u141 141),(R (R Z639 u5 5) u141 141)⟩,⟨(R Z1473 u21 21),Z5692,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u101 Z2310 101),Z6818,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u108 Z3094 108),Z7784,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R (R Z799 u8 8) u144 144),Z4668,(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨(R u27 Z1566 27),(R Z6028 u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2439,Z7115,Z2439,Z2439⟩,Z3277⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1178 85),(R Z4886 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z1859 108),(R Z6461 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2734 101),(R (R Z7433 u80 80) u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4184,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1362 27),Z5221,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2193 u44 44),(R (R Z6626 u104 104) u128 128),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2930 121),Z7680,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z675,Z4476,Z675,Z675⟩,⟨Z1506,Z5782,Z1506,Z1506⟩,⟨(R (R Z2353 u38 38) u174 174),Z6842,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨(R u121 Z3149 121),(R (R Z7816 u104 104) u128 128),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R (R u18 (R Z908 u2 2) 18) u146 146),Z4732,(R (R u18 (R Z908 u2 2) 18) u146 146),(R (R u18 (R Z908 u2 2) 18) u146 146)⟩,⟨Z1620,Z6145,Z1620,Z1620⟩,⟨Z2537,Z7139,Z2537,Z2537⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1203,Z5065,Z1203,Z1203⟩,⟨(R u101 Z1936 101),Z6509,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2788,(R Z7455 u80 80),Z2788,Z2788⟩⟩,⟨⟨(R u74 Z509 74),Z4264,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1388 91),(R Z5450 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2255 108),(R Z6688 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2949 57),(R (R Z7711 u104 104) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z726,(R Z4540 u56 56),Z726,Z726⟩,⟨(R Z1526 u158 158),Z5882,(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨Z2378,Z6869,Z2378,Z2378⟩,Z3193⟩,⟨⟨Z989,(R Z4777 u8 8),Z989,Z989⟩,⟨Z1659,(R Z6261 u104 104),Z1659,Z1659⟩,⟨(R Z2592 u82 82),(R Z7166 u128 128),(R Z2592 u82 82),(R Z2592 u82 82)⟩,Z3569⟩⟩,⟨⟨⟨Z186,(R Z4028 u8 8),Z186,Z186⟩,⟨Z1238,Z5099,Z1238,Z1238⟩,⟨(R u57 Z2067 57),(R Z6567 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2806,(R (R Z7482 u80 80) u128 128),Z2806,Z2806⟩⟩,⟨⟨Z582,Z4332,Z582,Z582⟩,⟨(R u91 Z1421 91),(R Z5503 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2272 108),(R Z6771 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2981 121),(R (R Z7747 u104 104) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z770,Z4604,Z770,Z770⟩,⟨Z1542,Z5994,Z1542,Z1542⟩,⟨Z2411,Z7066,Z2411,Z2411⟩,Z3234⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R Z4810 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1760,(R Z6311 u80 80),Z1760,Z1760⟩,⟨(R u116 Z2675 116),Z7337,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1147 u70 70) u82 82),(R Z4867 u8 8),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨Z1831,(R Z6342 u80 80),Z1831,Z1831⟩,⟨(R u116 Z2696 116),Z7383,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨(R Z349 u69 69),Z4128,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5165,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2155 108),(R Z6608 u104 104),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u116 Z2886 116),Z7658,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R Z644 u5 5) u141 141),Z4428,(R (R Z644 u5 5) u141 141),(R (R Z644 u5 5) u141 141)⟩,⟨(R u85 Z1481 85),Z5736,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u101 Z2317 101),Z6823,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3110 57),Z7789,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4684,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u91 Z1580 91),(R Z6112 u80 80),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2449,Z7122,Z2449,Z2449⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3861,Z88,Z88⟩,⟨Z1183,(R Z4891 u8 8),Z1183,Z1183⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),Z6469,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u165 165)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7438 u80 80),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u65 Z450 65),Z4204,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1368 27),Z5341,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2198 108),Z6656,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2934 121),Z7688,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u6 Z685 6),Z4492,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨Z1510,Z5805,Z1510,Z1510⟩,⟨Z2362,(R Z6847 u128 128),Z2362,Z2362⟩,⟨Z3160,Z7840,Z3160,Z3160⟩⟩,⟨⟨(R u27 Z945 27),(R Z4753 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1625,Z6150,Z1625,Z1625⟩,⟨(R u18 Z2551 18),(R Z7144 u128 128),(R u18 Z2551 18),(R u18 Z2551 18)⟩,Z3465⟩⟩,⟨⟨⟨Z139,(R Z3984 u8 8),Z139,Z139⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),Z5076,(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,⟨(R u101 Z1995 101),(R Z6531 u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2794,(R (R Z7460 u80 80) u128 128),Z2794,Z2794⟩⟩,⟨⟨(R u27 Z518 27),Z4280,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),Z5462,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2260 108),(R Z6733 u80 80),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2953 57),(R Z7731 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z732,Z4556,Z732,Z732⟩,⟨Z1530,Z5930,Z1530,Z1530⟩,⟨Z2382,Z6875,Z2382,Z2382⟩,Z3203⟩,⟨⟨Z1021,(R Z4784 u8 8),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6270,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2616 u52 52),(R Z7296 u80 80),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3575⟩⟩,⟨⟨⟨Z191,(R Z4048 u8 8),Z191,Z191⟩,⟨Z1242,Z5128,Z1242,Z1242⟩,⟨(R u121 Z2106 121),(R Z6572 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R (R Z2827 u39 39) u56 56) u183 183),Z7633,(R (R (R Z2827 u39 39) u56 56) u183 183),(R (R (R Z2827 u39 39) u56 56) u183 183)⟩⟩,⟨⟨(R u74 Z593 74),Z4348,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1425 91),Z5507,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2276,Z6777,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7758 u128 128),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z774 u80 80),Z4620,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1546,(R Z5999 u104 104),Z1546,Z1546⟩,⟨Z2418,(R (R Z7074 u80 80) u104 104),Z2418,Z2418⟩,(R Z3258 u128 128)⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R Z4827 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1765,(R Z6315 u80 80),Z1765,Z1765⟩,⟨(R u116 Z2679 116),Z7353,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3791,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,(R Z4873 u8 8),Z1158,Z1158⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z6348 u80 80) u128 128),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2700,(R Z7423 u80 80),Z2700,Z2700⟩⟩,⟨⟨(R (R (R Z401 u70 70) u80 80) u104 104),Z4148,(R (R (R Z401 u70 70) u80 80) u104 104),(R (R (R Z401 u70 70) u80 80) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5177,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z6617 u104 104),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R (R Z2909 u104 104) u128 128),(R Z7664 u104 104),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R Z665 u69 69),Z4444,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u85 Z1493 85),(R Z5748 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2329,(R Z6828 u128 128),Z2329,Z2329⟩,⟨(R u57 Z3123 57),(R Z7803 u104 104),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u18 Z892 18),Z4700,(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R u91 Z1590 91),Z6128,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2458 u44 44),Z7128,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3343⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3873,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1188 85),(R (R Z4900 u8 8) u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u101 Z1892 101),Z6493,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2758,(R Z7444 u80 80),Z2758,Z2758⟩⟩,⟨⟨(R u74 Z497 74),Z4224,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1379 91),Z5371,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,Z6666,Z2207,Z2207⟩,⟨(R u121 Z2940 121),(R Z7696 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z694 u10 10),Z4508,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1516,Z5845,Z1516,Z1516⟩,⟨Z2369,Z6853,Z2369,Z2369⟩,⟨Z3173,(R Z7847 u128 128),Z3173,Z3173⟩⟩,⟨⟨(R u91 Z970 91),(R Z4761 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1634,(R Z6233 u80 80),Z1634,Z1634⟩,⟨(R Z2562 u52 52),(R Z7150 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3514⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u132 132),(R Z4000 u8 8),(R (R (R Z163 u2 2) u8 8) u132 132),(R (R (R Z163 u2 2) u8 8) u132 132)⟩,⟨Z1230,Z5086,Z1230,Z1230⟩,⟨(R u101 Z1999 101),(R Z6540 u104 104),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2798,(R (R Z7466 u80 80) u104 104),Z2798,Z2798⟩⟩,⟨⟨(R u91 Z544 91),Z4296,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1397 27),(R Z5477 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2264 108),(R Z6740 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2973 121),Z7736,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z749,Z4572,Z749,Z749⟩,⟨Z1534,(R Z5969 u80 80),Z1534,Z1534⟩,⟨Z2389,(R Z6882 u128 128),Z2389,Z2389⟩,(R Z3207 u128 128)⟩,⟨⟨(R u116 Z1033 116),(R Z4801 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6282,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2623 116),(R Z7301 u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3589⟩⟩,⟨⟨⟨(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),Z4068,(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z322 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z1246,Z5135,Z1246,Z1246⟩,⟨Z2134,Z6582,Z2134,Z2134⟩,⟨Z2837,Z7640,Z2837,Z2837⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4368,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1429 91),Z5570,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u37 Z2285 37),(R Z6783 u80 80),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7767 u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z781,Z4640,Z781,Z781⟩,⟨Z1551,Z6008,Z1551,Z1551⟩,⟨Z2430,(R Z7080 u80 80),Z2430,Z2430⟩,Z3263⟩,⟨⟨(R u18 Z1108 18),(R Z4843 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R Z1789 u163 163),(R (R Z6319 u80 80) u104 104),(R Z1789 u163 163),(R Z1789 u163 163)⟩,⟨(R u116 Z2684 116),(R Z7361 u128 128),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1173,(R Z4882 u8 8),Z1173,Z1173⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6457,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u37 Z2714 37),(R Z7428 u80 80),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),Z4168,(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨Z1346,(R Z5188 u56 56),Z1346,Z1346⟩,⟨(R u74 Z2163 74),(R Z6621 u104 104),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u57 Z2918 57),Z7675,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4460,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1502,(R Z5770 u56 56),Z1502,Z1502⟩,⟨Z2345,Z6836,Z2345,Z2345⟩,⟨(R u121 Z3138 121),(R Z7809 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u18 Z901 18),(R Z4716 u56 56),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u91 Z1597 91),Z6136,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2499 57),Z7134,(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3408⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3877,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1194,Z4910,Z1194,Z1194⟩,⟨(R u101 Z1898 101),(R Z6501 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R (R Z2777 u38 38) u56 56) u182 182),(R Z7450 u80 80),(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R (R Z2777 u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R u74 Z504 74),Z4244,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1383 91),(R Z5399 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2251 108),Z6680,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2945 121),(R Z7706 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z716 74),Z4524,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R Z1522 u158 158),(R Z5869 u56 56),(R Z1522 u158 158),(R Z1522 u158 158)⟩,⟨Z2374,(R Z6858 u104 104),Z2374,Z2374⟩,Z3180⟩,⟨⟨(R u91 Z979 91),(R Z4767 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1655 u80 80) u128 128),Z6249,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2578 116),Z7161,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3540⟩⟩,⟨⟨⟨Z176,(R Z4016 u8 8),Z176,Z176⟩,⟨Z1234,Z5095,Z1234,Z1234⟩,⟨(R (R (R (R Z2033 u8 8) u38 38) u39 39) u168 168),Z6561,(R (R (R (R Z2033 u8 8) u38 38) u39 39) u168 168),(R (R (R (R Z2033 u8 8) u38 38) u39 39) u168 168)⟩,⟨Z2802,(R Z7477 u80 80),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z558 91),Z4312,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1401 27),(R Z5490 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2268 108),Z6746,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2977 121),(R Z7742 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z764,Z4588,Z764,Z764⟩,⟨Z1538,Z5982,Z1538,Z1538⟩,⟨(R (R Z2404 u39 39) u175 175),Z7059,(R (R Z2404 u39 39) u175 175),(R (R Z2404 u39 39) u175 175)⟩,Z3219⟩,⟨⟨(R u85 Z1070 85),(R Z4805 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R (R Z1735 u2 2) u38 38) u162 162),(R Z6306 u80 80),(R (R (R Z1735 u2 2) u38 38) u162 162),(R (R (R Z1735 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2630 116),(R (R Z7306 u80 80) u128 128),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3595⟩⟩,⟨⟨⟨Z331,Z4088,Z331,Z331⟩,⟨Z1250,Z5146,Z1250,Z1250⟩,⟨(R (R Z2141 u10 10) u44 44),Z6596,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨Z2843,Z7647,Z2843,Z2843⟩⟩,⟨⟨Z621,Z4388,Z621,Z621⟩,⟨Z1457,Z5637,Z1457,Z1457⟩,⟨(R u37 Z2294 37),(R Z6788 u80 80),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7773 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z789,Z4656,Z789,Z789⟩,⟨(R u27 Z1559 27),Z6022,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2434,Z7109,Z2434,Z2434⟩,Z3270⟩,⟨⟨(R u18 (R u6 Z1112 6) 18),(R Z4857 u8 8),(R u18 (R u6 Z1112 6) 18),(R u18 (R u6 Z1112 6) 18)⟩,⟨Z1813,(R Z6328 u80 80),Z1813,Z1813⟩,⟨(R u116 Z2688 116),Z7367,(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u85 Z1125 85),(R (R Z4864 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1819,(R Z6338 u80 80),Z1819,Z1819⟩,⟨(R u116 Z2693 116),(R Z7374 u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z346,Z4116,Z346,Z346⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5159,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2148,(R Z6605 u104 104),Z2148,Z2148⟩,⟨Z2856,Z7654,Z2856,Z2856⟩⟩,⟨⟨(R (R Z640 u5 5) u141 141),Z4412,(R (R Z640 u5 5) u141 141),(R (R Z640 u5 5) u141 141)⟩,⟨(R u85 Z1475 85),(R Z5703 u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u101 Z2311 101),Z6819,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7785,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨(R (R Z801 u8 8) u144 144),Z4672,(R (R Z801 u8 8) u144 144),(R (R Z801 u8 8) u144 144)⟩,⟨(R u27 Z1570 27),Z6105,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2443,Z7118,Z2443,Z2443⟩,Z3280⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3858,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1180,(R Z4887 u8 8),Z1180,Z1180⟩,⟨(R u116 Z1860 116),(R Z6462 u104 104),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7434 u80 80),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4188,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1363 27),Z5261,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R Z2194 u44 44),(R (R Z6628 u104 104) u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2931 121),(R Z7681 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u6 Z679 6),Z4480,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1507,(R Z5785 u56 56),Z1507,Z1507⟩,⟨(R (R Z2354 u38 38) u174 174),Z6843,(R (R Z2354 u38 38) u174 174),(R (R Z2354 u38 38) u174 174)⟩,⟨(R u121 Z3150 121),(R (R Z7817 u104 104) u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R u18 (R Z909 u2 2) 18) u146 146),(R Z4736 u8 8),(R (R u18 (R Z909 u2 2) 18) u146 146),(R (R u18 (R Z909 u2 2) 18) u146 146)⟩,⟨Z1621,Z6146,Z1621,Z1621⟩,⟨Z2541,Z7140,Z2541,Z2541⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3976 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1206,Z5066,Z1206,Z1206⟩,⟨(R u101 Z1937 101),Z6512,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2790,(R Z7456 u80 80),Z2790,Z2790⟩⟩,⟨⟨(R u74 Z510 74),Z4268,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1389 91),Z5453,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2256 108),Z6702,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2950 57),Z7720,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z727,Z4544,Z727,Z727⟩,⟨Z1527,(R Z5894 u80 80),Z1527,Z1527⟩,⟨Z2379,Z6871,Z2379,Z2379⟩,Z3194⟩,⟨⟨(R u18 Z992 18),(R Z4778 u8 8),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6262 u104 104),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2594,(R Z7171 u128 128),Z2594,Z2594⟩,Z3570⟩⟩,⟨⟨⟨Z188,(R (R Z4036 u8 8) u56 56),Z188,Z188⟩,⟨Z1239,Z5100,Z1239,Z1239⟩,⟨(R u57 Z2070 57),(R Z6568 u128 128),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2817,(R Z7486 u80 80),Z2817,Z2817⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4336,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u91 Z1422 91),(R Z5504 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2273 108),Z6773,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2982 121),Z7754,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z771 u80 80),(R Z4608 u56 56),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1543,Z5995,Z1543,Z1543⟩,⟨Z2414,(R Z7071 u80 80),Z2414,Z2414⟩,Z3251⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),(R Z4811 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1761,(R Z6312 u80 80),Z1761,Z1761⟩,⟨(R u116 Z2676 116),Z7343,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),Z3784,(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129),(R (R (R (R u1 Z18 1) u2 2) u5 5) u129 129)⟩,⟨Z1148,(R Z4869 u8 8),Z1148,Z1148⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6345 u80 80) u128 128),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u116 Z2697 116),Z7385,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R Z350 u69 69),Z4136,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5171,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z6609 u104 104),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨Z2889,(R Z7659 u128 128),Z2889,Z2889⟩⟩,⟨⟨Z647,Z4432,Z647,Z647⟩,⟨(R u85 Z1482 85),Z5737,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2320 101),Z6824,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z3111 57),(R Z7790 u128 128),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4688,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1584 91),Z6121,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2450,Z7125,Z2450,Z2450⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3862,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1184,(R Z4892 u8 8),Z1184,Z1184⟩,⟨(R u101 Z1889 101),Z6472,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7439 u80 80),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u74 Z486 74),Z4208,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1369 27),Z5342,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2201 108),Z6662,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2935 121),(R Z7689 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u6 Z686 6),Z4496,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨Z1511,Z5821,Z1511,Z1511⟩,⟨Z2366,(R Z6848 u104 104),Z2366,Z2366⟩,⟨Z3161,(R Z7841 u128 128),Z3161,Z3161⟩⟩,⟨⟨(R u27 Z947 27),(R Z4757 u8 8),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1626,Z6158,Z1626,Z1626⟩,⟨(R u18 Z2559 18),(R Z7146 u104 104),(R u18 Z2559 18),(R u18 Z2559 18)⟩,Z3508⟩⟩,⟨⟨⟨Z141,(R Z3988 u8 8),Z141,Z141⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),Z5078,(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,⟨(R u101 Z1996 101),Z6534,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2795,(R (R Z7462 u80 80) u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u27 Z522 27),Z4284,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,Z5463,Z1394,Z1394⟩,⟨(R u108 Z2261 108),Z6736,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2954 57),(R Z7732 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z733,Z4560,Z733,Z733⟩,⟨Z1531,Z5958,Z1531,Z1531⟩,⟨Z2385,Z6876,Z2385,Z2385⟩,Z3204⟩,⟨⟨(R u116 Z1022 116),(R Z4792 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6272,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2618 u52 52),(R Z7297 u80 80),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3577⟩⟩,⟨⟨⟨Z192,Z4052,Z192,Z192⟩,⟨Z1243,Z5129,Z1243,Z1243⟩,⟨Z2112,Z6577,Z2112,Z2112⟩,⟨(R (R (R Z2829 u39 39) u56 56) u183 183),Z7634,(R (R (R Z2829 u39 39) u56 56) u183 183),(R (R (R Z2829 u39 39) u56 56) u183 183)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4356 u56 56),(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1426 91),Z5508,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u37 Z2278 37),(R Z6778 u128 128),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7760,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z775 u80 80),Z4624,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1547,(R Z6000 u104 104),Z1547,Z1547⟩,⟨Z2427,(R Z7076 u80 80),Z2427,Z2427⟩,(R Z3259 u128 128)⟩,⟨⟨Z1095,(R (R Z4834 u8 8) u56 56),Z1095,Z1095⟩,⟨Z1773,(R Z6316 u80 80),Z1773,Z1773⟩,⟨(R u116 Z2680 116),(R Z7354 u104 104),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1168,(R Z4874 u8 8),Z1168,Z1168⟩,⟨(R u108 Z1846 108),Z6449,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2703 37),(R Z7424 u80 80),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z402 u70 70) u104 104),Z4156,(R (R Z402 u70 70) u104 104),(R (R Z402 u70 70) u104 104)⟩,⟨Z1307,(R Z5179 u56 56),Z1307,Z1307⟩,⟨Z2160,(R Z6618 u104 104),Z2160,Z2160⟩,⟨(R u57 Z2915 57),(R Z7665 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4448,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1496,(R Z5749 u56 56),Z1496,Z1496⟩,⟨Z2332,Z6829,Z2332,Z2332⟩,⟨(R u121 Z3132 121),(R Z7805 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u18 Z894 18),Z4704,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨(R u91 Z1591 91),Z6130,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u108 Z2462 108),(R Z7129 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3347⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1189 85),(R Z4901 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1894 101),Z6494,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2771,(R (R Z7445 u80 80) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u74 Z498 74),Z4228,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1380 91),Z5381,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2211,Z6668,Z2211,Z2211⟩,⟨(R u121 Z2941 121),(R Z7697 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4512,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1518,(R Z5847 u56 56),Z1518,Z1518⟩,⟨Z2370,Z6854,Z2370,Z2370⟩,⟨Z3174,(R Z7848 u128 128),Z3174,Z3174⟩⟩,⟨⟨(R u91 Z971 91),(R Z4762 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1643,(R Z6234 u80 80),Z1643,Z1643⟩,⟨(R u116 Z2568 116),(R (R Z7151 u104 104) u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3515⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u132 132),(R Z4004 u8 8),(R (R (R Z164 u2 2) u8 8) u132 132),(R (R (R Z164 u2 2) u8 8) u132 132)⟩,⟨Z1231,Z5088,Z1231,Z1231⟩,⟨(R u101 Z2000 101),Z6546,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2799,(R (R (R Z7467 u80 80) u104 104) u128 128),Z2799,Z2799⟩⟩,⟨⟨(R u91 Z550 91),(R Z4300 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1398 27),Z5479,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2265 108),Z6742,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2974 121),Z7738,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z750,(R Z4576 u56 56),Z750,Z750⟩,⟨Z1535,(R Z5970 u80 80),Z1535,Z1535⟩,⟨Z2392,(R Z6883 u128 128),Z2392,Z2392⟩,(R Z3208 u128 128)⟩,⟨⟨(R u116 Z1034 116),(R Z4802 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1712,(R Z6301 u80 80),Z1712,Z1712⟩,⟨(R u116 Z2624 116),(R Z7302 u80 80),(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),Z4072,(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z323 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z1247,Z5139,Z1247,Z1247⟩,⟨(R Z2138 u44 44),Z6590,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2839,Z7643,Z2839,Z2839⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4372,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1430 91),(R Z5604 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u37 Z2287 37),(R Z6784 u80 80),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7768 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z783,Z4644,Z783,Z783⟩,⟨Z1552,Z6010,Z1552,Z1552⟩,⟨Z2431,(R (R Z7081 u80 80) u128 128),Z2431,Z2431⟩,Z3265⟩,⟨⟨(R u6 Z1109 6),(R Z4851 u8 8),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R (R Z1791 u39 39) u163 163),(R (R Z6320 u80 80) u104 104),(R (R Z1791 u39 39) u163 163),(R (R Z1791 u39 39) u163 163)⟩,⟨(R u116 Z2685 116),(R Z7362 u104 104),(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1175 85),(R Z4883 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u108 Z1853 108),Z6458,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2722 u21 21),(R Z7429 u80 80),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z406,Z4172,Z406,Z406⟩,⟨(R u74 Z1349 74),(R Z5189 u56 56),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2170,(R Z6622 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2925 57),Z7676,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z671,Z4464,Z671,Z671⟩,⟨Z1503,Z5772,Z1503,Z1503⟩,⟨Z2348,(R Z6838 u128 128),Z2348,Z2348⟩,⟨(R u121 Z3142 121),(R Z7810 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R u18 (R Z904 u2 2) 18) u146 146),(R Z4720 u56 56),(R (R u18 (R Z904 u2 2) 18) u146 146),(R (R u18 (R Z904 u2 2) 18) u146 146)⟩,⟨(R u91 Z1598 91),(R Z6137 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2511 u177 177),Z7135,(R Z2511 u177 177),(R Z2511 u177 177)⟩,Z3410⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3878,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1199,Z4914,Z1199,Z1199⟩,⟨(R u101 Z1899 101),(R Z6502 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2778 u38 38) u182 182),(R Z7451 u80 80),(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩⟩,⟨⟨(R u74 Z506 74),Z4248,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1384 91),Z5401,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2252 108),Z6681,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z2946,(R Z7707 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4528,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R Z1523 u158 158),(R Z5870 u56 56),(R Z1523 u158 158),(R Z1523 u158 158)⟩,⟨Z2375,(R Z6860 u104 104),Z2375,Z2375⟩,Z3181⟩,⟨⟨(R u91 Z980 91),(R Z4769 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1656 u80 80) u128 128),Z6254,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u116 Z2579 116),(R Z7162 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3563⟩⟩,⟨⟨⟨Z179,(R Z4019 u8 8),Z179,Z179⟩,⟨Z1235,Z5096,Z1235,Z1235⟩,⟨(R (R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56) u168 168),Z6562,(R (R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u38 38) u39 39) u56 56) u168 168)⟩,⟨Z2803,(R (R Z7478 u80 80) u128 128),Z2803,Z2803⟩⟩,⟨⟨Z560,Z4316,Z560,Z560⟩,⟨(R u27 Z1402 27),Z5492,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2269 108),(R Z6747 u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2978 121),(R Z7743 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z765,Z4592,Z765,Z765⟩,⟨Z1539,Z5985,Z1539,Z1539⟩,⟨(R (R Z2406 u39 39) u175 175),(R Z7060 u104 104),(R (R Z2406 u39 39) u175 175),(R (R Z2406 u39 39) u175 175)⟩,Z3220⟩,⟨⟨(R u85 Z1072 85),(R Z4806 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u162 162),(R Z6308 u80 80),(R (R (R Z1737 u2 2) u38 38) u162 162),(R (R (R Z1737 u2 2) u38 38) u162 162)⟩,⟨Z2639,Z7332,Z2639,Z2639⟩,Z3596⟩⟩,⟨⟨⟨Z332,Z4096,Z332,Z332⟩,⟨Z1251,Z5147,Z1251,Z1251⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6597 u128 128),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨Z2850,Z7649,Z2850,Z2850⟩⟩,⟨⟨Z630,Z4396,Z630,Z630⟩,⟨Z1463,(R Z5659 u56 56),Z1463,Z1463⟩,⟨(R u37 Z2296 37),(R Z6790 u80 80),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3074 u52 52),(R Z7774 u104 104),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z790,(R Z4659 u56 56),Z790,Z790⟩,⟨(R u27 Z1560 27),Z6024,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2435,(R Z7110 u104 104),Z2435,Z2435⟩,Z3271⟩,⟨⟨(R u18 Z1113 18),(R Z4858 u8 8),(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨Z1814,(R Z6329 u80 80),Z1814,Z1814⟩,⟨(R u116 Z2689 116),Z7368,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u85 Z1130 85),(R Z4865 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1822,(R Z6339 u80 80),Z1822,Z1822⟩,⟨(R u116 Z2694 116),(R Z7375 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z347 u69 69),Z4120,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5161 u56 56),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u74 Z2150 74),(R Z6606 u104 104),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2857,Z7655,Z2857,Z2857⟩⟩,⟨⟨(R (R Z642 u5 5) u141 141),Z4416,(R (R Z642 u5 5) u141 141),(R (R Z642 u5 5) u141 141)⟩,⟨Z1476,Z5710,Z1476,Z1476⟩,⟨(R u101 Z2313 101),Z6820,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3105,(R Z7786 u128 128),Z3105,Z3105⟩⟩,⟨⟨(R (R Z803 u8 8) u144 144),Z4676,(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨(R u27 Z1571 27),(R Z6109 u80 80),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2444,Z7119,Z2444,Z2444⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1181,(R Z4888 u8 8),Z1181,Z1181⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z6463 u104 104),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u101 Z2738 101),(R Z7435 u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4192,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1364 27),Z5276,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2195 u44 44),Z6653,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2932 121),(R Z7686 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u6 Z680 6),Z4484,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨Z1508,Z5788,Z1508,Z1508⟩,⟨(R (R Z2355 u38 38) u174 174),Z6845,(R (R Z2355 u38 38) u174 174),(R (R Z2355 u38 38) u174 174)⟩,⟨Z3155,Z7834,Z3155,Z3155⟩⟩,⟨⟨Z936,(R (R Z4747 u8 8) u56 56),Z936,Z936⟩,⟨Z1622,Z6148,Z1622,Z1622⟩,⟨Z2547,Z7142,Z2547,Z2547⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3980 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1212,Z5072,Z1212,Z1212⟩,⟨(R u101 Z1939 101),Z6513,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2792,(R Z7458 u80 80),Z2792,Z2792⟩⟩,⟨⟨(R u74 Z511 74),Z4272,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1390 91),(R Z5460 u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2258 108),(R Z6709 u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2951 57),(R Z7722 u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z728,Z4548,Z728,Z728⟩,⟨Z1528,Z5918,Z1528,Z1528⟩,⟨Z2380,Z6872,Z2380,Z2380⟩,Z3201⟩,⟨⟨(R u18 Z1001 18),(R (R Z4780 u8 8) u56 56),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6264 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2606,(R Z7172 u128 128),Z2606,Z2606⟩,Z3572⟩⟩,⟨⟨⟨Z189,(R Z4040 u8 8),Z189,Z189⟩,⟨Z1240,Z5101,Z1240,Z1240⟩,⟨(R u57 Z2074 57),(R Z6569 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2821,(R (R Z7487 u80 80) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4340,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1423 91),(R Z5505 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2274 108),Z6774,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2998,Z7756,Z2998,Z2998⟩⟩,⟨⟨(R Z772 u80 80),Z4612,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1544,(R Z5997 u104 104),Z1544,Z1544⟩,⟨Z2415,(R Z7072 u80 80),Z2415,Z2415⟩,Z3252⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R Z4812 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1762,(R Z6313 u80 80),Z1762,Z1762⟩,⟨(R u116 Z2677 116),(R Z7345 u104 104),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1154,(R Z4870 u8 8),Z1154,Z1154⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z6346 u80 80) u128 128),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u116 Z2698 116),Z7389,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z352 u69 69),Z4140,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5172,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2157 108),(R Z6610 u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u116 Z2892 116),(R Z7661 u104 104),(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z656,Z4436,Z656,Z656⟩,⟨Z1483,(R Z5739 u56 56),Z1483,Z1483⟩,⟨(R u101 Z2322 101),Z6826,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3112 57),(R Z7795 u128 128),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4692,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1585 91),Z6125,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2451,Z7126,Z2451,Z2451⟩,Z3340⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3863,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1186 85),(R (R Z4898 u8 8) u56 56),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u101 Z1890 101),Z6473,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7441 u80 80),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u74 Z488 74),Z4212,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1377 27),Z5352,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2203 108),Z6664,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2936 121),Z7691,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z687,(R Z4500 u56 56),Z687,Z687⟩,⟨Z1512,Z5829,Z1512,Z1512⟩,⟨Z2367,Z6850,Z2367,Z2367⟩,⟨Z3166,(R Z7842 u128 128),Z3166,Z3166⟩⟩,⟨⟨(R u27 Z954 27),(R Z4758 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1627,Z6162,Z1627,Z1627⟩,⟨(R u18 Z2560 18),(R Z7147 u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩,Z3510⟩⟩,⟨⟨⟨Z161,(R Z3991 u8 8),Z161,Z161⟩,⟨(R (R (R Z1227 u8 8) u56 56) u152 152),Z5079,(R (R (R Z1227 u8 8) u56 56) u152 152),(R (R (R Z1227 u8 8) u56 56) u152 152)⟩,⟨(R u101 Z1997 101),Z6536,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2796,(R (R Z7463 u80 80) u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u27 Z528 27),Z4288,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u27 Z1395 27),Z5472,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2262 108),Z6738,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2955 57),(R Z7733 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z734,Z4564,Z734,Z734⟩,⟨Z1532,Z5965,Z1532,Z1532⟩,⟨Z2386,(R Z6877 u128 128),Z2386,Z2386⟩,(R Z3205 u128 128)⟩,⟨⟨(R u116 Z1025 116),(R (R Z4795 u8 8) u56 56),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6273,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2619 u52 52),(R Z7298 u80 80),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3578⟩⟩,⟨⟨⟨Z193,Z4060,Z193,Z193⟩,⟨Z1244,Z5131,Z1244,Z1244⟩,⟨Z2117,Z6578,Z2117,Z2117⟩,⟨(R (R (R Z2830 u39 39) u56 56) u183 183),(R Z7635 u104 104),(R (R (R Z2830 u39 39) u56 56) u183 183),(R (R (R Z2830 u39 39) u56 56) u183 183)⟩⟩,⟨⟨(R u108 Z600 108),Z4360,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1427 91),Z5529,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u37 Z2281 37),(R Z6781 u80 80),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7761,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z778,Z4628,Z778,Z778⟩,⟨Z1548,Z6005,Z1548,Z1548⟩,⟨Z2428,(R Z7077 u80 80),Z2428,Z2428⟩,(R Z3260 u128 128)⟩,⟨⟨(R u18 Z1106 18),(R Z4839 u8 8),(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R (R Z1787 u39 39) u163 163),(R (R Z6317 u80 80) u104 104),(R (R Z1787 u39 39) u163 163),(R (R Z1787 u39 39) u163 163)⟩,⟨(R u116 Z2681 116),Z7356,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3805,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1169 u21 21),(R Z4875 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u116 Z1847 116),Z6454,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 Z2708 37),(R Z7425 u80 80),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),Z4160,(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨(R Z1330 u10 10),Z5181,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u74 Z2161 74),(R Z6619 u104 104),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2916 57),(R (R Z7666 u104 104) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4452,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1500,Z5760,Z1500,Z1500⟩,⟨Z2341,Z6830,Z2341,Z2341⟩,⟨(R u121 Z3136 121),(R Z7806 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u18 Z896 18),Z4708,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u91 Z1592 91),Z6133,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z7131,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩,Z3401⟩⟩,⟨⟨⟨Z113,Z3875,Z113,Z113⟩,⟨(R u85 Z1190 85),(R Z4902 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1895 101),Z6496,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R (R Z2774 u38 38) u56 56) u182 182),(R Z7447 u80 80),(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R (R Z2774 u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R u74 Z499 74),Z4232,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1381 91),Z5383,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2222,(R Z6672 u128 128),Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z7702,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z704 74),Z4516,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1520,(R Z5848 u56 56),Z1520,Z1520⟩,⟨Z2371,(R Z6855 u128 128),Z2371,Z2371⟩,Z3178⟩,⟨⟨(R u91 Z973 91),(R (R Z4764 u8 8) u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1653 u80 80),(R Z6236 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u116 Z2570 116),Z7158,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3538⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u132 132),(R Z4008 u8 8),(R (R (R Z167 u2 2) u8 8) u132 132),(R (R (R Z167 u2 2) u8 8) u132 132)⟩,⟨Z1232,Z5092,Z1232,Z1232⟩,⟨(R Z2009 u104 104),Z6550,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2800,(R Z7474 u80 80),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z554 91),Z4304,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1399 27),Z5481,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2266 108),Z6743,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2975 121),Z7739,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z761,Z4580,Z761,Z761⟩,⟨Z1536,(R Z5972 u80 80),Z1536,Z1536⟩,⟨Z2401,(R Z7053 u80 80),Z2401,Z2401⟩,(R Z3210 u128 128)⟩,⟨⟨(R u116 Z1035 116),(R Z4803 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1726,(R Z6302 u80 80),Z1726,Z1726⟩,⟨(R u116 Z2626 116),(R Z7304 u80 80),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3593⟩⟩,⟨⟨⟨(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),Z4080,(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135),(R (R (R (R Z324 u5 5) u8 8) u39 39) u135 135)⟩,⟨Z1248,Z5141,Z1248,Z1248⟩,⟨(R (R Z2139 u10 10) u44 44),Z6593,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨Z2841,(R Z7644 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u108 Z611 108),Z4380,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1446,Z5616,Z1446,Z1446⟩,⟨(R u37 Z2290 37),(R (R Z6785 u80 80) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7770 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z784,Z4648,Z784,Z784⟩,⟨(R u27 Z1554 27),Z6018,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2432,Z7107,Z2432,Z2432⟩,Z3267⟩,⟨⟨Z1110,(R (R Z4855 u8 8) u56 56),Z1110,Z1110⟩,⟨Z1799,(R Z6325 u80 80),Z1799,Z1799⟩,⟨(R u116 Z2686 116),Z7364,(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1176 85),(R Z4884 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u116 Z1854 116),Z6459,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u101 Z2729 101),(R Z7431 u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4176 u56 56),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u74 Z1352 74),Z5214,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2188,(R Z6623 u104 104),Z2188,Z2188⟩,⟨(R u57 Z2928 57),(R Z7677 u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u6 Z673 6),Z4468,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨Z1504,Z5773,Z1504,Z1504⟩,⟨(R (R Z2350 u38 38) u174 174),Z6839,(R (R Z2350 u38 38) u174 174),(R (R Z2350 u38 38) u174 174)⟩,⟨(R u121 Z3143 121),(R (R Z7811 u104 104) u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R u18 (R Z906 u2 2) 18) u146 146),Z4724,(R (R u18 (R Z906 u2 2) 18) u146 146),(R (R u18 (R Z906 u2 2) 18) u146 146)⟩,⟨Z1606,(R Z6138 u104 104),Z1606,Z1606⟩,⟨(R u121 Z2516 121),(R Z7136 u128 128),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3879,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1201,Z5005,Z1201,Z1201⟩,⟨(R u101 Z1901 101),(R Z6503 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R Z7452 u80 80) u128 128),(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R (R Z2779 u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R u74 Z507 74),Z4252,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1385 91),Z5402,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2253 108),(R Z6685 u128 128),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2947 57),(R Z7709 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z724,Z4532,Z724,Z724⟩,⟨(R Z1524 u158 158),(R Z5871 u56 56),(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨Z2376,(R Z6861 u104 104),Z2376,Z2376⟩,Z3183⟩,⟨⟨(R u91 Z982 91),(R Z4773 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1657 u80 80) u128 128),Z6257,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u116 Z2581 116),Z7164,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3564⟩⟩,⟨⟨⟨Z184,(R Z4020 u8 8),Z184,Z184⟩,⟨Z1236,Z5097,Z1236,Z1236⟩,⟨(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56) u168 168),(R Z6565 u128 128),(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56) u168 168),(R (R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56) u168 168)⟩,⟨Z2804,(R Z7480 u80 80),Z2804,Z2804⟩⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨(R u27 Z1403 27),Z5493,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2270 108),(R Z6764 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2979 121),(R Z7745 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z766,Z4596,Z766,Z766⟩,⟨Z1540,Z5990,Z1540,Z1540⟩,⟨(R (R Z2408 u39 39) u175 175),Z7062,(R (R Z2408 u39 39) u175 175),(R (R Z2408 u39 39) u175 175)⟩,Z3221⟩,⟨⟨(R u85 Z1073 85),(R Z4807 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1755,(R Z6309 u80 80),Z1755,Z1755⟩,⟨Z2646,Z7334,Z2646,Z2646⟩,Z3614⟩⟩,⟨⟨⟨Z334,Z4100,Z334,Z334⟩,⟨Z1252,(R Z5153 u56 56),Z1252,Z1252⟩,⟨(R u108 Z2144 108),(R Z6598 u128 128),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2853,Z7650,Z2853,Z2853⟩⟩,⟨⟨Z631,Z4400,Z631,Z631⟩,⟨(R Z1469 u21 21),Z5671,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u101 Z2304 101),(R Z6791 u80 80),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7775 u104 104) u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z796,(R Z4660 u56 56),Z796,Z796⟩,⟨(R u27 Z1564 27),(R Z6025 u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2437,Z7112,Z2437,Z2437⟩,Z3274⟩,⟨⟨(R u18 (R u6 Z1114 6) 18),(R Z4859 u8 8),(R u18 (R u6 Z1114 6) 18),(R u18 (R u6 Z1114 6) 18)⟩,⟨Z1815,(R Z6330 u80 80),Z1815,Z1815⟩,⟨(R u116 Z2690 116),(R Z7369 u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1136,(R Z4866 u8 8),Z1136,Z1136⟩,⟨Z1825,(R Z6340 u80 80),Z1825,Z1825⟩,⟨(R u116 Z2695 116),(R (R Z7376 u104 104) u128 128),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R Z348 u69 69),Z4124,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5163,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2154 108),(R Z6607 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2858,Z7657,Z2858,Z2858⟩⟩,⟨⟨(R (R Z643 u5 5) u141 141),Z4420,(R (R Z643 u5 5) u141 141),(R (R Z643 u5 5) u141 141)⟩,⟨Z1477,(R Z5734 u56 56),Z1477,Z1477⟩,⟨(R u101 Z2316 101),(R Z6821 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3106 57),Z7788,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z830,(R Z4680 u56 56),Z830,Z830⟩,⟨(R u27 Z1572 27),(R Z6110 u80 80),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2445,(R Z7120 u104 104),Z2445,Z2445⟩,Z3331⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3860,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1182,(R (R Z4890 u8 8) u56 56),Z1182,Z1182⟩,⟨(R u37 Z1885 37),(R Z6464 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2740 101),(R (R Z7436 u80 80) u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u65 Z443 65),Z4196,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1367 27),Z5297,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2197 108),Z6654,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2933 121),(R Z7687 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z681,Z4488,Z681,Z681⟩,⟨Z1509,Z5796,Z1509,Z1509⟩,⟨Z2356,Z6846,Z2356,Z2356⟩,⟨Z3158,(R Z7836 u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u27 Z941 27),(R Z4751 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1623,Z6149,Z1623,Z1623⟩,⟨(R u18 Z2548 18),Z7143,(R u18 Z2548 18),(R u18 Z2548 18)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3983 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1222 u8 8) u152 152),Z5073,(R (R Z1222 u8 8) u152 152),(R (R Z1222 u8 8) u152 152)⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z6529 u128 128),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨Z2793,(R Z7459 u80 80),Z2793,Z2793⟩⟩,⟨⟨Z512,Z4276,Z512,Z512⟩,⟨(R u91 Z1392 91),Z5461,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2259 108),Z6732,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2952 57),(R Z7726 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z729,Z4552,Z729,Z729⟩,⟨Z1529,(R Z5923 u104 104),Z1529,Z1529⟩,⟨Z2381,(R Z6873 u128 128),Z2381,Z2381⟩,Z3202⟩,⟨⟨(R Z1014 u52 52),(R Z4783 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6269,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2615 u52 52),(R Z7295 u80 80),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3574⟩⟩,⟨⟨⟨Z190,(R Z4044 u8 8),Z190,Z190⟩,⟨Z1241,(R Z5123 u56 56),Z1241,Z1241⟩,⟨(R u121 Z2093 121),(R Z6570 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2824,(R (R Z7488 u80 80) u128 128),Z2824,Z2824⟩⟩,⟨⟨(R Z590 u44 44),Z4344,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1424 91),Z5506,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2275 108),Z6776,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7757,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z773 u80 80),Z4616,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1545,(R Z5998 u104 104),Z1545,Z1545⟩,⟨Z2416,(R Z7073 u80 80),Z2416,Z2416⟩,Z3257⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),(R (R Z4822 u8 8) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1763,(R Z6314 u80 80),Z1763,Z1763⟩,⟨(R u116 Z2678 116),Z7347,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3789,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1156,(R (R Z4872 u8 8) u56 56),Z1156,Z1156⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z6347 u80 80) u128 128),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2699 116),(R Z7397 u128 128),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z385,Z4144,Z385,Z385⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5174 u56 56),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 (R u74 Z2158 74) 108),(R Z6612 u104 104),(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u116 Z2898 116),(R Z7662 u104 104),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z660,Z4440,Z660,Z660⟩,⟨(R u85 Z1487 85),(R Z5747 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2325,Z6827,Z2325,Z2325⟩,⟨(R u57 Z3118 57),(R Z7796 u128 128),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u18 Z887 18),(R Z4696 u56 56),(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R u91 Z1586 91),Z6126,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2455,(R Z7127 u128 128),Z2455,Z2455⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3864,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1187 85),(R (R Z4899 u8 8) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u101 Z1891 101),(R Z6490 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2753,(R (R Z7443 u80 80) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u74 Z496 74),Z4220,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u91 Z1378 91),Z5361,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2205 108),Z6665,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2939 121),Z7694,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u6 Z691 6),Z4504,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨Z1513,Z5841,Z1513,Z1513⟩,⟨Z2368,Z6851,Z2368,Z2368⟩,⟨Z3172,Z7846,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z967 91),(R Z4759 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1628,(R Z6166 u128 128),Z1628,Z1628⟩,⟨(R u18 Z2561 18),(R Z7149 u104 104),(R u18 Z2561 18),(R u18 Z2561 18)⟩,Z3512⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R Z3992 u8 8),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1229,Z5081,Z1229,Z1229⟩,⟨(R u101 Z1998 101),(R Z6538 u104 104),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2797,(R (R Z7465 u80 80) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u27 Z531 27),Z4292,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1396 27),Z5474,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2263 108),Z6739,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2956 57),Z7735,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z739,Z4568,Z739,Z739⟩,⟨Z1533,Z5966,Z1533,Z1533⟩,⟨Z2388,Z6881,Z2388,Z2388⟩,(R Z3206 u128 128)⟩,⟨⟨Z1032,(R Z4800 u8 8),Z1032,Z1032⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6274,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2621 116),(R (R Z7299 u80 80) u104 104),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3579⟩⟩,⟨⟨⟨Z300,Z4064,Z300,Z300⟩,⟨Z1245,Z5132,Z1245,Z1245⟩,⟨Z2122,Z6580,Z2122,Z2122⟩,⟨(R (R (R Z2831 u39 39) u56 56) u183 183),Z7637,(R (R (R Z2831 u39 39) u56 56) u183 183),(R (R (R Z2831 u39 39) u56 56) u183 183)⟩⟩,⟨⟨(R u74 Z605 74),Z4364,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1428 91),Z5550,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u37 Z2284 37),(R Z6782 u80 80),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7762 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z780,(R Z4636 u56 56),Z780,Z780⟩,⟨Z1550,Z6006,Z1550,Z1550⟩,⟨Z2429,(R Z7079 u80 80),Z2429,Z2429⟩,(R Z3262 u128 128)⟩,⟨⟨(R u18 (R u6 Z1107 6) 18),(R Z4840 u8 8),(R u18 (R u6 Z1107 6) 18),(R u18 (R u6 Z1107 6) 18)⟩,⟨(R (R Z1788 u39 39) u163 163),(R (R Z6318 u80 80) u104 104),(R (R Z1788 u39 39) u163 163),(R (R Z1788 u39 39) u163 163)⟩,⟨(R u116 Z2682 116),Z7357,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1170 u21 21),(R Z4876 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1848,Z6456,Z1848,Z1848⟩,⟨(R u37 Z2712 37),(R (R Z7426 u80 80) u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4164,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u74 Z1345 74),(R Z5187 u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u74 Z2162 74),(R Z6620 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2917 57),Z7673,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4456 u56 56),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1501,Z5767,Z1501,Z1501⟩,⟨Z2342,(R Z6831 u104 104),Z2342,Z2342⟩,⟨(R u121 Z3137 121),(R (R Z7807 u104 104) u128 128),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u18 Z898 18),(R Z4712 u56 56),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u91 Z1596 91),Z6134,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2490 57),Z7132,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3403⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3876,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1193,(R Z4903 u8 8),Z1193,Z1193⟩,⟨(R u101 Z1896 101),Z6497,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R (R Z2776 u38 38) u56 56) u182 182),(R Z7448 u80 80),(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R (R Z2776 u38 38) u56 56) u182 182)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4240 u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1382 91),Z5388,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2250 108),Z6678,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2943 121),(R Z7704 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z707,Z4520,Z707,Z707⟩,⟨(R Z1521 u158 158),(R Z5849 u56 56),(R Z1521 u158 158),(R Z1521 u158 158)⟩,⟨Z2373,(R Z6857 u104 104),Z2373,Z2373⟩,Z3179⟩,⟨⟨(R u91 Z977 91),(R Z4766 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1654 u128 128),Z6245,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2573,Z7160,Z2573,Z2573⟩,Z3539⟩⟩,⟨⟨⟨Z172,(R Z4012 u8 8),Z172,Z172⟩,⟨Z1233,Z5093,Z1233,Z1233⟩,⟨(R (R (R (R Z2032 u38 38) u39 39) u56 56) u168 168),Z6558,(R (R (R (R Z2032 u38 38) u39 39) u56 56) u168 168),(R (R (R (R Z2032 u38 38) u39 39) u56 56) u168 168)⟩,⟨Z2801,(R Z7476 u80 80),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z557 91),Z4308,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1400 27),Z5487,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2267 108),Z6745,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2976 121),(R Z7740 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z763,Z4584,Z763,Z763⟩,⟨Z1537,Z5981,Z1537,Z1537⟩,⟨(R (R Z2403 u39 39) u175 175),Z7058,(R (R Z2403 u39 39) u175 175),(R (R Z2403 u39 39) u175 175)⟩,Z3211⟩,⟨⟨(R Z1036 u82 82),(R Z4804 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u162 162),(R Z6305 u80 80),(R (R (R Z1734 u2 2) u38 38) u162 162),(R (R (R Z1734 u2 2) u38 38) u162 162)⟩,⟨(R u116 Z2627 116),(R Z7305 u80 80),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3594⟩⟩,⟨⟨⟨(R (R (R Z326 u5 5) u39 39) u135 135),Z4084,(R (R (R Z326 u5 5) u39 39) u135 135),(R (R (R Z326 u5 5) u39 39) u135 135)⟩,⟨Z1249,Z5145,Z1249,Z1249⟩,⟨(R (R Z2140 u10 10) u44 44),Z6594,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨Z2842,Z7646,Z2842,Z2842⟩⟩,⟨⟨Z618,Z4384,Z618,Z618⟩,⟨Z1447,(R Z5634 u56 56),Z1447,Z1447⟩,⟨(R u37 Z2291 37),(R Z6787 u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R Z7771 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z787,Z4652,Z787,Z787⟩,⟨(R u27 Z1558 27),Z6021,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2433,Z7108,Z2433,Z2433⟩,Z3268⟩,⟨⟨(R u6 Z1111 6),(R Z4856 u8 8),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z1812,(R Z6326 u80 80),Z1812,Z1812⟩,⟨(R u116 Z2687 116),Z7365,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1177 85),(R (R Z4885 u8 8) u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6460,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u101 Z2732 101),(R Z7432 u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z429 u10 10),Z4180,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R Z1355 u82 82),Z5215,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R Z2191 u44 44),(R Z6624 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2929 57),Z7679,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z674,Z4472,Z674,Z674⟩,⟨Z1505,Z5778,Z1505,Z1505⟩,⟨(R (R Z2351 u38 38) u174 174),(R Z6840 u104 104),(R (R Z2351 u38 38) u174 174),(R (R Z2351 u38 38) u174 174)⟩,⟨(R u121 Z3144 121),(R Z7815 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R u18 (R Z907 u2 2) 18) u146 146),Z4728,(R (R u18 (R Z907 u2 2) 18) u146 146),(R (R u18 (R Z907 u2 2) 18) u146 146)⟩,⟨Z1614,(R Z6140 u104 104),Z1614,Z1614⟩,⟨(R u121 Z2529 121),(R Z7137 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1202,Z5020,Z1202,Z1202⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z6504 u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2781,(R (R Z7453 u80 80) u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u74 Z508 74),Z4256,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1387 91),Z5442,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2254 108),(R Z6687 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2948 57),(R Z7710 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z725,Z4536,Z725,Z725⟩,⟨(R Z1525 u158 158),Z5874,(R Z1525 u158 158),(R Z1525 u158 158)⟩,⟨Z2377,(R (R Z6862 u104 104) u128 128),Z2377,Z2377⟩,Z3192⟩,⟨⟨Z985,(R Z4776 u8 8),Z985,Z985⟩,⟨(R (R Z1658 u80 80) u128 128),Z6258,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2584,Z7165,Z2584,Z2584⟩,Z3566⟩⟩,⟨⟨⟨Z185,(R Z4024 u8 8),Z185,Z185⟩,⟨Z1237,(R Z5098 u56 56),Z1237,Z1237⟩,⟨(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R Z6566 u128 128),(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2037 u8 8) u38 38) u56 56) u168 168)⟩,⟨Z2805,(R Z7481 u80 80),Z2805,Z2805⟩⟩,⟨⟨Z570,Z4328,Z570,Z570⟩,⟨(R u27 Z1404 27),(R Z5495 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2271 108),Z6770,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2980 121),(R Z7746 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z768,Z4600,Z768,Z768⟩,⟨Z1541,Z5993,Z1541,Z1541⟩,⟨Z2409,Z7065,Z2409,Z2409⟩,Z3225⟩,⟨⟨(R u85 Z1079 85),(R (R Z4809 u8 8) u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1759,(R Z6310 u80 80),Z1759,Z1759⟩,⟨(R u116 Z2674 116),(R Z7335 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3615⟩⟩,⟨⟨⟨Z336,(R Z4108 u56 56),Z336,Z336⟩,⟨Z1253,Z5155,Z1253,Z1253⟩,⟨(R u108 Z2145 108),(R Z6599 u128 128),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2854,(R Z7651 u128 128),Z2854,Z2854⟩⟩,⟨⟨Z634,Z4404,Z634,Z634⟩,⟨Z1470,(R Z5689 u56 56),Z1470,Z1470⟩,⟨(R u101 Z2307 101),(R (R Z6792 u80 80) u128 128),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z7782,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨(R (R Z798 u8 8) u144 144),Z4664,(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨(R u27 Z1565 27),(R Z6026 u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2438,Z7113,Z2438,Z2438⟩,Z3276⟩,⟨⟨(R u6 Z1115 6),(R Z4860 u8 8),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1817,(R Z6332 u80 80),Z1817,Z1817⟩,⟨(R u116 Z2691 116),(R Z7371 u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3724⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37704 ok37704)
