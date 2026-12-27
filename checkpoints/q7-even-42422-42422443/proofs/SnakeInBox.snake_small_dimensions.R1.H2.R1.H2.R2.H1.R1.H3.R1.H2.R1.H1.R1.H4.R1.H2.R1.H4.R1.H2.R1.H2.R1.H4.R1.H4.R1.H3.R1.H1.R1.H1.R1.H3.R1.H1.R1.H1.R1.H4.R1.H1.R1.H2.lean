import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s38148 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 1071953475719954480) (lf 57349)) (node (lf 1368103) (lf 878300895061114926) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 135802974158899) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 6493893502061884063756) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 6198790635083801870468) (lf 3293509) (lf 1071965570347958342) (lf 6198790635083801870468)) (node (lf 11879702695) (lf 1117015865977405536) (lf 11879702695) (lf 11879702695)) (node (lf 51132995510293) (lf 98416626008090) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303419363561) (lf 8781641047976964751372) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (node (lf 1515699) (lf 6346436649659320827928) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344076) (lf 135805256138832) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 13872496543863466164280) (lf 129751902421006) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 121506572230797) (lf 1144021517937393688) (lf 121506572230797) (lf 121506572230797)) (node (lf 12148121757) (lf 131954818482216) (lf 12148121757) (lf 12148121757)) (node (lf 64328745918533) (lf 8707529810309797806088) (lf 64328745918533) (lf 64328745918533)) (node (lf 140203773386943) (lf 8191345242015231868948) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597575) (lf 3408153) (lf 129754184122416) (lf 1597575)) (node (lf 7046897705) (lf 1116999922052169780) (lf 7046897705) (lf 7046897705)) (node (lf 1925325) (lf 792710503654096908) (lf 1925325) (lf 1925325)) (node (lf 2056427) (lf 8559955859918876213260) (lf 2056427) (lf 2056427))) (node (node (lf 918828891648401540) (lf 3342673) (lf 8781695123058330501190) (lf 918828891648401540)) (node (lf 35737416622125) (lf 1144050657881211000) (lf 35737416622125) (lf 35737416622125)) (node (lf 12618104422856248672278) (lf 11811577904) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023669) (lf 8707529813608332689422) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 3359103) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 6420223628153316507676) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664121374) (lf 15973376110) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 8255266875) (lf 693635711039127572) (lf 8255266875) (lf 8255266875))) (node (node (lf 34636696870927) (lf 1135014318951071772) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 1008916279237279788) (lf 4228341791) (lf 4228341791)) (node (lf 57731273252903) (lf 96766150443016) (lf 57731273252903) (lf 57731273252903)) (node (lf 70926620958785) (lf 96767358402586) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9463472261) (lf 3522857) (lf 1071965570347876420) (lf 9463472261)) (node (lf 12550791341) (lf 1026927930309902400) (lf 12550791341) (lf 12550791341)) (node (lf 5436465167) (lf 1112511163147206668) (lf 5436465167) (lf 5436465167)) (node (lf 9298240007368016167084) (lf 8781442889593360089100) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 97316511015053) (lf 3162463) (lf 1071978764487606352) (lf 97316511015053)) (node (lf 97318390276241) (lf 837764098355052588) (lf 97318390276241) (lf 97318390276241)) (node (lf 8255168603) (lf 1466436) (lf 8255168603) (lf 8255168603)) (node (lf 8121131109) (lf 96766553096206) (lf 8121131109) (lf 8121131109))) (node (node (lf 101165338624136) (lf 107214061830190) (lf 101165338624136) (lf 101165338624136)) (node (lf 16711688377) (lf 9150422815860589019164) (lf 16711688377) (lf 16711688377)) (node (lf 9371950412022486253726) (lf 6493884492663606050824) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 14020102025499227619420) (lf 8560081965106489327636) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 4362330141) (lf 1144021518340046878) (lf 4362330141) (lf 4362330141)) (node (lf 8657575993) (lf 9150422829054728552500) (lf 8657575993) (lf 8657575993)) (node (lf 9076870067985174806694) (lf 108860778528776) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141304224751841) (lf 8560181047596826542106) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13355901063) (lf 3473719) (lf 1044956066809086020) (lf 13355901063)) (node (lf 15906250925) (lf 1026937276360065108) (lf 15906250925) (lf 15906250925)) (node (lf 184724396580942) (lf 98416223354900) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203907735783) (lf 9395896332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10403111059) (lf 3391851) (lf 130857722298476) (lf 10403111059)) (node (lf 417827) (lf 1026937272937513044) (lf 417827) (lf 417827)) (node (lf 53332555767837) (lf 108863664291910) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547829) (lf 108861181181966) (lf 16443547829) (lf 16443547829))) (node (node (lf 981886983952621714) (lf 878287699444989976) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12953542837) (lf 9298167906335885885470) (lf 12953542837) (lf 12953542837)) (node (lf 17181712604) (lf 78074452492296) (lf 17181712604) (lf 17181712604)) (node (lf 139104664527069) (lf 8560181044298291658772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1859747) (lf 878297596391964716) (lf 1859747) (lf 1859747)) (node (lf 1728707) (lf 1026943873765376096) (lf 1728707) (lf 1728707)) (node (lf 136904835915977) (lf 127552476479496) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195139) (lf 8707854079378573721626) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155655) (lf 3244303) (lf 8560181059691454447664) (lf 155655)) (node (lf 11745435815) (lf 1035935128356700206) (lf 11745435815) (lf 11745435815)) (node (lf 127556839325832) (lf 792708304630841352) (lf 127556839325832) (lf 127556839325832)) (node (lf 8255283307) (lf 78074720927756) (lf 8255283307) (lf 8255283307))) (node (node (lf 106507) (lf 3227975) (lf 127556637229126) (lf 106507)) (node (lf 97318524477583) (lf 131956697751652) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308438262509879316) (lf 84667764465690) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507057856689) (lf 8781650055176219508748) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023609) (lf 9150395792063801491480) (lf 2023609) (lf 2023609)) (node (lf 9298154428528259072156) (lf 135805658841168) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1153058410315284712) (lf 8560280120191559106574) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14832345237) (lf 878297595318222876) (lf 14832345237) (lf 14832345237)) (node (lf 864793395117523100) (lf 8265096200508301541416) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 107598678076773038304280644) (lf 693629113969360904) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 9445881518900173848766) (lf 9445723839029763080212) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 873787397950718084) (lf 3195163) (lf 8560280138883256778800) (lf 873787397950718084)) (node (lf 97318121824393) (lf 109964250529850) (lf 97318121824393) (lf 97318121824393)) (node (lf 1794243) (lf 76973800456204) (lf 1794243) (lf 1794243)) (node (lf 1639378441399517284) (lf 693631313797922828) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 9961593097067773902854) (lf 3359063) (lf 14898937936) (lf 9961593097067773902854)) (node (lf 1369121227842879528) (lf 131951597060120) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 122609976533143) (lf 999895880608145456) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 693632412504244238) (lf 2007219) (lf 2007219))) (node (node (lf 1253401) (lf 3506559) (lf 1253401) (lf 1253401)) (node (lf 4362543145) (lf 8264898035527627112476) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862871) (lf 999920069864292403) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980598971) (lf 8117261028144852451348) (lf 16980598971) (lf 16980598971))) (node (node (lf 87421577519247) (lf 878300893987373086) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 1144024268058640428) (lf 8523341855) (lf 8523341855)) (node (lf 108203214755541699262988326) (lf 8707655911099364409352) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 14167680481138641207360) (lf 8781442897289941483546) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1006706695) (lf 3178801) (lf 122052099571780) (lf 1006706695)) (node (lf 102266259734690) (lf 1135014321366990912) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449862223) (lf 1071955127001006092) (lf 7449862223) (lf 7449862223)) (node (lf 9298240007367613317292) (lf 990868890010025996) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 792713258540826760) (lf 3514795) (lf 122060555403356) (lf 792713258540826760)) (node (lf 132503030833297) (lf 131953073455150) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853203) (lf 120958292295748) (lf 14832853203) (lf 14832853203)) (node (lf 8389566549) (lf 8707655914397899292686) (lf 8389566549) (lf 8389566549))) (node (node (lf 85232590831888008332066826) (lf 13423370384) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9150449853405299277976) (lf 1080987066340999196) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510338141) (lf 76974940848136) (lf 6510338141) (lf 6510338141)) (node (lf 141304224768237) (lf 81369229721620) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6510092319) (lf 878304193193394216) (lf 6510092319) (lf 6510092319)) (node (lf 141300197744817) (lf 8486511182484352008250) (lf 141300197744817) (lf 141300197744817)) (node (lf 66527500754985) (lf 8707754990291166740488) (lf 66527500754985) (lf 66527500754985)) (node (lf 141304224555201) (lf 999883785980477466) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1188963496369373188) (lf 3391803) (lf 1044957166320730180) (lf 1188963496369373188)) (node (lf 11879686285) (lf 1135023667417153620) (lf 11879686285) (lf 11879686285)) (node (lf 5704933395) (lf 135799618797588) (lf 5704933395) (lf 5704933395)) (node (lf 140203773485231) (lf 1062926485121794060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46730922074131) (lf 3244397) (lf 8781650099156684619868) (lf 46730922074131)) (node (lf 1466531) (lf 1144037460319125600) (lf 1466531) (lf 1466531)) (node (lf 12839366271999406669852) (lf 999907975236206643) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1040503) (lf 8781541969884674048014) (lf 1040503) (lf 1040503))) (node (node (lf 6241361947) (lf 878297595049787416) (lf 6241361947) (lf 6241361947)) (node (lf 12550840493) (lf 900818892795314216) (lf 12550840493) (lf 12550840493)) (node (lf 106993846205060452603936802) (lf 8707502788712033533960) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 9445872513900345131228) (lf 9932767252) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6778429475) (lf 109964250415148) (lf 6778429475) (lf 6778429475)) (node (lf 11953940565910645915652) (lf 1117018065336205412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789388457) (lf 8560280116893024223240) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326211) (lf 8707863086577828479002) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548883) (lf 3358995) (lf 990888681219424304) (lf 548883)) (node (lf 15503581351) (lf 878304193998700596) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 74772159815688) (lf 876623) (lf 876623)) (node (lf 16040960235) (lf 8707502790911056789516) (lf 16040960235) (lf 16040960235))) (node (node (lf 1206980094170578948) (lf 3195211) (lf 8191345269503022563398) (lf 1206980094170578948)) (node (lf 12819226767) (lf 131956831969382) (lf 12819226767) (lf 12819226767)) (node (lf 134155184283858) (lf 1044919782925033498) (lf 134155184283858) (lf 134155184283858)) (node (lf 1085498367919587504) (lf 8781713105571002810380) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1677910035) (lf 3187075) (lf 1677910035) (lf 1677910035)) (node (lf 1564839) (lf 8412553050711841521688) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 14765416540) (lf 69825498701911) (lf 69825498701911)) (node (lf 1153058410315186360) (lf 8560289127390813863950) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2080595983) (lf 109964250284060) (lf 2080595983) (lf 2080595983)) (node (lf 1135009372759752860) (lf 9298167911833444024360) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 129757943210210) (lf 8117261021547782684680) (lf 129757943210210) (lf 129757943210210)) (node (lf 70927023841377) (lf 8707908119275567382548) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 73733) (lf 3178785) (lf 8781650074967428808752) (lf 73733)) (node (lf 128105521225897) (lf 1035935129162006586) (lf 128105521225897) (lf 128105521225897)) (node (lf 15906611405) (lf 1112497969007476748) (lf 15906611405) (lf 15906611405)) (node (lf 1639378441399468076) (lf 9445426597056309575692) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 96217938927759) (lf 3490135) (lf 17180917840) (lf 96217938927759)) (node (lf 97318524526737) (lf 131951999713310) (lf 97318524526737) (lf 97318524526737)) (node (lf 1108007568553853078) (lf 1071955129416925232) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056419) (lf 8117261024846317568014) (lf 2056419) (lf 2056419))) (node (node (lf 31337759285257) (lf 13423370251) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639529) (lf 6862972507520915324956) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612375) (lf 1112518865097424988) (lf 140202699612375) (lf 140202699612375)) (node (lf 9372081034554964132026) (lf 8781343814799604269076) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122606218043535) (lf 954870333990141982) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114341567) (lf 1080989266438029356) (lf 17114341567) (lf 17114341567)) (node (lf 131407277777063) (lf 9127362568) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304359002305) (lf 990876586591420442) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 140746078945348) (lf 4764852231)) (node (lf 128655344124066) (lf 123158725681248) (lf 128655344124066) (lf 128655344124066)) (node (lf 16040714439) (lf 98415820800014) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324271) (lf 891789697402585100) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1204243) (lf 3359079) (lf 140752253354076) (lf 1204243)) (node (lf 132504104607889) (lf 1026926277821235264) (lf 132504104607889) (lf 132504104607889)) (node (lf 16846151899) (lf 135804584968260) (lf 16846151899) (lf 16846151899)) (node (lf 16980582645) (lf 9530015758) (lf 16980582645) (lf 16980582645))) (node (node (lf 102815008792731) (lf 125357412974692) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751532957909018) (lf 8264916051025648255006) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 70925010313297) (lf 8707493781512778776584) (lf 70925010313297) (lf 70925010313297)) (node (lf 16980599021) (lf 1044916484390289428) (lf 16980599021) (lf 16980599021))) (node (node (lf 6510092313) (lf 963877533915988008) (lf 6510092313) (lf 6510092313)) (node (lf 141300197695665) (lf 9150620990736868098106) (lf 141300197695665) (lf 141300197695665)) (node (lf 1621361843598295080) (lf 990866690986868744) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 141303419248833) (lf 1153006175592775706) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1188972293469052932) (lf 3350935) (lf 1071984262045827140) (lf 1188972293469052932)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 990890334245060628) (lf 14698586323) (lf 14698586323)) (node (lf 9372026984762366017710) (lf 122055186694156) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 46732801155093) (lf 3285391) (lf 9445795936206219739228) (lf 46732801155093)) (node (lf 11363716797751741530132) (lf 1135043455203901560) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 139103322218715) (lf 655411) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089207) (lf 999877188910710798) (lf 2089207) (lf 2089207))) (node (node (lf 1946329101) (lf 109964250251288) (lf 1946329101) (lf 1946329101)) (node (lf 16980074669) (lf 9150422822457658785832) (lf 16980074669) (lf 16980074669)) (node (lf 1876069) (lf 6493920521460625080328) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634747998) (lf 1062930883168305172) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6778331141) (lf 1026927928967725100) (lf 6778331141) (lf 6778331141)) (node (lf 12027736546106338197510) (lf 9150621006130030886998) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 136905372803273) (lf 8560289124092278980616) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178761) (lf 8781713113267584204826) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3227925) (lf 1071953475720052784) (lf 1335429)) (node (lf 3825606697) (lf 1008913530995081268) (lf 3825606697) (lf 3825606697)) (node (lf 12175328519692063621130) (lf 990866690986631176) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040943843) (lf 666609716033650700) (lf 16040943843) (lf 16040943843))) (node (node (lf 95118293082253) (lf 3211601) (lf 8560289158177139441734) (lf 95118293082253)) (node (lf 131404458745999) (lf 136355549569144) (lf 131404458745999) (lf 131404458745999)) (node (lf 134155184283796) (lf 1112497971423395888) (lf 134155184283796) (lf 134155184283796)) (node (lf 1007733) (lf 81373390077966) (lf 1007733) (lf 1007733))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 2023591) (lf 131954818351128) (lf 2023591) (lf 2023591)) (node (lf 69825364451359) (lf 15570231400) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615707) (lf 9445777878926756741134) (lf 8389615707) (lf 8389615707))) (node (node (lf 6375596055) (lf 1026927927893983260) (lf 6375596055) (lf 6375596055)) (node (lf 4362592303) (lf 900815594528817196) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 8781343808202534502408) (lf 1892455) (lf 1892455)) (node (lf 70927023611969) (lf 9445804903823055896596) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 990900775847247940) (lf 4630618117)) (node (lf 1044936280432255142) (lf 109964250579008) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1695823) (lf 12013633548) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 96766418878476) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 927837190414786694) (lf 3195229) (lf 1071977664975962192) (lf 927837190414786694)) (node (lf 132503030849705) (lf 1008898685172187176) (lf 132503030849705) (lf 132503030849705)) (node (lf 6241869907) (lf 135802974158916) (lf 6241869907) (lf 6241869907)) (node (lf 1728691) (lf 9445426598155821203470) (lf 1728691) (lf 1728691))) (node (node (lf 101715094446217) (lf 107212988088350) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416622745) (lf 900822190524940316) (lf 12416622745) (lf 12416622745)) (node (lf 140202699514015) (lf 1112518865902731368) (lf 140202699514015) (lf 140202699514015)) (node (lf 70926889492573) (lf 792714903646765076) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 999903581552459926) (lf 1035935127282958366) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 8486340039101441851438) (lf 17114325167) (lf 17114325167)) (node (lf 9076870068535266394310) (lf 1062924286098440200) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141304358904033) (lf 1071941381092048922) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 15838576708) (lf 13355786375)) (node (lf 59926672416781) (lf 136352865214584) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714383) (lf 16577052686) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538449985582) (lf 8560181039900245147660) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 5570256915) (lf 3539303) (lf 140752387571806) (lf 5570256915)) (node (lf 8855301943827363070096) (lf 125357748519012) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 9224371956933029675162) (lf 135805524607044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980549861) (lf 1062927584633323534) (lf 16980549861) (lf 16980549861))) (node (node (lf 837756402579759250) (lf 16107724944) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2056379) (lf 8486340030305348829214) (lf 2056379) (lf 2056379)) (node (lf 141302345490653) (lf 6493893499862860808200) (lf 141302345490653) (lf 141302345490653)) (node (lf 17249050869) (lf 891794095449096212) (lf 17249050869) (lf 17249050869))) (node (node (lf 1297089473536032792) (lf 131954482937896) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 581699) (lf 1117024661869101120) (lf 581699) (lf 581699)) (node (lf 128108608659625) (lf 1071931485487497224) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482770506746634698944) (lf 129752707727386) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 92919001391241) (lf 3178821) (lf 13288210502) (lf 92919001391241)) (node (lf 61026049777679) (lf 1035951072684589152) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 1153057304226037780) (lf 1744981) (lf 1744981)) (node (lf 9372022478413690945710) (lf 140746884644876) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 83418980840614172431630340) (lf 3391859) (lf 9445795942803289505896) (lf 83418980840614172431630340)) (node (lf 516153) (lf 6862891440528599253016) (lf 516153) (lf 516153)) (node (lf 139103322218701) (lf 120952453726259) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926621024313) (lf 1152999578523009038) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 86322065875085) (lf 1035935126880305176) (lf 86322065875085) (lf 86322065875085)) (node (lf 16980123829) (lf 9371810772940340330536) (lf 16980123829) (lf 16980123829)) (node (lf 64328745951333) (lf 81372987424776) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358985951) (lf 122055723565076) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10773348923201055637508) (lf 131954482970668) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 7896134315035445444742) (lf 1144046261780856928) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063144) (lf 8707908112678497615880) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178765) (lf 990888681219326000) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 108863462883376) (lf 155653)) (node (lf 3154452519) (lf 878307492130979886) (lf 3154452519) (lf 3154452519)) (node (lf 15570903238) (lf 135804450734131) (lf 15570903238) (lf 15570903238)) (node (lf 1925227) (lf 639588117464072204) (lf 1925227) (lf 1925227))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 1153030364848586822) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 1135030264486920288) (lf 12819243183) (lf 12819243183)) (node (lf 64327672045589) (lf 84670381850650) (lf 64327672045589) (lf 64327672045589)) (node (lf 132507192074417) (lf 9445723834631716569100) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6641530511650192507012) (lf 3375481) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564857) (lf 6862945483724127797272) (lf 1564857) (lf 1564857)) (node (lf 8265136760400524181660) (lf 129749620490291) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141303956283625) (lf 130851414065166) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14832345243) (lf 878288799225069596) (lf 14832345243) (lf 14832345243)) (node (lf 16980025517) (lf 1117002670025932840) (lf 16980025517) (lf 16980025517)) (node (lf 7852630117) (lf 8781316786604770230280) (lf 7852630117) (lf 7852630117)) (node (lf 9445881521099734106334) (lf 8560280123490093989908) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1335443) (lf 3490073) (lf 130853695766576) (lf 1335443)) (node (lf 7046766601) (lf 1135014320561684532) (lf 7046766601) (lf 7046766601)) (node (lf 1695939) (lf 792710508217499660) (lf 1695939) (lf 1695939)) (node (lf 1941613) (lf 8781316788803793485836) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453732493) (lf 3375445) (lf 8781713137456840015942) (lf 918828892453732493)) (node (lf 35737416622121) (lf 1144052856904466556) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104419007622332438) (lf 12013928496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 8781316789903305113614) (lf 2056437) (lf 2056437))) (node (node (lf 10671546503) (lf 3383707) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 6862945485923151052828) (lf 3825639465) (lf 3825639465)) (node (lf 105785658228184424395685918) (lf 15972884590) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 17114833147) (lf 7305604288900155785236) (lf 17114833147) (lf 17114833147))) (node (node (lf 52228882915343) (lf 1144021518205829148) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 1026930677746794540) (lf 8523341883) (lf 8523341883)) (node (lf 61029808365639) (lf 8117360100739585015816) (lf 61029808365639) (lf 61029808365639)) (node (lf 14167680482238421467232) (lf 8117360110635189665818) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 10000343173) (lf 3408175) (lf 1153030364848504900) (lf 10000343173)) (node (lf 15772016813) (lf 1035935129564659776) (lf 15772016813) (lf 15772016813)) (node (lf 6375989319) (lf 1062926485121556492) (lf 6375989319) (lf 6375989319)) (node (lf 8855504637150434525356) (lf 891789696731480076) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 97316511015049) (lf 3211615) (lf 1062977062656868432) (lf 97316511015049)) (node (lf 132503030833321) (lf 109962706681900) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 974916) (lf 6376087579) (lf 6376087579)) (node (lf 8121131093) (lf 8117360104038119899150) (lf 8121131093) (lf 8121131093))) (node (node (lf 1269787) (lf 107214464483380) (lf 1269787) (lf 1269787)) (node (lf 12416524441) (lf 9297996768450533867548) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 630578719186059272) (lf 1843297) (lf 1843297)) (node (lf 14020102025499227553884) (lf 8707655917696434176020) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6509813789) (lf 878296496611885096) (lf 6509813789) (lf 6509813789)) (node (lf 8657575985) (lf 1008916279774150708) (lf 8657575985) (lf 8657575985)) (node (lf 1908841) (lf 8117459179931387346952) (lf 1908841) (lf 1908841)) (node (lf 141304224751809) (lf 8707755000186771390490) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 1062970465587003460) (lf 13356032135)) (node (lf 1417357) (lf 1035944475614822484) (lf 1417357) (lf 1417357)) (node (lf 22549364817) (lf 135799618699284) (lf 22549364817) (lf 22549364817)) (node (lf 132507192058031) (lf 990868890010124300) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 3441003) (lf 140753327095916) (lf 14161207443)) (node (lf 417811) (lf 1026943870007279712) (lf 417811) (lf 417811)) (node (lf 68725987057693) (lf 990900775847247923) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 8117459183229922230286) (lf 16443416757) (lf 16443416757))) (node (node (lf 1286173) (lf 878288798956634136) (lf 1286173) (lf 1286173)) (node (lf 12953542829) (lf 9371954882630858309662) (lf 12953542829) (lf 12953542829)) (node (lf 6913040483) (lf 8117206978352254140424) (lf 6913040483) (lf 6913040483)) (node (lf 16980549869) (lf 8707754996888236507156) (lf 16980549869) (lf 16980549869))) (node (node (lf 3557105699) (lf 878300894926897196) (lf 3557105699) (lf 3557105699)) (node (lf 1859779) (lf 131956429357152) (lf 1859779) (lf 1859779)) (node (lf 128108608430249) (lf 129751499767816) (lf 128108608430249) (lf 128108608430249)) (node (lf 3227907) (lf 8781641055673546145818) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286727) (lf 3260687) (lf 8707755012281399296048) (lf 286727)) (node (lf 15503532199) (lf 131954482987054) (lf 15503532199) (lf 15503532199)) (node (lf 127556839325832) (lf 792708309194244104) (lf 127556839325832) (lf 127556839325832)) (node (lf 7449960547) (lf 8117206980551277395980) (lf 7449960547) (lf 7449960547))) (node (node (lf 122891) (lf 3293511) (lf 129755660517446) (lf 122891)) (node (lf 105015240155279) (lf 1117018065000661092) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544308434414017740820) (lf 10335182874) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141303419347121) (lf 8707908114877520871436) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 7822230220957683957892) (lf 3473785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564851) (lf 9371756720948718764056) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 140749501890640) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445854497302812360888) (lf 8707854072781503954958) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14832345229) (lf 878300893853155356) (lf 14832345229) (lf 14832345229)) (node (lf 1135012671697354924) (lf 9298113868637915480104) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 130307766132963) (lf 7305604282303086018568) (lf 130307766132963) (lf 130307766132963)) (node (lf 9408965512754617893054) (lf 8560289130689348747284) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1089541) (lf 3244315) (lf 8781641067768174051376) (lf 1089541)) (node (lf 128104984289447) (lf 954870335869190202) (lf 128104984289447) (lf 128104984289447)) (node (lf 1925315) (lf 135799081828364) (lf 1925315) (lf 1925315)) (node (lf 1639370194860933164) (lf 84671790792716) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 9961593105863866925062) (lf 3408215) (lf 15570108496) (lf 9961593105863866925062)) (node (lf 1369129474381430828) (lf 711654512695427100) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1108007568553951430) (lf 999895882286219312) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056439) (lf 7305604285601620901902) (lf 2056439) (lf 2056439))) (node (node (lf 1677910025) (lf 3539327) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 9150341751067296202780) (lf 4362543129) (lf 4362543129)) (node (lf 123710025162911) (lf 1044956066809086003) (lf 123710025162911) (lf 123710025162911)) (node (lf 17114816747) (lf 8191048004439824875540) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014032031887) (lf 878304192522305566) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575611) (lf 8412670155297269645356) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777123) (lf 8781442887394336833544) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304359002361) (lf 891797393312874522) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4764803079) (lf 3211569) (lf 127550328799300) (lf 4764803079)) (node (lf 128654538801314) (lf 1144021520621748288) (lf 128654538801314) (lf 128654538801314)) (node (lf 6375989263) (lf 1071933685114978316) (lf 6375989263) (lf 6375989263)) (node (lf 1957999) (lf 999876089398984716) (lf 1957999) (lf 1957999))) (node (node (lf 96766755192972) (lf 3162467) (lf 127558113624156) (lf 96766755192972)) (node (lf 106114751733905) (lf 1026919680751468596) (lf 106114751733905) (lf 106114751733905)) (node (lf 16846135515) (lf 120954265763908) (lf 16846135515) (lf 16846135515)) (node (lf 8389566517) (lf 8781442890692871716878) (lf 8389566517) (lf 8389566517))) (node (node (lf 85232590957989897477251082) (lf 116561319952468) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 9150611967044938924060) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 8117197971152999383048) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224768221) (lf 9932668948) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 4362313753) (lf 878307491728326696) (lf 4362313753) (lf 4362313753)) (node (lf 12953526449) (lf 1080987068354265146) (lf 12953526449) (lf 12953526449)) (node (lf 66527500738601) (lf 8781541966586139164680) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303956250849) (lf 1044919782925271066) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1188972292462395396) (lf 3440955) (lf 1062971565098647620) (lf 1188972292462395396)) (node (lf 15906250925) (lf 1144030866671910996) (lf 15906250925) (lf 15906250925)) (node (lf 6107619411) (lf 9932529684) (lf 6107619411) (lf 6107619411)) (node (lf 140203773452463) (lf 1071933684510752780) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801122323) (lf 3309933) (lf 9445732885811436437596) (lf 46732801122323)) (node (lf 1466515) (lf 131956697333860) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441861148) (lf 1112518863621029958) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974951) (lf 9445624756539425865742) (lf 974951) (lf 974951))) (node (node (lf 15944730714125) (lf 878300893584719896) (lf 15944730714125) (lf 15944730714125)) (node (lf 12550840477) (lf 8264952085320225423400) (lf 12550840477) (lf 12550840477)) (node (lf 15504023779) (lf 8781289765007005958152) (lf 15504023779) (lf 15504023779)) (node (lf 2089087) (lf 990873288056635412) (lf 2089087) (lf 2089087))) (node (node (lf 3557138473) (lf 954870334929666092) (lf 3557138473) (lf 3557138473)) (node (lf 1630279) (lf 1117019164847833190) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 8707854069482969071624) (lf 136904835899593) (lf 136904835899593)) (node (lf 3514795) (lf 8781650062872800903194) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391763) (lf 999895880608383024) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 878307492533633076) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 647179) (lf 98415418146824) (lf 647179) (lf 647179)) (node (lf 15906726115) (lf 8781289767206029213708) (lf 15906726115) (lf 15906726115))) (node (node (lf 1206988890263601156) (lf 3260747) (lf 8560280150977884684358) (lf 1206988890263601156)) (node (lf 16040583343) (lf 1117019164512288870) (lf 16040583343) (lf 16040583343)) (node (lf 120960574963860) (lf 1071941381091909658) (lf 120960574963860) (lf 120960574963860)) (node (lf 1153054011731837104) (lf 6493920524759159963662) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 2080579607) (lf 3219847) (lf 2080579607) (lf 2080579607)) (node (lf 1564823) (lf 9150422813661565763608) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 16577691740) (lf 53332690001951) (lf 53332690001951)) (node (lf 2056315) (lf 8707863079980758712334) (lf 2056315) (lf 2056315))) (node (node (lf 4228112411) (lf 954870333855924252) (lf 4228112411) (lf 4228112411)) (node (lf 1135012671294636188) (lf 1080989266169593896) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 134155989721314) (lf 8191047997842755108872) (lf 134155989721314) (lf 134155989721314)) (node (lf 70927023841345) (lf 8781695095570539806740) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630585349) (lf 3211553) (lf 8707908134668730171440) (lf 4630585349)) (node (lf 128104984289417) (lf 131954483085370) (lf 128104984289417) (lf 128104984289417)) (node (lf 14832738445) (lf 98415686582284) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091627) (lf 792710504794947596) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 113810124972175) (lf 3539287) (lf 999920069864292432) (lf 113810124972175)) (node (lf 132503030849709) (lf 774711504548495400) (lf 132503030849709) (lf 132503030849709)) (node (lf 9076798001593970114710) (lf 1112519961656279088) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 8559982882616152113166) (lf 2056403) (lf 2056403))) (node (node (lf 3825410057) (lf 123158389325835) (lf 3825410057) (lf 3825410057)) (node (lf 8120639513) (lf 6862999529118679597084) (lf 8120639513) (lf 8120639513)) (node (lf 122610245099679) (lf 1153057309057876060) (lf 122610245099679) (lf 122610245099679)) (node (lf 2072701) (lf 9445426601454356086804) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592719) (lf 963877533244899358) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 9298276000423524368428) (lf 12819325087) (lf 12819325087)) (node (lf 128108608413863) (lf 990866690986770440) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304358969585) (lf 999883785980379162) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 14764703812) (lf 4764917767)) (node (lf 1417261) (lf 125357748936804) (lf 1417261) (lf 1417261)) (node (lf 13893165199) (lf 135799216144398) (lf 13893165199) (lf 13893165199)) (node (lf 69826438291503) (lf 108861046964236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 3408231) (lf 127558247841886) (lf 1812111379)) (node (lf 8855301943827497320616) (lf 131954281414720) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967070875) (lf 127555362160708) (lf 14967070875) (lf 14967070875)) (node (lf 16712114405) (lf 990869989521653774) (lf 16712114405) (lf 16712114405))) (node (node (lf 120407194837147) (lf 126456924602470) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564859) (lf 1080958479172468766) (lf 1564859) (lf 1564859)) (node (lf 6510321745) (lf 8781280757807751200776) (lf 6510321745) (lf 6510321745)) (node (lf 16980599005) (lf 1062930883168206868) (lf 16980599005) (lf 16980599005))) (node (node (lf 1297089471254331416) (lf 1008913530189774888) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1153027620231119024) (lf 9298276008120105762874) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 132506789404901) (lf 999873890375827464) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770506747171700960) (lf 120956614574106) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 84122371432583) (lf 3440961) (lf 1153049056546455620) (lf 84122371432583)) (node (lf 26941189316623) (lf 1135024766928781398) (lf 26941189316623) (lf 26941189316623)) (node (lf 14698602707) (lf 1112516661242298388) (lf 14698602707) (lf 14698602707)) (node (lf 8855513644349823500462) (lf 127552744914956) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 3309935) (lf 9445804943405474496604) (lf 46732801187861)) (node (lf 12416622741) (lf 1144052853481914492) (lf 12416622741) (lf 12416622741)) (node (lf 123709890928845) (lf 1466448) (lf 123709890928845) (lf 123709890928845)) (node (lf 2023655) (lf 1044913185855504398) (lf 2023655) (lf 2023655))) (node (node (lf 6241361941) (lf 954870333587488792) (lf 6241361941) (lf 6241361941)) (node (lf 16980074653) (lf 900825489865179176) (lf 16980074653) (lf 16980074653)) (node (lf 59930162520133) (lf 666607516205088776) (lf 59930162520133) (lf 59930162520133)) (node (lf 115457138711704186634747966) (lf 1071938082557263892) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6778429485) (lf 1035935128222482476) (lf 6778429485) (lf 6778429485)) (node (lf 98531217821735768159698950) (lf 1080990369439334496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803241) (lf 8707863076682223829000) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211529) (lf 891809487940780080) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 120958090969136) (lf 1597573)) (node (lf 3288670217) (lf 1026927929504596020) (lf 3288670217) (lf 3288670217)) (node (lf 1695949) (lf 990890333439754248) (lf 1695949) (lf 1695949)) (node (lf 16846282987) (lf 81373255860236) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552868493) (lf 3244369) (lf 8707863110767084290118) (lf 112711552868493)) (node (lf 8781505959783715618958) (lf 138554572824700) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1761367) (lf 96762392371248) (lf 1761367) (lf 1761367)) (node (lf 1007699) (lf 8117234003248553295886) (lf 1007699) (lf 1007699))) (node (node (lf 10671562903) (lf 3441021) (lf 10671562903) (lf 10671562903)) (node (lf 2023575) (lf 1080987066072563736) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 15839158380) (lf 69825364418591) (lf 69825364418591)) (node (lf 8389615675) (lf 8781713106670514438158) (lf 8389615675) (lf 8389615675))) (node (node (lf 4228112399) (lf 1035935127148740636) (lf 4228112399) (lf 4228112399)) (node (lf 4362592287) (lf 9150449846254446313516) (lf 4362592287) (lf 4362592287)) (node (lf 57731273482311) (lf 9445426594857286320136) (lf 57731273482311) (lf 57731273482311)) (node (lf 70926889590881) (lf 792718201376342042) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 172037) (lf 3227941) (lf 999907975236206660) (lf 172037)) (node (lf 1044931881915957384) (lf 954870336271843392) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465223) (lf 9396215820) (lf 5436465223) (lf 5436465223)) (node (lf 132507057627309) (lf 8191147079233580695564) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 927837191354318991) (lf 3244381) (lf 1153042459476590672) (lf 927837191354318991)) (node (lf 106114751783057) (lf 1026913083681701928) (lf 106114751783057) (lf 106114751783057)) (node (lf 8255152219) (lf 12013142084) (lf 8255152219) (lf 8255152219)) (node (lf 9224480056518695862450) (lf 792711604306575374) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 828746454143238280) (lf 107213659177000) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622837) (lf 8264979100320919928860) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 1112519965414375528) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 68727329366109) (lf 96766955749396) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 999903581552459918) (lf 131954482855966) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325151) (lf 9150422825756193669166) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266394278) (lf 1071931485487398920) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304358904001) (lf 1153006175592677402) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 15972810820) (lf 10134610055)) (node (lf 7315234829) (lf 138551888470140) (lf 7315234829) (lf 7315234829)) (node (lf 184724396580942) (lf 990890333842407438) (lf 184724396580942) (lf 184724396580942)) (node (lf 13503584176538181550126) (lf 8707754992490189996044) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 82814444134824463330082835) (lf 3211625) (lf 129757942218856) (lf 82814444134824463330082835)) (node (lf 1466419) (lf 126457260146790) (lf 1466419) (lf 1466419)) (node (lf 1810525) (lf 130853897093188) (lf 1810525) (lf 1810525)) (node (lf 16980549845) (lf 1071934784022282254) (lf 16980549845) (lf 16980549845))) (node (node (lf 981871590655615122) (lf 136352529252472) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16845856923) (lf 9150422816960100646942) (lf 16845856923) (lf 16845856923)) (node (lf 15101313244) (lf 639585918440816648) (lf 15101313244) (lf 15101313244)) (node (lf 141304224653533) (lf 108861583835156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1335331) (lf 1116999921246863400) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 1144046259633373248) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 1152996279988125704) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482770504547611443392) (lf 130852219371546) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 110511187435657) (lf 3195205) (lf 990900775847329862) (lf 110511187435657)) (node (lf 11142112670088899641358) (lf 131956428505099) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 51132995625029) (lf 792718200235491354) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192107241) (lf 8191345237617185357836) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 83418980840616371454885892) (lf 3424627) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466967) (lf 7084252369413516525592) (lf 466967) (lf 466967)) (node (lf 139103322218653) (lf 120958292295760) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710259515496) (lf 120955809267726) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361557) (lf 131954482806808) (lf 10537361557) (lf 10537361557)) (node (lf 12953428125) (lf 1008916278968844328) (lf 12953428125) (lf 12953428125)) (node (lf 59930430971973) (lf 8117233999950018412552) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358887647) (lf 127553281785876) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10773348927599102148612) (lf 1116999921515298860) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 8486430125394151096454) (lf 9372063005305799114848) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855486620552901755048) (lf 9445777875628221857800) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3195149) (lf 999895880608284720) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 8117459201921619902512) (lf 286725)) (node (lf 6912548903) (lf 109964250431534) (lf 6912548903) (lf 6912548903)) (node (lf 13490503816) (lf 1112466082901360648) (lf 13490503816) (lf 13490503816)) (node (lf 7449976939) (lf 7305550241306580729868) (lf 7449976939) (lf 7449976939))) (node (node (lf 7379454313395251101828) (lf 3162439) (lf 120959567364166) (lf 7379454313395251101828)) (node (lf 11879702671) (lf 1144037463741677664) (lf 11879702671) (lf 11879702671)) (node (lf 64327135043605) (lf 135800021352474) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363505) (lf 8560289126291302236172) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7822122132367603810436) (lf 3408249) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515687) (lf 1080958478769815576) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344028) (lf 129750358917200) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141303956283577) (lf 140747018862606) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10537312397) (lf 878294296783290396) (lf 10537312397) (lf 10537312397)) (node (lf 16980025501) (lf 1135017068535447592) (lf 16980025501) (lf 16980025501)) (node (lf 7315693637) (lf 9445399573259522048008) (lf 7315693637) (lf 7315693637)) (node (lf 9445881521099734106302) (lf 8707854076080038838292) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1597587) (lf 3522841) (lf 140749300564016) (lf 1597587)) (node (lf 57727649128457) (lf 1144021519816441908) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794255) (lf 76970377764876) (lf 1794255) (lf 1794255)) (node (lf 68726792478821) (lf 9445399575458545303564) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 918828892453707908) (lf 3391829) (lf 9445795924111591833670) (lf 918828892453707908)) (node (lf 35737416605737) (lf 109961364504600) (lf 35737416605737) (lf 35737416605737)) (node (lf 122609976631495) (lf 16577331248) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007267) (lf 9445399576558056931342) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 3408255) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 900812294920142876) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862875) (lf 17181335680) (lf 140202833862875) (lf 140202833862875)) (node (lf 16980599019) (lf 693635711844433940) (lf 16980599019) (lf 16980599019))) (node (node (lf 52228882882575) (lf 878294296917508126) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228243487) (lf 1035937877001551916) (lf 4228243487) (lf 4228243487)) (node (lf 61029808136231) (lf 8191147077034557440008) (lf 61029808136231) (lf 61029808136231)) (node (lf 14167680482238421270592) (lf 8191147086930162090010) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 10000375941) (lf 3440943) (lf 655428) (lf 10000375941)) (node (lf 12550774947) (lf 131954483134528) (lf 12550774947) (lf 12550774947)) (node (lf 7449731143) (lf 1062947927746248716) (lf 7449731143) (lf 7449731143)) (node (lf 9298240007368015970476) (lf 76971183210508) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 97316510998665) (lf 3277151) (lf 1153049056546455632) (lf 97316510998665)) (node (lf 106114751766673) (lf 1026915282704957484) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961242) (lf 2023492) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121131061) (lf 8191147080333092323342) (lf 8121131061) (lf 8121131061))) (node (node (lf 32437673631771) (lf 107214867136570) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622825) (lf 8265006121918684200988) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 7305541231908302716936) (lf 53332690051153) (lf 53332690051153)) (node (lf 14020088513050675347548) (lf 8781442893991406600212) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 4362330137) (lf 878297596123529256) (lf 4362330137) (lf 4362330137)) (node (lf 11806492703664705568816) (lf 1035937877538422836) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 66527500755045) (lf 8191246156226359771144) (lf 66527500755045) (lf 66527500755045)) (node (lf 141304224686305) (lf 10335420442) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1122313) (lf 3522871) (lf 1071977664975962180) (lf 1122313)) (node (lf 1941677) (lf 131955624009812) (lf 1941677) (lf 1941677)) (node (lf 5839167571) (lf 81369229582356) (lf 5839167571) (lf 5839167571)) (node (lf 140203907735759) (lf 999876089399083020) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161240211) (lf 3178861) (lf 140753461313646) (lf 14161240211)) (node (lf 1482931) (lf 131956428898400) (lf 1482931) (lf 1482931)) (node (lf 68725718556701) (lf 990900781685899334) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298276040562678857908) (lf 8191246159524894654478) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1946378261) (lf 878294296514854936) (lf 1946378261) (lf 1946378261)) (node (lf 12953542813) (lf 8264916056523206393896) (lf 12953542813) (lf 12953542813)) (node (lf 7181475939) (lf 8190993954647226564616) (lf 7181475939) (lf 7181475939)) (node (lf 16980549853) (lf 8781541973183208931348) (lf 16980549853) (lf 16980549853))) (node (node (lf 6778331171) (lf 878307491996762156) (lf 6778331171) (lf 6778331171)) (node (lf 1459212463387459588) (lf 1144037464077221984) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803301) (lf 130851011411976) (lf 136905372803301) (lf 136905372803301)) (node (lf 3252619) (lf 9445723842328297963546) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548871) (lf 3293455) (lf 8781541988576371720240) (lf 548871)) (node (lf 11745419427) (lf 1116999921649516590) (lf 11745419427) (lf 11745419427)) (node (lf 15570903176) (lf 98415418048520) (lf 15570903176) (lf 15570903176)) (node (lf 8255299691) (lf 8190993956846249820172) (lf 8255299691) (lf 8255299691))) (node (node (lf 221195) (lf 3342663) (lf 130855172161606) (lf 221195)) (node (lf 131403519221903) (lf 1135032463510175844) (lf 131403519221903) (lf 131403519221903)) (node (lf 121510330785941) (lf 12013748250) (lf 121510330785941) (lf 121510330785941)) (node (lf 141303419314353) (lf 8781695091172493295628) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7822230220957885309060) (lf 3506553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1466535) (lf 7822257240352062128152) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 140754065293392) (lf 1826911) (lf 1826911)) (node (lf 1153058410315284664) (lf 8781641049076476379150) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990878240020267148) (lf 878304192388087836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1135012671697354908) (lf 8412724196293774934056) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 134706081112293) (lf 693629114774667272) (lf 134706081112293) (lf 134706081112293)) (node (lf 2105473) (lf 8707863083279293595668) (lf 2105473) (lf 2105473)))) (node (node (node (lf 872488965) (lf 3277083) (lf 8560289146082511536176) (lf 872488965)) (node (lf 128104447402121) (lf 1008913531397734458) (lf 128104447402121) (lf 128104447402121)) (node (lf 1925339) (lf 891789696731340812) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517228) (lf 8191048000041778364428) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 9961593105864873598986) (lf 3424599) (lf 15838576720) (lf 9961593105864873598986)) (node (lf 1369129474381430824) (lf 1008893187614048286) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1108007568553951382) (lf 1112511165563125808) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023651) (lf 693632413309550606) (lf 2023651) (lf 2023651))) (node (node (lf 1677893641) (lf 3309953) (lf 1677893641) (lf 1677893641)) (node (lf 8120705081) (lf 9297915703657241051164) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862863) (lf 1062970470351863900) (lf 140202833862863) (lf 140202833862863)) (node (lf 17114816731) (lf 8559982885914686996500) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606218076303) (lf 878307491057238046) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575599) (lf 8412724198492798189612) (lf 12953575599) (lf 12953575599)) (node (lf 128108608643271) (lf 891787497708224520) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304359002353) (lf 84667764604954) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1543626759) (lf 3309873) (lf 129749620490308) (lf 1543626759)) (node (lf 128655344124076) (lf 116561655914580) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449731087) (lf 1112519959240359948) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324327) (lf 1044912086343778316) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 96766755192968) (lf 3391845) (lf 129757136912476) (lf 96766755192968)) (node (lf 132504104607913) (lf 131953878761530) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853147) (lf 135804450734148) (lf 14832853147) (lf 14832853147)) (node (lf 7852564565) (lf 891790796243107854) (lf 7852564565) (lf 7852564565))) (node (node (lf 85232590957988797898440714) (lf 117660831580246) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1414164371814629402) (lf 9298275991627431346204) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338129) (lf 8190984947447971807240) (lf 6510338129) (lf 6510338129)) (node (lf 17249050875) (lf 990873288056537108) (lf 17249050875) (lf 17249050875))) (node (node (lf 6509797401) (lf 109964250382376) (lf 6509797401) (lf 6509797401)) (node (lf 17248559289) (lf 9150593969139103825978) (lf 17248559289) (lf 17248559289)) (node (lf 1621361843598311524) (lf 9445624753240890982408) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 141303956250817) (lf 1062934181703188506) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 9740061028098481635332) (lf 3473723) (lf 1071978764487606340) (lf 9740061028098481635332)) (node (lf 130304007577741) (lf 1008923977362178134) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 12013699092) (lf 6107586579) (lf 6107586579)) (node (lf 140203773255855) (lf 1152998479011381260) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 29139004497941) (lf 3342701) (lf 8707908158857985982556) (lf 29139004497941)) (node (lf 1482805) (lf 136355549151352) (lf 1482805) (lf 1482805)) (node (lf 12839492372788973043740) (lf 1112519963132674118) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974935) (lf 9530114062) (lf 974935) (lf 974935))) (node (node (lf 51129237069845) (lf 878304192119652376) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980074677) (lf 8264979106917989695528) (lf 16980074677) (lf 16980074677)) (node (lf 15504007331) (lf 9445372551661757775880) (lf 15504007331) (lf 15504007331)) (node (lf 70927023726687) (lf 999880487445594132) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6778363945) (lf 963877534184423468) (lf 6778363945) (lf 6778363945)) (node (lf 12027736550504854511682) (lf 1080987070099095636) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899561) (lf 8781641045777941495816) (lf 136904835899561) (lf 136904835899561)) (node (lf 3547567) (lf 8707908122574102265882) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3522835) (lf 1044931877553176624) (lf 1106053)) (node (lf 1384489) (lf 109964250480692) (lf 1384489) (lf 1384489)) (node (lf 745539) (lf 135798813491208) (lf 745539) (lf 745539)) (node (lf 16846266603) (lf 9445372553860781031436) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206988891270258698) (lf 3342667) (lf 8781641079862801956934) (lf 1206988891270258698)) (node (lf 16040452239) (lf 1135033563021803622) (lf 16040452239) (lf 16040452239)) (node (lf 134154714497172) (lf 135801497747504) (lf 134154714497172) (lf 134154714497172)) (node (lf 1153054011731804336) (lf 666610814739972110) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 5838675991) (lf 3375485) (lf 5838675991) (lf 5838675991)) (node (lf 2023615) (lf 9297996766251510611992) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 16577708126) (lf 69825498701855) (lf 69825498701855)) (node (lf 8523849851) (lf 8781650056275731136526) (lf 8523849851) (lf 8523849851))) (node (node (lf 6375596059) (lf 963877533110681628) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 9298275998224501112872) (lf 1564735) (lf 1564735)) (node (lf 134156258156770) (lf 8559982879317617229832) (lf 134156258156770) (lf 134156258156770)) (node (lf 70927023808609) (lf 8781713109969049321492) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 1409392645) (lf 3277089) (lf 108857020432452) (lf 1409392645)) (node (lf 128105521160329) (lf 1116999922454822970) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906480269) (lf 135799081926668) (lf 15906480269) (lf 15906480269)) (node (lf 139104396091621) (lf 7305703363693911605260) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 783713206245908614) (lf 3490139) (lf 1044956066809086032) (lf 783713206245908614)) (node (lf 106114751783081) (lf 810740301567524904) (lf 106114751783081) (lf 106114751783081)) (node (lf 1794139) (lf 1153018270220443696) (lf 1794139) (lf 1794139)) (node (lf 1859795) (lf 8707556835206096961550) (lf 1859795) (lf 1859795))) (node (node (lf 10330428896601853558792) (lf 107212585435160) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953526453) (lf 1080962877084827676) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 1062971569863491678) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889607277) (lf 792714902841458708) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 855771350710796430) (lf 1008913529518686238) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325179) (lf 9372062976718496792620) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 999873890375729160) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304358969569) (lf 1044919782925172762) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 14898937924) (lf 9597689991)) (node (lf 3288702989) (lf 126457260564582) (lf 3288702989) (lf 3288702989)) (node (lf 16040845519) (lf 9529876494) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538450182222) (lf 8117459182130410602508) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5570207763) (lf 3457383) (lf 129757271130206) (lf 5570207763)) (node (lf 8855234388183685070992) (lf 1135012668878323776) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698569883) (lf 135805256138820) (lf 14698569883) (lf 14698569883)) (node (lf 16712114389) (lf 999877188910612494) (lf 16712114389) (lf 16712114389))) (node (node (lf 102815008776339) (lf 16107307019) (lf 102815008776339) (lf 102815008776339)) (node (lf 16845889723) (lf 6862999530218191224862) (lf 16845889723) (lf 16845889723)) (node (lf 8657838173) (lf 5460875831733246869512) (lf 8657838173) (lf 8657838173)) (node (lf 141304224719085) (lf 1071938082557165588) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1297089473536049180) (lf 1026927928699289640) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1597507) (lf 1008916280579457088) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 1044909887320621064) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770506747171700928) (lf 122056126218266) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 92918464454789) (lf 3522881) (lf 1071986461069115460) (lf 92918464454789)) (node (lf 61027123601455) (lf 1144031966183538774) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430134419) (lf 1112518860265586708) (lf 14430134419) (lf 14430134419)) (node (lf 9372026984762365821102) (lf 129751768203276) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 83417800140907063963435012) (lf 3482023) (lf 8707908159957497610334) (lf 83417800140907063963435012)) (node (lf 16443154581) (lf 5829873772398985314328) (lf 16443154581) (lf 16443154581)) (node (lf 139103322218709) (lf 974928) (lf 139103322218709) (lf 139103322218709)) (node (lf 2023639) (lf 1062927584633421838) (lf 2023639) (lf 2023639))) (node (node (lf 6241361933) (lf 1008913529116033048) (lf 6241361933) (lf 6241361933)) (node (lf 12953493677) (lf 8265006128515753967656) (lf 12953493677) (lf 12953493677)) (node (lf 7315693667) (lf 7305577260705321746440) (lf 7315693667) (lf 7315693667)) (node (lf 115457138711704186634616894) (lf 1153002877057892372) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10773132750418941853700) (lf 131952938418187) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 127008023060679) (lf 1117024664016584800) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789159081) (lf 8781650052977196253192) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227913) (lf 96762392510512) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 122057602613296) (lf 1204359)) (node (lf 7046832169) (lf 1035935128759353396) (lf 7046832169) (lf 7046832169)) (node (lf 1679555) (lf 1112510063367127048) (lf 1679555) (lf 1679555)) (node (lf 1958123) (lf 8117234002149041668108) (lf 1958123) (lf 1958123))) (node (node (lf 774704907479523460) (lf 3260753) (lf 8781650087062056714310) (lf 774704907479523460)) (node (lf 1450033) (lf 139654084452478) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 96765009854512) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 8191020979543525720078) (lf 811091) (lf 811091))) (node (node (lf 14429659287) (lf 3473789) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361316282518) (lf 6862900449926877265948) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664186958) (lf 16577822828) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 8523833435) (lf 9445795893325266255886) (lf 8523833435) (lf 8523833435))) (node (node (lf 6375596047) (lf 131954482839580) (lf 6375596047) (lf 6375596047)) (node (lf 8523358271) (lf 9298023798844391161900) (lf 8523358271) (lf 8523358271)) (node (lf 57731273482279) (lf 792708305771692040) (lf 57731273482279) (lf 57731273482279)) (node (lf 70926889590849) (lf 7305703371390492999706) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 1044943972181000260) (lf 4630683653)) (node (lf 8560118009301034123400) (lf 963877535526600768) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 6376005711) (lf 16577036300) (lf 6376005711) (lf 6376005711)) (node (lf 139104127590573) (lf 8560081960708442816524) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 927837191354310790) (lf 3277149) (lf 1044957166320730192) (lf 927837191354310790)) (node (lf 132504104607919) (lf 131952670801960) (lf 132504104607919) (lf 132504104607919)) (node (lf 6241869851) (lf 16576544836) (lf 6241869851) (lf 6241869851)) (node (lf 2007157) (lf 7305703364793423233038) (lf 2007157) (lf 2007157))) (node (node (lf 84122707067016) (lf 94567664214060) (lf 84122707067016) (lf 84122707067016)) (node (lf 12953526441) (lf 8412553052910864777244) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 5239505895649074839560) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 114852675792889672658419804) (lf 8117360107336654782484) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 999903581552427150) (lf 1116999920575774750) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1581121) (lf 1080987067548958766) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 1152996279988027400) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304358772929) (lf 891797393983979546) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 17180917828) (lf 11208351879)) (node (lf 1450157) (lf 139651400097918) (lf 1450157) (lf 1450157)) (node (lf 184724396580942) (lf 1112510063769780238) (lf 184724396580942) (lf 184724396580942)) (node (lf 132507192090855) (lf 8781541968785162420236) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10134659219) (lf 3228009) (lf 130857453863016) (lf 10134659219)) (node (lf 434227) (lf 16107765904) (lf 434227) (lf 434227)) (node (lf 68725718605909) (lf 135805658841156) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549813) (lf 1152999578522910734) (lf 16980549813) (lf 16980549813))) (node (node (lf 981886983952629915) (lf 138551552508028) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12819325083) (lf 1080987066475216926) (lf 12819325083) (lf 12819325083)) (node (lf 140752589668572) (lf 7305550239107557474312) (lf 140752589668572) (lf 140752589668572)) (node (lf 17249050861) (lf 8117459186528457113620) (lf 17249050861) (lf 17249050861))) (node (node (lf 811043) (lf 1135014319756378152) (lf 811043) (lf 811043)) (node (lf 811075) (lf 1008922878186094676) (lf 811075) (lf 811075)) (node (lf 132506789404873) (lf 120955406614536) (lf 132506789404873) (lf 132506789404873)) (node (lf 9482761497348356702400) (lf 8191345245313766752282) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 110512261177481) (lf 3227973) (lf 999907975236288582) (lf 110512261177481)) (node (lf 11142328850567662002214) (lf 131956428505155) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 51132995624981) (lf 792718204798894106) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419363565) (lf 8560280119092047478796) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117108525703317) (lf 3506547) (lf 117108525703317) (lf 117108525703317)) (node (lf 516119) (lf 8264843990133075312664) (lf 516119) (lf 516119)) (node (lf 139103053717709) (lf 135804450734160) (lf 139103053717709) (lf 139103053717709)) (node (lf 113643749955258445950943288) (lf 122055320911886) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506572230805) (lf 1116999920173121560) (lf 121506572230805) (lf 121506572230805)) (node (lf 16980123821) (lf 1026930677478359080) (lf 16980123821) (lf 16980123821)) (node (lf 7315726437) (lf 8191020976244990836744) (lf 7315726437) (lf 7315726437)) (node (lf 141304358756543) (lf 129752305074196) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10773348927599370584068) (lf 1135014320024813612) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 8486466154191170060422) (lf 1144050660901109880) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 8781713103371979554824) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3244301) (lf 1044931877553078320) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 90119) (lf 3211535) (lf 8191246178216592326704) (lf 90119)) (node (lf 6912598055) (lf 1026927929101942830) (lf 6912598055) (lf 6912598055)) (node (lf 127556839325832) (lf 806225706286743560) (lf 127556839325832) (lf 127556839325832)) (node (lf 7315742819) (lf 639588118269378572) (lf 7315742819) (lf 7315742819))) (node (node (lf 7379454317793297612932) (lf 3211591) (lf 122059079008326) (lf 7379454317793297612932)) (node (lf 16040468655) (lf 1035953271707844708) (lf 16040468655) (lf 16040468655)) (node (lf 12544308438262509879364) (lf 891797393312735258) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 141303419347177) (lf 8707863078881247084556) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822230220957885309074) (lf 3424633) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1515671) (lf 6862999526919656341528) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811278492) (lf 135805524607056) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141303956185273) (lf 8191345238716696985614) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 121506572181645) (lf 878296495806578716) (lf 121506572181645) (lf 121506572181645)) (node (lf 16979959965) (lf 1144024267790204968) (lf 16979959965) (lf 16979959965)) (node (lf 7852564549) (lf 6493947543058389352456) (lf 7852564549) (lf 7852564549)) (node (lf 9445881521099733975230) (lf 8781641052375011262484) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1597603) (lf 3162395) (lf 8191345257408394657840) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 878307492936286266) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925327) (lf 98415686483980) (lf 1925327) (lf 1925327)) (node (lf 68726792429613) (lf 693631312992616460) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1171471) (lf 3490133) (lf 14764703824) (lf 1171471)) (node (lf 11215908654132681343016) (lf 1026904287588679704) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 122609976631447) (lf 990888681219186736) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007251) (lf 6493947546356924235790) (lf 2007251) (lf 2007251))) (node (node (lf 7895918115861830975622) (lf 3441023) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 7822176177757792567324) (lf 8120639541) (lf 8120639541)) (node (lf 123710025195679) (lf 17181892736) (lf 123710025195679) (lf 123710025195679)) (node (lf 16980599003) (lf 84672327663636) (lf 16980599003) (lf 16980599003))) (node (node (lf 52231030431759) (lf 878296495940796446) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341871) (lf 1117002670294368300) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563847118798886) (lf 8560081958509419560968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 14167680482238152835136) (lf 8560081968405024210970) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 1105927) (lf 3457327) (lf 120952453726276) (lf 1105927)) (node (lf 12550791331) (lf 1116999922857476160) (lf 12550791331) (lf 12550791331)) (node (lf 5302181903) (lf 1062926485860220940) (lf 5302181903) (lf 5302181903)) (node (lf 9298226494919463764140) (lf 9395798028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79724123619464) (lf 3318163) (lf 1153052355081388112) (lf 79724123619464)) (node (lf 132504104607917) (lf 131952939237420) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967087323) (lf 120952453627955) (lf 14967087323) (lf 14967087323)) (node (lf 8389566565) (lf 8560081961807954444302) (lf 8389566565) (lf 8389566565))) (node (node (lf 85231410240267290920763402) (lf 107215269789760) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 8412670146501176623132) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 630578719991365640) (lf 70925010329693) (lf 70925010329693)) (node (lf 14020102025498824900700) (lf 891794094777991188) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6509813785) (lf 878300894658461736) (lf 6509813785) (lf 6509813785)) (node (lf 12953575601) (lf 1080987067951611956) (lf 12953575601) (lf 12953575601)) (node (lf 57731273498665) (lf 8560181037701221892104) (lf 57731273498665) (lf 57731273498665)) (node (lf 141304224686273) (lf 990876586591518746) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 9740061028098481635332) (lf 3359035) (lf 1153042459476590660) (lf 9740061028098481635332)) (node (lf 15906218125) (lf 1117009268907638868) (lf 15906218125) (lf 15906218125)) (node (lf 6107603027) (lf 98416223453204) (lf 6107603027) (lf 6107603027)) (node (lf 140203907735727) (lf 1044912086343876620) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 3195245) (lf 8560289170271767347292) (lf 1220629)) (node (lf 1532083) (lf 1135030261064368224) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861204) (lf 1112510067527876678) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 991351) (lf 8707754993589701623822) (lf 991351) (lf 991351))) (node (node (lf 1946378253) (lf 878296495538143256) (lf 1946378253) (lf 1946378253)) (node (lf 16980123835) (lf 6862972514117985091624) (lf 16980123835) (lf 16980123835)) (node (lf 7181492323) (lf 8559928836122088685576) (lf 7181492323) (lf 7181492323)) (node (lf 16980484317) (lf 9445624759837960749076) (lf 16980484317) (lf 16980484317))) (node (node (lf 6778363939) (lf 109962705862667) (lf 6778363939) (lf 6778363939)) (node (lf 1459221259480481796) (lf 1035953272043389028) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789388489) (lf 8191345235418162102280) (lf 132506789388489) (lf 132506789388489)) (node (lf 3318163) (lf 8560289133987883630618) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3326223) (lf 11811815472) (lf 286739)) (node (lf 15503515811) (lf 1135014320159031342) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 135798813392904) (lf 745551) (lf 745551)) (node (lf 13355992209000642732130) (lf 8559928838321111941132) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 1155085) (lf 3162443) (lf 140750776959046) (lf 1155085)) (node (lf 11745419407) (lf 1144039662764933220) (lf 11745419407) (lf 11745419407)) (node (lf 134705007206549) (lf 990876586591281178) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011731837160) (lf 9445777877827245113356) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 1466519) (lf 8264979098121896673304) (lf 1466519) (lf 1466519)) (node (lf 53332690034775) (lf 14764703795) (lf 53332690034775) (lf 53332690034775)) (node (lf 1121531563521933496) (lf 9445723835731228196878) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1302559) (lf 878307490923020316) (lf 1302559) (lf 1302559)) (node (lf 1135012671697289372) (lf 1080987067146305576) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 1099008067021611234) (lf 84671522357256) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70927023841401) (lf 8781650059574266019860) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1409359877) (lf 3326235) (lf 8707863098672456384560) (lf 1409359877)) (node (lf 101716705222793) (lf 1026927929907249210) (lf 101716705222793) (lf 101716705222793)) (node (lf 1053962173398220994) (lf 891789700019830796) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13429788191944845590572) (lf 8781343810401557757964) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 87420906365063) (lf 3473751) (lf 15972810832) (lf 87420906365063)) (node (lf 1369129474381414440) (lf 1026907586123563038) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1108003719927611542) (lf 1112518862144634928) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023603) (lf 84671925010446) (lf 2023603) (lf 2023603))) (node (node (lf 3825410069) (lf 107213926793227) (lf 3825410069) (lf 3825410069)) (node (lf 3825541145) (lf 1080958479038251036) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862815) (lf 1062970466325332060) (lf 140202833862815) (lf 140202833862815)) (node (lf 17114816699) (lf 8707556838504631844884) (lf 17114816699) (lf 17114816699))) (node (node (lf 122608365592731) (lf 109964250300446) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575583) (lf 1080987067414741036) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777095) (lf 74772159954952) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304359002337) (lf 10335322138) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 130849266335812) (lf 2617368583)) (node (lf 128655344107682) (lf 117661167542358) (lf 128655344107682) (lf 128655344107682)) (node (lf 14966972615) (lf 78073312083982) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 1071933684510654476) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 96766755176584) (lf 3457381) (lf 130856648556636) (lf 96766755176584)) (node (lf 132503030800529) (lf 1008911879311720512) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967070931) (lf 122052099473459) (lf 14967070931) (lf 14967070931)) (node (lf 7852433461) (lf 78070694838286) (lf 7852433461) (lf 7852433461))) (node (node (lf 85232590957989897410068490) (lf 123158389719136) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414197357364863026) (lf 6862945487022662680606) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 8657838175) (lf 8559919828922833928200) (lf 8657838175) (lf 8657838175)) (node (lf 139105067180253) (lf 999880487445495828) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6510092317) (lf 954870334661230632) (lf 6510092317) (lf 6510092317)) (node (lf 17248559281) (lf 9150611983537613340730) (lf 17248559281) (lf 17248559281)) (node (lf 1621353597059760168) (lf 9127460872) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 141303956119745) (lf 1071941381092147226) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1188972293469052934) (lf 3522875) (lf 1062977062656868420) (lf 1188972293469052934)) (node (lf 15906218125) (lf 131955758227542) (lf 15906218125) (lf 15906218125)) (node (lf 14430150867) (lf 16577101844) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017742) (lf 120955675049996) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46731190542357) (lf 3162479) (lf 8781695135152958406748) (lf 46731190542357)) (node (lf 3825639445) (lf 138554572406908) (lf 3825639445) (lf 3825639445)) (node (lf 12839492374438441811996) (lf 1153057307581481030) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2040055) (lf 990869989521752078) (lf 2040055) (lf 2040055))) (node (node (lf 51129237069837) (lf 878307490654584856) (lf 51129237069837) (lf 51129237069837)) (node (lf 12550774941) (lf 8486340035802906968104) (lf 12550774941) (lf 12550774941)) (node (lf 8634112179769926238370) (lf 5682263782215928414216) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023726655) (lf 1044916484390387732) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 6778429481) (lf 1008913530458210348) (lf 6778429481) (lf 6778429481)) (node (lf 12027664488512300269574) (lf 1080987070233313366) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 128108474212521) (lf 9445723832432693313544) (lf 128108474212521) (lf 128108474212521)) (node (lf 3383707) (lf 9445777885523826507802) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204357) (lf 3195157) (lf 1062946276331094064) (lf 1204357)) (node (lf 2751782921) (lf 954870335466537012) (lf 2751782921) (lf 2751782921)) (node (lf 876635) (lf 16577003528) (lf 876635) (lf 876635)) (node (lf 1941739) (lf 666609715228344332) (lf 1941739) (lf 1941739))) (node (node (lf 9887652997285959254020) (lf 3178833) (lf 9445723866517553774662) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 1144040762276560998) (lf 131403384938639) (lf 131403384938639)) (node (lf 1098999269653364884) (lf 891809487940640816) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153054011597586608) (lf 666610815545278478) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5838659603) (lf 3391869) (lf 5838659603) (lf 5838659603)) (node (lf 1368215) (lf 8265006119719660945432) (lf 1368215) (lf 1368215)) (node (lf 69825364451415) (lf 15570108467) (lf 69825364451415) (lf 69825364451415)) (node (lf 8389615723) (lf 8707908115977032499214) (lf 8389615723) (lf 8389615723))) (node (node (lf 2080563215) (lf 1008913529384468508) (lf 2080563215) (lf 2080563215)) (node (lf 4362592315) (lf 9372080988917983051816) (lf 4362592315) (lf 4362592315)) (node (lf 134156258181349) (lf 8707556831907562078216) (lf 134156258181349) (lf 134156258181349)) (node (lf 70927023808577) (lf 9445795896623801139220) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 106501) (lf 3326241) (lf 13288128580) (lf 106501)) (node (lf 828759099802173576) (lf 1135014320964337722) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 129757137707148) (lf 9395658764) (lf 129757137707148) (lf 129757137707148)) (node (lf 132507057823917) (lf 792710505600253964) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927828394321764486) (lf 3178845) (lf 1062970465587003472) (lf 927828394321764486)) (node (lf 97318524493969) (lf 109962438246440) (lf 97318524493969) (lf 97318524493969)) (node (lf 6376104027) (lf 108863664209988) (lf 6376104027) (lf 6376104027)) (node (lf 1859763) (lf 8781343811501069385742) (lf 1859763) (lf 1859763))) (node (node (lf 84122774184073) (lf 107212853870620) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622761) (lf 9150395794262824747036) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 1071978764487606323) (lf 140202699579551) (lf 140202699579551)) (node (lf 68727732019293) (lf 7305703368091958116372) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 999886538786652302) (lf 1026927928028200990) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 9372080991117006307372) (lf 12819226783) (lf 12819226783)) (node (lf 131407143297191) (lf 1044909887320522760) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304358969537) (lf 1062934181703090202) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134560903) (lf 3506485) (lf 15570108484) (lf 10134560903)) (node (lf 7315267629) (lf 16107765955) (lf 7315267629) (lf 7315267629)) (node (lf 14966972559) (lf 12013649934) (lf 14966972559) (lf 14966972559)) (node (lf 13503516619794991923246) (lf 8191246158425383026700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812127763) (lf 3506535) (lf 130856782774366) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 123158725263456) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16846119067) (lf 129754385449028) (lf 16846119067) (lf 16846119067)) (node (lf 16712114357) (lf 1044913185855406094) (lf 16712114357) (lf 16712114357))) (node (node (lf 120409073901723) (lf 16107307075) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532059) (lf 8264979101420431556638) (lf 1532059) (lf 1532059)) (node (lf 8657838161) (lf 5682236760618164142088) (lf 8657838161) (lf 8657838161)) (node (lf 141304224719069) (lf 1153002877057794068) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1297089473536049176) (lf 1035935127954047016) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 565315) (lf 1080987068756918336) (lf 565315) (lf 565315)) (node (lf 128108608659657) (lf 1062924286098538504) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770506747171569856) (lf 127553684439066) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 110512261111941) (lf 3547567) (lf 1153051255569743940) (lf 110512261111941)) (node (lf 61026184060943) (lf 1026943873429831776) (lf 61026184060943) (lf 61026184060943)) (node (lf 8043744303020015894674) (lf 1112519959777230868) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9372026984762097385646) (lf 130851279847436) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83418980732527781374738436) (lf 3359091) (lf 8781713150650979549278) (lf 83418980732527781374738436)) (node (lf 1098979476296319124) (lf 6346382606463792283672) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709890928797) (lf 2023504) (lf 123709890928797) (lf 123709890928797)) (node (lf 2039929) (lf 1071934784022380558) (lf 2039929) (lf 2039929))) (node (node (lf 51129237020685) (lf 1026927927625547800) (lf 51129237020685) (lf 51129237020685)) (node (lf 12953493661) (lf 9150449844055423057960) (lf 12953493661) (lf 12953493661)) (node (lf 6778806341) (lf 666607517010395144) (lf 6778806341) (lf 6778806341)) (node (lf 141304358985967) (lf 120956211920916) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10773348927599370633250) (lf 131952938606636) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 8486466157489772093634) (lf 1135039062526099552) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835670185) (lf 9445732839631948070920) (lf 136904835670185) (lf 136904835670185)) (node (lf 3326217) (lf 11811717168) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 127555160834096) (lf 1335431)) (node (lf 3825541129) (lf 131954483036212) (lf 3825541129) (lf 3825541129)) (node (lf 1794253) (lf 1112470481216372748) (lf 1794253) (lf 1794253)) (node (lf 1925347) (lf 8191020978444014092300) (lf 1925347) (lf 1925347))) (node (node (lf 918820095555379332) (lf 3293521) (lf 9445732873716808532038) (lf 918820095555379332)) (node (lf 26941189365801) (lf 1135043458626453624) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232641372183) (lf 135801497845808) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 8559955861018387841038) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 3539325) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 8264852999531353325596) (lf 1515577) (lf 1515577)) (node (lf 105784551419033653416149022) (lf 15972810803) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 8523833403) (lf 6493947549655459119124) (lf 8523833403) (lf 8523833403))) (node (node (lf 17044242358287) (lf 1116999920441557020) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341807) (lf 9371810775139363586092) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616135) (lf 792708306576998408) (lf 61029942616135) (lf 61029942616135)) (node (lf 70926889394241) (lf 792718202181648410) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 565253) (lf 3457321) (lf 1062958370958917700) (lf 565253)) (node (lf 1044936280432255112) (lf 1008913531800387648) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 7449747535) (lf 1112510063635562508) (lf 7449747535) (lf 7449747535)) (node (lf 9298240007368016167116) (lf 8707655913298387664908) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 79724190736521) (lf 3342685) (lf 1062971565098647632) (lf 79724190736521)) (node (lf 132503030849681) (lf 810742500590780460) (lf 132503030849681) (lf 132503030849681)) (node (lf 6376087635) (lf 557107) (lf 6376087635) (lf 6376087635)) (node (lf 8389599349) (lf 792711605111881742) (lf 8389599349) (lf 8389599349))) (node (node (lf 101165338640532) (lf 107213927612460) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 8486340029205837201436) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 5460866824533992112136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 14020102025499227619436) (lf 8191147083631627206676) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 2080612377) (lf 1135014319085289502) (lf 2080612377) (lf 2080612377)) (node (lf 4362592305) (lf 8264979113515059462196) (lf 4362592305) (lf 4362592305)) (node (lf 9076870068535266164902) (lf 891787498379329544) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751857) (lf 108861986488346) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 999920069864292420) (lf 13355835527)) (node (lf 11879686285) (lf 1008922877850550356) (lf 11879686285) (lf 11879686285)) (node (lf 22549241934) (lf 792714901700608020) (lf 22549241934) (lf 22549241934)) (node (lf 140203907735787) (lf 9445624755439914237964) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 3309929) (lf 140753058660456) (lf 10403094675)) (node (lf 483379) (lf 136352864796792) (lf 483379) (lf 483379)) (node (lf 68725987057749) (lf 140754065293380) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547861) (lf 891790796914212878) (lf 16443547861) (lf 16443547861))) (node (node (lf 981886983818403986) (lf 139651064135806) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16845856923) (lf 9150593953745941037086) (lf 16845856923) (lf 16845856923)) (node (lf 17181712606) (lf 639585919246123016) (lf 17181712606) (lf 17181712606)) (node (lf 17249050845) (lf 8191246162823429537812) (lf 17249050845) (lf 17249050845))) (node (node (lf 1368227) (lf 1144021519011135528) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 131955624050772) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 122054918258696) (lf 132506789404841) (lf 132506789404841)) (node (lf 3162371) (lf 8560280126788628873242) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261243017) (lf 3260741) (lf 1044943972181082182) (lf 110512261243017)) (node (lf 91277957943850287122137102) (lf 131956429316192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327672045637) (lf 84666959159322) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192107185) (lf 8707854071681992327180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123072213014) (lf 6862900447727854010392) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717661) (lf 122052099571763) (lf 139103053717661) (lf 139103053717661)) (node (lf 13872528070710259515448) (lf 127552879132686) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10537361549) (lf 1135014318682636312) (lf 10537361549) (lf 10537361549)) (node (lf 16980123805) (lf 1035937876733116456) (lf 16980123805) (lf 16980123805)) (node (lf 7047258181) (lf 8559955857719852957704) (lf 7047258181) (lf 7047258181)) (node (lf 140204578824415) (lf 130851816718356) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10773348927599370633220) (lf 1144021519279570988) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 8486466157489704943750) (lf 135801497608240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052579047833768) (lf 9445795890026731372552) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3260685) (lf 1062946276330995760) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p38148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57a401c871100520d64788834a4a7015405f9206a4a3244c45c524f843601aa926c61d0ce9492e30e842ea49302ec923c0bd248b01540675243898e1dec2ac853ea483015405f80b6a47f037c5bb523d869648ee30e8250a473037c91bc4d302b548d60168092a467118c1579231909a227a917c411242948b637a86f10a8148ae37a86f10a7548a6210828f03be092a35bc30d0d6e16ea46fc8df07cd489e04887f90ff6244448988270fe60524004806aa44b155c86843f58aae0fd2911c28d01710fd61fa905ca44300b4035415d86ae057290fc10506ee04228e4c16723910fd61fa843b206d47268fe80d3239120b6478882ca41b154c86743f587ea482c2198e46a417154c82951cd8aa639ba1fac44107ea3b42475c74d0eb21aea1fac543081e104c90683f5011e104420f841b24161dec29f853b036206cc0d6843724361bd40c7875f1f5e415c660905902ce23ac90f85b7063a0f343ec86852399487e90d90570842106c33c828d239b47347fb521d843a459a90dc42108361a042d7866ea39b096488b48eb91ca23ac48888c7104e20048e65215a42a024a90cc41d242f0bac1748028a42b447431652138aa64322908c4411df9483e399862ca41b10f482a5207852a02e21fac43d08620fd42a9905e87eb481c1fa84410a86108420f841b241619f43bd8add0a7e19d40588ed0a40f10c4829855120b90fd621e83f520a92136463884c87eb10c421d84210836481c905867d0ef619bc1fa85532071482e21f905aa4131dec3e95207886210fc2a1841f083614ec3bd855320c9481645088bf08ba103c27451c38072470a901c017240310d405251ff846a04e40435151886245428fec089006a05c404851fb810a020c1a1813ea3f3081487d51f78aa6118a8fac8c711d547ce332865f085d048609084aca31b1bc41da918c8f0f1bc43c3423d868a08f2402c80512221fc244ac895083147c643d8898a3df00e48f6c09323d711748f4c80310e2228224cc6ef09311fd648087f48e231bbc1a085f10e21469637787109243469449051e7900e479648988e6a2771bbc89d51e3868e44ea8ebc5f323ad47861d887bb07a5477e07e813ea3bb05d47d1435185be05141a851db85be0d428ecc9231241475e37783450e15475626181a30291474e18983d2a3a3034c0a451cfa382024a8e6c0910006052243dc91310f5472e47483e6a39305248e3d1210ff1470e8e18090893317dc24c51c588de12ba8e1c3e52383200c4388882a37f22244808808a37b2304488889690eb21d443b891e90ab242442a51bb81e20bc2433c92310cd46e60b78f20a36f177c8dac20b0b7946ce2c586baa33b467417851898dde0d148c451b18dde17b438551af8dde46228d6c6d90c6a1da28d5c6ef068a1b442f9870a91530ee433948598dce1b0c8888701234a22a23f6c7ed10b10bc616e82f0a3531bc43918782a34f246445251a3a34604d242dc2ff0e02216c8d2c9231205467e19886e7233d20fe47a883e90e721cc483c909120d468e3f5890ca343179c34b519f844e1c0441f88f512154676429890483770eec0da41b7836e0c4c0dd519b85921a5a8ccc7fb232f244c41951958fda21d28c9c8af11ab23d446a51918dde1b4c8c783050e1523de37786d706761c2a410c91910411fbe3f788f70d3d207e8bf881ea31f15ac2de48539232214a8c6c72f0f0d462e3f7885b05fd234649188d0a3131b4438548238dc20bda3f5c7eb1045461e17386f10e5e1aea17bc2e505ed46167ff87391ff1460e1cf91818e360d3a8bfc923115145f63918784a2f703dc43f881b91e2206a5bcc46f09292dde266815a8b2f1bd408e846f09591646379820f0ada16ea0a0c5910d4a165a09ec141060e04f25bacb7916ea1e545bb517981be056a8bbc045013d0f461e883c90639237e44085cf0fcf1f9c46f48e991d221f6480887ca2eb10cc0228187013d45ce1a08710a2e309fc17f88451212217a1fdc3df07f5211e3778499868a1c42249c4930d4e12622dfc8f5108d08fe10585be847708ec182823ea2df03fc24a516d868e1c428b5c2110ad616ea8b4c6d30e11459e01b82550126459615487fb1226212a8b1c0b7017202140418125076e0d0c8865161850e19ca8afc3d70af600cc1f347e581261ff43f2887d07cd45762bd862aa2b71ffc8acc8f11179455e1eb8585007e0f9a8aac20f041a19ca8a9c031044601aa8a8c617085d453e308842ea29b099c321514b910220f6463883ca293133c35d514780a2451613b80aaa287134c217511b806e446c049c0890125450601f913f843644f6025806aa2771b4438640ab811602aa89cc03f043a15fc0fc5137850a02e289ac01f003208cc0425133868608e2898c33f07a544be250869f115644b648c88f8910b2444442512b85fe2144491885aa25304b40e9512780a202aa887c3bb0e46443a892c7f92247244440251219222209a88fc8291226201a88ec8eb118e200288dc1f922331ff441dc9011075445e2be862aa22b137c3648740a2270e5c1a7c2df069d444623284a0a21f1bc429787af0f0d4436379820b0639442e22c80bca2131bc4335910784221702882c11d0959440e118822b06392fc637586ed17e144061cb8399177543fe03083fea1fb0c841e250fb8ac6169a37dc6e70df52c26190832b1611) (ReplayFast.packedGroup 6 0x15fc97e53018afe0f9a97fc039254e07b41f352fd87ce167c43c888507e14bee44287f0a5d34ba497b52f98ef614ea97bc0d302da052297ac11f024600a2979d12301514bc6416880b01514bbe0698148a5db201c05452eb8e7218c2974c82725994b9e12f92a8a28711548a152e580b200a2971c7390c59497e06984bd01164b8c13880ab100e20a400992bb03b6497a971c24b049a076c1a587e310560532970c57103f14b7e96183e6a5bb106c04f52db84e202d296cc8b709d14b5e0249144a5ab237446952d388a6017c13880bca5a312f40a5492b90de24aa967c01904954b3624083e8a59716641f952c7a24212f49638148a593448425e814d258f004442f52bb897a034c0a652ad8b3e0fc2952c02d01214a6630e929188a249fe2d78672a4e70124054526984b248d2921c28d017547fe22883f883d307a43ef51f9809202aa8f1c42704954756229805f240d4726229805f0179470e0498001015546de13b9126a2df068c47d9163801202a2888c60504ee196287ec5af07f508a6114822f063943ee229805f016d42061a5892d88b249a246fc3d711bd248e02a916292331aac94849178112470a489c08d23911f9601c87e4922310ec95649098876117a480c3d724fd23fe1eb92ba91fb010c8ff48fb811a475247cc6eb23f123d6371916e91df1bac87d45a98dd616a22d3c6eb0b4d0f961eb83e487d30f5c1f443e787ae0f9a1a6c2df0699128637684a091c71bb488846ff8dce1bfa37ec6e70df91c06373870089471bb425147758dd21dd23b8c6e90ee11dce374877287e70f641f9414f811a053a0a3c08d028d0536046814c829702340a543ed87b20fb21f8c3d907e105260468148815b022c05640a9811602a21f7c3d907dd23861cb90fc8123022404840958112025204bc089012d223e44790809193116493948a588ae4a62447c43b114921de22a9242902721dc409486f90ee21ba420c8771081209643b882490e324244474815921220523f4c8710fd120be438882e903b21c440e480f90e2203a430c91310c1004e48980129073244c41c44c591921312458c8c91161229e46488a6919f23d446748dd923223e2431c91910c51f8648c87e0919b246448b48cb92322332434c91910d1036e49180da918f231c49647e392021f8a460c90111b9222648088888ad324442b4485f9222217a3efc9110fbd22d648888ee91272444460469f91fe1a7a448c8fd0d3d223e47d869e8c1f238c307486391c2183a2b4c8cb0ad1131645a84c48833224c20c48619122106242fc88f08310bfe43182fe90bb218417f481590be0bfa408c85d05fd036e40880da9027205406d47e19026036a009c7e100251fa63f480128fc71f8c00947df8fbe004a893c4470116449a8dac6ef23c51c463e68710a3631bcc8da44758de646da090c475024145f6378917ca3230d148d845d58baa46428c7c6f3231d45b6377916ca2d31bbc8b451738dde45ca8b5c6f322d508fe379823e87ff0f7c1ff43f787be0fda87fc3df21fd1e0e378878296130cb4584478b8de21e2a3c2c6f10f0911de1f084768e1f1bbc387470b8dde1c2a384c6ef0e111e2637887888e1b1bbc38645bd8de616f2883c6f3220d170637985c08b731bcc2dc45bb8de616ea1fec3df07f90fe61ef83f88adf0f8c2b751058dea4412255c6f5095512ce37a84b2895b1bd425644b18dea12c235bc45925491abe35786b6a3571efc8d54bf18dce2fc2962c4790a0523c602f8453226d231647888c4848b008c122815ea58721ec3f952a188a210ba265c4cb25414b06144831c91e7231c47952bf8eda1962911c45924454af61388656a57700e412d85850fc94ae6394824ea56f16642fd52b584be028a956c08925594ace17f885f1212211413e52b191d218aa957c041013d4aae01c92aaa55b00b495547f790e21fda955c45f11321fec04852a98c3a0a1c12552a780964882896c2ff0d3e44b442e52a580ba0a5c05c52a383520c72950c4c90d7542068408443088a430292ec2350639219617f887710c920a64898828a32f187c92e48b9a32e22e294cc4d3035a4a6294fc7f30ff7244c3fd529d87c210ba94dca3f14961e5452348bd917a23c443f529982b6007405b52278e5a1e1a5cbc02d244d2e565ca8b910f2a2e5a121c243085d4a5e148831ca52b01540218080a5270a5488549e19386279415189e0a5231ac430d85bd0cf14a3e0c081b4a51b155427544af8dea12ba945c6bb24d60f8c217528985da0422943c6210d754a1630e824c909f21c44275283844a44f247cc8f90d3d4a0600e8160a4d30a5430e9268a4f349e435d527f807215ec3f251fb823647ea93ec4e92473494444c51cb835a48e2473c8e71226226240bc271055501c6489881680df01c4000806ea2bb45742bd91caa4f703ec40cc9011031209e413891110f122b648488aca4f30f8c30f842ea4ef209c4888830a4eb015405f80b8a4e70a549265271817e45d2937c8a1106f21c441b526da4d610ba8e2c6f5238949ae30d86190d7549a6128801f0179499e15581d504e2063c05e5081914a4204224907c914b10fc21e909c90432084452526589a2186c2175263804a10ba930c1290209497e1a5824ea4bb0784128525b8ef619d292cc3e30d75495e263924aa3a3151c27544138826103c8e85255802e)) (q (ReplayFast.packedGroup 6 0xdca48c25b0125523e95680010121523633f84590ce5522e21f845ea23715f488d5489901e449aa43c04b290b520c956488b8b9e1f9c4455483a69a2422a40c17528825142a3fc55108b551f630187330c8951ee42f88e50c5951e63fa9260a7ff012c25b93fea7bb4f748bc547780964cb401983d70fe6221c44c806907de1174095854d039a024448b87fd273621f436683e6a8eb10b43215473899a140aa38c87307894be62ac92f8a8df01140c380a4a6fb00bc9be546d89a605e48bc546ba8d247a4a285469805a519e0ba8090a8cb512422e52f988aa4be2979d2f30fe1518e37785f8a8c3226422e545fa3ea18aaa2ec55328b70644a2cc44128aa1172407c80f1141515e42f8896a8ab225c8919272a5db034c9765453832202a2a28c55308b9513e018944da702512e48494498fee2282a23c0130fc31f844085437a86e0fc2a22c04b265b00b499654438eb614029a6c88911351ade308867f051a116435b934d0c8551068f48090a23b18ac88e8092a87f2424a1ed1e9012550ee25e8860a87300d404954378b8e44f2a1ad36b0d7550ce0e082aa9093448c42454318ab2141aa17c44b033a02b2936c3df24d950b62d9831ca297452c1f3515d87ae4572a15c4d3037950a643d83e4a84f184433a5425901e2252059c425016645e2a11c61d26a550861f38881110620f43fb81f9283f002c035540980665022a0ec57128371ccc3235325886a4c92a0cc2571589505e8a581f8a8170304a055415873e45c2a09c21505a9502e12f940aa8231fdc035540fa58250360d880b6a8170a1405080b90842007c1255409a282161496f462189a21882a03c865121d501601f858507d1500e02884470151498601983e524c201a29ffc4bb097200cc1f78069022a4ffa930c47924c15006433834ea7ff0f941f383ef07e211fc2b1912ea4131a1490453fda4820edc93a53fb88ae06cc920526d88a249b29fcc2770159248e229805907f6248c1fc53c780824f1a8a2c44d22894fde2409317117a4c129fac7390aaa13ba9f9c3270df94fc68908148a7db21fc441881b0fee03de9f680f6a7c300f402593e0a7df141c28186db0e4a1aea9f6c00900d14fae3f4888307cd4fa606993a4a7cf1cbc9f2c3b50f094f8e024803d27c34df49efd2c3262d4f761d9815ea62f00f498b53db88ae06b492053d9919a1cfa9ebc0c527ab09b40505393833a15249c952438182490a9e9c04b005e4ab497d937ca7a34c149c4880f117d1886310842ea79f097c066538d805e01249be87f30fe220a4891938ca3f747ec04153cd832249ca9e5c0c127894f2612f80a481d703ac0fe53c7818a4f1612f80a0a5db02341ec80510322004c97653c38b0a49729dec05501864b0411493bca78310c432141ab836649220d4c1a9035608a49dfc31d277b04e494a44b1824a12c292ec6050c5544de02a9136845b08b492e531f81864c7a9ddc7fb23f94b6625e93a50a92448496c531f850a4c7a9dcc4c722a14ede224885ea58302dc96080b8a76b207445f53b3824e4a5a24fc49f22590a5e14b829906394ec62468612a75f0d2c0a35297851e4a5a9d6c1b103660c72960c3b725814c162a49304a26f030c89b53ab82fa037c0af53a98fe61fec95244a7894e11da9d3c86f0d3d4e960ca93a389860522996c171265a4df29d0c05b00ba0c72956c44525594a8e0d592a2a73f12249cec8a711214e6e23284a10912469c455539990ca22cc25088e3097213a293bd27703a54e5e25e819125e205229cac13310ca22ca9a1c3df26854e4e9c481d3106a202a9c8c13706394e3e031831ca713112c9c4538d8322104c054538b81a603da9c4c19d01514e1e30b82610d12190a9c2c051088e06440b3938381524494048476188621d842478508a28718448a15381844644f29bfc04900d14d869b08090a6fb04b4034537b8c3a450a87ec45121f94dde21a9376a6f3092c00c80a4a6ef099c0525375a3824b329b9c25501254dc60f0856e83d307a407d536f8dae4d129b6d35f224d4dae08186e30209481e22c9206a6d3077c0145367888a167c1f65365807209542bf936381264d868e083e6a6bf201c3fd80928c27185430986baa69f10c49a7535d83c2164a9adc68b26b31d6c322535787e209c42cc8672821b04340fa535589961aec30a842ea6a70a5412853518ae20f9a9a7c6430c8e1d6c34a52fd888a4bf29a6d18f0ce54d2e26b835f02bd4d2610a806aa68f0984321527f8c22114433d927ea64f112c993534586761c329a1c61125414d061f891bf224d04361768107821a005c083533f84aa086c99ed235253e488299dc61704c2092a99cc00b22354cde016822326024b0c910533589aa1aea999c4310c7e4a763b0874f09964a7435d53318b320fc2997c16b25dd4cb694f8090a65709548a0929f24694ca60bb8481122d4bfe97f9234a64f068c054532584ce0282991c45924814c8624080f6a63f0984119868905a9183e38b88710c1d4b6e0c792daa63b1d5435d531b88624c663ad863ea62f12041f2478b876a1cbc3c551b38b1a46ca2ddc56b0b754c5620d84270c854c4e46a885ca62309c4154483b90761ff404b530f8c2219fc32152d7889a4b5a20cc82d08314c362b88642a617184433d8642a61303440a65307897a0532982c4b709d14c0e4018090a5fb) (q (ReplayFast.packedGroup 6 0x57de3b286baabeb059c048415d899a060c0ae55f3863a4a5c1a98248abe3086c12a82aeabdf035c0898148a97305eca5c48cb91961622af6c9050e0157ae02f8028abd3141c281842f0eca1d4c2469258a2ef05e48bb55e7a5ae09dc42455538896554aaf2c3df24ad212642482a88147098c05155e38d7649ac1f19494abc3062c21980452a75577e2158678a6130d2c984512982e644a2aeed44908c556fe02595bf1211561e0969586abb7187433c55d9852a1a4232dc05f113e196c47984170ca9196632c80aaabaf016404255d589360ffaae9c0512559574614680c1294948e691c84eaab9f179c0a05457a8ae116a967c25f259d5736026819701514bce97980688cb320344798658ab97007c2c883faa70300c49c055c9888a564297dc05907f515ae2b585b880db4bec03655c784925716011815eab8704a403755c18882012422f95bfa89201aaadec90928924a9aaddc4bd0322052aadcc1610046092289ec04b227a4bec95655b78866060495750fd80be43f2adac17b239556ce2a9956928d156c622b80b6ab5f47aca61465b88a6227c44b88f31126148428e818f093602f41ff82710b32196aad6c545087a1182ad5c43f087a41b2a3bc43b28ed51d620f9474ab530b7c1d088648b5308142b185a8ab4f0674aa055a5833649caa1bc0331132225c44d887b110a1fd4a1b83e6ab4710fc23055a186ae0932931c4d706b6498aa6fc44729bd567e3088431292a489c217552b924e1dd2a05d5072a554d5e0289123110a4d5c05552cf81820a1496780a1002a00648f180b8a59f0a1420d8421259e502aacec43504de028aacdc4bd02d20522accc03307c9565e02a80bf23f64902a79c03907c94b562b1857b0c124b5447754df910a448c02894df0152126ca79559580924cdaac9c431085a18cc284559180960fc2ac7c25901255636208825b0c554b160b192c4a45f0964917558b87ca562645e84e6a60705d445fc4eb260622fa23bc4d3094a039423b5587843601baac2c3cb05a5560e3ae8640a887131c2ac9442a9db53b404a5581887e3dfaabfc11911c51dc638a8770aa2f0c9c37f538f80460384a8b81bc80c301849c7557d806a0244abdd1e9121151ce0c09472aaf301e41a1813aaaef01ec09e5575898e113c29d557380921104a32d46500d155c60c88fe8aadf008c00c8108aadb1194244556ba3d60242950c3df254155a63fd889908c5559e024844124e62014a9b512d8ac644b2ab2c1672979558ea24806eaac3017c22983f8aabf047425748cb8e02232c4825263a4c6057aaaec5af0bf1556e9a6845eaab30e5ca035557888e537aaaac44108b9554e0d19272aaa31d9c3b2858eaa9f0624083554d8d861bfaaa5c4f50db61da2aa4c52f07761e22aa3d5470afe161478b55479db215f476b554585a2032c2b095438866062c052440b80fe17d4205554180924bcc035551d81a600d4a8e814caa7f00cc96f9536aa7b098c1c9553b84c60292a9cd1f108b954de0198068aa6b00e40495533888202aa5c9c21d172554c62c2857d1c9945be8909123089645baa97c82d113954b63fd889908bd54ae2bd83e6aa5319f4a4c54018e360e84a008902aa4f087410d8d7eaa4b01f411d55238b16132a9b0c03926c1548617481e10995547e2da83feaa3b20b43ff8096aa37047c01455198b0a3a2aa8bc3b7076648eaa8ac71529461d044668924aa271d7c28255118a22238aa87c441015954362be8b7caa174d9475355098882117aa83d1f108bd4fce36293f2aa0b219c48a55038072473c1f25501885a1094a7fc6f30de219baa7ec03129f7012403554f9885a107c05294f78032093a480cec71c02240475d48fba23e23eaa7ac605087e217a291c18f0936148aa79c18f0a7953c68b18148a9df05dca6194eda2b613a2a75d451113221ec98b54e9896e10f443054e7a3d252f2a72c7fd0ff621f444c83e508ba11e42a185048a1701441f845058a0a107c285538d82ca4e320abc42d02ae0942a66c7fb2246533404841238246046c04154e38072519a899c083010a082489954e1a2b213ba9ebc04127ad4ad60c592b4a9bf01441f752f7897a4bdaa6ec26729b7185c12754d9917a13b2a6bc4572481535641788bea9a70f94a68c8bd09d1533e09c82f30205533600080a8a997108420f94c986ae531e0af94c58046093aa61c03502ee0242a60c62509d5068602583ee833f00cc1eb84bd011a226444b889b10f6218489187f507ca181c30480a900d201ac23f847b11ba067c0d0832f04062042a5fc16f297b00e404854bb8106021408d8228a5bb010496e9274a973037ca5bc35702bd4f5e21a93d6a96b116493a46498f121e0c18186a30e19190632084210c9108360149217041a0c72392c7250e4e10baa59c0b1037952c61d38772a95f171447754ad8802016487e511d806e15f488e47e587ae1f92a55c7230f5e1da2a54c6c50e01529e36484e50e81529602f84530171528e38a8772a2fb1eb41dc866722f9528635186a70a5212b41898786a8e319843c44beba3e61e125f4c6c30f2e2f9ea3886fe96ff2f9c5c18b7f0b8a2df25f3cbe90b9617245f34be997d6171c5f4549f8822226c22f549d8882117ca4dc80f015552663088644a92f1c8c3c351d1896e4742a12c08b0346130ca1280a8a92b131c22a842ea927) (ReplayFast.packedGroup 6 0x51be22595a6a71f4e3c0db53eb887651420b5c16b2a39447612d911ca6e710fca3f52fd807e4bf296cc16925b14dc60b495baa653010ca6752dd851a5232966c3b729654aee01f9300a56b00c498052b187ae4ca206dc2e301b515a61ee856890270b8c4095243807a4b328dfc265237d471e1ce962c8a17111c28551918746588a2d4c5c70b514466228951e9a5702fc96e4cb588664ad2653c3272951325e22c9242990f05b495d48f98b8e23e2635d2b107cd3066219946e9823187c9b8411d823a4712090c6f50241300e36991908fd3109c322459787ce132e8f8950885b7150c283420dad1600e430b8265041a0b6c2cb87e908621d9c323857117fe0f5c04582e305c2132c60447e987ae022c17182e1194e34acb5a8c188b2f0b6c10682650c2e00e41eb808b05c60b84b5984310ece191c32285710cfe347cb518c11099701249f542db841a099430b82db2d5610c43b386470ae22ffc60487e919350b6e13286170d121f8cb55420d80720b6c13286170ece10c43238571041a132c5ff84310c2e191c2b88c970b2e347cb518c9a8b2f0f7c2189495254254a465484cd0896165c63d44cb85b610c430b82650ece191c2b8803918050b6e16d820d2d16329c695857f17fd0b6e10682650c2e00e4b5584310ece191432386870bce19ec2b885d31a3e113460182db099601641fd844f17fe165a600d11f029d2ffe01c96868b2f0b8c16f8c9b196a32a40d184c30a96053ca978460899700e417082dd192e095488c937285b700e410682650c2e5aac21887670c8a191c2b8867b1a3e300c2e985e90b1a162c2f383d717fe5a5c02382db18d60fec1fe80430312109422780870b2e142216dc2db1802321c265818329912ffe16d8bff18f6132ca5c8c6a98070f5c04582e305c201449f5420d84ca185c01c820d08621d9c32286470cfe15c468f91c718065ac28e3c18306ae568415e838e99c75abc22f420d841a099430b968b0072338c6018c8e99c734acad082870afe347cb518cf8841b099430b8689041a1f8e2189612841b5a2c3f18ce3041a300e17182df02ce471a106c40100b20f7cb458c030466099430b8c8f18d60d5cad0804311fa037c0bd96470506021c08d820c8fc7099430b968b00720f5c02884470fc609c4ad09385191d5ad602482250fbe1fc403556b3ad163064aca8d2aad635a8c64456afa3e20f9a3f1c08b05c60b843f188090155471e0c894bd238e051a93dc44f07be4ee2635cc6b2d16343c3b3968b02e249ec23c8d0f191610c4b3f527b80720b8c16e927b29795ab630b95a0ad575a2c68756a987860aaab53c3ad05355a9630b87670c8d5a1e9b98255100220f4b4356a387ce5a868f8948aad3f10c43b3969d8c2e1912b4dc6050cad5a5e04582e305c25a5ab4cc17718d553161ab94c502b1194625b85450ca256b48ded1bd0a415a5e3f1880922895a56370858ead270a1c16b5691aa0e0f92b47c16f297e471c983568d850e5682b45d4e30ff62264b248cf0a60f0b8c16f9306915322a4337568984e256820bbc03905c60b74a61848102ed4dd601c937529855a1e17082dd006e07f20bbc17724f749ec3fe52c5a9e64b14a5e568587ae245a3f4c44107ae022c17182e1009200cc22f87e911415a0e09680f4a47f05f491f5537809654dab40c43b2b214f0e12b93c2acff13340c18508a7ef05cc9fb51bf8c2e0d4c126514780a2111c8df9146acfb0d1c386567ba8a247a4b0256798b3e237a209c165082559deb25952f27d159d6013824aace7113c21756718082097c062809cacdf19dc290566da53e01ba278c4f1085d59ae88182d8a783185c9e0564b887a592ab34c0492711599e25b84eaaccb1fbc48a8740a4b30f8492c5663844a50448af53e982ca4fa2b30c17901be4982902c4eb0c06506a40ec0c1244503de2a98033090204b40b992050fee207407b538b82ca4e2ab2fc031043656fab2ec6d50e11504e1389412acb718743419160acb319cc33883bb0c36595e2978786acab185c12556538446594601895c0a8ab1104a2a9450a8e710cca395417a82e0f9ab27c21b2b815936129824aac97153422e564988825142a08d41111054ede25b93b69257015406192228cef0e8c38f834f12561dca338c677084e19c2b23c0df02b119b63c4918d07620e3a334c6690cda10bab22c71b0e81590e36085cb2c830cc437e563f86665532b1ec867230158ee4338850ac7313ec1c456378d960bc243ac8750e7d211e2f988468f871f0c1a0913aac6b13ec2b055178d8a545ab19c6d10e1158c638d91daac5f0ee43c4562d8f2658ae38a8774ac53178433756278dfe58963a088cd120919662268658a23344640fe53bba7762262b11c71f0ee958860ce8fd4a75300b402493a900d50cde19b8822ac3f24248f48094ac3b15c49b0433b8dae0cea387d61d0291013e026804f10290cee19d870ea6af111c9ab561d881e02a2b0dc16702ea3f4ab0cc16702e23c9ab0bc68b0eba1912b0ac191032a3bf2b09c7670c8958460b68e2aac1f0f7c1f0955e929f253c014560d8f5644eab05c3b70106021409191fb0272082418e5609830206da8dfd1bf2559581e91882aaac0b05d404a54b5852a52d2a44d4891211580e1548329055558061319542abff060405255fd810617d404055fb806e4dcaafcc4cd296d)))) (q (q (ReplayFast.packedGroup 6 0x484c0e9525380aa02fc020808127fa490493a811b2e21485e09c9296a147485c43e889b017e5c4cb8b925321455c5ea2890ccae2b117c21d908aa42f5c3422b96db017e50349fd804100aa5c5411685f512b2485ab8ac055017e0104040845724ea50349fd9711851e5c42851c43f0876428ab88d7132e1e5c42b89c43303164abab88cf7d0272346c18e570fa62e4332929c45724a55c36a5a8691017e100c56e570b8c9a1482b84c18501395b6e02080bf00aa5b6c4a49216ae0f010c09b80dd02095c1602a9292828f034c0a3570392125c068f892ba83bb39d40ee96ff88765bf6b77845eadf705ec0af55d984a631aa8aec6050ad12b4608d831c954f00fca054127826e037409341dd8356394a0aac0b90846109c22b802904a202d408f8154835701541ef8453035602fc0209275242e248c20081dd2042114c93a805507be010490b80bf124610040ee8141017e436c01f821d0afe2aec1f3807f041208e419e887d154e2b4444d81d108c5077605f81410b0a576457541ab9cea38e4b7d845300aa10041fd85b307f2457447e83df0086485c0ee84a903555bee739857b007e095ca05841118d55be643d9156addf47c48ab549fa2ae00fc2c2825710fa527c635515da2ba52b470d8e77007a161412b96ed8c0a31aa0eec4012dda52b4b7781dca2bb39cc70d803d04ae502c208915cadef43547be964b27ee2264866882908664fa495781811fb1484e2a69212a85b100447e942d07f54b4e0c792d2adeb06b40ae56f3807a5ae214cc1b305324722b68c4532da134268fa93c3296a3422990c169006604b40699320a5df0594977523da47a053ab74c4bd2dd15bbe43e889b2dde5bc6b258e3aaddf21f444d888123ea592c9e18e88addb01541ef9217008230e2b75c77b0d022322a3dc60528f54de6219818b04c64de2b74c16909d157fe21995feadcf0f0c2a781d4adcb006491d56e3811a12f4a2896e1a9ea225ab6fd451258e225ab5ac4cd0a11584e0ca84c30a3d4c1604684c308324fa292ac26306ae05fca6594f924aa0292408c869102143f60b990fca493037c0bc8104a1fb120498241ab863a4a5c0d54569811a5ad2242c4d32c2509d62c282570c55077622996db1cea114cb6d805f07f616cc2cc83f921fa0f5cb6f850d095230dc61d8e77087e1814a028585278623948fa88b5113e195c32a846104e209d42ab9249035a06cc715831d011a23f442f8e1b08ce1c742428775124a23740ee8568adbf114cb6d8e712dbe4f0c8fa889f2c955b7e22996db21fa39dab6ec1830a0905561d9815503715b6e02a80bf00824904b059274adb30f0c1574c8f8c22323a9d5c4cd27550b5e14580bb075e0b5a794c17102ce05d4794540d80b65032b6bc4bd02de13aa940c1ad2502442ab6ac3df080e2522b69c41f085a1912b68c6f30dea017c1ff56cf88621904ac98646a9a31204a689316ad9b025c8e083e49b2712f425b8d92ad974c5c41392f6ad9310fc21e90e8ad8f15142a88df698db34442408c6cad8b10ec21e8dc4aa3709ac9e0543d80724d1ea1e845ea52b185c9a34b3588621d9c59a96c0a21b01dc06194a505160a2487d845307be015402195a7252a485c09c93bd22961abe37983fe80ef030ca52828b21f6114c4958055046608bca8d807707f60fe435781252219546e117823301865294145828921f6114c1ef892b00aa485c491914b07fe1bcc2c8951aad87100c04256c184d61f8a9aac43126a95afe218863f085a14023f4c41b0fd15af622281a0ad771a2c22b828d0c22496ab5cd6af2c955ade21e96b58986217ab59c04b25595ac625e84b71f91503e22b80550186503ab55c4c3032a052ab52c617050a0932b4cc4eb081e1172b4bc617050a5682b47c2e505ce0e42b45c2eb05ce057a62ac54d0aae43aa106c18f0ed614820bbc265041a05dc62a4ca1899a52e241dc03904aa20ec89c4bff89ae4cd259ac42d0a0d05de0bb8571166a2ffc65054c58ff65a1a67fc43f28a133e61f28c89a3e2118a632c617298905de0bb84312d492b0630b864682ef2b0467c968f02ee538c0ba8c8918ca1ffc0bd9159239633fc2a484b709d61ccca5c8c8b883e317e21686469583343cb47969919162cd462f82df02f6185c1ab95a12c8e02c412a8ac098bf05dc62f817b29c6472c3fd8ca92d0f2264ad6562d8a9a10f48f54b35841a2cd462a562388ae02f2b09c0df02c1518e20d84270c8d4eee9dd8462a5bb1a8c3588592a2971bd4092831c9a6f1d74a4b4c918de6518a647c5af25b92cd659a867f191e185c142824b003e00e464882e305be00e40b380910ff21fec8908899028e4e940c780bd08ae34dca458cfe966b0a1459a4c8f850a1a2459ac617049a5684b098571166a0b4c10a914a966b0b741b3836506c2191459a8431191d452e01c914aac270b74321864108620db41b98b35191f05d40b38c8ea2970b8416e914b03f54afe22492beaa37015411480772a3556ee36c8592ab4f04dc94a552f80725abc4844c938afe5232648c2852b423244649857f2d61547e1f3951da3e256b2a67c57f2d45532608d813ea96715c4a54c7330c8152360ba93608ca310443285417807e505aa12c44b28494bb622392ec97d30cb45f4539782d24e5a974c03d25d14b2604692c8a58f0234963466da35219b28e1c4412385) (q (ReplayFast.packedGroup 6 0x5d7ea84975d8882226444b889b0ff6448c3fa92a524e606fc9bf575b85ce0ba4128575984b64e7ababc54b08b55d5639c862ca5530974954545f90021814a2f4c118b5a3042979c04925e55d4e3788670adc35b84a4557518a1641e2b49c6832d255d3e01c974aa53f48d494f937ea6c715c49b1574d8dde1bc43ed574b88824d1aba1d0a709023da25ffcbff02c15c762fd85990a15575e20095d6a85311e4a14570f88a216bcb2d52c58ff621ec96256eb82ce0654b73528d8e724a32b66c0390a02141c23c81632d995ad637486eb0ca94a1e0be96b499cf5b44673410d84a2465c94340d981b2043481056dda3e2568ab36c57f26c1043647f810caccf47a495255e582ce51029cfc43f268d4a0610d966d2bf548be85a8ca11f95036608680d911fe42b2691c5492ccd347e3af96dc902f086c1389166847b082411e457389a64a0206cc10d2bca00e412c9347245e540cac787fb1132118c3f285730b02522ca1f87f92242200442696eb0e66137c2a18479081e347c867908d1a46141440b816303063f6c20981490296036438d939eadd70434ba5808f2e9a0434ba595e50072563c3fd889908c6155c12c943f2e3a5bac8474817831e072440b91c8abcb043412a970f021a00e404987fb1132540c23c8f7d2bca118ab87c10d0072024c3fe887d2e1e024c3fd88992c964354a4590e10ff244849a3974308c55d3602f94ad2e7d2ba633b8ae8ae97527c0868255021a00e404987fd10fa5d1c1f3574982fa472aba3c57f21b55d160c49512abcb150caf285570312544c8715743881e155c8718877031e06b49778fd8ae8313043f751d5819e4752659ccb300d15cfe0679206ae7b089489e573b87860762b9cc2e50211130630684c110bd4e960b393a4ad371b642ca5165a2ca563a262c43f2d35035606a80d309895cde19a831ca82f15fca0b57358aae118aa80d50124594ba625e92e8ae670bcc0834569889215a2335c6670cd617e2a6ad72d29aa4bda840d2f72102321ab98c21b26225292b97d317117a5cb625e848102da13a2b95c4af0a815ca60a08aeaae4f167c2e757218aa2118a46bd56d11ae23e2068c18f01a123a610482388357239c318410d83560434b90900e8c5f0f9c474862eae4b150ca3957238252041ab90cdcf245242b2b8fc12d1ed15bf61eb888527fe217aa0fc605088a217a9f6c605088a2182914c03322ae161412b821b1106505c3fb941ea25f11fc23d912ea103063c8404caf806604b498b848102e64fb2448c3b10f1104360d58caf021a48a44489257887e408a448d6fd24ad13162628890abb700cca055229821a495caed9229006640742c296b8ae1b22648fb5229a4ae0434b8692292d6e32248ab522987be1164914571b84e219c2b8ac87d11362422b86d15710fa226c22f843b2005578e3a587572bc55ade2a9901aabb704346d054e1a62e12040b994e110fd495e0869020a45310cc92b4d1d881a0fea086c10d293e3472086d5db021a527c91455f3830a54ea914d2292bcb47dc86652299132226c3fa821b00de04b4094887b2b3211e468d8f7d008a098c0c280a5020e041491482f300460374af9420d88b20a54464820d0179483e94b824a821b527c086515d887a4572675cc1919d6094c907410dabb60434b8a84332c96522c22990d52bca4382086c0331132226c41c887b0fea566423c96b7043601bc035812900163df460c818704a60432b5bc89b0fea561aaecc08d2bb150c62639430abb7527c6f155398a9a148291ec5af07fd342621f8de48c5b18143164ceb8866061c2844cb381d21f7a657ce39293e39d2656d643193f23544854c99811a5ada63ac40d15b931ae46e88d311f12aa646889030e01235e45388d6835706ac5548c351a0e327c8ab8d0911012aa60d596d10de21bd455480bf008231d46578c9908760774659860522ae00fc2c2887d18d6226c129964b08b6028465685430836107c29d4c75a93e010405f96d119d610ec131809d2a86061469894eb18e92aa661e81aa83bb116437886f3052a576a0d5c1ab201e06ac0ee8aa9296a32c6a9c90ae81a3008c068923c955306ac73041dda15a06ae0d581dd19622aa2aecc4bd29e954e63029718a4a754e48ab52178ef615643ed4cb1a93e02fc65896f7296a485cb779252a42f010421980a104a65c32658d49f2e36010405f805508ae4f6ca06924124ea063c14a8cb1242e5c7a658d2191962028401f85850c0a5762b8fc0412e3e10cc050825320465bb601f85852dd95c7e7d0901b2d963ceab8dc041017e0154041971b08055c76b25845f0876421ab8dc041017e015404080832bfa17bc2c28aeaae3300fc2c2825718d55c461e1855703ad5c368ab803f0b0a21f4635889b0c0a592c81856f7887610f480356db817e2bac96dd4b50d21494e22d964b2147154c8134aed807a502a554d02103560774851970d24a6085402080bf00aa5c5444f88a1109a20dc554812900fe5b6c20d92af0142058c129971125b60aa2554c2150b86010405f8055010657f455485ef0bee2bac57686c106665bdc20d92af0142094c15783c303a21bf457289050ab613ec46684db0e8e2bbab7bc041017e49d413882a904a65c24b7b52538356077485194b524a621f444d948b2c9643da929c1dd017e0104929841b2e27098c0505711ae26) (ReplayFast.packedGroup 6 0xb6647f8f7c820f0b64b8b81072e9e42aa2fdc26b2f210b6616c94352e2e041c01c93630bf608cc344826b0c8200e404987f922462214ba79079224e142c138859905a61f0c2fc45fb8d124a543448233080218040218059010e04dc2fd85b311fa324490c831d04c20a0ca098640aabb155c84754138f860b4a16cd4352e2e041c04780c72e9e373cba78039246a1ff443e83e70ae21fd4a7d82150ff2221489186892e3a0984a7d82150d12504c32082d9089a1f0caae90aeae3b1014b8e9078ad8f5b1c6f3854b1bdd5c5e77f81070072024c3fd88991dda5c5c4848ee0ae2f00e404987fb11325c3ca458f02adaf0654756558384d6560ab4cc42d0a11587621f8f14a86b041ca1a9794a9530b0c15c824aa56f15c495b543591fe4ea6ba790ac8fc34f34ad287e0a69723fc6f150f983be0942644c1632c392e5e2b89294957323fc86d4ab583c2046ca1a4107972e2ad40838ab9191242aa7f0c1912b3534c648b936108f215c4bc84c89af0632240c490ca99f715c4b5c4c8984a62cd4bc190ca966b00e416d85710b2d2ae647f803921861104bc190ed031232847f6816701221feca7288990ebe55542ab90f8820f08cc021825300720f5c6448689020e058c0bd8189122e4d8404884790ae21fe43fd86412246221444c875d06fe0e141698271224e2ae467d8109003a021c200907895731104b249555015a155c0c88fe4820f08cc344825300720f5c55c979d166a245c9b0809108f215c43fc8641110a1d740838cfba36a18042fc84010b325d4259ac25302ce05d467d4ab98d12094c01c8b3515724d8404885710ff6190444c875d2c924894aaa4ab98072059c0ba8ab89a5b0db40854ab984a62cd422082330d122ae443c887d2246226caaa8557038602b413897612ece3f9255cc25307ce0f942b8847928ea1904a5c875d020e3f940f68557236a1584300807b1571322647f80391912058c0c480910ff6226485684412e2d322647f8c89215933f620083f89913110412988ff0072322467e80910ff62264b8b4cfd8086059c0ba8fe11a5a34c406f94b92ece0d5c9a59329085a13541418281049e0c740f081372869322622088ff0072322404887fb29ca22643af95550aae438a644cca111fe059c7ec4c5b850646fa5b4c4d329712cd63449793166a15c42a183e723e2555255acb9704a6039c47f8cfd0466094c1eb97950d12316c9b089170ae211e432081f303da2da416c837915692da630b8c89070a0dcc5b4824f00f655ba644c10700f62c9262dc25302c61a2430b96c118b5305e64483e6972f2e5c9d48c171baa5ea4917c16702ea48ba60bd78102ea305cbbe53a9972e094c07388ff19fb3c5c77980390c2e33f49b080910ae21fecbd0889923ee3c2277ad4a92d3133f60b381752ee1305e22080392eba317422e4b97811e031c12988ff172e305c77a868919fa185cb608dd102ea538c9b087ff0ae24564a3a864129721ccc3ae8d8d1bb61554b6b4cfd8d12094c01c83d719fa4d840488917275215c43fe8479042a19043fa82d926fe0dfc1bc972299fb1a24129816302ce05d4bce8cfb9f8e33f467d97aa9deb3074bcc9360983b059c0ba8fcd194242da60bc25300723bd43449745182e4d8404885710ff65e4c32088990eba5924aaa85571bdd305e344825302c6059c0ba8c171b22306c60e97aa982f1a24bc9876708625b042c5858d2d1e5b4c3f485090856123460b9354ae8b094c344844100725d74bd2955507ce3174bcb4ef591fe00e41eb8ef52b86024448b87fb08f22264b2495551bd6150c2ab97451bfd570e0b381751b2e32846f54ef580725d7a62ec1c3039a4bca5cbc25311fe00e404495c31abe3bd462e868902c605ec0c4936101223ab4777857103da1ff43ff84bd0c821fd48ac8b970e6601bc0e384eaab87094c47f80392b8631746b486890c2e5b0462d8d6326c202442a996938ae21ffc3fd864122b222643999698ab87023c063825311fe00e40b1818926c202442b887ff0ff6456444c8f010d121904399837f2d265e7c2a9969898bb23fc780868904a6185cb608c5b26c215c432081ed2b85316e0b381751d62317462d97aba972037c9a5947509aa46cabd4d79726c15e9e3a486baaf4b21e444191230fee504abd1c6892a350b6e3b384312f425e44216847905b633e2bd0c7670862191aa09d4fb282647e2bcfd48b1e195e76344979b8c2e5b02ae1c03907ae024448b87fd08f21fd4ae18106af33375cbcbc1ed27515e5647f8f00820f185c083836d049e008c00c8104af271a249e057918ece5b3abc7c19d28055c6e2cc971aa42f0f4490b573985d65ce2bc6c17b22f117fe37986ef0bfd5e2e91f818f2805458630e9160af1313dc249578180725e02bc3c7fb11325422bc2c683050e0b52bc1d64923d347a4a715781a8825422afcc1832bf15dfe0ba81711af55df66f4816702e236546508d7eaef7440c16a577984ba5d9a236c46d2cc957161ab95a1049210b4ae25777a2761c3436a8508aeeb04549cd573785ca5cdabb9c28724755dc67598f0919423a7abb7c77b24994a7e04987fb11321fe48918441253e5db693981c72aa94936143924caed71104a05576986c20d94081535190fa4d42bb0c68d2ec15d9ea5c842d2b415d9614291c88eeb47643ba57638f824dbabb0c3cf05a5))) (q (ReplayFast.packedGroup 6 0x9ac14281a91f965a5c1a5801f1b1a222c41687ff29c5222eb5592d11ba6063cb11482b80da4114213882b03122e9413587672d1e03ec4458bc51ccd222e2bf859f0446222a5e2c26b1a6244349174ba58096136c073803f088a0f646818d051cd2022460e9361122e52f42c385770ff21ff444287f52d7a01a4232956d0256228cba0939a905741142138ba481f71d9c0c4826b08621a24bc996c12da61fa42c5858d08561424246935480db4114213806d01f620ac70c8caf1cc520aea228f6881f701dc6eb8d771a8e5dfc6e8826b090200fc03b81a92d2e0d2c6c680d3097a321c0b5882b103221f407d81f3248501b68228427174a012c5e2803f1ee23864096861700da5b043448e669ee34434a22979d1edd2f16734932d1ee12e9603b8dd704d600fc1f5864b00ee3f2c30b81df03c25e84b6085c10ae21a242038dd50b26167c37088df174a07ac5e25351835a1212886c031221944f606f96faa26f12f40b4928c884f411447f8426a21b088c89e492b80ee36c2445c88b2b9101b6025822300da4ab220cc41925ed109e9678e60851313340c19434828f51147a5408386ae06a203bc08300ee3312061d26f03a502d60b8957c8107020c03b892b20b5020e04180771981020e9678147016a030c8869087028e02d488680831ca506a613096a48107051c05a8083035244347df8229806e0a2a0d4c147016a443483c40838106051a061c0c308ae5034a078303277902d611493508107030c02a80df0086020c05c80b508464da40d44229828e01540618285016a010c0aa81df035244dc2138229076609341298445006e0a220d4c0c303510a2eaf2964a851301dc9a390448453030c02a80830172115c05a8043221a52ec0dc84030466569a041c043221a0154061828905162ea411982290806020ab32c5830aea5992b67c55708c159e6b2590d2a6b7109c20d935aabef10fc9a38001290956ee21f952d806e4d1a9dfc9e303de27c20a3d2cf028e4d4603b8e46828f051c03b9044828f01dc7a5814700ee47f498fc7fb113247a6b259054a3c700dc01d8e16a26b239c92e50f784d25c22460c8c1113501de9678076a1eb115ca0650bf807e533a85ed6a122ad01de03b814788ae44da03bc1471cc201dc0a3892b18e639c473a8fcd8a9a494a03bcfcd046601dc201814727ae0a1430b975b187a57da7e6d13708a6030c02a931f2d8600647e5c28526753cbe1f1841d08561914add8642918720a446185209a7721f41f44d39a57639ca639c43f087a3a225d4d5a7277d2e9e0b381711e5d2e8e01c87fb10f602441f383e502c65b3a5ccc16702ea3f1a55cc6150f0923c6411838a8d5b04941ff4439a3d24faa117c7fd26a218fa0a3c6ad11fe0154061892b226e0a1420d842708ae02d4bad843904a62e8c12680230032077c0f0834b1a7608bc119807f028e2ea4ad088f100722ae45cc857f299e5ae487b4b99983a3f34bb890bf104e5aaa55cd0c31a7243d4951964b217a3fb2478cba70c8d051e0618055050a44dc2138457016a10e41298ba3003234ec10a88f1007224ac55c8147173215fca6796b91f1d051e0c78253049a0d2c2bf92bb10f2568489081471eda3c940b396aa828f00e40b88c73028e3f22639d6ab1f7a59e47e74ab9818601541429137084e115c05a843904a62e8c00c81df1a7608cc117824d06965d6c55c8fcb08ae2e646398f8b2546592c79690bd9132059c41496aa9f97094c01c8d01217a3dbc95193f702e23f2c85a96ab2f424d444154d3b84a609341d98081023656840dc4ba98b261b8436f956e974f0db41b98102887323fc89b8439018623c43568403263e00e49a390ac974744dc14291e28d5b0a143564083826e020a356d13511fe030c3568ba304a6030c02a80b908ae109c05a96a52eb657dc1d9831b2d2e06e2356cba70186529489a892b175208fc3564ba9aefa2e9e061913511fe2e8e0a0974715b12e6621c952d23f91ab606180550172115c213892b04c25a94bad95f717322e943c586a10d5a1bbc5d48593174e194c5d185c51a755df602a80c3010a006499d5771a576430a89ac285018644d2256c52b095957de02a80c3016a0984b52965507660064a5d47538ea657da89ac055226a02e4213975098ab154c62a575f82ea3daaba8c25d04955d160ba81671b2134c60c483d71a615c8e024937cae3b50ac0af55c789024332912c05125f92cd659a81072b8e59b28b1c19122c6566a59ac8ff020e5e542bf9361183a0b6626592ba820f041c16c8b351ef64ac48654e9b83b61f7a59ac2d91d36489485580392e96542412988990ff602440b18b34ae2f0f9c1f296cf8ae211e4b67522585b23bfa74dcab905b30b640838e9b2e2e5c7495890a725621a240b891fd26c21fec2b888992aaa560c912571d9ed25e0c7bb4abf83de2afa74dc2d9020e5c5c74d56938876117274dc68904d63a6cb8e8883100647f274dce971d36154c0ba94e32d264d82b8ed3171df55c5ebce82d8a8273c54a568ee4a7530f9c0f694fa991310c432096d31912141a16cd79511fe4ea447f90ad020e0b6447f92b1219a041ca0997950882094c11988ff00720f5cae38917012211e43fc87fb22462264aaa85430aae438cbb08d1f04e23f640c880acab8f05c416c543586ae571aa09c8ff1bc6041cbca8049265a) (q (ReplayFast.packedGroup 6 0x5aa2606d26f03a902ee92280ba968b00e49b0809302c65392580c553007a53ac240840f29a50c3613282e905ce536a09dc13b113a0a74186804100aa02fc90c9712861b098c124430b887653aa09dc263113a0a741248c4506020c3444e829d046e0ba418782eb01b2335c6068257043600c44e195bf196e017c0148045027631840968b0084930c3418582e905ce0924127861d05352c5e01782252b7d2bee57d81c7037e2d1257dcb1703862bea622c2e905ce537244ecca3188a50d444e8c569a2300b49a34ce5a24a52f2664c0372709323644c94cd112d227644e8b35198131c6016929e98371104016975d2f0e117462e92a4913b30e444e8c8d02fe50aa603c433278d2276a5d8c3906160c3c0a181b50322110468d8c0701a6306cacd882d1139306e0c8844118e2448c9e694031836339402092e498e321e48ab8cc8980f064422082e905d6301c0628041127200a402380a92246225cb2490f718e1301e6888c7128ba301a688c191088201146888c1b0aa605a425e945f106222dc0e984e9025211e4b9c4d11a8ba3442a74d123299f225ca2854bb98720ba417382e5196a062c134838905760922a48c8972b45523e17482e72ee550d6a1a8ca2a8bf448c8909162a8570c2c18782e705d60564a15968aa86b0ba4173826129b5503eaca8106a81b1fec43d87f725fd4ef63208c498e6613aa622d3bd1946330462288ff18914f56218934298934f5468d4c4585d20b9c9ea8c451a0631229eac2e91f954ef69678ca2a73b059cb1692a4a73701142135369851a1164308867f0ce53126624828d24754b9617482eb07be4b929aac0d3272d4bf60828339021549862c69354a45f096ca2f949281f703ec22f51c1adde592a6a7c1692dbd340e68181471a9d42de003800d29e9353e85e8e46985700b461591e886b7037c1ad96fa9a07340c7304d078ea61422681c8ff20891df63ee87d90e0e1df418e4d0181f6592a615c8990ff65242613c22300dd30562a68e7093cf279c8544b998dc21aea4f3c549214d245e0b98e48922307bc0f5925c90570a1412e828880db4b3c0364813abb2225a0a3d48b01f722643fd949281b70624284406d828e03ec036807701b6204c4158db71b66522c0ba8899112e1fec442948e905710e401c94cf1bd1204e03b8d431a9e352c2a997012b45051e07d806d088a01dc60a81471a8636cc16dc0372901051e0a3806d01f630542228077102610e447f80391bd61a24a1e8253050a5d9c0d48fcb2e8a008c00c94bd2382245a07dc06d028e01dc06d80fb05b6350c01b8909113232843fd95f51b110b6e2228d49011220ac47f803904a62444a9792ab0ae2058c16d49119bf215fca97482b888a50f4afb8db681f7051c03680db2f3a03ea409c06d173105de2c6952281f703ec22280771aa236e404495c3255503ee222807701f6096c5cc40fbaa5a5bb46a140db982a01b696780db00da03eca43905681f7051c03680db02ee1114415946b04d603ec142881281f709ac0c487672d1e331407d482b8d12012c2228c2b184e09ac07d8e490062514444d87f500d201ac0948215050a06a47e582d300460064bb4417782ee391a409d767122215a60b38fb082ef4164016975881b720ac036d2cf028e01b468190b7290e012c22280db02ee514444c889b10f61fd4acc953708f204a40d48fcb00460064ab7836b24c105de13580331cfa06a47e5868900460064b50891680db051c03688ff1a0e05dc47f8d0704d61d9c5d188872d665e74680881281b7111403b950709b600cc02580e7088a0f641f5959907ce15c4366845f112e226c44288930fea5a04b5e953700d61194ab6812b03ca07b4451939b0a9a036c2b484c3032a5c2a06dc0e701b61f7ca8d8689080e09844f350b79a063dc685e8e749a0f341c4094dd7808a43da036cc3500d935ee01980930ff651da69dd4e92d0d34c6025890928924df260ac077182a204a0a3d2cf028d34b60d680bc9a0b34ec3fe4c698aa65b7498b489d913a514260ec5532b5d051e03b81471026305463494451869051e0a380771a0a34b469c8d4911061fdc60e4d2d9a0a051c03b8d49217a39d434484450096307470d87f30fea04b4a75887b113654fc73795992d9e11742b884791cf2150c3ad96be9a0b051c01f807711fe533c6818de31bc210e43448d052f3635ea682c089088a05c49554d038872022401f83d900965114a3b87fb10f6024c97f959907ce1fc43fa858703ce221444d87df2d7a592c08bc11727353076025937d1c35230e0ca93e90986230a5e2d39d090d2e6603b8d4892570c142e0488b88ae4ee20a3c92b028e391a415ccbd10274b3c0364427886a4f52036d045084e01b4415888b1026398248bc3e7122e15c41b98640922f0f9c1f2857108f234b4320481381ce2f140bbc1770112012c073803f088a0f645cc946902ea1fe43fe9361122e221444987f510fa161c2bb847b2b225af4034806b0dd6204a5d2c54917492e66135804b25fa42d434481a91f965a5c011801917324d84a5e85710ffa19043fa887d06e649825e2c089009600fc22283d91a06341485b946902ea4d8448b87f90ffa161c2bb847b110a224c3fa887d2b225af4034806b10275bf49ff864d02560794306912f0fbe1a7c2a48813174b0654290488b80ee375c6a38dd102ea) (ReplayFast.packedGroup 6 0x5b470b580782d205cc7905805aca64182b7dce7f0b0a392299ac041013944f63e88696972305d40b88f4c9717033c62b80ca965b1104b7d4b2981b23ffa593cb2d1652138c26f8b26965b2e2c5c884e116592e2689e835b26692ca65c48b28ab775a1cadd580382e23d42039c0cb00e602f26a0cd41044638f2c00c4811e4d5fc673d81671fb9584670d96111cdd518e20e842b0c8d317ea3197f118be14fabffc7d107a50d461d08350affb241c37f57fb8a2a0ea4b1557f9932200a2aefc4232bbd2d3636186c916995fde0118250afeb10d431f4b89971213945c857f38f364342bf8c41b083e14faa41c3af037150dea419436afdf01dc70794db1dad5a662109698afdb146cabf57eb875e5f9abf4c5090ac15cde37883b12e6d5f9eb8e81b494bf297c54c571dae3a0562bf2c42b004e094252fc5cb13b1055627284e314bd01760ef805d02a95f8e2a29434afc30824058962290d321a442157df92125f769a69556afb7547498b575d805a5d72becc0012d1906be25481af283d4f460b993d0a3a31ce48e8579f80a25e7c956535f80724d7c9c453419152525a8b4c051088e4d02384c70922d21b4431f57d780324b9abeac44103225f4e0549123112e5922be8c041017e0282be7c19d27f15f368c686709d373a6c12857cb850e4a12be4c4f509255f1e3958782af8b10c4263875b2886141c23c81632d095f0e24094eeaf831a1c0ff57bf82c64ddab10c2090535453e22c914e8c3f108430f93eeac2b5854b108eaeaf7b46341dd81b7037a489c08f815eaf4f1b149f993d9a7b22412309c617049907fe0ff86130eaa163432041ff8c8619142c6858b2f4d07de0188066800b07fc00281f69b47368c814821b1bd1368e10e82231b455eee2c2857d20c15ee61ef8408af6f15f482b44b18a5612c235ac6b50d621362bdac11b2f6714bc0dc4fe7833a06447f357b1830a548a11bc311060608dabd7c267183155060d19540acc700ccb3157ad84c6092abd5c4412a3659220cfc45f033e5272bd4d403101e5a4aa3cc87b28f145be0b3916eaf4b0004a055491a9ea52428b7d16f0ff25592296c8670a595e7e9a69508a26b44d4ad1546580965192bccd4df085a4d5abcbc08925555e560118160af2753ec3f9887b25695e1e38d873f2a0a476a3a1c7430d321d1abc0c5d70b755dfe1d0918086bf0d7c086577d8d8a46749f9577b91322422bb9c25f18315a369c4880f2c95560e05f92aea4ef033ca52513f806244fa632c19524ed248e1328c6485d30ba44915111889a4442a69c34129a54f7606f93dc8a5b0e8c29654e5886a5392a80c68b2b05049e22a950080af015c09355e98c3a5a32966c11b2599497e0b6925ea5ab0624af441e9807607a22c0c58125a9196e224865aab2f0104acb5477887251da9f7c42d27dd5dc6395842eabeb04b4afa576f8eee19baa74c43b29d246dabb4d12329b95d6e06f817909a6063c0ad575980a21dec22a93418cea19bc138859926815d1e1389298a85b112c045912310be00349c45277a7d215340b2812d24ed507e02c942c890b1814224865686bb0f64a0f41af835e0d742425745852a06b42b6574184c2185c2189358ae7700e4a1f48c1843a24242be88c12e4d546e44c951b112d5c06b80845eae7300fc2bf8c16a49f00c492752618b164982b86c3e7117a13aab85c7fb2e1935ee96b8d7aadfb030406c54fd843653f2488c91100cd5bee22f944926fd5bb6911805b051a1a0c16b977a8d6f488c02f86b6a75300cc3fa887d27515b7e2a99572a8cb10eca3256dd84ae07e28f3d25d23ce46dab5fc66f1152489ab5ec27724394fe622693f8ad1b0974b4656b3a6de040a222c59f0c0a111432b56a586f65a5e1b2824ead1f199c1dc8784ad0f096c82c56738b0a5d1ab11c3b7053557de7fb901b09023cea5f4c39d17d1341601c8d04aa3315fca8c4d059a0a025a424d05904ae38ca055c849015523a615c88e8abeb05cc9c955eb83464bdc88f940286b7135c1ad55e5817e56da659c02f19655726b698506ab87115433c86730ef61a5aadfc0d90191569e2b88640aadf134c1ef9672aadb09bcaa15523808a4ddaa8dc8292246458a452c17f1149028e0c580a2aa0f1154bb754eb8696321aa72c26f0eba54a2a21c431288515b602a9622841f083c2b685bca9bb0644a0154db80ee041aa69c7cd0bca1c2aa66c3410da61f3c38654bb8bca45a2635c6eb0ac631aa35cc6b90d521242a41d48321a2151485854838a8e152c8535437a1b242a42a890c8a81b0a5493f488d809610eca1b845e910f221ca06888ca8bf22643fd95faa86b451440784628e3f02e41db80b68a5b1c7c1a745258a5a149421752e588621d6ca9452d7887651aa94fc5552e7549be36a870ca48b520cb405231806e096c88e8411268d486602f845307f5470e22091f8a1ef5abc22e4ac588aa496a55fcabf15893486a45880f25ad32de10d916685d30ba417583df2bd5328e30884312929315e03b80d8987300dca1f489d861a346a04ac89d053a0c3404a80d9198104ee17482e72845025662b809504e2227417482e704ee48ec69040958276227414e824904a6315c2208095238602b440087fb109a226415581c908c10256403880d22461fec4268897012a0aac0e78460827704ec61c40bb88b202ec8854c45a462))))) (q (q (q (ReplayFast.packedGroup 6 0x70c1e9834122620dec1b18b131682197c3c3852f039a2f3232fc3b105a21eec0e183d3063e0d041ba836317820df45e986cb22622c4c1bd8b4101da0bc442888d1146a0cf45b88305060e1ac4396872b31422f4429c864b0efe47cc47c81bd0372026c31d8bcf015e057c06791a1002e021a29cc72b0e5a0b443dd88910a72627a0e1c37d06f60d8c16883b10f760dd40e189ab0cbe2f045ad8b4117a60b7419280ed2c6e214459886b10e5a1cac59f8bbb163a2f44c50830523c12cfe3dd82d10cce2cee132869296635a3c3c28bbb0cc22f4458ec6eb1771197e168865e957303b4b1b49ab86c60b441d887bb2262070c589865f868247820e1c3b10f760b448988ab90f0a1984b47878706fa0dec1b1837507a60c7c19e8b5503862d5c32f81bf1355070e58e8b3303862efa58ec6e705ba2d3c5a18b3f163a2cec5918b31164217243cd981912064fca5a7c6c505ba1b9c07682f110a22d645b78b4f16ce2ee6103981896b31b1407682f110a20b74373989d16b22ee4101981896ab25b457c865f03862c3a57fcc9f0b4d197e32f8525013602ec0654ab986c60dd455c832706662c1a55cc72b0e5a1ac41bd836305a20ec43dd837515fe0f4c182833d31422d5c5aa896d0ac2157c55c877f0d252d560df8b55169e62745ac4b5796662be459f8b1d164608142e486c505ba1b9c380890303de606459e8b310c6e2d2e333869295ff0dec1b18b4b03862be40e38b1c838707340e18afe96970d8c1bd8b3b16ae06fc5874b378f36138cb134b2b96562d2c0f78b36964308141038b20964f27744e98b272fe5628633094710b820f7c227989f885e18ec349589d8b926262c4dc03f2d2158f6b1e8850b1331b14076919d194d625ea038ca6b12b179c20142118cde084433a52798c4249e2c0fc20f0b7a0f8c01457bb8882546c230528b8c2219ec337448d891a123c9454b9faf76418a5cdcb9b173d4bae2a8981f25d5624e1439750b12361cc8a7588f8072563ac46c5712a01622e22091ecb1132fd45fb879d17ad621e12c9346a3d747acac758858cf65262c41d45f08c16206891860510be00348a2587f8c2e09943f1587d84ca185c8a898732f4161ee13b8cb6b0f322641298ba2b0ef19fca4c58759ed23df462b8e99176f11049294bb58eba1a1c3204bb3860e0c0c0de4b9d81e60bc25cdcbb3173a1e3c5cd4bb38f2e1e4c5d94b9f976e2e7c3ce8bb4b0e713242129260aa531d741329528b0e35a5c052586f875a0942c36c42b083a09bcc35d8610c8961a6c30826f28c5619e1b5824eaefb0c9cbbe58658db61242c31c2410e611d563a4875524b161863a8876324b150860199420b0bf077c1479654b06b086c0189834af23062cbc8585d886a01140bc91772f0a0332c2dc571182d5c3632286430e6615c4b86536380721d9c3f1863f04a64d8ac2cc3af03792b061b78ac08acb1b1c38b85650d3d5f4e22097d2a61b12041eb84e9116e22ec42f887d0c064c34921547da4a22184a3e84eaaf0b09b490048ed84be5e12472c25924ba2394476912310064514000958eb0af1484138876b0ce9615602c8401010d4d6e130935b22a1614e302911cb0a31fd49c0584f84ae086caf3584d84aa4d1ac25c0332c9d612606f8179008a51e2624cc490c8d611ea01880f1211611630b8435085d610e3db8784b0831c6c1a84c018346554c2618c00b07f21e443e94df1136150cb494827990e209c9214b8986ae093c0f08b888247048c0de53b1885a1d849d857c58ab25f12c1ec04927522024a9956638e3e06e293ec03324f94b7e0249662a4fb4b7ca7d406380c616dc1fd445ba4fa116ac1dc2672ca960e62b8931aa6b31a1c9ac5837886a099cbe85835809253ec4029144909f09dc47288ed23ea013c45a884f113e444415587992b455bb622c96ecb067184433f96c0ac17582c05b5831881a558292dc6110ab615843f6c4550cfa496a27cc4e301e61fb2278c4f909e1589e19986bf2c4d60be1a087cf24dd2ae62188ca315721492039c073019d5fb6361846511b92b461db8ad08d331b54b3e44898d321a6c24449298a360ea4bf6962b116224a25bcc1150269207e08a846501e2128c40f8134914f1b545bc47ed8d920bc442b87ed114e247c244869b0e815f1ebe391a90c89575e11995d6ab9309bc0c587672b9160b60c5959cb057110421f8e12ad6b13dc248552b89ea124244ac605089a22525fdc05f08a634725cac45300be55842ee83fe96eb2dd45ca87930f3a1e7c5fd50b78f1e292a420c841121e5902055c277089a02aa28cd123112e522a027c43f0c0a239445a96b511da213c89182772222451405682ab2c060e7485b8519009e1c74a955829887e1814b5a912304ee44448a280ad0556580c38a839d216e1464027952ab04f02546795505869e54143a0582589c61d02124c95f0f2e256a09dc13b0491608e13891232a65608622080aab03f239c230581d8a6e0eec09287870d6612cac0dc03303da5702c0cc3a50226462aa9fc0492a7d605e33987849fcb059c7f251cf87c610ac2c985950d0e60421f4c039239e0fa2c0ac3e1083a141c24b58138e624962c08c41d0c8a1652c07c3ad05760f4ac06c3ad057a0f4ac05c39f069d15a62b48e48ac230ec43c34b9187621edc1e949179722245c70b4f299e525842c04ce271c92) (ReplayFast.packedGroup 6 0x4e340968fbb2bfe419c01796de9bef30640bc8f1c9b0b337c812801b19de109c060826d27ae0f7c6c28eeb1ada00cc0258f97110621f43fb889b26fa4fac7528c191e1d361666f902519de4f5c1ef84411b0a37340198f971b3721e4441887d22461fdc44d927326fe071c22e4d858882337c8128cef27ae09b400d97851bee3e5c019803d1b0a30640bc8def1b36546c9f54df780a25a34214842310f2220c43e983f22461fdc44d8df728065a4c0e395369f2f337c8128cef27ae09b400d842707be10ac20e83e70ae2190c34482cf080e27a4699c1ed139933be66f902519de1074013801b1a6603141349543014a058c0c2817f214a4b9c8788b011f2e42f47cc50f1a1e242f487950a59b7a3b7478ed06728ba3eea75cc1c7038a28fa5e6c42b179934ce66f91d299df107400d93ca99bf41741ef8cef19be527c8524cdf8036580466f8cef053a1a5c349864b0876117c44b8885113e213406c842b083a009c00d8f1d1a6661c47b38429004a094c04c8363015e0aac0af82712bbe16642ee850b13223c3c0b48eb89ecf107400d80a106f6027a78eccdf19de0a7434b841d00363c74050809f12920e04ae785f51e67250c4a881ef12753c76677829d01b203347998f67139a01e44b881c503a25ea478e4f678876117c44b9123053a036415191271e3b527c78e4f33853a33bc06c80cd19be1a5c21d845f112e448c2fa807b0ac23ccc15191271e093cce4b281d113a534ce51c91a10bea17742f88a411396290c5238cad995a23e2677c09500360f7cab693252f624ddc0b1817f19de61a42b88d33212e2c047b34d338876117c6718033007a3e246c28f33017e546c7524cef9a6633ba66fc09500360f7ca63956d30da5ec46778cdf1a6734cc1858c78a98f295c14e842b004e2564a6380d9019a01f403d89d912f6534c04c89f9054a5a5c52254d3883a006c01280a5133a06fc0e589bb148a0d8c18397eaa98f256483b94a70132095c4fc54a7883a006ca9d53d5806630fa9e2c57119c54eae22093a1807249962bf8ce2a47710ac20e826b30d547ce3718494a3a7409420e801b278946e610a81290101468e12a973aa33b0f7c2015165a24a48d2895c6d90b1d08be01c8163085610741298387045e025a67ec45724c904c60258033262e21e44419123110a1fdc89394030a1601ac03483a50226081409892b2987f088cbc94c1f808603140bc809c97d7045419991a30dfd279e90989e6860f0c1c8e94bd380b233f25e8c4cd27a92f3e30b835704ca5e541274bcd804e093a5e4c6df13d52f0643e889b2d252efe012815b06de05825ddc35704ca531a5dcc0332a3d146628c91b696e351f444c4b6f896e151cac54b6d887a5d5a5b3c17123723d325adcc3f29c2307a5acc4b716af1204ac4924296ab53649214b4fae8641125a1d7f702bd2d0612c80ab04ee00048b24293852618741a98250967f1afc38a98248c7703c431d4b3d867a0b348f04b398f1e1c54a534b0790e62c1a59bc33301da1b148ce9516809f013c3164a0f941e1e745064b338666468c4104b31a03e2cae77f80771bc12c9e8108b239e0201dc6f144f3b04e1b7cc4a849109e649b2238c47109212c8608d83bb0a5e06e48c693ab0ab920863618700891711945bc882109152c7635f879b0dfd0ad61d682b507a512b609284ac962b214c4829516962702c40654b1182d25912587c6c10df92c360c6959703692c1e1cc83c49607300c3204af98da6534a4d5d63d0c751cb6bb88bea8ccb1c6c59b465fa74202f231dc3252c6d15ce07980ef12d514e68959636815f098c05744f9807e0f920e1c4f9130902be16887bb015e032c59d8667017502be1bd83630f760ec416883d3060e14e405797e730b2009429a91f30136032a057c5390cca199c33083b105a21eec1e98341067a0c7c18381c322620df41bd836306ea02bc32f87870a6a14bc29b857307fe2fc439689ab013618ec5c596e515f248ec01181030e552be691d8023020641147238f4b2afa40da4d5c6670cc20b7c8f98507004a006c081877f133626144ca896113122c844c585c9022a0e7cc4b477f9e5209bcb7e98071e9a05947d8472d87621eec168836306f644c41e983070a72197c3c3852f0a6a0d0439691f312fa267c0e68a808e5b14e405783b10f760b441ba836306f644c41e983070cbe1e1c3338573013618ec34b80cf17165b941a0833d010e179c91d802302062cac395d6191c8d197e333872d0efe26aa29cc3b105a21eec1e98341067a44c41be837b06c60dd444887852a9214e428685350a6e1a8c012801b083a057c0818507302a197c510897d133e2a7c5388a6701da1b2c0aa97748cbf2c9c349863704de3ca427cc98b03de26620e1c7bb07620b440e183d3060a13e433380b1053513e632f81c307620b443dd83d3067a0c7c183913106fa0dec1b1837509f21cb43958891135706e40af802324751cae16883b10f76070c1e983050d621cb439598a10cbe0cf418f913106f60d8c1ba877f0a722724518896d142262744c644f98f0e1e1429a852f13562c1c4b68af9162a2c0c58791f30f3618ec27c81ef161a2c448cb86df0b2926ae4d58b33039a2efa4d5c6610d8a26ac07681cd05e22db45e488530b92241465349ab931a2c8c8f9863b03de1a5c59c85e71679197e1d882d10f76)) (q (ReplayFast.packedGroup 6 0x17b431e91890b1a10ac1f1802707c25e568c3824e8b1316248c489cb148a589e2fa8a38aa571b6ca9545ed8b12462406d96270bda3e242fa91a0af272a843c98a9eac4f16248c480db29b227642f889cca8031e743cb8aa30c722a72937c0db28f21e743c995491541261606d8a49148e1e3c3cd8a4b2a9228fa2f6c42b083a17cc2f6863e923b0324b134589a312162446782650856107432285e928c5233e215802706ce0df412745898b12276431c8635138627541bc81f3138d176e04084048b1346242458bc101b627744ec867b0b12276c3c7879b13be274c1d887852a921cbc4d289c923c20cd44e39401194d16268c489d913ba122c311842b083a176c2f289d70c8e27542b186c70b12233c48e834106f60d8c4c289c90e361d14272926f139d5c4e4ec833d14895bf63cd8a3ea8f31e743cf8a80a34b25f43ce896ea313122c82b4a1d8856009c132824a8e130eac128448b8b86122c3848a1d231218e431a91a507c60f7c5498a8b13f646c40f689daa34b1c248c498270916170c5e094790b964694b72c6f130c1577e33085b8a34b609c06d96e50f2e59748d289d72dfa577c34a56fd867a23a2b72c3e307be2a5c8d889deacbb0f8c1ef8a432362272aa3cc635304e2a1c8d2c6f330c1462650e87090916170c5e080db07c60f7c8c491a50b7216f433094792cba172c546878f151d5976188830501b62a7c550879307a6291aa3cc42b004e0f7c2e183e309161c2450e9189234a16e43318637049546961ef8a930b962a1cc4a8a54a3132874384848b0b862f0406d91891526474c54a89d70f1e0cf48f08a96a3130f8c1ef85b907c60f7c8d8866113b627743c789de943b170c1f183df143a16f418291a494c727743c989de943b170c47b8709091628745318639231227cc0f589d694c7170c24580db152a298c54b879322e6290a531c48b0e12170c5e0842b083a298c5218af90c8e02bc4a94a6391ee287406d801b004a45b4b2e89790212298c07883c31e6943ce29484aa8e13170c2458bc107c60f7c54891b10b7a0c1418890f314be5b941e98a448917122c38497132dfa170c24587092e2646bc2cc8bc115122a64522833d28f2036c215842315361e3c96e8239153a0c441049816a35f46bc54c57138b8643cc1a08a448e13122c2e1842b083a1c24b8957578b8e2762b89c48b2dca5bf62e28a98adcb0ef406d96e50b863e24a3c8a8aadcb0ef42e180db0dee3e2454494798c7a3cba9e5c6f117371c8c92c46f9948e1714520448b9782170c37c823b09162e6c75c807d12a217144ad52e78856108c59e833d301a19e275cd3cb14a52e6e42386f98916170c1ef94788917170c5cd94c71d7218dc2cc8b9b0b86531c9c5863507c6164c96e86bd0dc21b7c24585c903d62882245c5c301b60f7c4ee89db29b2271c4e7878f0f361be44ef89d325ce0ec43c38529080e01ec4e8806512ca03c424556df8b922962acbc4df132d459e1ef807d080d2e6eacb8c030c6a18dc2e18bc101b610ac01383df04762e6c7f996e507be08542cc842b083a006c211867904e2459c72196df01415b96333824aac4f25744ad879d128d2e6e5e095971806036c2e186350c6e10ac013824b04e20a5433388e9067a2e6c7fa94891d752e6e5cd85c30476006cb1393252dbf01f4b1eca5914b61e3c52e562784aa3914a448e02ab2f170c5e086948b3f0f7c65c859f19b9562e5078a02ab130f7c800859f1fe5536691d89dc9d733ae449d54c787c63432a3cd4790806294aa3cc3df0b8e100c4e653cb8b8a2962916ca99152246be2e489d8a1e710ac20e91af0e161b4c31f46a986021aa43854bc19782036c215842321e633549168cdd0cfe53fa916c3df19721bc4377831b0de610a421180250b3e2a4c54b878f0f2e1db454a8a4319a20d9c1bf922d00da5faa879cbc10856009c87994a92795474e8e98a94a79709ac215841d304e618432383e30b261b841ef840325cd4e2e4fd89f30b92270a973c9e9139a4aae0f58a14a477272c3ce89daa3a72a4c3ce8a42a34328e452c879d14b52f0606d8689178243ce186923a978310ac20e826b0c8a1bbc3788bc121e32a7454c879714892f061b38bc0a14b0b144ac4f9993b23e5e0f78a1e9f132a6c54c879d1489341e6838a7e9a4f10ec8f64d0795361e6c54c4c79953a1e5c54c4bc18856009c130824e884f2a743c98a9a81b70f7c84784271cf242c404a842b085210742118c7920ba00e421c8d071a4e036c96a84790a862f041f24d07a162417421c90d098f3417485884390072022421d8095085210741f183e12d224aac23c816302e23e2463c8d069eaf014413b86050cb1349620e83e307c21d4cb3f40db885210741f183e121a2349c692875301b53c76b96938b038e4bda5dfc1ad08522efa75cc5c912b53a9621484232c1e15026fbceb9136a07444d64ddb80a24d7a686c6d30b25342e010842305660b2405c442784c60f7c213908320ba342c68696fd1df20144223841d00360294aa1818502fe42ec7ba93551fa1343620e801b2e25342e133841d003602942138d0b1a1a4174bd8956d02fe61a47ba90bb1fa215c492192e910fe064440d8ef926425f446ed4d8586e6093a677c80728f2202266fc4f701fa124a213c01b19be409467784272f0a4f5c13680c11b0a36f476e8df71eae) (q (ReplayFast.packedGroup 6 0xe04524862713c908e6c4b823908560af48c28d851491461615e829f01b646140a08a41173e1ce482c5185853e0af491d98a51482589c4e581ef03da4612b13c5f3148948ee06d8733057a3e24b1382bd01b60a7c399905924765facbf98a40afd7189c0f7918593ca0e0450950f98702619a11cd897313e628c1c0836f0472628c06d829f0f3a1ccc15e8f892fd64614164895a84730a7cc52823921e72a2450f81ef11d3276424c8a56868b0f841ef90f284730a7cc5280db20b21ce411c8345173e17c450a81ef13990d164ea83450be2294a1a2c29f003600848cd906122da088c0408db2847310ac16183450be608e447490f8b1470a7c2158027315a628c1a298b30be623a412558b3b14a27e4544862720b1628e14f98a520b262ccc518627277e2752c59c29f314a270c9b793beb15b036c3ce8733057a10ac0138f89315a5e4ac4fc42b313e625c6c2c387004e3612c4fd89f312e036c54f879715460af47c4842b004e6284c56d8ad049562c61f181eb03da288c54698af8dc21652c56c42b004e5a3c397824e96970acc5a558a98042108c05b80b90cce55229a9c42b004e4d4ac50c0db057a3e2414f842b004e25749a9c0990592032c349836f26a5627ec4b989f31420e04c5498ab8932296ac54ca23053e629454681ef13b9629e36a8490b14b0f8cc5258a1b12e0a7c1f198a3314262963698594b14710ac0139866b143627c54689fd03e6288ac4fd897053e10ac01386d10ed21ca41c3824eb12f0af414f80db131e625cc4f899f31421e7c3cc89a113461b443918768b14362844c5989f26de267ac50c997313e267cc4b82bd131e0a7c00d83e1004a0bb419098a112c2040cc5189a10da2125c3b494ab13261ca44d186cf237626342968850b1470bb4c4f899f312e0af44c7829f01b60f8c1f087330f26268c1c69059230e1ce436a8f4d01e2264ac50d89f133e45b4b3e86d3133a17cc0e1589fb12e0af44c780db0f4215844cb5897857a263c06d83e307c2600cc4b899f0f2e268cc4ec6f130d9625e15e898f300661be1f183e10dde61b6c138752b007036c214841d00360f8401289a10a121e744cf869926de1b540818494afef2a6454e878f1535534e3ca8a98a14b1b6c24a430998c21d4a15ec42b004e429412582bd06120aec4ac50a586120af48524709883a006c04f82c501490c2615e83bd0852006c012830906f60dd41b1815f0e120f4c19f899d2e26040c3958f672fee006c012810312f6287c076821b29a602fc6b957f79f36059479a47098856009cc3743098856009c18483d3075a092a184c01b004e0cd419f82bd08561074c38842b004e006c012824f06ca0d5cbfb42bd88561074013801b057a61c413182bd8e12036c214801b004a0af4c36980d067e0cd4184837b06c60df40af81030e5626844cf878f134602bcc014309b0da603419a833f06120a7c38482bd304e036c42489fb312e27f43c78b4b13fd625e1f1801b07c20094c4f586d853e1c2415e982707c6006c1f0802108460094c3680bd075e0f4c8988309066a625c42489fb313a27f4c4fc37f0ea6261c0818916b13b036c3cd878f13de27fc297855eb12f10ac013836304a161b638482bd01b610a4012967506f60dd41b1837d02be032cc0147098856009c1a0980d0e120b1c12547098682603421580270e120f4ab3ac42b2ce961ae3338250b01326844cf879b132d600e00d802512b6257449b878f0e56257c081833f23c15b56297918c90935a1c42442bd858e10ac01382bd0495577e1f183df2bbd5b0e4ee8a8d2d4b07bc51153bb93f2349654486271535297e52f8a8897830f8c1ef8305067a16f49164b6781b610ac013824b049e603c3338367068261a250ecb67301116266698cd53006059c0ba8fb520c20d6c692848f24b1122e21580272d490a7e06d8bc109160a7c2c48a1d075a44c482583d30aae0cd49dd836530d54eee825801b004a4ddc0818e4d27763d42a31d6c32da916262c49827053e2f041f0986b06c60eaca3183d306120d648d9586b8856009c132824eb0d361a4c358a850f1e2a0ac35c7950f362a8ac34ca9f15421e44540581586c2093aa1ac0512869280e1ef84048b13280c14f85890c7218d41bc93be940710ac20e8a0304ca1912bfbc1030e562672501ca03053e0de42c489f9216f07ac50f4a0386fa0a7a465c6db092d0a7e13298152fee16242458bc101b6279414f8a03148a609c85b8cd530c2518c52494c7148e1e3c4658a4aa16f2794522842b004e093c85b983f83da290285bc3e307c2179431a858d148e29248c390b6b04b0194202581787c60f7c3319106a77f4efc0f581ed143560565e08ff6afe728e4bf985eb1f115fde5e097eb1fed51e6a3c97f38bce17948d057eb8786036aa4bd49715461e6454154978f3e1e4c54254799f1217ac52b540183de4dbc51151898f3e1e8454f4d0da8f22a7c3d08a8298f310ac20e83e31a1a18fa465c6670d2917b6662830d30c116262f685890dde44ec18098608b1316242f68a1d0916036c1f088cb22fa0ee4a4b850d15320cb43d08a7f221e14a44dd8a6f02322164a958a649197036c311848b2312162463c940107c628741ef867b220e232c4ed85f514b1232e1968797151e2a5c360856311955006215841d0c86500454c4c798b1217b406d863518f2) (ReplayFast.packedGroup 6 0xb9436e93ca8b131cac06d879d09ea0bd415e83df1f12577c8e985890b8a2a34c4a91a08b1308e417a80db057a3e2448e85891c991cae27a80250472058c214830902be0bd415e829f01b60f8c1ef8a47144e1b9c16f88cb1f12292482c95df0d7e1cd439c879b23a628fc39589ad130a0eecc0e852f0c96199c51e87872b161a8c103858f14821be42b188ef207a41a4469849d11b9232e15e8a4709ea0bd4c1393cb0db21b7452088cb0b961714b2e491789ea08e40b1801b004a4d4c08586db19824f2a27ac0250472058c214830902be0bd415e80db122e291c5228a4b0f1e292448e8a0f09ea429450e44f5857a245c5078a13148e036c525878f1492140c11c81630036009427a810b14c5283e06d82bd122e291c525878f26a6292248ec23902c60a7c20e801b014a466c04f491781b60bd4b1389170f2e609c48e83e307c21d4caa886f319aa2a3c2e28a96923b4d4c85289b0922f036cb1382bd0a0608e41849827076a46143b2c3e130ca2a021dac23902c60f8c00d83e1004a4d4c27a87531442042c53380f318c50c2611c8163057a0a7c06d801b004a0ed428187652c4e1ca41b6954b021626c45338a21153203cc18490f88ecb036c15e83b50a0608e40b1829f003600945238a4514961e3c524872906da552c509810b14c646b41b88a4103e62792281caa125350ed615e80db07c60f848c383b50a06343452396fd1491140e11c81630852107400d802506da1b6c085850306e2029448b43b587c20f8c8c3872f0472058c14f841d00360094bc983b506da552c3b283710216029450e43b58856009c39783b50f0a624c17a82bd053e036c34b8f8885eb0af406d842b004e00845cd8f8905ea291c524878f0f36292c51f891d076a1cbcb6a87852d1e092cba8929304c6032c4a3491d8472058c15e82f501b62e6c5248a470f3628fc3c78a4b2f260a7c7c490590e7210ac013872b135a61ac4c2472b944e058c214841d07c205147d8838d0a1206fc47a896e85eb08e40b1841d003654ec11c816301b62e6c68696272f261bc48c482bd1f12609c1f183e100420bd45a583b50e5e461cb6a87852d1e0e4c12e94a12526283c129891d0e5653641518ff51d7638cc01b988a8e5708b402b872a96970bd45cd823902c60af41c642f58472058c06d8b9b1a1a589cbc982bd1f120a7c8f982f5071e2d2cb1391f305ea5f92c37c42b004e61aa17ac3e307c20bd48c35793885200940af96d502b5589ebc9879d0f2e2a8a8f9c163085210741f08a1d235747cc2844b9b8b8646ac9a988cb8472058c15e80db00360094465810b0db6429427a8b9b154252de3788723198b609c92c4b9b947e1e546608cc51736292a852c23902c6006c012810b0db60f8424848cb84720af41f089b114260c9c3628a63194e24144298b9d119628ea531c0db057a08e4c138a6314961e5451f84f5147603cc7a54a638de2298a4d8c0db07c21e5c85289b10472058c20e801b2c4e08e40b18429004a52dab4ac163083a006cb13d53b143926c6b138238935326a407989b0ac4f0f8c1f08309313a29ac0798a2486130f8c1f08308a35708e40b182bd01b60f8c00d83e1004a291c45191ab09ea299c9a98a21021603cc184cc6306114d4e1b691858856009c8c251ab87c2619454c82390856009c87c8729150246161c1824e9503299c0b1801b004a288408580f3150143e6533829f0472058c00d80250ed246b436e8a8b1442042c0798a8106e207cc4fd4a819e9a058c214802502be601a451c1630852107400d802515422a043788723304e496436d86dd0a06042c5338a2109c203cc7a643b987c65a5211cc239312e0b0e215802721f108e68c28239312e0af414f80db07c60f848d585711146589c7c48d0d20b213dc37283b9153e2884bc98627230e27ec9a998a903de5364215802705850ee645191ab0ae2589cc4b823901b6461468684f70dca0af41f183e10f3a1e5c551918731420e2a161c2c307720942c36ca7f0f422a62b13c0db230a228cc4b823909f62a8437883e307c261b2550caa1150a1e5c5404aa18f421e6455048a3ac4e228abf5ca9d0f3229fab13c6ef047244ee1f183e10ea60c0489d4a6387c60f843a948a3a35615c445188e9b1565b0a451d1ab114623a47cb4a1983de2862474c29f20b246ac313989703de278c9a98942914723a48d586c7230a036c3cf823909b6625c14f90590e6a211c4e389d314c60b7427b8345139e27443768465090e228c2ba87eea357461411c9897057a0a7c06d962723565facc528a8930cf588452957eb9f125364bf58a8d0f3a2a2abf5c5e90281589e1f184fb30de5a6c53b87a1151546aec4b829f23562a244a89353277d58861ef923b8be2100a8d5d897057a0a7c06d98a51f1246ac51081eb13f64d4c4ad51ab81b60a7c8c298a5312e1e7451198a103d627f28c2c2bd053e036c1f191850b2a050436c97f2a30b08e4c4b82bd01b60f8c1f08a412476609cb108a4909f628fc8c289cb2356291c3ca8a4b0de21d4a8c2c2bd14825884524829f20b2625c1c39185277d588614f923b20b2625c15e80db0c4e2794bf58a470f1e1e6c5258a3f2c42589c4e55621b12e0a7c215802705860dbc9a9825131520ee61dc86672c415fae15e829f2476625cb1388471395589ebf59058a4770af45225185870a)))) (q (q (ReplayFast.packedGroup 6 0x109c19a83d2884f10ac21483150756604a1dac3e111e90e66188830505a20f4a15cc0db05661dacbfb83df0572296c2fa84028573036c159876b2fee0f7cb6198952c790ace9b780db05660ae409f94cd21e50ae654d879114fd0ace1a19867027e1c4409f91730be627349b782a183de285209fc073148a588451c407381b601cc3b587932c4e109cb108a5a80e70ef406d8073154604fc7c48a9f05422a3415985c30b8a577c8e942b380e62a8c06d813f077a2a7c19682a1151a1b041598aa906110ace0398aa301b604fc68683bd153e0cb41508a8d23420d1453986c10dce55249f389bf146e0e6c16f811910b6080606d8f8907c60f7c10082b30b8253648e985f5040e1a5415c958a86133e2432586670cc2562c8e9820711dd0a8609f80db077a0a848d042b39f12081410191d3302e562a150c13f01b60ef47c483df312904fe039813f06862a6a13fc5eb233904fe0398a9b00e62a3409f85f32802277209fc07311ee23a2039c0db0f3e04fc03982a104fe525c1da968f0d46475c184427f854204fc039827f07320accb10981714ba0d14b4786a30e261cbcb3e91d7139a29345298971149e28a452a8329040a1b2408a86ed08ca0b7c1cb912c85670e641598a888733036c1de83e307c20f7c60186d30baa59f41a1842714ca27644bd8a91068a461c36483290dd608145378a33022a0b7c1cb918b10a246ec50f947911ed0a8609f807301b60a841cc827f09321394213962114b91396215842307be0d14b6a9549053e1c4c2c484e50baa0d0c339458988464674b1085e12cb113963258a57139a29345298a4f14521984364846505be31ac52a44998932297414f86a323ae295a1ccc0db0f3e1392184c399061113961da884709ca0c26184834314ed139606d83b5073317c4528430993a623dc50c42a1827e01cc1848847027e01cc18482a10686588469989d503d64dbc50d427f87c21b5413f980309210d0e2f294c6861301cc4dd82b315121b4cb3e81c512f50ace52b849913b24dbc7cb42a1827e01ccb108991027e01ccb108021084602f44f482a1129109fe1f084f7314d09ee1f183df14aa11d44e6407381b61e741de80210846267c7c4962704fe01cc51a872f2d1e02f413d89fb12b60a861648099019509ee21580272c9901ce13f80db077a1e74215802706961c6c1a191a500e60c845108381049d01ce06d83991a1a0d2c1de962706123e24039827b13f60acc59d427b8856009c129824e80e70e6416f89bd07360ef47c483e308460f7cac5895b00e627ec150980b10d621b42df827b0402081c2e091d284f720540cb827a873326f41cd9627077a3e24211864b0cc2199c8e9958b040e256c03989fb0542602c434827c80e70b2404c80728687036c3ce827f038a26f2184c0db1f120f8c1ef86eb0dda474c53886610b8214a4188878884ff036cb138d0d077a3e243ce83df077649bcb6a852f303a51c43258667146a29c48e98bf12b16440416f871b040e0d0c18480db077a3e2468696270a5e0eeca3891d3040e0bd408d8143037a476c05398a910da55e42df94d9054609fa1a1c3bb0a5e036c3ce96d5146a49bc333910107be6074a388bf114e22c8406d879d040e0b7c184c97d06560454184413f81b61e7409f83430732072c4be439982c6036c1a18d0d2c4e5e4c3ce82f5038226f21a1c163003600941a1869926de042a1a1c16300360094b594309902a21ac8c142f587765ed214fc3bb2cad04fe06d83bd07be0a7c184813f09ca100c8d0413f81b61e74249813f05ea288209fc0db2c4e0ef47c4879d07c60f841ef82dd064258dc42881cb234a047453884950dda1a8c36f968f1516562c1cc81ef29b211d41a191d3027e081c8c544e582c6036c3ce8429083a142453384e5294e38741ef8f5d01b60ef47c482390b123e143448f3d23463daa2c4c8ff04710c2614f936f0b121cd418487658bd617c42fb83b99f322a22184d36f02c60ee424983bd14ae17cc2f283092a7a387239ad19d0e6916261ef858908061cd68b681cb12e1162614f936f02c60ee4249858909ca29942f88a4c8b13058c1dc83bd04720f7c7ae839304a65cec7b5429f853e4dbc06d8d0d05ea15822b9c6e3092d0bd60b18429083a0f848d5429f82c6036c3ce83bd047210a420e83e307c20f7c14f84db0a120ee47c4962714420b7419086cb01da469408e8a71092a1bb435186df2d1e2a2cac5839903de536423a834323a6081c09f918b10ca245446c85850afe1d14477871b0c964f9451a413f821e04fa14fc0db05ea124c2b9829e861313941844573857a5884b3e86d3108e0c240798a148613298450b81ef139d0bd63ce8a2101e6124c53342bd8ae6285c0768972853f29940798a1e84730bd414f823902c616241dc8309057a0e341ab96948e575fac522429f853e0bd4377913a853f0bd43688589061208e40b182bd053e10ac20e84230ed2498c394838904c628722c4c30905ea08e40b1801b004a042c34c810289eb0c04bbb43b9885210741f085090daa12521daca9b0f3e29fa184d36f05eb08e415e829f01b60bd41848589076a3e2454f905909ea0ee4545862713f6466c4ad44f582c60e321dac72b04720c242c48a3509ea00940b1842902be036c451910f137a051464093cb076a1b743b245898e5613d42c489171362) (q (ReplayFast.packedGroup 6 0x10cc051440b866620821a0c34117210ed60229248875b0adcbf0406388a2018a09dd48f0275040639981008757103c9ff43a385c61f821cfd74d0ef90cfe223975881ab0b8c06a433d8c0a1602191c7d12a890c7e21093ee85ff05cc58042f5805e5a0a163c43f2d9d0ace22484c0853f0f649f6414592ba040615980db053e05146839869020210ac01382c716ce4f9c12742c781b60a7c0a2802700360084012895b0f36253a159c10101b60a7c0a298691a0e10a420e801b004a0b1c1bd80af06ea4784c0485071ece0cfc1b1810302c3057c794414582020514159833f0abe058416391e12ffe0ebc7524161828a0404159833f301a05841ef840b0042009c20185dd0426101403d855f312a0f84aaf9827023a257c37883b123c214bc18e868300ae1e1435182f7277e24ea159c1450202047415982ff13020bd418f89ff06460eac1b083d3144a0cf40f589de8647047408082b305fe26045e6831f86f606fc4d142ff8566051408082ff06f602bc49a81bf126d0bfe080814502c20bfc191967485ff2cf400d802107be0e7a159c161028a040400d802107be0acc17f8b3d063e0e7e16885da863f5e4c19183652fc90bfe1598161028a040408e89c105ea0ebc1e9833d066a277c512831f05fe44f42f381ef151d0bfe08e801b05fe4ddc065895e863f06b42af42b3828a040408e823900360094159898113820ebc17a830707a606d406c82ff066a4ddc4d18a25020603b4b0c8e1a85ff047408083d3067a277c1bb8a2506f60bfa17ac2d112bd0ace0b081450202006c01083df167a0bd415983232fc90bd61688081080e24e43419548828b040408e8021153a0d141cf86e714de0c7c14e83a3143e0d841bb8a33133a5e4c38482df028a25ec1998115037e26ecaa4852f0c965ef40539223051a0b2c50589d9040650520a2c429083a0ed417a85091376586c0a28e2a874705841ef8405074625ec0b0807b12b10e8e1cf832702c20e8c4298905194e170c8ce43a3ac6e18ec07380ed14ca5e244ce431f8202047414f8a9d076201cc1e9831f067e0cd4b89897b143e0e8c0f58ca713f224141bd8853157226721d1c5c317810e7e14f8a988613036406642cd8856009c15ac2c50495058652b8101023a10a41f08021084600941ef8309067a0b3459e82b5060e0f4c1d783ab138202f40b0972b2c290c260808309139a252416880af23c227a419a92aa86474784182842b004e5a3c333872f2d4e093c05798a886130a7cb1e80da85ff07ac4ff429f820204741a0829f2c4229748f082d112910a7e0808341023a10ac013870d0d462a741d88b913126610a100d3bf13aa271c0f989c2827f0d84c09410f840608145044101827e01cc08080db148e1e6c2af8a3e820301cc06d8a470f3628fc0808a13064e1b2c16e811d14961434294852f147a26b408c82ff144e1c6c087829f12de468410088e3147613dc2b0420181b63e240398a47064e1b9c08e8a4b0de208e421483e1115622cc45888532b5224348dd8201194e15fc51d84f314810bfe08c8073148e1b9c06d8f89023a292c1f183e10e5e461c9f3968f0c961984ac591d3074a081c42e82ff11aa22c4a5788e314821b7c51d429f80e6047452580db148e1e6c51f8529147a14bc4d681190a1a040450983270dce3e2416e810f19be28ec4718859115622cc2e197ed2b52577c2ce91d2821f0d2c1c68101823a01cc52586f101b60f8c1f082e526de291c35f879b147e04044c7829f24b2461c3898a27061228f4087850d0a5e26b41a88119037e21ac4b788ad076a238c51d410f80e60f841f1811d14960a7c8c38a2705be4dbc52386bf01b61e6c51f81010de20b9492c87132f261b9c7c48239064626b44c283bb05ea06dc32586670cc206e44b780a72b16474c0878333073e081c432855d22e2247c26d829d0e8a188c06c432380e64dbc52386bf01b61e6c51f8101131e10a420e81bf12de0ed4284855c86130f8408e807314964dbc52386bf01b61e6c51f8101131e0f7c294981d220a26b40df896e853f01cc9b78a470d7e036c3cd8a3f020210a420e86e32fd1040603980db023a292c1ef8101147646841a28a3d06461a8c370829f148226b408c840300e6291c06d8f89023a292c2e185f529b20cc438088591206143446883090f050c8e52391a1068a28f43738f8905ca1bc41f183e124b2461c3898a2705be46742e197f30bea177452094d923a6158c19897ed2bd904061f0810109ee15ca15cc5e90c6e0502159c42b004e1cbc1b1968f0495047603980db0ed60accc3497f705721e3c523849901b61e3c213811d075628841e9836309ca27ea08ec0db0f1e288438a86e9085610a40138025146a0e8c2138bcd06f6267c0af811d13b60cf4c068250823b0c1c36582dd07be0c8c1d68a0d040616241e983af137a0d444358855102a06fc5ce811912fa299c08e8a708b130b74181833f12fa03b4b1b8851303216248c543ad86460b741d69817301a2a4c19f820512fa03b4b1b885110ce462c1a88589822a26f4538852b0371139619e81eb13b51266159807301b60ae43c78a470ed65fdc2158027066a60341b08250884f0b444ad42b980e6292415c837701b60acc3b59869084e10a420e97e8884f0acc0398a4901b61dacbfb842705a22572213c76b304e01cc52482b90dc6) (ReplayFast.packedGroup 6 0x1f4cb6f86bf05a21bec48191d90cce0a8450289af259a02c404380cc866f14fc52d8101066e0e6e3e68a56866f29745288a4f0a22296c38a81010f1a29643e98331302e2c745028903074e1dd217dca5b14ba04041248a51042a295c3e6827b01ff14fc52c86bf02021e3452785110736249c48388ad163a1beca8b871105f63ae450a89712a220cdc07f8a4c87371c54080878d010a199c1508771140a26bc32583ac8493092452b42a18752146cb1542498492273413d85c914b20a843c687d10f8a1ee451c8a5b14ba0cb438a83238ac6199c1918a04854309244e685c914b209ec375982701b6040452d85bf0542294c75c8a390d820cb43cb8a5d221e45f49e589af140a1b74a50839b040e285452782dd0232216a2e4c7cb108d158e080878d0d7e5ff44934323873a1c54080878d010a0f841ef91c70ee6143432584ab075a293c28d89ae85431f141f183df08ea0214167856125ce1d9c3494249810a006c1248a5905420a742e4856314b61f1406d85e3147215841be876701b20c8a2f1c797054629748be8a048ac7092452c8a530b961b04373821507c20f7c080878d0fa21ee4b218a3914ba240c151871511a2476450291c7302e14342fe8a550956158c2d48a4f093a345c3f745c98b7e296c08086bf0f1a1f443dc8a3914ba0a8c1528715073a28144f498170c6e29543c885c9142a5904bd389032e32476430287728543092452c8331054216fc52d81010d7e1e343e887b9147229741ce8be68bb70f8436f96b48b7f1b643cd42a18492296452985cb0d820cc4380890f232a0a8452d81010f1a1f443dc8a3914ba0e741e242a18492296452998270f8a036c2df8a390f2e29749e586dd054116fe3e28085304e0f8c1f082d1194a0d0e3a9856084931f2c1a1936f0542294a042c9590e1209240428948849321442f1408592b20f7c201840500ca17d42e185db12b6252c124893b0d8602142df82a3233d02160428959304e4f2c36e917d07be100c2fa989511d3280450381ef138909262ed88e90492036a485c6350bce163a37cc5c3148e1be452085cb2cb90c0636893cb060258322dec3e307be16f247ac2e50dba1aea474c0850bc61f144ac48dd8a2229ba297c0771a1614ba467c4972a2e1bfc3618a168f370f8c3cd48cbb0da2912458c42b1b0922ae1f183e111d5176e2ed89468eb31b042e286fc8bc7609c0138025003600844a787591156036c042842907c60f8421188eb279648ac4af85e31a2922ae2ed8947010a1e64a5b895e8eb3176c4a380850eb21b4406d87a112b5228ea698a7e90db1b449e54851810a21061f0952a892f03f436d849689ff1b6c9e5449787c213fc24b483f944207bc54547e187c60f7c10885b88f3718d42ca4709ac4225222f1c8510f35176e46780848bab2a743298a90844f0ebc08d97e6821f2a2c2e48a86810b043c4ac85e3003600842ea80850e1217c44ad41459fee1614810410f92b2178c00d80210baa02140a285dd067a25743c680650bb61afc08787e1044e3fdc810919d0bce161454345dd87be17742014227866208142e48841044d043e4ac85e3003600842ea8085028a0cf4087893a867b0f7c3438402821f20fc08786f7028a0ef43eb85bf0bc625641518941302e17540138025003600844a7895d0102583c4a689530dce0214214841d07c2573c4a88f3311ea252c280833c907f1bdc4a387090b8625740a28959114621b44a0433d89be119486690531a1e0cf4b8c410f8bc6006c01085d5028a02144ac83df0fa2625420185c30bba043c3f08947028a25741988959054a254449f88ab03de24dc1c08942821f178c49d895d0d7e05143c685d500ca0cc4b20890b121e20fc8ca8227040a043c5218a870b0207b4518824113e522ae3c686bf0dfa241446683e10f72257c38a8b390e82072c4a58173126a5df447a894291471e344ad895d0d7e178c49d83310dfa240c8ec8959004e006c01080250f761f444af894f084e24e44289191128a090449f86bf06621bf448288cd03d62cfc4a18377126d21b63c680270036008401282a3128e1eec3e887cd12be253c4ad83a706621afc37f890323b2109cb158851127121a6120866113912176ac48ffc90ab276c2e289d490a31434288871b129920861f086e309211f862f1893a8f3f4424128479b8a2a24e2108c42b00360084211802507be0844c0f866e8f230f8cc57478587c60f841728b988efb0e5cbc347458dde1bc43ea472f953229bc4bd8a1f0e5e299239aca991522171454445f381b241322f1c5f312b116f610585e30b7914fe21483e108460f7c25584af024a14fa397c0f117d51c6e1f083df024a12ca388c3330dfd1c3636586bf144117ce2f9870987be100c4a440b9ac1602e236aceb914a91a6637085928ccf194ca5846618e36444a2f9c5f5129117a654f8b0f15190826104962280e701cc0808a48823b040408e8aa28bcb01fcbdc45db8bb6256421580272951176e00d802107be257408089590d1a518a2eac3df080a25222dfc3e307be080c10289412212254a2cec3e30d7a1b1c35f8595151516262898a748b030e5c1e2457387be101c4e6452f87be101c52981ed13d114a630b8bba89e709bcbc844e58d9e2e72260c26b2c2d0a3e19291ba80bb0a3c02e43998fa20e6224cc03907cd109e3c897fa8147))) (q (ReplayFast.packedGroup 6 0xa3c42989050e02170c37c86350d2d0d462968a471426289c4b786c306a258ec147452d961214b43cb81c5130114b65108a350d9e0bc4b1d8350876729140e5897a8633609c07e83df080a0b2c08d83010632036c87880fd010a01f447a8025003603f4042807b02060b2c08d83010632036c43985432a960eca27fca6b14ce1e5c51d431988560f8c1f084230f8a0c64a7f88ea86330f8c1f084ff063223aa27fc3e307be170418087090f8a03f427ac08507be100c202807d0bf10ece15e9874868710a4012815f06e210a4b4583e307c20d0c4758085085200940ad834309ea1f1420e801b014a5a2c0af872906020ecc2a180fd0e661bcc18d84ff018e06f403d807d0ab2040c916810716b513fe2158085085200940ad80270a5913d620e801b014a10a4012815b010a10ac01384fe8687107400d80a508525a2c012815f0e520c04042815b0596046c215802701b643c41a184f509ff14b406544f58d4202141dcc2cf0f3608021a1c4292d160f8c1f0834286031bbc368925885971f241be82cb0ece1582165c085083a006c0528b8b0596092634982008237021420e801b0de21c8c38d83b909ea09241bf9827014a046c5c582cb0401092607e824906021ebc1dc872309ea13fc378871b010a10ac01383df0d721b643b4838927ce092c202807d0cd51da612487af2c691ae637887230e360f8c1f091872c7252aa124c0fd09fe1ae42fb808500fa09241dc86f107c60f843b482cb304e232c47580da8ed30c2404246b9860213d41dc8693049213fc21583e3004e0f7c33385f88d270f8cb4d4249849213d61dc808509ea1eb4164869306e261ba27ac4f50f5613fc2e186f10e461c6c07e808507c60f841ef88eb0ebe0e1c202807b0d72006c012810b18da285c4b9899314ce0c94c4c44f587721c8c214841d0f3e1b449e58769070e13d23cfc0db077213fc37887230e3603f4042842b07c6009c1ef86a900f601f41b8837d070e232c4ce954b057a245c3b486d90f3e17e248bc02500361bc4391871b02060f8c1f08753012a319a1dcc0fd010a0f7c1dc807d08091aa650180fc8c7b0214317c3df0acf01ec20243b989fe10ac1f1802707c20ee42c6863d2f290ee637887230e36080431c83b889ff0214215802709fe1eb48be824b0c72466a27fc0250de21c8c38d80fd010a0f7c203807b0036459c354982709fe042408d873314be080412996e518ae18bc2c291570ace29844bb8a1b10f2166407888851ec2142c74f462f8402094c012801b0212021462b90c31f223c5c15e974f038602647454567807e16143178a61151627544bb8a870c0a159c205820515fd1aa636887ab0d524f2a483c9d313a2144c4d248f58c6a18e410048e18dde6182467c68d0d160502451c17f26ed21461b188508eff58242ad44e593fe27f44f689a7125227aa113c37b003600940858429083a14241b1815f010a5df49f98327120624144338853119a228c27282bd0efe28ac5348227308226a2451c98d13262684240964481e727ac4fd89e3130e03ccbbe47098db21c22439c9a3133e1e5c4c747db84ee00e49b6458991462a7228dc8cb0fb6036a28aca8f144a07bc4ef45118a222a142c489c08a2314544da85111365145628a851b14d921b6506896914022cdc4c4485b830a124a428c3650149211e4ed977d138d1dd62ea8a0a8a7710a4211853f0a751dc652089770396266238dc3e307c223d2384c75d0b29199e884824a8bc70adc12545c98f7a040454d45bf8f7a040404283b1058a0dec898830713425e4c4bf81bf2f6626fa24bc6bf065a4f6437e43478d7e0cb458386fc85430dd4c0842498856009c8be824a82a302645c5411b8db24f2a07ec24914a20a8451c8a5701fa0d1c52c87a101b6125c1d687ad14b628e452c832d0f42021421580270036008401281cf03925fe44d783bb02362c7448791950b0228a40a881b506de14b6058824a892f28e4528834714b21e8406d832d004e006c01080250fae073c0e897f912e20e141b98a15119e28a443988e089131bd447543479472109c1a38a5c884f609c21340fd94ae609c1508249073603f4213c7b310da01ca07ec2490542295c1cd8a3914a229643d0832d01b61eb452d83ad084e2c744818867010a009c00d8021004a073c0e497f9135e03f408d9579139a0a9415189e9140a09043308a28884f296452d86bf14720cb452887a108521074013801b0042108c0128a4d0a02137caa68905234e23340e781c92ff226bc88a96450776046c2448a2901ce0544586813c875b28e41d68a50873728e45288a5d0f32036c1a38a590fae0e6c1d6c1d112e10e6e5288a5d004e006c01080250736293424b81cf2ff10e6e1968799004e006c01080252a9a073c48197f906e614b451443478f32036c3df8a5b073624944668715004e006c0108025222a29340e781c903a25fe44d78971068e046c8ef439ba38e109c2868511135e1c6c52742a185420e6c52b8085304e02bc9e589e90db21b7452981f314290e6e150824914a2297452b87c701b61e543e18a58866f021420e801b06fe0df43ae82fb814a2e2a166c2cd01090ad615d82b4859b0aec16642a194b6040415087bb14ad0b3616680848543296c080878d04920214214801b0042108c52e871505f6273429f853b149e0cdc52a839b14b2) (q (ReplayFast.packedGroup 6 0x25fc4ee8a9f14e62a5451b832d0d861c4408a820505be5562085c0db015e01cc16280fd0bd61f743ea863d068a042c1f183e1230e1af43c683df06821012085c0db015e0214215802702160e2c1c6809917160ac4ba8411d913221ec01f83e68217036c215841d0c8a0b1407e8025015e01cc2f587dd0c7a006c08487d50ed6150c04283df04de13041c6822f0196042ca21967f1ca6386c7308e711c5610ec461410b831a2efc2ad40efaf563faa076c42b07c60a82057c0db01da03f40578429083a006c01280ef0916141c24981038c7a040a080c01b2a86216a079c3e107be14dc25540ef885210741bb8507104103b606d808507be03f4202840300fa03b404282d10fa20e642f383070202047454697372d4a2772076c0af305e2a6406d80af01fa18f41ef84030b86172408e878d080a01942a180ef0d7e1bec4818905121a476442987eb01e604fc085899d12f603b450f413f81b602bc07e808507be101403e84030b861724077811d0f1a1afc37d8905119a609c371882109b604fc3a186230f2104fe2158429192204fa085c0db0856107400d83e1004a0f7c08184951eb63da436f96930c7e2264b7c8f7c81e704743c6837709ee124c2ad80e70a1a03cc17c8333064e58ac58540f3ac6e28944b5962b05fa04d2077c0db153502be1de80db02c20ec405782cd01de1ef42df83d3020227f419a971303d6288a077c2b5015e0b142e180db1a0e122c0aa80f301de29a453386bf0df62414466964506c228aa077c0af01b610a420e850102160cdc24581551eee2674077897a844f089c4c943898ef246ca113c2bd12c203c44c540f3858a02bc15a82cd01b610a420e85011a0e042c24580f3066e170c7bb82bd1326267c5a68227131503ce2e180db0856107400d8645014a03cc73790cd04b2406a1a0c0650e5d042e2158027003600941a0838908ca6054085446588560d041c480272d2d0e2600d802506ea0dec085434181fa55dc04242b582c202142158027056a0d02057c2c502c202143dd80af0202036c215841d01fa17d42f3864707110de60a0820082ab055453489a109c22a0a0aac1552b2e264a162d19d01f90586162808501b604743e8816106f20b345c5846508561074013801b30e1119604c899c8773571c7be438993ba62c44fe437981b604741e7808502c60584a538b8a82c30b1406d811d01fa18f43e8842b0852107400d80250c8a0dd4084837b0a1226749bb836302c10b1607e80850c5e036c21482c5066e0ee4042811d0fa60b44c13842b06f249641c487308773036c214841d0a02108c9158d151a264fdc637438981b60214215841d06c60ecc5c591cf0c8d0de604280db023a107416287d305a210ac00d83790dc20ddc1ba80a50c8e2e2a1bcc0db058a0f7c08e87d3312a1b92162c0db023a0f7c162870308050b1606d811d14061f34042807d06f20b14377842b08520e245c583b30e6233121d9c41d003621421c4c42b083a31e42f5863e858b036c042842b083a0b1432298a504010de6377842b08520b9436b813e866f006c012921e860b0f8c1ef87352362297a17dc12d1ef90b2e1f1912a851f0f8c2f5858e84930b9c394830081b722c406d415185920542087c10f0b96171c549411b9b2e37acbd58d6881b7092408d80850856009c14782cb0a360ad4124811b051e0b2c28d833701b50b2ec1380db0dde22aa06dc28f0492046c06d85890f861caa147c28f023603f4042842307be609c16586d10be21efc180870b0d1e1a5c18282bf12310b2e14782490236021420e801b0596036c281837d05a20bea165d82707c60f8416588ea86a302141ef84070d1a0c2218cc99712ea072c51f42cb81fa10a4124842324560c5418d86f5051e046c1ef84051a2a315c0de8510851f1d7416580fd051e0d0c31c86350492046c06d850306f20802165c0fd051e0d0c31c86350be21efc47b8200851f0a3c18688e0851f092408d85890eba036a124c2492ec60e0c1248025059603f431e801b108204141bc811b06320a3c87880db083a029417285430e6610a41f183e106da1d7c475815f0de613d42b88f2926c22d6a147c3790dba1f14b10835101b60d0c14783890f2e27ec0f68a8a871327fc0f68a8e86870e2404243198492009416580fd0c7a006c420810506f2107405286dd0236263c4b789e5147603bc18c80db268a0d0a1c4c5f522cd0d461f1890a868743c41ef84031ed23d6c70d85f52a5e07b414743198c7a21041bc82e507c60f843e287c1148e0c642448a3c863325bc08a898f0f1a0214215801b084600940828a3b0d8603bcb1f846517d6240c032917f1156033c06384a329fe01b463b42cb870a0922147c9df13b61e5c4e5424981fa0f7c202828f09f6021407e807d0ac20e1c3ae8248851f03f431e801b004a0f7c165810306325f244c9898b131e25843678321051e03c442b87eb140601940e28b79130612c44ca431986320d0c3a680da868714b407e80250036040cbe482bd06321ca438986a306860b2c2a1811b07be0e241d9962109fe0d441dc8f371e3e5ea40b48e931e7a1d3c06c43b9810a0b241dc4389810a10ac2118f3907120b2416082b121e219d48ce85eb1ee617842ea88e88a5b0b2c1d9829d01fa009400d81032f920b2c08d87c52c42036c27f83c3148e284c4b786c3064e) (ReplayFast.packedGroup 6 0xe6a199c07304721e3438c86bf2c4a1bea17eca5700e60ccc11c42cda4aa3aa2161c2fd0682040403982c320ae0f841ef84ab149e295c03982390d02223c22f82cd112d0cce3e287cb0f720cca166c07314ae08e4343905912621e341ea82cd0f8a1f2c3dc87d114b6296452e8a390d7e145c1ce94f52a290d0617e807309b60d14824854906810d1626d85530683156c52843378546291a187c605109e18aa17ec07314ae08e417e850d061e14ec3e287cb06671f4403982390f1a0cca187ca5700e608e4c1380850852108c37887bb0f661ee43bc87ad24b203cc29e8a51075a01e4187920b20890c3e52b807304721a04214841d07c60f7c28086df091e17f449594c881e70f841ef80f32abe37dc18789628667297452d8a591472054635f8150861f25d40e4896e85fb01cc82b42cd80e6295c11c868720b21a0421e83df1262117c52888990a1e40dc14f905a858b1f34213839a858701cc82a42b780e608e4830868120c908f603982390d1a1a14838422f80e608e47da86811f71073603982391ffa1a04800410b8d0e415a080c073208903f61d9825081b71d2c92c4073810a01cc354807d01f902be15b823c80e702bc06d810100e60b343ec80fd058608bc16281cd0e061074215810b0c7e1d1421483df1406315c44e92590ef20bf4280908b219a435478090ad0a8a5ea217ec0db015e01cc16281cd0e060f8408082cd083a10ac3a2842908460cda166c0fd07be1074215810b01b6040431f822f2116150c1618a0318ae42b4bd48f00858708bc16280db015e01cc0e68703083a10ac08581010c7e1d1421483e108460f7c0c782c3059a0bf4255830f0666241c4e78d35066f124496a8494861f0c3c17e82cd045e036c057841d0856042c080863f147e144c86a4333861e0bf408082cd058608bc16280db015e01cc0e68703083a10ac085863f08520f8419982a514ca29fca818491092a144c28381871d0d0cce19483e301b602bc03982c5039a1c0c1f08101059a1f648c3822f0e8a1e34c1392590e260ccc19b83410b021b1c43a43418216072453b433781b607245414333839228b2187c3e107be0bf4255810114dd0bf605780db020201cc16687d9031e0b140e687030e8a10a41f0842307be14f43bc84af061e4962166c0db015e01cc0e687b5031e08bc20e842b0216040431f842908460ccc24d82cc85870b0c17e83338a860f7c20e842b0216036c080863f045e422c07e8a0318ae42b478097dd2d250bf6161847901b610a420e8501015e040403987d9045e0b140e687030856042c31f874507c20f7c8668d1b24b21de42558a7309be29b2161c18f045e036c20e842b0216040431f84290846126c161853d21aa144c53f42c38586136c24d818f01b602bc03981cd0852108c3da85410ab50b0e24d8479031e08bc06d80af00e6073420e842b0216040431f842908460b0c3da82cd8a8203f45018c5721aa067478042c3845e036c20e842b0216040431f84290a024332117c585045d0ac61f183e1073a0e5c54e9187146508be08581011511073616285c30202042c06d80af00e60f8c1ef87d50bf244241178a41151a2a2c4ea8a0705461afc10181cd233d08be2c28101058a042c2fc859901b602bc03987dd0a8608bc15882a100a2040407e841d0856042c06d863f07be101415acc571e010ac608080db083a10ac085863f21590a8621d9693269a0fc2117c10101b61074215810b0c7e0f7c84541cd87be609407e413f95125d5c5484115839a07444c74101858a04042f880fc82030f7c07e8403010a03f41a180db015e01cc3c68429083a0f841ef868d0d0e03640808115027e1ee42558b8b0ab614240c080990efe1394b0a810b136e07b44d2413f81b602bc0398681022a04043468687027d05860198b2c827f02bc06d80730fae1dac214841d0a020f7c44780d9027e5bbc22f900f20f242bc7ab8eec827f4334780908b21c242b481090d500a25f8a08ac115015e036c039813f0fae1de408084290216609c211922b24b20b0c372413f822a143408080db015e01cc34686870d02170c3dc855902c204fc8078cb1215904fe0428b8b030a0ee4a4f95f6822b143408080db015e01cc346808501fa1a1c06c86810b8610a420e801b004a0f7c284835100f6041408a85430f7204fc0b084812bee3dfc74c8f6929d23d6a0b0c10b01b602bc039878d14d228ec5308a6714d61b1c0a8c32d0dfa24848e3413f87be433c80d8efb210a50d485341158852036c20e850908460f7c0aa8efb210a429ca6f88971211040607e863d00360f8401281150922124c9b580db015e01cc343868d010a2e2c0a88100822b03f41ef863d08f2036c05780730d0e1a0408581150fae13dc2ac888f0ee2626c2c290ac822b021406d80af00e61a1c3468429083a1ee4283818b1715042e162810b0bce03f2085c2c507c2042c36f8495027e039c08a80db153602bc039878d07be03f43ee8a990c7a0d1420286bf12f629bc0328bea827f0b1406d80af00e61f5408ac5eb01f9042e06d80af00e61d1416283e307c203f42f785eb0bae1f743ea863d068a042c3708785230e1c4c08a8a990f22188c16280db01fa17bc2e180af00e61e3409f8497139504fe35f87910c46036c16285c3015e01cc3c693d92c8104565f880db015e01cc3c68a4914d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fcc48291a7119a05440aac4db0e7a1a6c2434151810a01e431e809900e608e43c6837b031a0dbc4b781430efa25b208ac2b9021f01cc01090588207040c08a410b821e03fc2cc807902160d0c31b938a8217170c03c8085021646bc1609524820701e400d80250205045601080ff0b3201cc11c80fd022a3d4c3438f4902a20f7c0398f470876107411c8c6118c61d541f097c1085214247a681550a86099c8f191ed1c2d04560108073022a41620a8c07907c2125436f84f4822b01cc11c83e10d0e04540a884950856107436d86df0c7d054615e8226822b18f403c40fd87be100c03c402180f20f7c010989501f9040603983df209640f47a8957d1c9903f6010862300f201cc11c878d010a0f8c54c8791143e03f48d793f3120a214c349859515361b7c532863b2efa25ec073957681fb0b0c03c40f380f2459c04240db80e608e41f086db01b61242010c10f004203cc03982390ebe03fc3c68429004a2a644fc8383070e0dc450f899d02be5df4073969481e701cc11c875f08520f8c1ea83e10846609c3e288eb19aa32f49158ccd0d02334466e8545096e24cca484021821e166403c807304721e34152834301fa008411e81cd01e60454080810f00f20d0c31180ff065a054448188d110ce05bc4ee89c310d227120b7c8f9151a281c4f88661048228ba08ac599021e0a940108079068603fc03982390f1a10a40128a8b13b62a7c4fd858311f220fc469838106d223344cf815f146a2c4411740f3821e03cc19b89da81e701cc11c878d01e604065208cad139503ce103807304721e34151832d13aa1d6464f88ee804303f403c8599021e0a941a180ff00e608e43c6802104e2194c07989fb13ca27f44f0834681e709c4079814704c6192c173889700f20d0c0398239085610a420e83d5004e09441ab836906de389c28a95d90f72141c72440f384e201e41a18073047210ac214841d004e098c12883571c8a0da41b78fad0a2a070c0b787b90a0e411a010c079010a166415280fd01fe0f7c080856700e608e43dc802113ca27bc0e88966804301cc11c87b900f20d0c04298270f1a0b24010836906de09044364021810a10ac0138115070202641a482510de202140108025019603cc05893b2822b0adc18c8115039e258215bca49148e289c4c7896f0cca28fa0a8c07304721e342f4859d0df9040607e80790b320a941a180ff00e608e43eb863d020227fc28a8a4b13020e040e589a2820303f408781010a86192c07f807305ce051c44c91e50c5a05441318e4682a31c5403982390f1a27ec4f2892f056e054207ec0790b32043c1528343010a03fc03982390856009c16887bb057e1a0417e80fd039a3fd40a383231c650cce131824e81fb0ef40398333209e0b9c44c889f0ff62134a4980fd05550cce1de80730856009c32982ab109621343fd889f2926522c722832384c60ecc12742fd93fe0dd428a40fd84e201cc215802701fa393a173c07307be522c22f843b20810afe03982390f76021416883bd0c4610ac21183df207a1a448258ffd0cf210ec138960708bd0a9627a807881ff01e4039808508561074013801b04a603fc16282a5059634941a1824b049e0afc42480a506d60802165c07320b10a9607f810f04a60b142cc807304720f8c1f082cb054a17e41738cd719b223aa173c2530856009c12b82fd05ce093a17ec08504a610ac01385e305f90b3e95c871a854b03fc12982c5021e0b2c03c80730472609c1a190590f5a1f1c34682cf05fa0a94c1f42fd80e608e41f183e1192a23aa167c0ff021e01cc11c878d13aa276c4ef89cb0d820cb41ce86fd121e465412b83c4821f166403c8735021e0d0c42a42cb80e608e41f183e119aa334c47542c580e608e4215841d0c46191c321889d0cfa1a1c3aa859f19a903fe129807900e608e4215841d01fe0b1415c80fe858b0cf432240ff84f603fc3c890b684f7573c03c40ff84f601e407f82c38bde050207fc27b01fe01e403982390f1a0f8c2ca87910dbe271c42389cf01e218f44b2427b81fe094c03c8073047210ac20e827b0c8a27642f78cd319aa1d5215cc0730bd909ee03c8073067a08e207fc25300f201cc11c80ff067a042e2e18f2e81ff170c0a0407994ae01cc11c807901fe1f3416140ff94ae0f8c1ef82c508ea042c2e186d501fe18d416540ff858a295c10a810b07c60f7c23a86d50572296403c8a5d04f601cc11c878d14b60bf438a8a15064e03fc3e88323147103fe162821514ae296c03c8a5d04f603fc528407994ae0b1404282cf0216170c03982390f761ee41d6807904750bf603982390dc2473a162c2c50216170c52b807304721e341ef89cd14b25b7c19885cb14aa294cc0b95df0ad6281452e864b0cfa0e9c1658a5b0ac6528a162ca5700e608e43e6842705871f2c1cd410b82020b0c52b80730472021408580c7019e1a3446782cf0a5e15ca085c10b0a9a295c03982390f1a24c452887c50f961ee43e88a5b14b2297451c86bf0e2a0e7419686fd120647643b982b78d7e01cc11c878d065a1bf448288cd07aa125c3a084b72921042e52b807304720adc0859058856f295c214841d058a0bf452883410aa60adc0c58506858b10fc3028a5700e608e41ea893108be226443082fd14a2154c1a08a5b06660b1452c434194ae01cc11c87ad0f8e) (ReplayFast.packedGroup 6 0x8be44b8885045d09ee13497d72a85094637997528493207400a845901821a0cb7680a1084253fa120c2692a8508f69b48239841e3f2a117d681044f1664b2d4211844656f2105c0311132225c44d887b0fea0f9c1f2806b03ca32ca101c045030e4f22100c08b08760f6444c8897113621ec89188850fea449cb4083ab0c9e217a0ffc01b0096225c44d935703fe1fd421284550cd21c8c035821505a61ec4b0841ff8096448c44295332e365a020e8d3ad0cbd073e26392f8839b099c97241c584aa50fa0e1d2bb25864e020e0d4492b5905be00d861108b210c4c48933282b70b8417187de82ab082c2ec918e82a3006c9ad413f9b6201dc76841158eb610c464482532d9a2d142169838821f0144bea410b95f607240e281c115f9042625e89128207061c60c84cd01e50406ad7840f29dd03fe7fd80fd81b23b12079c01b01be01140ad93dd037a091497a400380a2111c9cb8003270903b640797ce81b7510416340af80364f9c651918c810b491c065407d8036489cbb8878680f32f944488bd480e710ec076405382ce4772013c4472b9a500c893819b2565009610d8223205900869ae824a80370f7c03c801b2476008435e801b00f20094311828f1512009c03980af01e60094010857919a6014a013ca9b00421af403c801b004a188c14786c71511009600d807900e608e42158423004a02143d596290421009603983e307be01f404280af01e616e40128026810b01f4215841d0c7e0b2a03ec07904fe006a029c02100361bbc36386cd1536036c5324025803601e404283df00fa17dc20440218042006c03c8073047203f42f88a450f9e1edc53f853b0a7e2a7446e9054804301e4010832906560c8407f802500a6006a07fc01b00f217dc2f889d880a70cec4e34025868617944bd4021803601e40398239010a00843d587bf004a02bc07987e1042203fc669805319b503fe01083e100361bbc039823907c623aa079c25300e608e400d87c10f7e1eac39986ef00f2021421583d508461784660853b0a7e19bc3aa830120aa416c82c874b089214443ba9053016212dc768808b28f502be00d82491799014e09f877500fa02ba012c01b0da201e415c828e8043006c03c8025004217c419d4021804a0b9400d86ef0dae496403c8073047210ac214841d07be014c2f585e10c7e40dc65f8cc320b200849dd905b01e641543bc98630ee903ce1f083df0a1a12ac172801b0dde1b5c92c871315220ac453785a50b46127424f40538676006a012c02501f9009e09f9056804b006c3b28078804301cc11c842b08465dba00dc079085610741ef801b00420094013863f0bae100a013c025003601cc11c83e307be19f434385b8804b006c03c807304720cf407f40218572006e03c80210bba01cc010808500360f7c01289f30592009c7f98ff50876491422f8d9d112e221428583f11d76000405f943f1c65009e00d8a93004e2a5435f8021004a01e41a189d706621b9c03982390f1a10a420e83df01e60ef43e887bb14f22a5c080899b0a0e138c81c9047198e10ec22f889f112e213444282ab07e21bfc10183a700a6501a080c02506f627ca079c01b0042009403c834313ae290c1518a090036290c03c863d12f2072c03c863d12f202144f982c91336026458981c51371009e010801b004a27cc03982390f8e1f1453c8027070e266a013c1cf1485009603c834313ae09ec0f68a868043006c03c80210b7a2a42010c021003601e401285d715210096010802500e610ac1f1842307be17e407993bb207e009cb3a910722d20a5476c402788560f8c01383df0ccd03ce01280211922009c21582cf004a0802010c02500e608e41f183df01e6050452f802101fe33541bc93bb0b721f843bb871a81ff006c548402580e6411400d807900e602141ef8405004a02fc81b8ed10876556c285402580e60f7c81b8253003610ec01280edaab60fc2012c43b00e600049a38e46804301cc182906e8037043c08a802500f210ac20e83e300360b1432285e70d31006e08580730472008433e868b0d0e41c442e904b00e6021400d948b11321fecafd8e4d01324dda010c025083a10ac08a863f01da1e14389810b06ea0454010807304721e3454c8a9b092e2912076c41d085618fc3708073047203b43a24025821e0ae4081816301fe01cc11c808507be054404c810f02160094343904b207a587c726402582060544087810100f2006c01281550c7a04220aac41d085618fc03982390bb605520a8c101021e01e40398239010a10ac20e801b004a0f7c16286450bce101c03d91cf0dbe0422080c10302c603fc03c8073047202141ef810f02160544c1386870202101c66a8f51013201ec3aa89e3058a259c8e780f117910546087810b020603fc0398239010a10741f083df02a231847a88c631e8e1d540ff80991c2e478c0b785431a4e3d220b7c07302aa08e20a8c10f0216040c0108073047210ac20e81150c7e19140a8815586f61f720a8c5db00f218f403982390f1a05445118a2112d6285c386840b120a469c4668155010a026403982390f1a0dec0c6836f1426050c3be8a1082a3021404c807304721e340a88a6714d21b149f98905119a05bc1bd818d06de28ec0a1877d145505be03982390f1a136c3a3415180f218f403982390f1a1b3c078897f12fa)) (q (ReplayFast.packedGroup 6 0x15dc1f2846501160144b4691272b9a142caab815b11c61bac103912f115e12ec46a886108eb18342d344659ad20eac76441ff83fe0806028968d121222641d3887b22ae37aa0ffc0d91e16527c761407980f211940ff820127ae39ca100c20107e34f5c72342018d1201dc9eb93eb112e08043088e0900a25a349ab84551ce108069f58897110a448c44c887b00ee4f5c21d83d9023a00fc2bb83e5187630dc70482011ced07fe232807903fe39cc03c846503fe391c03c868908ca07fc21d93eb080a0fc46a4420181160144b4691272b9a142caab912f0c9e12ec43041ff840210d4136930f0ae204740ff8db0840311d4100848b1bc1080621d94510616122477f90dd1bc2345c68c820088eb11d434492cf04da121c6d844758d1210d45cb811c87e3226c3fa804b00664d241f8411d823a4faa0ffc4350cfe09b4a4c8095084e184402593eb11361fd49be803103fe11d2245c48b0aa600c4a32812d1dae3d44a2e985d1f69122e0369070891301b4060939b1f25121e21a855308760f6402593eb1132225c44d9123110a1fd4b4081a126fa1bac018946500d604cc095821708ea022cbe9968d2b4a056c0df886528fa22cc25c84a088eb5ec474a446580f211949eb8e6e87e3226444b887b110a0f9c95b83f088cb01e47379053259e3bec6ee842f80a25a34215c3a7121110a622a832907bd109e21a826d0182092435b4423ad1a439a1d3c033009610ec44c8897113621ec44287f52b320f9c0d0953726fa161cbba438387ce08662b8829680f3086403c83831c8e0e9c2118041086a154c13793772fa205fc77f97bb1fad108e02085531fee19ec21a94e504de4ddc2b0905d310a0dfc1e18bd6874f36c41d58ff68707086482940798432414c03c8e46858738e41d58d4880f301e47fb905b29d260dc768407980f20e9c80f40798876514403c8ff6852f10d430b914c84330e0c2118427085201949f588a1106e227c426889910f60c2c308864b012a39cc71c8c3b186e30f470d867b007e010c1f383e50b0e15dc23c847b0586382402a845904320a5c71542198ae220a492885530c4610ec1ec8169097a0e1c27587170aca1ccc3f788250c822454129873f07864a7c15795ef043204d2214d3eb112e22142a98611080a033c56b855b0ac211543bd867d0cde1664b408d48884f4fac2a9830b08765394bd8842b0ac2124c2028bdd2bee0eac6bc44238706108c737429781be05ec01497072652455414b92a30175108e86584350c22025433d826f310a4c2c3b187510ae2162c1ef9213023a5a4a1c1c38321960c2c73997b11ef50e0e21d838308460c2c9f5842b08464fac4508837113e231c2a9830b00ca10ec04a8e771c7230f470d8519007e3824c4d8ce308f215c430b826506022ed4c2f85611cf2109c1e1816302f607640ea8e2b02262ccc0c781950f4e1ea42148e708857226443d84352f62010413780a52fa205fc27c98012a363a62214c76b0e66317a213d707063a04e4b9944239cde406c8678519306e3bea1c1c3832f6210140678e6f0aa62b5c2b0868715b90e0e1c1830b27d6226c3fa8d7922823cea1c1c42311361fd41c18ddc8847522c867441da2465e3a205c18f179d102600c83e3852a092a1f0cf4f26aa3eca1efc45529fe452418243d5825a51921e2d73520cd0ece23e8483075b4e9cbbf43aba7d6512489f43a7acbe36da1cdd2551f7101e644d87f5012a01e489f83a711361fd444c92510aa610d489f861704ce0e6c3228db50e66348c0b181732a4635ca03cc89b0fea01e489f83a79b7653a46ad439da4aa362203cc68711361fd444f88c7113249442a98435012a44fc6dd8dbd0786185c133839b1b6a15743b680790f4a179ca0d439b8c2e303c22b8321060a12d426984cf1b1246cc0b48c4887331d743438644872f0334992438da4a205a425e83870c1e13aa161d3eb112e221489180512d1a5f4c893850b0586555a1c3c08d2875045e08b87de8707012c8a0937d1e790e0622a832086f312dc106437584c24b921b8c4550661006e00d8cfc86df006cc3e4369803649e21b0c01b0e590d6600d84f086a3006c97a4347803661121a2c01b229d0d0e00d91428683006c445433f8036149219ec01b24c10cee00d93b8866f006cacf43318036492a195c01b26f50ca600d87248647006ca4a43218036188218cc01b22a10c1600d842e8053006c01441c5806e0712180c3530522093217ed75511ce4dca03ec01b04ca54a43088459229e0a548df92852caa0d640f0820f0d7619e4267807c85cf1d9c1734021850e0082173c2e704a65cea173cba32ef505be00d867b0c2210c48a7816f30e61a942d595210add0b9603b8b3485c3006c65142d18ae24c549ab40dd8046037490742cf91f64c9a165c6852a0d0b26409948a835724242be81aa858b0104b0040578c3a0144220845f293a225c1389123110a4a1412594030a16555c1a9802303be063c2cc849b2652015c33c86f106390b0eabf8273232623ba160c48107ae494443d886109da490c301941c857f120427442bd83b607d215cc6110cfa0cfa15bc4cf23650ac621d803f19c50a9697892d082a7006c9918435229e054c9574243803610ccbe88457098e090c93a428f8d0e4c6a13fc01b0c2210d48a7867b08b2328c0b798730b565fd498d93412515) (q (ReplayFast.packedGroup 6 0x36c47688f4b2bca3ebc982824320a908be11792711da108be6d881f1acbe066e768806d1fed0476b7f905a81571814028808b07b2095c13b91b70156479c32c8807101a07c42ba858303ca1ba48f2829f109a004c316871d2d520b8c23640a180ae047482c80a10866136c8708519085e11946f1411d80ae028408e905b033606fc6d8419b80ca066c1368c19027a01942028f4b20ae04b43448b18833760d47fb411d80ae028408e819b056215c411793d72f463782117c5191b4206fe020956c8337015c01f80512d1a066c3ad843321ae510ca18847903020f947ed976910f1066e08d855721c9047605080512d1a136c215411b80a25a3401f97a92d260a840cb8899112e21ec891888507ca0f9c89395570aee081c47191930b4d028605090591e02438405cc06d01b10286219861704ce306405c875b26b21914323868b0ae20ac408d811d2bba028208dc54d1dfe0d0486940b98172046c08eced1306e36c208dc04b20ba3b442ab8079259e3fda087c54d21ad03ae0368dba81735c5402e40a1809644fc9be8f4080ff1a2414b4079abba493a034c031009610eca3282a12d2604b444c889711360e9c43d88850fea5ae4acc81a100d6161c46b405d8ece09bcab6818b00565c5a02bc07900ae01fc02e80690142066c02897d51c5610dc195968d1c95028603f805d00a201a4bea8553011601e402b80b91cee568c44c8897053e448c25a9403224e063c13880a11c5502e673b94e91c71028612e83572b7101fe03c80571ce601a402e807900ae01fc0cd8e0280ff01e402b807f18ae391a03fc07900ae3824034807900ae01fc1618d4908b208bc9f5407f858601b473b406980f2015c737405d80f239d402bc2b5037e01a402b819b00ba49547da405d88760f64b719071296a043c76b4057856a06fc034805d00ae047492a805d00a25f547cd80c500a210ec6eb807f2d1a0f8203fc041018a09a4050841f0836046a02bc11d24aa095c2a9843b08c2225c891912704e222648f280512d1a53a4bea808b07b202547dc8fb30c3a098c12581db00ae3c84c03803b002601fc20b92e301723eea03fc03b04ae10ec2308899107249441ec886108b613ac31280ea80af098c22a818500ad017602e925500fd027e062833880ff066c03f819b08760f6475d8ea9018a08ccb7188ed1db501fe21d83d9017e01dc02a8f9b2dc6481c800405da4aa0254a4f8257008201742438ea9190a02fc03f405da93e095c2a9843b08c2228441b889f109a2264414925107b201740b9809f097a4bdc1c396e9190e4c1c27586070c1211f4241977f10d6330c438409f9f663aa422b848880bb527c12b8553087611844508837113e213444c882924a2225c1ec809500ba05a4aec84bd070e4a34301809f0836122476d8e951dba06141318681165d122602080bf00aa49d49208271031e0aa48dc81d2813f010424880bf0912027c0c28f4e892357cc74a4489817e015422b95b1060a063c293853515d24b4202ec0411f663aa46428f21017e4fec87a805d045a2ea2243c3d90876154c2308899096e228441b8897112620a40b495d9032a5aacb73966e88eb1de43e94465a78e4082190d3c71e850ad60df832105690ce6134817f26690c8682c811d8876514444b91232b9a449c44280512d1a022c2a983d9023a00fc1508cf92aae15dc0ad86eb040e238c89788af0976235423a945685ab098cbe842b5856a01a2166ced900ee3ffa15ac2b520b107fe30e845506420f7a0dfd0cd2dfe414a08dc23300a210eca4e845f112e09c4a6f82d50d1a158205cc681158901fe02e826300aa02fc02097d1158e106cafe924124ea02e403f8ad12b9e2acc19c8abe80d301a40ff811b025606fa08dc11b037f37e46db819b8b0a047208dd3eb0756226443d811b22ae3ff49678ed682373c5c967903280d3046c0ff806902560144bea839c82574fac44b9123224e2214b4082070dd610ec0d0889b0fea22649289455032e066c028968d0116154c1ec803129f64dfc0ad821f037e4e62034c1ff023601a4166812a86174b3c6b542cd88760f646ad82cd1b765b8c1ce42cd8aa610ec1668d7308c22264414824d8c3a0a5492a82631b1253ac12642cd8aa610eca3082cd259e3672166d25104ae061492a82631b1205a425e928d165e1a046de412b823607fc6f180698876012c9f58899113e225c44d88c7110a1fd4b4081a10b3241641d5803100d601a410a821f02560f64185846500da0b24166446588ca1a0c12f82872cb65f2c169867108aa0f3c8c64465a59e3b6a185d2510aa60f6418582c906bb49547cd430b9d76400422c861d052a19cc33c86810ed6409439c87a50f46072c9fa91d110b107fe0ff8ddd219a080648480512d1a00c4045843b07b2225c44d9123110a056c3fa91272b9a5694b4081a129f61bac103821f10ca236445984a10d3a11ac1ae85a683ff11946ee944b227e406a08dc43b0402154c18593eb1132225c43d9123110a07fc053808b00a25a34be991272b9a142caab818f0336081c375848722ae360408d946d1be507fe100848903fd123e9678d68891735a40368dfc89134fac44c887b22ae4b3c780420183fe0804232d2cf1df507fe23281fe890f0f6401994652b32056c9ca957e88cb4fac44b88852246226443d80d908760f6408e803f22ae) (ReplayFast.packedGroup 6 0x451c891905f20ca225c15c83c481d303ac074829d092e039c047843b07d6015cc0394510b86225c8918885069e3edc7908c8318fe0e9c06280771d52449c28595d304e216847dc825f2ce24a14013814106d60bbc2be8aca869f10eca288899105249442a980e707b212f4bd583872dd24c1c27587170d924b3c74a8ed9189e4bdc643847d0c0e0eb2075c0e9092e03ac9eb80e71e420d846c440eb897a0234074826d27ae10d424b80e708760f6424f98070aa65144bd58899113651f43fa867f270203ac6ad40e9892e03a47cd80e909760d3c21d838d02da12f421d83d90aa651441b088991812302c6d4925110520e1cb7484eb25ee321c303860907650e36a2897ab113220a497b93e9031e3b04a6b901c86c300bc2a983d4869f12ec074849f092e00ec1a780412f56125475d434fa89a3672074c49f0976125c4848899113e479441c884d01d20d3c126c24d1f6d0d3e484889910524bdc64383a107b210ec1c3872102da4c1c44b888524a2154cb7493e908fa120c1a7886b10de22b4abf83ed0dd6166c34f424d84ae15f401d821d222e0aa40fc860304e2076cbd640e9893e12ec24b824d086a24244508837112e221444c80e708760f641c6803b300e154c13797d11d52022c02891472912142cb4683e11f7209c430b859905721154c1d91bf0ce619e41b08fbb03b612d494f801301d2116a1c6c24d1212226441483d908760e1c301816d260e12f421a8623113e1f9c928821d0aa65eacb7484eb08fa120c13787332fa2191c62785712e4e173c2cd838c849b170c11d8b171b12242444c882925ee321c1d083d908760e1c39085c307d6101c44d87f5112e2214928821d227e2adc1a7886b019a22b42a996e927d20934abf93671b75134630b826724bd12ee24b80e7011e0fac25d805709be3cd41f580e7092e023c02b8e95306e134226fc43b28a2226c3fa80e709be4e046b844df8876514444d87f501ce137a268cf531182134226fd13f1ae513467aa94b51d2912ee24b80e72f563c82257c3731581125605f932488573c2403b8de885bb0b748a043aba59e3a82167c051059d0e0eb808f2c865b0fac047944f00ad0c9e2a5807881cf578407342dd8fe60b3643d8382823321e498b40e781ce125c08c849f09624b3ca278d5a81cf0b3408c84971ff23b4cbd8842b093e242444f87e7109a226441c8497092a039c5cf825705b90bc62be82dc859b125424b8119093e5ec416642dd843a00142e882af0d8a0c9c17883c316290b360a082dd065a0b3475d857d2db50cb61f589091132227c8f28839109a0cb40c28055017e0114695840322650cb676c954704ae087431882af000a1ccc1de826305da06141c942dd895e08ec1f5821d075612aa095c21d156d046608c849f0256125ca2784b11b6509ce0c898468233125407384970256127cbd8906319963fe45cf8909308e095cbef94891132227c08c83a5035609cc41c884d0fce0b72095c49f2f62125c24a812b065912e612f8c1e825704ac258c0c51bad0cb6028948501ce416448498472fbe52240398899113e04641d286ed04e216642d091e5107221343f3968d2f560cb412982571f360614ae2432d8afa18c4315860305ba4004ae18ffa85bb087415780050ba20cb416e85388257014424b968d2fa65eac095818f1b6a51b46c444afa89e3672255c4071b720504a8644a3a93e40a224fc08f093b0fac02b4497811e0facb818056892b023c1f585c300ad124606c8f008913356406c8d9c890f03646b0446d89a20c12232c4571a5910be6dc8f531f6e3194835442b81b2418a1d3cd891a623c82171c03d27890b5601996b8823701dc6f640ab886a418a02bc057014202ac08d8e4682df11640b7411badfe39cc08d854d1ce20b8473a411b812a192c26d811b00d20b54704845918ae05be308867b29fe05ba16acd511a7a30140b742b585c2315a055c0a101565bfc72340ab814202ac72342b182ee0c62055c0ab0142015c73a8e771ce60ac42b8851908624e1c71c40b9899a02e2055c0ab0142391a055c0a10156382213fc4cd063102ae05080ab00ae0ac4117c571039b185c13297a08173060c29440ab81723a42050c057014202ac08e81cd00a25a3482a41cd8156047404a81cc840310cc16a41f1899a0cc20e6c4331da2415c0e682d51b6107360e681f105690736b2f8ff681fb0b346dc40ab81560474b7f80512d1a192c86a811b0aae073486c40ab8156188c08e803f0b0a527cb5c80fd180e377c77e827f03e303048ba40ab8c96136c08e80ab045e2cac26d864b015608bc10097af03e108be034854d21a502ae04a82e3015600fc04a822f164502ae04a80ab1dfa592c44c887b00ba3c02055c0ab01b10ce6308931885c7192c26d80690a9a3bf405590d48587031495742b5acbe00c416182b504d2092215aced5056a3a52161cf351ff60ad6096854d28c90a8679a8f9b18ca3fea14fc433098e0cc213fc623293e00fc2c296b901fa455c44187f700964df49678e9c84873b546328ea8845f10cc170826d084e4f5c9858cfb1ac9080606c8f1683e310cc17081bf1afe359c6f883452c96133444c8d9510524fa208ec4330c3a0c8a055c6110cf609fc22c94fe8143015c05096ff023a07c410084db015610cc6d893c71fed07c6b7f811d03e2181421d83d9045e)))) (q (q (ReplayFast.packedGroup 6 0x166c891815b004e573417c827d108a210c45684a10d3611ac431885e822f3ffc05c8f9a81fb03f476980b91d51024e2c88fca80d31154bcc405787d6015c0978093020e00e4044843b07b210e4036822b009635ec443947700d251141f787fb10f61534a79849925fe161c0f381170fe108ae0978093020e01b421c88ff29b655ecab291fd1b1e08acaf48dec8457133417381a1a972360206ac1550c81024e04980d520a600dc0d0825304b6519c9c287f92246449c13890592d5a3eba0d5c01303b64cea0d0d053087659ea0cdc0771bb9054622b822b0462074206ac093025e414c96b813e812700dc04980d5270a0d3c07dc0b91fad0356049812f08763b5c03b806d1b6e41c407d906f08620d1417084cd20d24e747da4093806e024c12d80d5270a416405c8fae81ab04bc049825b01aa1a0cbcd905881ab04bc049825b01a9051e15893c081ab5e7483a806d1db1024e01b812f01261fe43fd9123113203543118147270a5e3c15c905b1f5e0b1c266815120b9051e04a814702de3b420a3c29d0336416a06ac03701261fec44c87fd10321fe4891880123ea136c044843b07b2416465f8cc32d9e41740a38051270a5e3ca018faf20aa063c91f88771e96416c0b880d4828f00dc21d80930ff62264b67905d0ff222141b58147027e41540d581a086d758b4049434f9872096c86d41c5ad0e30e20a3d059028e416a097c34f025e0dac1a781c505ce10e480d436b838a0d3c47f902086c31daca13434f893a10ec0e281e9807261320e2c1c51fed0356a7a925d0c5a1c642ba8583069e03540f4434f88ce2f12196c7490fa90c8680d96b702ea55aa0e2c1c509390bbe12a952c859f1fe4161c89304190ae682a9059006e10c41a193851f5d0a8600c808684e718443f6424d806e621a121c255006e1544c45416b897a05ac069834b1d35088601b81c384aa622a0a6c03723d504be0028e388257517ca8440f984b631c2074d7d72791039e066982c814312dc2a292392b59001692a832d01d2001409580a101ce10cc9e392cf1aad039e753832d0402361a050c32d00a2070c095800501ce023c1f5812f01425a344849485308e226444b949d2fbe01cc79883a5032e01c441c85a101f104be0a68051038604ac00280e90866039c04783eb0c960284b468909308e226444b949d2fbe01cc1d2819700e220e42d0824301f31bb4891805101160f6401d857d02b609f40138845025e0bbc11088ad03f6003c47180f884874f1c6b741c387d6090c09580e7011e02840e1824d111a4f4c7dc424da21a3cc20e1c3eb011e0284121812b038622347db41c3829a070c0744243829a090c60380e8848703a409583eb011e02840a68d970386366485f8d888387185c136867f0fc505360028fa102570cb409580e90866023c21d83eb04e605340c58cb504820b0c060802b0142502c6ad414d84e604ac00280e9058a188c244412b81d210cc09593c7029906ae24d81ce829b06ac0a6812b093e03a40e1824309164f4c9678f1a848703a424f814d0356070c09580e70876123c025937d111a1fc43fa888511360684b9a849b20ee073c21741c382ca034ca6e938d059e20248918df31112225cae995572e6a37f424d81cf1bfd06ae0a6812b093e0014074843301ce06ac1908d808357039c1d594dd30a220220a6c14d0256127c44e827303564b3c13981c3111a4f4c76d41c3a7ae09cc6b041ab84da4f5c0748433084e0b8498785710356223412141ab9ab65bcc6b2414d82564f5c24f889d01d2039c139814d259e3554a438ea2829b09b49eb8433084e0b849878e951aaa3a742b882d482570014095827301d504ae0958041069d04ae24f800502563ffc4468da88257039c002812b01d2053444693d305420b84800414d9b3a00f485f857f1b565ae41708da482573cd40e18d7081d72ca47644005acbe0fac04780a108760ae422f889f109a226441c91e50c4603a409580eb15da093421d845f113e1f9c4268899107220a48f284db01a6059412b857d043a445c0d580050ba20abc20b86090d961e741df9505029903ae1f5808f0142170c21d82b908be225c891889f0fce213444c883901d210cc073836129ba0e8407597d08257170c14e8407047604ac184821d09550ae615c804b00ca0fac14e80e901ce023c21d80a10b862234112836b080e08ec5c0838d06c24df49e987f51f72226c33e97351f750e36032829d07d6023c05082250b8608ec2038ab7019a223407383832ada062c0158b252e7a05947aa43838c2255b4137840885730ae4047843b07d602841c683832e023eda1c1c3eb011e0284074843b070660dcb808ea8870710ec02891472d1a0e0c17097011f710e0eb808fb286c30e0c790434faada03a215cc0e904e60ae41f5808f087602841a7967706d660dc1a097011b690d3e1f5808f01420b141b042b984e60a74073808f08760fac050834f00820e8405f932505710e86b818e94871b5c046c4436b88765c0482c4361ae06356a1a7d7011ae50bc68f8805c857303647a940eb84a60bc2074c0e9092e039c04783eb1e9a3ec402b8d311b6603ac4848899113e225c41488f322464fa4a6e905f1da6115c93a8271088a52d483240eb81d2125c0738f4d1f620fac04780571a6236cc020906327ae3fe407584951da503ae02894dd2d1a) (q (ReplayFast.packedGroup 6 0x144002811926be42a208cd3892091019e44981dc8043000c33d80212bf61fe43ff8893106a015400288c92e0a05d40c7803b21621dec85489e708860de200dc005214e001480780670036046423594c30ff2448c8938271006a01440448611000a0f64098825502d63eb2098c067003611aca6187f92246449c138861103cd019e002900f00ce11ac00d94c30ffa1fd4002913f1b9d019e00d846b29861fe4890800502323b3c03390811f59019e002800300aa530c3fc88930cf65d1403390488233006c958846a80cf110c25b85490419006e010801b02320eb4001815300ce001492a8131209257ac7d64131886a000c33d8611000a11541c094ff060a133c1b040678c9600140338c9d193604c46cf4067886a001416882c31b1a12f40b6806685a310d41a1848100a2001416193d11ba5054e33d80051e7235dc7a4821b00a20be208cc01b00060eb4235800500820a94bdf8051088e04649aa8fac8233001421a81192d62019a08cc4350c22115418284b500cf099c240867b29324c2c399857116a900ee1e1855503a9006e001867b000a006c8088f6b1cc63bbc01d9047306e0b746e8401b800a04640a983ad07aa006c776800507b200ec6d78fad1fea012c04680d304360b443f9812d00cd0b4601d86110026076c13383e280370f54002801b1d7e0b0c6af401b8006001400d82c30741006e33d861108b253fc21a83450902304c6c680d325b2374c00d82d087ab000c33d80051e7235dc7a4821b00960be610c813a82a70464001800502a60eb417c94b51d9d0be624084350cf61844c1b8c5118a63ab406992d91de211541c0830505a3133c17c41539d2e52d470c4119823211ac0a980051dda10d4001867b0c22001422c834529fe135426b82d106c332ec17cd1b3052d0b4621a800527c2304c8d9914c85874f7c8a04153800a351c9f08e44823300140a981191c0e0a9602088a28233000c33d800500aa046472297451cca110c25b90fd0a920b0c45b41dd88b2063c05883610a41054e74b8e19023302fc0a940038006008600290a6800707741f582a50042000c203808f0cfe0f52001c021054a001400194db2095000e0108119054a0774168800500050b4633f861105f2448c9ab9403084a11540c7978d0835008608c800500425ec4733402187d60b4420382a50cfe077430883d5086a09b498798770db2008220dc051000a4e24a6e8fc887ab029c0638adc85a30a940ee800527ae391433f861105a20be643c92ba85a30144002912326ae4e2422a8e648233046415281dd0cfe001413582d10007000caf48fac85a3184400292b12ebe52f49b082d10ff1046615281dd000a0be408c904b071a37521d9cf491b5e57d48244119876610d433f8051088e184400281191e9236bc01d935504463eb4a3783432091046600283d5023211549f193f71ba50f569ea8d76876709ac33f8611000a391470c803d0902046420d84550fd21304732873316de39b217cc00527ae3982152c00505f23fd480a81dd054a324c1d642a580a2001421a92bb10f2448c9c494dd20260d0c7cf423d83220a920eec2f9000a0fac0ee9015047a3bca0eec2f9000a11b41d983d503b90ece31183b3000a01dc767857f085d11b6002900e88d700147b442f9800a429c00290ab000a0be423583ac85f3001482283eb080611b40288447000a0f64bd894e50912124c02088a31ed2120401e82f909a215547e84489814e0a7400283a707d6101c11d80cd156d120e2bf882688fb0f0c2aa8bd688db0014855862307660014235d3652089119e0ba960510021ffc426883508b70f0c9334445a6ca36ba21cd3651d9d10be777948d1d9d102696e86b509b21a9c2c943ef81be00a208cd35702310ece1d983ed800a3bb21f0d31710fe456440d88792242120401e93f71e3a3bc41a18eac877f110c5d243b387660efc00292cf1cd10efe1d980050be50e9e1d383bf1ba90f561f5823c87670ecc1d643bf874e08746cf43b387d609bc03e43ad800a39821d5c1db04ca0f8a0eececf0afe07721d3c21b04464052107c21b1a8107760028ef31d9e357c0258223027700cca0883e680fb10d41a2861108b20a5409d81dd07c601f4ad0801f041e1a9c35184d9252614d433c43a19e7232bc7fa438d995e3dba1b5d64b1be50d3e7fe80d91d8d0ce60ba81711f0d0be65ee8bdf0cfa1582173c4310cfa0ce215cc61508d90ac614a8272850f05ec49142318c2e079a108c01f07c5079e13295a080af0b847384027ad723832002c02700ae0014484889910f64aec72341c580ee38220cdc4310c2219fc1438261252a5954c3b92e50db2083c0f081e681fb4d44123856c804f015c108843b006e520401340b583363bea013c1c5016a015c21d82ef006e48c448493471132094c3fd887b01224aec11882b10c9619fc15c807702ce009c07e42b9ad3e36ca158c909113221ec95d80370ff602441588f5520ca32840b38fb88563242444c887b25765e7c09f423180ae242444c887b257610ec1778ff6838b10ec02b82ef246208c40e28b35014e2c9a118c43b05de48c4b818ffe8457045c7fc41e7850e5f2c21497cc8237046c786412f8cfe0a1c130933b041e45843388c5b08aa34dc3f44073abd23ac2013c0512d1a00dc918808908760f6448494892fbe01cc44b82070dda) (ReplayFast.packedGroup 6 0x35415a908505f2000c01380d5025e095402a845902d60ac4847416b8aa6119a097c0772005035601382f9017600fc0f38623113a000c09795fb0ffa21f498080d5211205bc84240d5abf61ffc41a805508b2000c308864b0aa605d40b5867b052a5c144648673031e0eec0e9812901aa099469b864107c6175c150416b82ea154c01f95fb0ffa21f498087ff106a1fe4449912121323f0421e84c3032a5aacb75966e825f009c03b82f90176079c311889d00063e74097956502de1ff4804887d257502ee013800302d60b84842800300ee390c7f995fb0ffe20d40ba8295000602ec139818f0076410a161c273211d05ae001802703ce390c311889d059e57ec3fc88932e0a063c0b5867b02de23247d5903b20721dac25e843d2a7105ae0b582c320710b3e03b8ff2845305d42a9843d2ad5079e0138611052a079a097c00300ee0b3c02a90052012401cb7b82290aa619ec09742cf807e15fc9808883100608a49b296b91cad08a680294e31c6904be25b82ce80e75314afd4027845206fc0978229004e01cc1708bd1092b1254730449d88a20dd61ba83a08453009c853812f004e52b411490aa892f52b4855422980e615fc24b8229004e3bb47e2819125d25ec47b44499a576505c43c800b001e448c890870e892f0a941144495a1523bb48b78fc48453009c8538027025e52b411490aa891f14dc33c4229804e08a40ba8e60845301cc2bf9361004e3982039d045004f009c020956d045204bca568eff00e608a4b9c846b8aa63bea114c027008255b411443b3906620c4414912329e108a609794ad04520ecc86597ab1fad024621a809087670a940134329a95a407a048c26f01224dda114c4412e0201ce7688027008255b401382a500e5070e2a997bb1f5d024630892a108a21024a3a864706520dcc26c847307fe198c30940739f5e5eac8294069888206742a6851e804f04bca56807317a201a404880273066070c75995650ff62264b2582e11e21070ea8581672cd9009e0488069025e01cca5684510676383c2bf803f004d0246097845100e60cec0488069025e01cc5e88ea904523b52048ce0300d301cc1708069012204bc0398bd1086252b430881b727563f9cc1980cb254212d40e1816722de244c55581891f15070ea568fd680d301cc1708091025e01cc5e894ad036e070c7428fe7007e1534c1980cb155a157c03496b883870b64048c07305c204bc0398bd11c8e10c43089833088200dc0e1819102ce4e0c04892a100121fe425a93f0838700dc7d98f9b0a9a070a039c12f295a0ecc235848f092a3c242bf936526c23b0c0b38072892b00e4a3387fd1dfe21f4980448f87663822236c03f03fd11ae76883b3825e52b423583b30882154c2368175007255aa245ce7d1cf600fc2bf96b887df010c1f7446dac92226443d8d3888d7414c22085531c8e05d401b956a83ff5474980412f86f211ac21a8623113a04bc33d82970ae216342c581ff08d91226bec96b888db000c81b803f2d72421a235c0031dc204bc22080030cf6184417c803704ca1f8c221d481210910be622947e884b155c2a6909e825f04bc1bc43eb8aa60644a6a412f80063b84001812f00825804a7282a52aba4214bdd8fbe825f04bc00180cb04ca0fac1f982551ca5106e2b88ef4824f12040939374880700dc68281fd08f24a221f9c00320050fb680297ab1f390fae2018ac287c3490c45e82be87ab15fcb578b6c877f08bc67143b385b2432a1d8c27320b90eb64269310874319fc13097cb231a49321bcc00320f105ae0b595fa85f3000c729416b8ff62264ad69086809710f42208ee4803710c426683448007006cc1383eb0096066c001404b809610d400d9827084e19fc002861102d63b3cb6097b1047b3bbc1f08e9682d7012c21a801b04da61dc33f930f0db2609c308858b08524f5c00283eb00a21014b6097b129ca156c249943717ba5d0c1d99046824f52cc277404b875a006caf4801b0c2219fcb6080030b8609acc138005024e05ac146845926d201dc12894270b620de400d86110cfe5b041358127000a012c17c9044824f000c00d98270cfe18442238051047a00dca3387f922462214a0191270836063c1388455024e496c339859907e6126c29e841f099e07721bcc78102a256140e842f98ed609ac002803928ce1fe43fe88930fea21f417c92a7042a1264169857107620d8669b864085f35ac46c683bf1ba5012e00290471ba2221c025423d800a33247e3404b803600148598dd11dde110c025933126d108462238051047905ae70381071d9d0086308920704ca084200dc16b00365ec401083ac81ab116430882951192099433991bf1a6e03520eec38123664c2a0b5c1dd004200140b58e3707063afa0b5c02103ba05ac17c800507063bb217cc431000a18447038d47186600c40b783231cce399494184430fe22214ac882dd8b320b4622c8611052a19e4339867d015e0cdc1dd892c858711642188611052a0994a9481cd237e617c19b918f0cf10776053802102d6039c1d6416b804206fc1d64153900a554a098c26f0fc501a62b882e680430014822846d2bf61ff443e92bb000a42ac03480210862184433d936280d3001480780052bf61ff43fa8dcf04364a9a010c005201e008412a95fb0ff2448c00183ed224e09c433d925b00d2))) (q (ReplayFast.packedGroup 6 0x6a0f3ce032a82389a0e9c01b001e019c0078021819e0082097c89f109a04bc154416f80ae10f4012801b001e05bc0cdc50d093905be10797010062184471e816f04a64b9474797a10a96616a0b7c43d006250842b882e71d1e152c5b6969100f2226444d8479001620e43fa81f500de0bb407881292a9e388202bc02500ae006a012c01b0c46227400181e7004a05bc308867b033660cc76683371fe5066e2189362804b079c00d8003004a10f40e9819b05de3fca0e9c43d0062090c0cd984d201100960f3801b004a000c170903a804b079c00d819b0586074c17080248337188c44e819a83cf006c311889d0c221144158822b05a20b7421e82f903ce0bbcb298eba83cf2f440f3433780924cfa0f3c361087a00c491a81e723da1fe4173854b22463c64aa98fee85a3006c2288623113a184416882dd8cf616bc94588a90c2219eca7f8431060a0cdc0bb82e685a3006c158822b05860b8416e92111a210b0e01882e1058630fc9b28ec485870094161422b80360ac4168843d0c46136c17c82ef273a08aa1b0c2551ff9079e2b881e704363ff217cc43d0062184417c8253278a5e8217cc43d28790b4600d82e10c4622740b782b1004a074c16882dd84aa3fea168c01b0562188c44e816f05c2009411781e683a70b8416182d10b32074a161c031205a57ec12a9281267e2004a818129001620f423c81f505da03c4aa78f8a85630b8424e41e7a6724cf2033c4510cfe2f44218828d191e019c8e49427077606e40929830834b12dc167401b801e069400d8ddc80cf19fc22882c28037006c0f3843d05de069480d801b03ce019c12181a505610b3e21e91bd08b90ac69ce95e91f61090e21e93a080cf079c00d81a500ce0b3c829804905624cfc814927f04e2090a167c1a500ce0b3c769940d21950b3e0d28efb00ce006c0d281e70562503421e8037205209542a691ec856310f4286803708a219fc083828d2392509c1dd854d2d7247bc2b8825306c1079e00d81a503ce594c024933f20a6029c083901a83cf003c033801b034a0ac477d81e700cd0ac615882cf21923bec14696bb239206b483385692cce5cd2167c223006e4ad42bf9337110221f4a109361001620f444d825303f60bb4b9a81630cfe114416782dd2a0e3c3a16ec28d2d7647240d68fe4859f19fc3088f0721d6493418083cf056b34dc1c942b185620ad2161c28d068a472429a9426856b3b4c64790608563114433f8107051a323c8e4942721ce14dcc1842a185de3682128d7211db9090e8e1983d22c908e629b83fe834b069400d41e7852a003c93b41a58aa600dcab49466825f09c493b401b9cde019c097801b281a39ca0b5c49b0a39006e0978067001e01cc8ea84510c2219fc146801b239219d42e1840d2ac214dc738412f80ce06940398e09025e1844024816b03ce090c33d8238848738f474781c18aa201e20b5ce4700a605ac6118c21004d069603380731c8e07040d282432e1e383a121c1a50c2219fc0f38239809211047398e7925221544138949b08b9079e2288e711ce61dec2d7928a834b00c433f8c3f256a383443e81a4838301cc723843d0a8a117444b8e0907ae00c4045804900a6056c61d8026834b226cb9095071c2904beb298e08812f1104891889330ae543a039c00f1a91019e03380032109019e00782f900e6019c09783f30436095499e8047001e5cfa033c0370cfe025c03381a50aa6519c0ba87ff0ff64d848ac889904d6106a0d2c61108b219fc146867504a24da4311889d000606942d8903b0f0205440e881a784d656120d2c0032079025e01b822880cf4da42e18238803712dc2a2843d051a19fc00d80472b5a488c8858067112d01ce00180971ca64214001800f1b8201cc77095fb0ff2448c220824323f209c4161908682d70704a7e4097801e000c729809702d6069408383ed1d790696001903682d704bc00196531dc104be0018dc0812f000c04b812f1d7a5e0c802412f800604bc6498106825f370ca078ee2812f000caf48ff280a7068c2a29458804f0f5c018804901161514ad694591132226c10581a5034e21ec3fa959907ce53ec23d821f042e0794a23401b8382454a007c027306e05ac17080532152079c1588097004e05ac09794ad00a642acafd87f92242200441e8255003644e400793a51f89025e0f3816b025e009c170801b295a014c03b8fad20923fd48258167032a00dc12a821d012e20043fc884d107a4484b6c93a320a2003c97082e682d7014c853816b03ce009c029812f0542125c0ba8611075620ea158c053004e0a8603b900e83cf014c730416b80a64112097c05306f102eeb8594e280a7009cc1b802703ce02ec09782a1006e52b403b80532bf61ff43fd887d11324c04b3c82e1219600dcafd87fd10fa4c0412a805508b205ac15890de80a700dc029857f203d014e9b096b900a6059c1708fa4854304bc01380bb295a015422c82732bf609543fd88990542592c83482e120c205ac1589072854357ec3fd88991002213412a921d043a09c4b2596d907624152139c0771fed02deb3180b683a700dc2bf88de825f02eca568e4703a60b840978e6e83a7391c01380bb295a39cc0e994ad0afe4aec44087e704e6087424582dd0b9d09ce43e889b00ee5bc20e9d4ad025f39cc06ac5532e7102ee01380030176) (q (ReplayFast.packedGroup 6 0x188c44e826f00420284a72800302a6425c849822b2071054ebd8815323ee226444d887b0fea4ad4613812d1e8d054e7b080f7207903c63b186ba80f301e40078ddd001e006c311889d04de0084050807901e25394bd88153072e00ac0aa8db10afe338c60b84410aa235b20aacd7f1bf636dc240855119f1054e007801b0042188c44e807901e209bc05084350c22115418284cf096a0e04bd896d117f6154c2cc85b502a61aec3b18c8b0ae2118c44c889f24a221ec3f3819b027708742e740f18c46227413780a1086a184422a8305096a0d0ca72867f084e61dc3998763085216d4339866f04e20cfc298853507fe0054023978502c603c46f78d911ac6155c0c88b5c81e305bc2a984eb116e22ec891887d2a664aec6ad40798c462274010801b04de01e4050c4350c22115418284cf0cf653fc0ee40798036003c03c80a1219603c41cb801902763fe4769804929fa1fc4c11983a827700c461f8efa81e3006c21a826f29ca008403c80a1001e368c865861108aa0c1426783810c462274b688bfb0b3216d435d8763191615c42e788db0fce21ec44f92b50789028600d84350c22008422a8305070209bc311889d001e19fcc3b876307be16d43378531081a0fda03cc031003610d4308802108aa0c1425a834329ca09bcbd8800f014204ec0aa82232b82070476e8ebb1d2a3aa42a880792e4205b400588991136494441c87f509d213ac613873301e2322c2b881fa838300c411195c10afe305c2a88f0482ab05547fe8ed720e601240e0415582aa4c5c43e889b09965c8478c415580623a7c7a095272b8104ee007801b004210d43088455060a133c1c0826f0c46227402f96d117f616d435d87630c8a198c8e48533081a47fa050c031086a184422a8305099e12d41c0834329ca09bc311889d0cfe109c987987729fe15c43b186bb0b6a19cc33782710a62446400a80472f0a058c050822322a604ec3f887f52246226ca9982508143154cb868ed728ba3ed2010c01b29ca09bcbd88435001e000c01096c70142370c6e28d75096e05546e3930b310a36b42b8873316ad05562368dac8143003c00d94e500425b1c21a9343004a02846f497391b650286007801b0042539421a9343004a5b1cbd881550141066e6db8d7f248612042b8941b09cd0556ad6889924a205546db90fd1afd0556ad68899105211b46b993e9073902866f897391b69008600d94e504de10d40018031004202848489097087a152c0aa9093261640e42b890f682ab5ec47ae8b6d11361fd40968c268143008400d826f2f6210d4001819b261662142b8873303a605540fa8bb91e8e02840b68243a4aa3eaa0fac1f51dc90556001826f03a610d4985867b29ca184422c83452d7e15742a981550bae400c10d8b7a83370084018801b29ca003c001840703a608ec0cd821b0aba154c5bd41d384de5ec4311889d086a109c987857103a60b54766819d28a9083e0968f808043006ca728435268600940ff97b1001e00846d1824318aa3d3410784628487090c21e970108be083c7c14243a1d6439c115c5572e71008600d94e5086a4d0c012800f0aba0082012c4510c2219ec2d796be8043154c0ff84352686184411d80250042090c1378b65086a191c5c681f316d60e14115420f825a558a012c55303fe10d49a180312f621844107821b004a090e92a8408804b09bc2a98b65096a5ec421a8647171a1ccc0f9802516d6058c115c36d29f1083e60b8cf90afe12047a041ff88a253941d041f58062593c80341e780925a320e9cf5f01ee40ea013c053004d066e80290091fe607fc803416f9ace5eac6ca4153801e367406a8da680e7154c60b406780920c9a02bc04502f24802012c5530142305ca68857f1f15008610d82231ff9006e00d800320f2006c73080250042006c007970f0192015c12a900e80af19ec1328ac6804b5034010c02100364112010c01b001e009402b84511a8e399c5e88e2900ce088c01f833b1cca0084703815329f5015e007805700360094c198d9f088a375202bc01b004a60cc5e880570afe4d949b081671f3d015e007801b004a60cc80a95fb0ffa21f43fa8801107a09541d3803f29e648840378479001604a40fa82ed01e2553c7b74025807e006c00780251a8e399c95a822311061fdc02b94fb23aa381a02bc01b001e00946a38e67256a21e48908881107a088c2bf8e63007e015c61f8e0680af19fc61a8c33007e114402f9369051a442c2db9427031e0eec657942102763864129800b001207ecacd82ed1c5206b495183cb02f60ad2012c00f003600946e8800f0036324c6ea40258036003c01283a700ae01ccaca84391d7d01ce01f90151de657ec3fe87f529f5015e012801b215615fc95a8883100654d4afd825320224dd4a5f82951e725d9c7cf4025803600fc855857f256a220c9b088032bd2519c0b38fc68037003c00180251b82006c01280728037114400d8623113a184416e801b004a003c02b816f03a60b840cd41d3887a0a820cdcda5025635920b7c2b10035019e170837480af006c012800f00ce0b8402b816f087a0bbc6ce416f8036003c033802505c2015c21e803705de49946d340579b4a37c49b28db4804b000c0128e530036188c44e861108a20b7402b843d00362f440128031001e05bc0e9819b041e079a0cdc0570336) (ReplayFast.packedGroup 6 0x5e34085815906c65b4a10cc4b700065ec47b9817304320f82189c54f0f1a3fd482783c30eda0cb2114c78d0aba153c0a9800304d60c443b690b9209e0c4c73597b104510c4e25b876d0a9e00e40ba8b4906263bdc03b8dd928d25f0c45f87ff1ee61e4c41a817b03aa06547e74313896e45bcbe18fcf02f63dca188c78d065a2fe41de91a92c5e622458182d28453000c85c93f71ee5081e01c930282a71e340018229040e1e340cd815285ef5b44676415382a60f0c1038435053a152c3c680030aba29ec53e8bd72f6209bc18382f72c962264928925529062d740ca8fe321fa3cc217bc43d0a9641947aa84b728fe05cc5b84207b0fe081a16ed3b10609081e0a9829d087a152c04a878d000615741af83c32c96081c5728bd711321db4067830724a20b74c418e8121fa388c1328a7d14f634ec30180051cba114c626846d1d1a0c04a0f42ddb106393a150c78d0337157c0cd42298eda157c103c54b0f1a0cf20a9d87f02a5066e21895c882a7054c2a5878d000615740cd8207054208a481583111c810a862a5878d04520bda103c54b0f1a081c7199001086a1db45fc826f2f8d081e2a5878d04520b7c727419b8a961e340cd820704531db419e42078a96081c8158e411d965a340ce804905ba36aa103c54b05424f5c136843d0452081a150c43d0a96118444b912314fa29ec7408e132f5634ec0ce950f04d638bc30196888337152c04a878d03361db45fc86f10f121e2c3c1962f07761a8c3588b5d03822ffc01182a0862310d413797b12fa23d1407b8daa85ef152c73b82df81822b9216ed7b1054a3d14a6a8fa8845310f422e82d5112e15c489186412cd21ccc7868e1329c25ec475142079aa637b46b584352f62022c6c18173064d066e21e854b1db6393c8329001033a4f5c6dd9273101620d489497b11ea905ae229805f0eda10f42a5889702d6196c44982710b32472429183fe82a761fc2a5878d00061574114876d17f20cb43c4878b11221e0c8d4962f06260c441ca83bb1796622435986b117ee2ef45ae82df05ba054c8e484b30b820f040cc819517de2fccb1886ed040e20420a9c5c30a961db45fc83bb16ba1bc4047809506be054c083819a82a71ac4351830317fe037c13582f702a508a61a2800320b6408c05380030452046c9ce80831fc508a601c8228868b1e342ae808f0a96000c1a2835506bf032c5724355820e00e41ea4345887a3b6c83295ad033a05d46464343887e07a20b5c45300be152c224876d113e225c32d88f31126166495f83ff082e05aa19fc49317d90cf61968bf9077a46a43249888866f1e24b1791be859b0b3444c433580063c0a196cbf911222f5a193c4b72619051e130814685f3170c08341eb83d62e3a177c26b2d39008601082ef0f421e645fe42ef80422f6c3ca8bd885db00b401c8dae85cf103cac096c92f8631ca170cabd15a60a8c56442dd8f121e0c18186a30e1508460b4821085431acc150404b8876012a055c4330155038e26780e285a300f478e42c388624a7215ac08b31010ac6376912e85431aac1af425180064d3a11ec30d06dd08ae192881e8447022c44a41ff8b0a5eda071c0e3094d07ee2ae943715ad07d6aea851c83bb0ebc04241d3833a5b5a0e0c19b1daa06447d9419b833a0654754416f96c62d843c78b5e82a71d441aa838a81232fd40488bf6826300cc01e80391a7d02be2a690a281432fe45fb879317ad02463c78bf8801f018c007407d8dea1aba030c32d263a1f52012d10523fd00865fc8bf50f2e2f5a00dce8f020e41ca007d14b00c247fa001c0030c22003c00d8021004a01f4bd8826f29ca04c40c598330ece5e84841867b02de08ec1d38407015e2e145c387930f1e2dcc57c8b8280fb0084001802519c2006c21a907b00fa5ec413794e51eb24c2cc4280a1210615c4399903520fa151c5ac407d804a0084001907b001e36fc00d907f044609bc03e8edf0042003c00180251b7e012400d94e521065ec47ac843502e61554096939303ee41f43f9834324a23ef4b969034804b006c21a8611268602441708153004a099c9ac4153803602443088451001e054a0b7c391071e0cd44114091803610d49a18021012209bca72802519e60282048c00f004202446e7416d8afe0f82048c01b04de5ec4010800f02da0e9c308819b01220e5c00c8031049e0d2c0e094fb0fe620a443d816f1f5a411c6438f4882df00c461f816f216907067798eef1d2e3b3c2418eac8123066c02f801b29ca09bcbd88021001e05b41d3823b086a4d0c30883e3052a4a4c00c81e10c26063c9bb809106e612bc1b285350a4e164c3698b7521763dd482896cb1fa1066e92a801a82df00c498b8c3f1edd05b600d9827084e10d401097b103fe0d0c0b6816f1f5a4e347a4416f806230fc1c690b482db008400d8435047a3b3a033cc651f5500860b6801b00420b8400780030c2209bcaa197a1005615c403396c519c636b2033c61104de5e842b89543005660cca7282e10706012c0fa8ce31fe63b34033904282db006c01082e10c46227421a861108a24d0c264816d0cf60094a7f833d05cd05b6007801b00421844228815384de550c0988015003260ec3318d1c80f305cc1f04021803610d400780032f625394010834300f2054c6e18d751b9a362c2a88155ae5e36b20a9c0790036))))) (q (q (q (ReplayFast.packedGroup 6 0xaee11d814105750d7e6ad825704360aa413892991db60d5613180c886a307d41a2c10b295a3b6a0fad041296a3b32023c4b70a8a10f430e92910b5e1144138866f2a661dac02381f485770aec6db433d83fe2baa189c45124790c3ebd2968c85db527c0974293800a4214a568efb1a1e072c8674119800a098c92a81b702323aac12b819516a504660ce81188453187414a9290841f0364776412f825e4112106c807015904be0ee80d900ea098c92a81b703a6046612b8b528143161456c4075814201d40ee8119025e08160028e42825f10f4002830f2071046605081dd00ea0b9c21e8039000a0c4c8f540a19cc2411403a81dd20f2096406c8ddb1dd901d6050949f00e90286050807503ba10f408c8e49096e56b444b812f1c060ad472794ad028254c40658aea825f095c72495ad112e224c44c91e5096e151402c843d08a60834727925d2a6210045e9833d243103264fb89f52921028603a80c901b20282064c07503ba04bc064895512ae04647248e031a86095c10d8d3b0092594cc1095e70c06393413892911c9d04660ee811900e904be08c8e491a86095c10d812f2b59046621e98830a8a414a03ace6103ba083c08c807482af2e2c10241198b0a095c3f24075886e391482384b72bf61fe489180751d9e112c15a904f295a412c0f5800b023101d672295fb0ff212dc2298075080252b45e99219209e126c2cc8549045101d6722814120960bb40f59853223a15f490e81db209e180c57582712e0a0a4c950807502ae0d440dc433d8b32126c114420f83ba0cf482280d9041d0cf61d3823b02820bb4adf858515750bb615d904a841f3984176958f10021fe442688f32246373c776820f08965d1c8fc4337800a422a196c8972246378cb348f00824304845e94327800a4212189c54521090c462ad8a7b14fa53d2187c54531050c1e10e857d2db90ba610e857d001600040fc42e7800a394a126c43d04990b7e0028f5a857715f45c942a1896e05d42a494ec8453112444988b50a3e4b4c2424219ae3e373a107ccf119ea3bb402690ae840b1614b9441eb84b2087488d404f913e013c44b41dda03a4354854949f20a9072e12b8585061d066e13b84c4831b156c9098ae482b349547d9410b8082100405f82e881df095c89a404f809e21344799828816700e4c4340a18ab6484c1af404d84b2181413b844d11ca2d048a29111236e4fe4b018657040a16a402683a9262500863c6810b00420214050904920260f0c15094370aba42cc5eb97b104de3db40b98b4902fe0dfcb5886410ae20f82050c78d010a066c042802102161e34001855d24aa02cc2ab843504de5ec453d843f01420f0c5eb86170c8a0dfc1b394f726ed02867d28ffb204e05a40508f3e816710d483690e92f6209bc0ac97d1054a03bc78a40a1897a4c32042d87f02160214732802120260f0c00190c120921e34a1b855d21660cb45eb817529c61dbc5a487ff06f60dfc1bb8365106a02845fb8bc7179626ac0ec4085b0fe00843c6855d0aae000c0858085031a0d7c21f81eb058e2b9444c80cf0ff621ec0e5817b01be02cc994820f1c7639ec23e83d3301e0772107d4e32a6a095481341cb8396083c73d81731c3d083ea7191fd1f01072e2ab8057169238ec73d8e1f08fa490c1bd837f2b4d06362ab906d1d1243a401c81752ad62d240bd82e6810b00843c6855d0aae000c08581cb06be29f421f8095041e086471d8e7b188238b41e1847d26e605a40028ae5065a0c1c44c8b491cae033ca418387031a0dfc1bd8453010a180c32686410602507c8b58bf2841f392cc418ffa839741b474480bb21d1049e22693cc81b700cc67140918aae064460682c680af00e406d4021b0fe042c3c68003286e1574010826d0122412485981cb00ae049c7b641cba7ae374cb588fc903965ec47b641cb82d20afc9da9320812309b49eb809100ae072c0ac826d175e015c9eb817f2b3a2d2406082c7113608a40b98de71e0e083c0b042299afa4ea474e41cba0be3d3c093c17302fe2d22048d7b104da4f5c21a812702b229ec0e5809102d205cc79541cb9fba379ca2d82df1e0d024621f83d70122364c25e80f71e5505668748df501ee3e3a093d5ab20da417c7d99807011a12f453e8091a8fa226416340218f1a1574a1b810b0122008482490b31cca05d413580a102b23db2050c17529c6456c09340218006042c3c694370aba024486b843f04d60c440f580a11cf6072c5a48e7b02e6387c3b5878d0aba50dc0108ae4839705ec6348e1e8143042c3c694370aba024400190d7087e07ac13583110ed600e406d8ae502e205d47c0802180420aecbb340218f1a2f5c0508021039646d458d41eb9c96417c60e81751e9e05660bd8b488123000c085878d0aba50dc1358159209242cc73296b102ea00e4114878d000622441358baf16920dfc1bb864101222f1c60181ea8453000c135831102ea2f5c3c988be82b3435c21f8159043239ec7168169097a5eac70680771a9a00cc22e8ce3113215c492893bc843300e406d81752fe10566725905f1f6605d4bd580db1daa00b403b8db482a75bac8cc9564821761fc0a9878d0aba08a4001831302161db42a7833717f1042e2a780032172406425b82191cd605d410397c329c61ccc7b987ff106a5bac01d929f1f9e063c094817b01be) (q (ReplayFast.packedGroup 6 0x316c2c886ad03710e56229840d2b963f2c21f845f11321fec9528d0302ce20ac7db424b894a0a14bb2824b0a56187a1c6c11920b6414c1c680050196114c0a3c689028d0e36681905885df1d6c34582ee86070e341818ed0871b0bb482d9053071a1a241ca80852e8241721cac005072349ec81b438dab76391a1c2c0051cb50e0e346855907a20e7a1c0c25b23d90dfe93d8e108677113c19d8e74829b1bd40a6437b8a9a43521bcd12129d505ae0b582c685db0bb47fb4377af563ea2126c44104990c36891830c86eb00146e0436f8006378a1b6cd031aa10d9e0018de4861b06741b3830c8213064408443678ca2543a1b2d4552ca63f9a1b1c43f28a2226c3fa97232ca63e421b0d7ab2ca63fb21afd6531cb10d5621f946a869b04b47ad432d80063f62194ceb700063ad218acee900063b9a176c2ed259e0c52187c605097a10fcad194911132225c1ee83db24a24b2427591810e760c3a18ac2ed062349540e18ed0861f1cdc9d3430d896e50b2181d65320ad0bb61768e468127024c5fd42398d0616bc11c867085db56cc6d842e9a9261fec44c880123ea15f4ac69450846309c411842e18006416a167c2650c2e0e62104c43504ca185c14b86470eba082214dc35701be05ecb2393292545078618682650c2e08c41ab824f0046077c0f0829b2d4e0c5418183b7179e2ffc20f876311e2191a0e3c0d3007a12f40b483e124864ba40e3917a85771e34340801681fb01540d680fd07dd06be22781af17a503860028e548193038406442b5ae964d1c126c43f1d95053e21e814e8487001481c4237800a40ea026c8010ff221344799123197e330c026905a820312040804229a24a4fe2107cf0d217e3c22082d36b08e20412104c69700061a52070c80101c21fe2100c0051dc107d6220843d1c19079e2bd8c1683bb10ec92941d385b2436a0dec43f3105060e9188ffc81671104059415d9d2252b4745414f88825872090d4e72915025e80b854d030603aa00bc097002e4082086c0051d7a49541f64097802e3fdc0ee8017012e0434807854d037a036480d8ec1033a0484a2c8da082430f5c2a6808b024205740a794ad1f42408c2619490829f06740458fa72c965a3426188990012524416788290cee053a0aec0410a9a57fc129901f295a408c0a29134821b005c0ae81dd002e06f426d855b201e3fdc7608545096e022c0e9810d0242408c80f94ad1b41074e01981452a3d06f609d900e812f005c04b8e38831b079c7004183833a516204bc1dd1a02025a0aec0d91fed055e6d0812d1e75053637983fc827700148014121887a0c3a04bc017201d011e81494ad205500761949022802f005c82c8017008e077404b8121003a4954b258899105204ecb008263008a04f40a182571609050e0968f4a827736249f495e11ae5048600b8e4703ba093400e410d94fa5242072cfab22ba4102070c84d11e6448c02640cbada232e2064c2592871025e02380cb0402032c00e8017008e077402a843d000a025c2a6964b113e225c3f388933106390c71384532c26126c1ff8bd30b323934a98813a812f095c21e84db01ca27d44fb854d2c96226444f889723ca2134070814d1852309472780c9226a18b4159809681c3060c12b8b2f158e015422c80e101620a22072c183099a001412b843d297209141ab95f923c615348f58e4308a6508c7279135024254c2070c0bd16a609c4a1940cb82ae007400b804709b6095c04a80cb158e06340a184cd030609140ae83572bf22b3407280e1037a0c541ca83b7069a465c086886f0ea61af448f964515dd06360db81c11561025e25f9664803b411400bc09709220634023801d031a005c04b804703ba079c6a8916f1b2e13348b78d97033a10f4b258c8d02e206820c6c097092206340ee8017012e074ca56854d03e9074e00b8097066d063600b81dd012e0632076c54d01d9063621e970121b5055e0209601008d048e0028e04823f52b47814097a93e005a00ec3090145005e8568017008e077406c8309003a06dc0e98ab0803b0364184815d003a047cafc401d837a616411b801c802f077406c8047002e3be404b82c51cd9025e2c2825726be376c472800b2106431c0f594ad2189005e10782c5002d00761db82e0802f036400b81830929005e06c849502ae2e2c06c84cd003a0164200809702ba57e400b91fa812f010c8bc93dd0245007612b8b8b01b2025c23c84cd031a05745d994c90ebe0d5cafc96991686005c00e938f041202020c6d17927ba5c1c0de40978b0a50141f48879083a3942023c04720b2011c86680d9008e077404b818d065a56b20c6c0d9008e3c040ee80970a8a011c19b818d295a07d687080ed81da568a0c6c46d21b504be0b9816c812f42b4023c2ed008e414a03ad7ab0485011e0ee812f05da01d404b95ad112e07d40238119031a08a482d418d896e15141884119800a40da023c1192b5a225c4499123113e213425b8545087a0d7c023818c83eb025c2a2823b0576086c2ad8b8e812f025cad68897000a12dc15a80a7017e042c4ab895529ea07d215ad5ad112e12dc2a2843d023252b40c6834504ae0d520c6c2b52f560e6a04bc097017e063204bc141012e551c12b82631761025ead688991072225c25b8545087a0ad408c82e90c3a11440ce809685d341c4b46825705d1) (ReplayFast.packedGroup 6 0x54cc08983a504fa211440a8c2f2e1e312a00fd0bd001d006e00d92cf003d09e6344966a834b161416a40f9800a0bfc7b2401f803e003c13c81a501f2000c15b85530066551c60b42b7800a192cb87831481f309e407c800e83cf00cc0f341a584f2007c001801b001e0b340d282b704165eac19642cd8156003a15bc04924265554a2c889911366124b0a4279803e003c77d800301564332105c441006651b40c7956724e604a44039429076901fe220858522ae54fc43c887d2246226cbb6401f803e006c007807f04163c0a107c3d708ba083c44c420b841608e617f8e98841707941368435008a6174bc28163041608e2121c20f1d5d08e621f803307ae154ca28889910f60f9c2b8820f217e3aca107d251097a48141c3420b8d1200cc21f82cd28a1079685e8f00812742fc74f407f803e006c007807f0126012417f97ab2c925a347f58899113661247c740938092003c0f2809305fe5a3410593d51f15082ec2e836483cb003c01980930d120b34b24409381260124bd596492d1a3fa444c889b10f61fd40f282ff1f190796022966080ff003c00d801f034e01fc0f2820b30ba5eac7ed420b85fe3dfa0f2c2ff2f5651547ca975b1fe1069617f8f7c80ff003c00d801f034e01fc00293d5034a0d8c21a93e31ec25eac30b956f1e590696bd8836128da063ca2a407f801e006c00f81e5034e5a8401983e70ae201fc01981a483cb003c00d801f2d4200cc1f38571034e01fcbd59455031e51b47ec41a7a2ae21f444d9648834b0ee41f24111a62e3dfa055c4cb22ad024e220808b00660f5ca4596e12d22036c44c84dd23ca606c316401f803e006c00780931e1a02ac7858f0705aa15c485f807f1e1102ae85e8f0c8127007c007809300924f542114093801e007c024801b0156024c85e811081575a34874401f801e006c0d2801f0156083c00281a727aa424a0d3c43527aa185cab78fdf271a5ec47c141a5834a069c77d41ab886a0ae414b82b7068d069e04981118092022c01983d72d22117c06d965102c2225c1058571043e085c0f291230fbe11a4088807f1a5e0e8a0d2d0bd219d02ae785965321d9024e220843f1e19007e85e915709963c3200dc00f003e006c05d88ff0155006e007801f0036000c0198093034e154c0d2823903563a1a11cc03303ce000c0198e8503575464a8f41a583560a3434181a48357001400180331cae547c2c28e5a834b154c8e485af031e19c43b581a51ce1069e00180331cf65becb5c4093800639d404981a7006639cc2bd8072834f001400180bd1cb603e62a980e18066161460b40bd88b20a3402f82392391024e0028459051a000c0198e7f1caa017c8e482391cfa2fecaed915f0af616642088881182e47d43f385430aae18a42e68e830e661bdc904401b803e000c007801b012602f41218e10817b02f40fa803328163a142c2951e817b0014b878e05185e30b40138e56812707d400f8003001e00cc07080931cfd006e00f800f017a03e40018e75000600cc165951907ce21f444d97211c2a5dac00d41339ce65dac70440f9800a007cb878e52817b007c001800f0066382c0708e7f0882024ea05970f1cf9007e09980f9001e609c05e81a70356007c1aa8093000a324c850401fa5620014344835505ee3dfc13c817528d65a149b0888f08f215c400f427986aa09e4a7187fb11320bb6ad690d684f30d5400282f702a106ae0d3835521c1069e86681ab034e43bc2bf936105aa058c19c816721d2472c7f141a7834e5b2413c41a7800a069c84a41ab83560c9a14cc40d2b9506ae049843f035609e634480850066484c22e889910f60f9c2b8950121a106ae00281a799ce054634482852eca0984c2f81b3275a05440d340bd826603e40078e6f1cea39dc00281ab0126065a00fc457050a06a47e5826130be008c00f80190c8202f41b992fd275906ae3448033087e154c17f94511c362264928887b07ce15c40d580852a0239e20d5c26b2b6a19047158733097a05a42754197a17e3962099c00f0266065ca078f02832f39dc099c00f026642fc083413381f2003c737843f00660f5c7048c3b1cea022c024855305fe5144a2a95731132225c0cb813310f6448c1f2953308f609c413c83a30355090e6218c47004e3a1a101c8ff1ced061e00290bd1cb903e600788ff217a39da007cff7001e36c2033d27b073100be1b68d52801f0bb4007802f030e03e412184330c3a03a41918181000a3d1c033903a81f303e4121418785da003c017827b030d03e621980f8830f57441c68ed281f3061c07440ab80064332017c00f259e00ba031d38d1f7d00be00782ed00c602ac8298ed1040641647a58143005e09b422080f90302480c5bb818f25e503e69c68fae80c7414cbb98ed1028600c482d8f4b00c603d692a8fae80c701242208165279a034c403880923ca01c43fa891101e9003e00290370606000c82c8e4718560bb41818e4701f2414c14691c900be00140658459304e0a640d88239081a2fec0319561001e12941c0839d098e0fd42ab832324da417432e8705242d0e7614691c908b2017c11c9561094a12b4001814103fe2f821c0c381072b155c165905c870300b41c040f99da20c0c723800301f241621c6d70f30090c0e17698270606391c829838d02320e5482d439988a6017cbb28fcb0106))) (q (ReplayFast.packedGroup 6 0x6c007805301b2033400f917508660014c1385010eae015c22a81cf064648ac93584a50045015e01384c7003e10cc2ac85010eae006c007805301b2609c033844f01c248ac1b4401f8036003c02980d9019a1e340138033003e01bc00b80e72d22117c06d943d08f222643fd94bd02c61d7c28287cb0f721f4402b862715aa2bcc5f48af080af025c817401f8036003c02980d9019a009c02b80b701c6007c81040e3839e21dc09284c708aa1dec8e2921b066102de01380570036003c02980d9006602dc71c902104b65d2c48040b7839e21dc092877b0ab21a0468f875f036a0ebc3ec40578036003c02980d90066093402b80b708f25664b42887d1136117462e8084816f009c2ac80b72a25038622784c7094a11dc0719575037614f205bc00f0036014c02b80d9049a02da042d48b1d95019e002900b217a403202bce41217a38fa029c0670036000c0298057004e003c019807fad22036c23c857109e5019e00d800300a6015c013800f00ce039c070902500fe0212073c18d1c7503863ad80030066117cc3c82b480ff117c44c87fb01b615c4019969108f2000ca5e82b502c601fa05bc1632f2d019e00d813b0036014c01380cf016e038400d80cf0006014c02b8027001e055c09e8aa5081a1a1c0338e38816f43ec02f8453000640940428695172a049413f80b681c343ec02f84532da2014c01398270eb6039c07080b681cf10c4266817d05ba4a1a070c45300060c5c09290ff0c2e55842069781051d01feac982532f41014e03f801b004e014c073407f80060014013801b00fe49ec806407f804e006c007805324f6001471a8ebd2f8a5d74163902480a70d04013c07f0036003c02983092036036407080af00de117444c889710f6448c98b802702263cfcb3480e8804f00cc43d83e700de03641eb8027022a3a9a089c04502f245dc04e841f01e5038608980d901c2082c76040e181b2038401983d728a2226443d83e71f4204569288553097a5eac0b48387298203aa029c01b2036006c007805302270bfc79d4053af6201fa013c0531f4a31ec63e802680a701240378053195232ac0cf902e81d33b14bed8e9281c3110476040a18ef61a04337407f8036003c71c901b00fe0364bc18ec080ff000c92b946a80df110421e80fe80af10fc21e9030803f050420680a08037007c967801a8047101409e834d1549006e00f801b001e00ccc13802300060d040028057111e04cc212845d113201bc00280031cba397c0428689032d01be3fd887b297a0f941f3816308f215c42fd40678eb604542a1845d30f247ba02bc05700c7000c033405788a65b440a34023803e006c0078023000a015c031909b1cb64e744158fc280c7001447f81a51cad015e007801b003e008c02b8e7521aa4e744158fd880af015cb8781a511fe3a1460a81e680af340c47f81a51d11008e002800f0046018c02b8f631cb64cb48fe812d02e200243fe93610fea20640374063801e008c031801e80df01bc17a4063aeca06b403f80e1174e4d84074806321c103a6bb281ad174e0482037c1ef00dd038673a807faeca06b40c7803311fe340c73b80bd059654641f3887910fa448444d97351c4a3a3c71884132815008e0078023000a422c02bc00511fe061c16580e10aae397a011c25d003e5d940d996d100365d2400798270312008c03f80e90226015c8704113ada22fec2c8824b3061015ebb281b103660a14b6891032ec23f64871816700ad03a6b6897650366008c03f8e74804706241428457098e4aa419880230032077c0e882f307964bf427e839280ff340c1014063817a59ca00fc01b001e007c031807f01d23bf4178964a81d3007c12f800f0036007c031807f1832044c07482d518ca49542c28eb481d310cc78990bd1e2a062c07441139d42069474e407f80c6007c00d800f009201fc1368c192d1a3de4096816080ff018c00f801b001e097c60c80492d1a00cc089812d2e464e34ab987f30a8621ec1f2847928e601fc7f4411380925a3403f8f8c80c7006c0318113000a49ec7704113801e006c00f806303ca131c2198005022611542278ee882270cc47814063801e006c00f811304da306421980630302480c91b818f2ace04b430b956f05bd018e002927b00c63d6a089c01f04be003c00d801f0226006c60c84c70866003c1b8803302460f9423c8f7f025a4e34ab997251fb5048e2208d9a822742f412f8c1905f6058200fc00f003e044c59a8003029e041c2bf80da8227382400f801b001e044c091804903ea1034099965101b6117c10a8571112e448ca9982710862000c13086172676191c2c8963316fe39ca099c43105dd048e34480851cf21a24ba04113801e044c01981331ce9044e0078f7105ce5c3c73b401f8036003c00f8b35020e00140018c1b018e044c2e197c50862000c2638033087e5a8ca45943d1132094c9628ba32c66103463a8adf0c66172c2e28359156e2b6c227823e822749ec774401f803e006c089837f0245044e00f801b0226056a10bc0031ced056e002833b06bd044e00f801b001e044c1c286890862110401993c52529044e19d801a803f003c01988ff0266003c47f80050226381400f970f1c25044e00788ff006604cc007801f00921104045800511fe00cc1eb858522ae49f4a9f8879042e087c891815b24e6) (q (ReplayFast.packedGroup 6 0x2bda029c01f005e113c02f80530b5e0c4c30e8295091e4a4a029c02f00be005400780070046095c10d805b19fe014c44f83ad08c9016e00a905280a70054007821b000e095c21f860519fe227c42682a904e247240c78d4f1f5d00ae00a811900560054007800704ae0a7406780531c8e49a440087f9109a448caf880311da21104c4581c924e5014ea528271196e0a54727402b802a00ac7234007800e00be00a8118800f001c00a8db0805b153482a4007802a4164003801f802a003c018821b002a57047684007803e099c0018015001e227414e96d108a6617c1a38007016e05dc0554007803e22740038015001e0a740168453068e495420480ba800f00548298267086a114c1a3802d002a003c01780032b5612d414e845f1132226c3fa925501765ec41678031300e50dc0358007001a51f42f385d3243100be00a821b001d00b600a80c7001d00ae0168015005e003a00fc015001e007c82c8e47000661ec82d4023802a416a00fc0151c8e3b4400a800f053a205c93b401b88aa028200ac0150882117c44c887b22ae007c00d836e803f006c0298de4802b00ac00d805d003e008c03f827b00de006c00f9827004601fc00a8d63012e00ac6b496ef28a1005613495d10182116440e8c970492005402d8407013a05fc0dc82d70d0a07ea03fc023003e006c029830a80df007c011801b00a600140378455053e006c00f8023000a01fc6ae8dc3018222942a98dd71b1605546ba407f8036007c0298023000a01bcae8801b1ac101be6e58d6b00be030445295b11bae32d46cc818f1b065b2c08d4023800a006c011802b00dd006e00d984b00fd039e2a9854d1e0d038611c8efa81b710cc198407f8036527c015807f0035014e85e802b1bc6006c015805280ff0a742484073aaca0644114405d853a121a029cd21053a03640f2402b8056014c1ba402b80e610fc03f805d2ada00ac1df40c7853a5b441378435089e0ae400180bb068e617c26791b3015716ec5fd407f80a6377402e97b100a610fc22f889910f64c5c6bc405d80ba01ce029836680bb01740298d4880bb0d0c011405380a60174055405380a601cc019843f00fd01ce02e801b00a6001400197b100e603e484a4073a916226c3fa843f01b615c4bd8826f086a0014063925500e5031eac38f5c80e700142a982ff1e4605a4107405380ba014c173405d80e6006c00180c72f620174441887d0fee226c22f95872b01031e0638073087e08bc06d40b788a65b44218861704ce09443238c11058501ce029801b053a000c05b807301ce085c1cb801901c25ec412980030c46086cb288ea3262e185c92a824f10f20de419440e780e6006c6908efb003610fc01996911a4201cc24080e30036348403980531c1101ce00180e7219e006c0748033053a188c44e80bb0ae201ca074c0c701cf006c21f80db0ae20a74311889d0176006c05b825300a60a7406794a504e2522c44f884d087e036c2b8821b217e0ab473983c3176a39e205bc01b000602dc07380e100a6085cbd88003066a132c08840e7816e006c6908efb003610fc01996911a4202dc02984811c12038ebd88e9881c3612c78640c780a6085a05bc003016e433c05b80530006031c73b97b101ee5602063c01b016e014c14e8623113a036c2b880bb042d02f600190ce816f006c21f80db0ae20a74311889d0176006ca45889f109a02da05dc61704ca114cb68843504120d1c14b864718222e54393847301e102de14e80cf2e61015e70d84811cdd014e00d805700a602ae00280858006423202bc01b04aa021402b943d087a000c93d90d6810b015c019948b273e226412987671745015e00d800300a602ec8674053806600be12a939e8047007c00d800f004600bc02b80851a9a153421e8052810b015c47f808511321fec8fe95651b1e13340d040579a921d9c135800317462264b25948b1be900be00d8d49001e006c00f8023005e377400780230036538c3fd8899010900be001802f018e02ac02b8d4a8157156c909810715ae170c206402f9a9200e400180ab1bce37b40b5802e815700e46849480805f379c6f7988d2d71008e00d800f004649ec9a58d48804f06b487d40238036003c00f98270156009c2a98437005e008c227801f00be0a3488580bd081a2fecab08533094a12b4182865d17c500be9a5802e8157000c05b8b690155015e6a4817500ad02ae6ee80ab0006154c0708d8f02d2015c6a440e184d6000c22796d100be529487d90f50e3e4b041e582f304f210345fd83f922d612942568ba117c207cc5e140b78262379421f8ddd29023522055c003018e5b442278fcb02a20a6204bc441087a3592042c8ff06d501be6a288ff1b91019e18694ce80af04846f697831ad5014e9298d50804f352c47f8dea80472cd46a4401f9b42006e00d800f00a6009c06c80cd003e45d40ab81611d81007e00d801f204a003c029802301b202ac76040239c7e03ac220975d2d9d007e007801b00a6008c037845f11361fd401380d9019a007c8ba803302ae4dfc7604023804e006c007805301b2033400f91750866609c26385590046015c22a8877039e1dec191922b024a11bc45386192bc61f5c18f83af251d015e007802308f2566443e889b11061fdc013801b00a60364066801f22ea00cc0ab937f0109008e0138559098e) (ReplayFast.packedGroup 6 0x1c000806b003e002c62b80e7000a02aca09400b800e00141a880050016592c44b8257087a001c3258605008e02fc085826324aa24f407240479da649540e08d4f1d51007e0358001001e008c0038075003a02bc07f801f07ae315c0ee8ec31d7a52b476582c924aa3a9a00fc0071d763fe400f800702163fcc1ec84b7292202341ae400b800e3b54085903a8003008c03a801d000e0194025806b0a9a0674b46964b000a002c0008899112e22848f2883910f6448c44988372a1e011c027804b003a01d4011800f00d6011c076819d0a9a029c1319255036e095c5a8855d05764194bd58fb8808f592c44b968d001a029c2e1800700ba495408694ad06ee011a02ec605061a326492a8fa2809f095c2c2827503fa07e4a028417054601a411581d68097003c0118075003a001c027805d295a01ac02590e92f5649547f5404b87ae1104045860500961184a48889923ca21ec2c29405278618a426e90268097154c025406b80de01d202ec00f003a01d4011804f0882001c020800519d2401c2c281cb04ae427415d9601213e4bac848404f8882001c6678ffb04ae001481d94ad20da09dc037905f085e013ca28404b815e34a40e54023803a01d40258007018a0104aeb8022809701d400e800f009601ac02e8007018a0104aeb8233000a23b484e405da17a012e0258005000e031402095d7046623b4820404b800e01dc06280412bae012c32580792d1a1534006805108c2017444b95b701c901e600380c50082575c11b4075800e391c62b8e0900fe391c035c585091100be2d9828104250076007802f00ea47042c2801d000e315c0378091034e527c07f401d8102001c0628c570282161404b801d00f2375c00380c500d63a7a03cc54d013a12dc03c409d800e0314032842b00d706740354097a1a60206040843d003a484c92940818af6001c062804118ae09041348dd70122027404081630aa605b42079252812300fc7834081807e3a7203fc00f1ce101d603a802f000e315c00781f51f9901d6017800718ae003c0fa8aa71d0901ae557809f036d017600380771d9a40e404f8096805f003c0178e4700ba484c2ad814103fe098c12b8bac80bb001c219805d0316560a02ed05520ae3b44b25968d1132002c0008839060d00be0078e47005e01740578ff90ab63ff40038141014215f405f8ae280bb00bc2ad8007018a484c0a081ff15c500be7fb801d980e001a007c07f00ba024400780d9003a01d4035802f089e001c200805907f61664a56855301023c0c055c58501dd020622097ab28a2227c479819b24aa3f6a017c0051dc20014017406b80fe0174048800f01b2001c17394ad00d639da03ac01d00fe0174048800f01b20a4c003401d80fe0174048800f203601d409d8007295a0f5c00e82c924aa3e8203ac07f1c71003e003809520a6154c007805508ae00140658e470082042c9fe93db017e49047d590f5031e05a4116808123ee04a4061401fa96a4002007c0070aa63fdc00f807500b2113ca56840107f6166405583452b4622644148897189e49540078ea881571104bd58461113e23cc0cd839a803f001c6128e03040a1104a56825708c2007c7274075800a01d4766409180fe024402e80ab01aa527c0d3834e8157128ca4f96b72e71024603f805d1c8e414c0038091017e0c42050cebb2f560d72048d053000e01040a08263013a05fc0e18ff701224b6c19e40918282551ca0c407f80fe0284048805d0156154c00380c51bae455c43e889b2c9221fc8ac800700ee02dc04f80b4816f5cb474c40b5800e031402095d700ee077475540ab800e031402095d7064d02a624081c6814302442c2800700fe0314020805d014209a404e80d5030a001c7bd809f0902071c7eb40a1800e0314020825f013a06140038065016a11048658aed1eed025ebd580051f55024603f805d20a6001c04f800700ca070c09f407f9c8e01748e68bb7038a001a02ec4c700ba115406d807f1c8e0014048949f1c69024603f8e4701b2017400394ad2a3200fca4f8e0080ff001c603800700ba391c17394ad2a32001c03b8e09007f00fc2cb405d80de017200ec0d9000e093401f800528160074806406f858a001a02ec05d1cee391c06c806b9c1238e461b81ca80bb001c6038e77000e01dc04a805f00ba0164227840117a601f497d84a5095216642d985ad0ea60e0c723806f0312507c1e38e790b0a155c89a825300d501be302982b0b0a382473c8e1b2d9e155c44c889f226a479447982530c52131432a879304e20a247158165012101ae1a9838e80bf391c85f8e7280bb061c102405ba23a1044c414053abf61fe48918801109a09640f5821d00160abc0e480a8805f5eac015d2551f7d008e03b8200803f0bf40274017a83e00560d982912391001e00a80071b61003e0b4843f0c0a0234983830f03264b1a003c01f000e005c00a800f044a0a7411d8623028210340ff8b7c803f005c00a9056802f00ac00f8015001e0a74003862300a6005c15d8015001e001c016905d04ae086c1e19232802f00bc00a80532b56008c0078007053a188c82a802d02d6592c00b8897172a224c24d961301e9014e015805b00a6131c017844f08660c140038015001e1874768984f20b5016e0298007002a003c12b96f5031658041318faf008a04f47a5814302ca)))) (q (q (ReplayFast.packedGroup 6 0x38aa025c001068200760058001003a013c235805b00963bec77e95a31132494487e80e280b7002c027846b003a0f5c21f80230002188c44e80070096010421a8efb18b20014ad18ee11132113c5e982b9094a46cc30b826726ee55bc0b18242809f000400381bf009500d6002800b1dc1008e000800300464374011805b009e00d40008003000e01dc9b29022806b008c01a405b8046013c029c0010006013473b404f804600be00583350001008e21f8023005e07a4003805b005e013c02997b10001014e017800b00a6038202ed6d11861014e029800700b70004c1b805e80a700bc027802f0016008c14e843f0002185c1338c1904a20b8c049404f801642fc707402f809e008c21f802f2416620a017c023009e001421f9883005e40da014c24f261200a2027c0070002391cc1b801c8047008c005800700ca42fc598402380463fda026c001306e001a011c023000e00049eb800b217e5fba025c00b1c11008e0038077003b002c768400f817a0002005c023003a000400180070016003c02090cf2f56228c7ed400b8046007400584410002000c8119883008f0004001920c80470134023801d0016110402598830045013600e8001000e06fc007404b8002000c0874047803a000493d803f800a021400040238002000c811401d80161104011803f008e00e4a40801d2035011e01f80230016110401b801d29023fe201fc023001611040008007007e484c23088972246011c07693f9032239c41528fd4808f11049098461112e406c186901c807f00040258435000e01040058023007e011c85f80050882022c30b826726ee058c02697ab28a22264015844f2ade0d1c25a97b105823c9a026c001000e01049bb81630c2e10d400284410c46227486590851a26100402c844f2ade0fec1a381ab1fa6177c25a868703220ecc04390d102525c42025c00b0046011c22080a70002000c8e68461112e448c9fc818f032238ac14381e0808f38e400084350276185cab7901b2f563e8201fc023001600fc0238e4701da417cbd58158808f11047fc80671ff500fe01180010c2e04647239053086a5eacab78fae803b0884afd825510021fe442691230039008e0118001045e00fa011c0050002008c02e8037001611040008623310655ac0b381168047002c08c802300de38cc0768e4a805f000493d802c801700bc023800a805f001c00093d7001e002c0238001000e4f5c005805308824734230889910f634e434482e7080208cc2ff8623113a09840178561171e2ebc0f68e791cde490c01097ab1c3606bc715402f800e08cc02c802f0002098434484010bfe4f5c8e6804b009a013c2ad8057067d014e00580530002001485f805b24f65e74869916f01f5016e000979d2111014e00590bf000210c400393d7000a0bbc7398e791ca61a24029400b8016110401b948120a60014000805b00bb0e44016405b806e1104053988b2ad6094c0b8800108620bbc0b3816300020014001861700b6157c05c87672d8219b40e681b71f760704a5d816e80b7000430b8623113a131c93d8cb91e8e3eac3b08b8880a749ec010400b8016001a027c007080201640008623113a010c47e939130a901360038233080201640008623113a113c5e983fb095212942d683d1063a1c1c300838900c100be0ef802e80970f2414182d2808f00e422080a724ca041a01ac2e10001008e93d8000801f085c000400b87e2000600380010016315c78080230256003a011c001000e002c62b8f01004611040008007001e00d41bd804708c2225c891804d295a495487080ed2ae24fe201ac007004601640258001113a113c03e804d006a3df486681af2f563f62026c00103a6002a025c04b000e002c62b80011e01012e0008035001639d486683eb24aa3f62023c00f001600040038e8705b203b40ae40358002001c1628e748047000419b401f83224e0a007c0012042003c00582e5000d003e0009021000e002c62b8001003e003c01197ab1fb2027c73a40239c2212c4750401f80160bfc007c007000239d460390cc80174164000c00111fe001c08c801f295a416c00f81190002002c0078ed1000e114c5e98005019602540118035005a3d2c00bc4a9002d00d600081bd001d008e12c8035273d007e08c8001001e002c768800700aa007c01190571e96416cafd805b05d248740f5911d00861fe4829802d04e2076c20b91212e92472401480d11f5d008e000800b001e3b4412c91fd10021fe43fd91f5109a448444c81ff20ae47a4315805b05d208748298417055e5bd40e4932f1f5d007e000985320ad003e005800704e63b42005c001001602cc007401d84ee4fe40e482aa801f0004005800708820464afd9883001e52b4026400f8882014c82b400b801623fc000400b800e003c0058001030652b48008145245d003e00088ff001e000498f9492801f001c0058059304e0004220844f00fa003c00e94ad08022f4c1fd84a90b66416c01b8605242a59ecc45873320a6155c1c1905c803b003c0009057006e614cc45839520b5003e12d80008017000400288ff206d0006007800700ea0074000806b003e002c62b80472c9622648f293c3023e003c00e807500460004035801f0016001c0028c57008e592c44c91e52786161412b843d1dc63ba497582bb1dd5011e007801d00ea) (q (ReplayFast.packedGroup 6 0x4c8425e814b077a00dc023834b04ca1d74179838a804b001c029803f00ae016c012802b26ca0082015c02b005b02e402f402b8862054c1678036804b57ec3ff9159106a022402b83d70ff20acc400883d109a095401c8035005e002c4f390fd096e05d415093b7040e011c23f847b0c1621c434f891b104a00940ea81d92be206540cc8015026a017c02a83ef065e0c9415e402587861cfa011c1690059006e02980018002004e001805a800323fc011829d002600040538005008a009400a80cd25be45d40158021001616bc30e801b006e15842aa873907862b9c567837d2e1100960098001295a0084012805f03225784005816904ae087424c402580260004053817900e2009402c832b0136532a011c013000a001c01180152e1e4f5401040138006016c0298017000200cc009800500724e1402f803d000e623c3fc832b22465e2c21b403d80a6001401c938500be000400ec0a70031004e019850d002e0144223800300b6014c1eb80350002004c003925500be53740c888071012479443d8889003a002c108939700de01e439080d70c06181c01b92bb280a008415892cb0035007622a982700ba000c02d807b0866131c301861b091a33aa009c033002e000408e800b003a017c0098210803b011402984b902f2037ca368015031e0072019c01700a2000c02d805300ae00cc002825b26bd00ce000802b80ae067405395e10016279c0c2925500ea05a402f40238962000200ec04919de500a009c34b04be5f2a000c00300a6016c0238013000200848af88830fee5c8a009c8ff0026000491480068027007400984550002008cb8780168047111c98b8879110a089cac8401d8016004c08e8004802723fc00980010c960074025804f009a12dc22585492cd20674403880b24a220a4462852124aa00b489b867726e1007602b80012452004c00580072bd2017c0d196ca802723fc000801d008e50240028057086600cc1eb80490116005c22881f100be034caa994251802201c301834b0026076c199401d800a09ec0034001802a014c00088ff00b50006002804100b6011c0008023003a1614054802a80470144223803d0c3a098c92a802326aa017a011c051088e008c06981650322514c976880703b620a49d7824e80fb022c25e81910831010616280048003014c02d88ff002a014ca56814100b6011c0029673008201f400382570c3a01fc03d800b092600040b98bab15c202645a3407f8042015cb00800b13ce12dc097407d980e002c921887910fe448440d9159013e019c02f407b88660c8a03cc169226e22e401d4075836e156c58f406b82721c1c11a82f3079a0d2202cc05907de134c0bc824526690096089817901be010c02c83ef004a01ac0af80a5048e1084ad0402580b2037c02184d5020a01ec012407188660cac081401984ba0d5ca5c817b085a50ac127801904ba037ca5c977906b605ec1ab842d09aa0a0cb8e9647049e0c6c55a406f870e201ca29406b82f203ca034c2eb01b9019e24082d080630014162803100cb495402f4031802a01240458191024e201c40487f500ca20a403880150062018402381f701a6059417a92ef03c610540094065a2ea4f3c60c400180022d3a030c0010431017e0008fc480bb000467b405b800242b202bc0012151014e0009044809f00047b6404d80023daa025c0011c31011e0008f68807f00048574037800242c201ac00119e100be0008cf4805b0004792402380023f1a010c00121550076000907a802f000483c40158002373a007c0011dd9002e00090a6800f000480740059cc2000600e80070002000c010800f29c61fec44c82ed0002000c003800b002a008c0028016804700740108023000e011c0008003001e04047bf400f8046001c007401785ee005a011c0070046005400584530002000c00282f7047900860008003000e416a00ec00700a6002a00ac007007d002e0178007803a10fc01b9883003a00d401c843f2902008c01680070802002c90c85b32ac201540a680210002188c44e85430aae484c86884a9094a0054343822d063a1c1c30091b30e9211d201bc007001601dc00e8021006a00e421f8320806b008400e843f2416620c0038273001500b6010801d087e00140168039088500b60028021241600b2010c01d004200e421f83bf00010086010854d0016007400280cb00460004311889d0c2e00dc145802d08a605ac18c84cd02ee0a3c7dd402d800e002c03b801d087e620c7f94021801600041a08007001601dc00e843f1ff600b4c41400b8042007421f800b006a11acc41403580163b0400e803505f2008a01ac01d004210fc00582db1da5008600e843f006a1534c41803500163b0428680010862008c005868905de008478240358002002c01a927b1df9007600e804d009e012c003801d087e008c0008623113a473402b8461000a226444b805d24a2224c7298e6f1ce210042298bd321fa486424d8e1b0b66584c14d8e2a80af012c003801d239a013c02a843f004611840028899113e017492888f31ca639bc20092190b32005c02b8e1b2dd205cc15f8e2b082e4af4232404f800e007400098371c8d005e011800708a62f4c0008623113a005a025c007003a0004c1b8007003a10fc011800100963054230889711260b9c2298bd3093639c418c9613099a) (ReplayFast.packedGroup 4 0x456487e805709a61fe4891801b007e1134016840b015900b6013800b021208c402f402780a647f43fc888502e2006c01f802d002e0144956802700425e74003402da4f6015c8b7802c8057614c02d4029803600fa013cce5236d008e0b98022804b003c01f8025004e00a402d4027804e009401f806d002e0174229823d00c500a69678d02804f0094967803f000a009c681805a804f009401f806d002e01dc00a800b28d21fe4890817503525d941a5818f25a2020c02f4025804e00940028029306e185c13383411832015c023813d00c2028c92a818b26f2017c0588165032a2bd2014c025000a60dc029800b002a5ec46578046804b0094311802781b2014a012c05b004a001c02982552bf620043fc87fd0ffe20f4890881922b20d0430b800b02ea009c02a8033008603f4015805f004212f489c81db04ca00a2019c3410016014c023806700be134c0d68bce8057115c12a80532bf6200442687ff106a0d04005817500aa00cc01b86170ff2448441e982700ba010c07e805f097a0994180806b30be00a403481db005500ce2aa845a8057010c0358bb5063a15c409b8402804f0d040058175000e57ec3ff88350ffa20643fc91211002213412a808f304e017400a80cf2656086c87a801724ee43ec0138271252e063c02f82a70076))) (q (ReplayFast.packedGroup 3 0x3f8200ec029000e011c92a805f01a606447f0911f27f1005e00b800d002300449cb401783220e1c10640018052000400a801730f6001a00bc01d00be000400a80490052113400b8052803b009c00e8046803323fc029401782ce005a000c0290002014a00bc039003d000600c8001014e0be4010802b005a005c226916f2aca015c3fc927b224644848b1800a805b489401040198002009c05380470032017a000c02700a60004023803f304e0174003827700e6017c12a95fb2d7a1f6c3fc8021002e448c0d7942f00ad009e00d80a7006a00bc01f8053004e016c0648b35000d009e013800b0212017c02991fd0ffe) (q (ReplayFast.packedGroup 2 0x3492a800900521134011800700ca12f40698191029220b440592730029001e92a800d000e00a422693d700b61814008807d00bd00461eb8052801b011c004d7b124aa00a402d805f0012003422680110011001e92a801d2f62016c02f8007005211343028277002d002625e8605089a01bc1118009105e) (ReplayFast.packedGroup 1 0xe000c029800101b2001400c8008800b001496780018002003a004c013000f0094000c0070016006c01f8001014e00c2003c001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38148 : (runProg 6 (evenMask 217) (s38148,get4 s38148 0) p38148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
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
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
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
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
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
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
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
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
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
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h18 h36 h38 h44 h56 h80 h82 h85 h94 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s38148 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R Z7650 u98 98),(R u1 Z3 1)⟩,⟨Z936,Z4372,Z936,Z936⟩,⟨Z1854,Z5918,Z1854,Z1854⟩,⟨Z2699,Z6889,Z2699,Z2699⟩⟩,⟨⟨Z188,Z3639,(R Z7774 u104 104),Z188⟩,⟨(R u85 Z1175 85),Z4664,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z2135,(R Z6254 u98 98),Z2135,Z2135⟩,⟨Z2890,Z7025,Z2890,Z2890⟩⟩,⟨⟨Z504,Z3854,Z504,Z504⟩,⟨(R u91 Z1378 91),Z4937,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2376,(R Z6616 u104 104),Z2376,Z2376⟩,⟨(R Z3076 u44 44),(R (R Z7155 u44 44) u108 108),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z706,Z4120,Z706,Z706⟩,⟨(R u94 Z1543 94),(R (R Z5378 u36 36) u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨Z2558,Z6761,Z2558,Z2558⟩,⟨Z3257,Z7278,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3433,(R (R Z7670 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u18 Z1004 18),Z4460,(R u18 Z1004 18),(R u18 Z1004 18)⟩,⟨(R u101 Z1892 101),Z6053,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6913,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z296 u69 69),Z3696,Z7792,(R Z296 u69 69)⟩,⟨Z1203,Z4728,Z1203,Z1203⟩,⟨(R Z2193 u44 44),(R (R Z6465 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2930 121),Z7050,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3880,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),Z5074,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2406,(R (R Z6646 u44 44) u108 108),Z2406,Z2406⟩,⟨(R u57 Z3123 57),(R Z7178 u98 98),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z738,Z4184,Z738,Z738⟩,⟨(R u27 Z1565 27),(R Z5466 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2604,(R (R Z6822 u44 44) u108 108),Z2604,Z2604⟩,⟨Z3283,(R (R Z7336 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,(R Z7739 u98 98),(R u65 Z62 65)⟩,⟨(R u85 Z1070 85),Z4532,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1962 37),Z6084,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2801,Z6980,Z2801,Z2801⟩⟩,⟨⟨Z382,Z3750,(R Z7810 u104 104),Z382⟩,⟨Z1239,(R Z4801 u8 8),Z1239,Z1239⟩,⟨(R u37 Z2290 37),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2948 57),(R (R Z7111 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z3996 u8 8),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u91 Z1427 91),Z5135,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2434,Z6719,Z2434,Z2434⟩,⟨(R Z3181 u30 30),Z7234,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨(R u16 Z780 16),Z4252,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1625 16),Z5595,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨Z2646,(R (R Z6849 u44 44) u108 108),Z2646,Z2646⟩,⟨Z3302,Z7366,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,(R Z7755 u98 98),(R u65 Z129 65)⟩,⟨(R u85 Z1125 85),Z4600,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6194 u98 98),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2837,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z443 65),Z3803,(R (R Z7830 u44 44) u108 108),(R u65 Z443 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4870 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2342,(R Z6570 u104 104),Z2342,Z2342⟩,⟨(R u121 Z2981 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4052,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1527 94),Z5296,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R Z6741 u44 44) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3201,Z7261,Z3201,Z3201⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4316,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5768 u36 36),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2681,(R (R Z6865 u44 44) u108 108),Z2681,Z2681⟩,⟨Z3319,Z7385,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3385,Z7656,(R u1 Z9 1)⟩,⟨(R u91 Z967 91),Z4404,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5981,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u37 Z2708 37),(R (R Z6894 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3645,(R (R Z7778 u44 44) u108 108),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1180,(R Z4680 u56 56),Z1180,Z1180⟩,⟨(R Z2140 u44 44),(R Z6261 u104 104),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2898,Z7029,Z2898,Z2898⟩⟩,⟨⟨Z509,Z3861,Z509,Z509⟩,⟨(R u91 Z1382 91),Z4988,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2380,(R Z6624 u104 104),Z2380,Z2380⟩,⟨(R Z3099 u108 108),Z7159,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u94 Z716 94),Z4136,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1547 94),Z5383,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2562,(R Z6769 u98 98),Z2562,Z2562⟩,⟨Z3262,Z7282,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3443,Z7674,(R (R u65 Z34 65) u69 69)⟩,⟨Z1021,(R Z4476 u36 36),Z1021,Z1021⟩,⟨(R u101 Z1898 101),(R Z6063 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6924 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3716,(R (R (R Z7798 u44 44) u104 104) u108 108),(R Z322 u8 8)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4747 u8 8) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2214,Z6473,Z2214,Z2214⟩,⟨(R u121 Z2934 121),(R Z7058 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z565,Z3885,Z565,Z565⟩,⟨(R u27 Z1399 27),Z5081,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2414,Z6653,Z2414,Z2414⟩,⟨(R u121 Z3138 121),Z7182,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z761,Z4204,Z761,Z761⟩,⟨(R u27 Z1572 27),(R Z5472 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2618,Z6826,Z2618,Z2618⟩,⟨(R Z3290 u56 56),Z7341,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3545,(R (R Z7743 u98 98) u104 104),(R u1 Z89 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4548,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1972 37),Z6094,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2805,(R Z6995 u98 98),Z2805,Z2805⟩⟩,⟨⟨(R Z402 u104 104),Z3763,(R (R Z7818 u44 44) u108 108),(R Z402 u104 104)⟩,⟨Z1243,(R (R Z4822 u8 8) u56 56),Z1243,Z1243⟩,⟨(R u101 Z2307 101),(R Z6546 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2952 57),Z7115,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z640,(R (R Z4012 u8 8) u36 36),Z640,Z640⟩,⟨Z1446,(R Z5174 u56 56),Z1446,Z1446⟩,⟨(R u16 Z2439 16),(R (R Z6724 u44 44) u108 108),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3186,(R (R Z7249 u98 98) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z787 16),Z4268,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1641,Z5688,Z1641,Z1641⟩,⟨Z2656,Z6853,Z2656,Z2656⟩,⟨Z3306,(R Z7372 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3591,(R Z7759 u98 98),(R (R Z163 u8 8) u36 36)⟩,⟨(R u94 Z1135 94),Z4616,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u57 Z2074 57),(R Z6204 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2847,(R Z7013 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z463,Z3813,Z7835,Z463⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4888 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2351 u38 38),Z6581,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7143,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u16 Z675 16),Z4068,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u94 Z1531 94),(R Z5342 u36 36),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨Z2511,Z6745,Z2511,Z2511⟩,⟨Z3205,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u18 Z892 18),(R Z4332 u36 36),(R u18 Z892 18),(R u18 Z892 18)⟩,⟨(R Z1737 u38 38),(R Z5776 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2686,Z6870,Z2686,Z2686⟩,⟨Z3327,Z7389,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3401,(R Z7661 u104 104),(R u1 Z16 1)⟩,⟨(R u91 Z980 91),Z4424,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),(R Z5997 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2729 101),Z6898,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3663,Z7782,(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1188 85),(R Z4696 u56 56),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6277,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2908 u104 104),Z7034,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u27 Z515 27),Z3866,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1387 91),Z4996,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R (R Z6630 u44 44) u108 108),Z2388,Z2388⟩,⟨(R Z3103 u108 108),Z7163,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4152 u36 36),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u94 Z1551 94),Z5401,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R (R Z2590 u82 82) u98 98),Z6773,(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3267,Z7287,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3469,Z7680,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1033,Z4496,Z1033,Z1033⟩,⟨(R u101 Z1939 101),Z6068,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6931,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z334,Z3722,(R (R (R Z7802 u44 44) u104 104) u108 108),Z334⟩,⟨Z1230,(R (R Z4780 u8 8) u56 56),Z1230,Z1230⟩,⟨(R Z2221 u108 108),Z6486,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2939 121),Z7062,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z579,(R Z3934 u36 36),Z579,Z579⟩,⟨(R u27 Z1403 27),Z5103,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2420,Z6664,Z2420,Z2420⟩,⟨Z3155,Z7186,Z3155,Z3155⟩⟩,⟨⟨Z768,Z4220,Z768,Z768⟩,⟨(R u91 Z1586 91),(R Z5495 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2627,(R (R (R Z6841 u44 44) u98 98) u108 108),Z2627,Z2627⟩,⟨Z3294,(R Z7356 u98 98),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R (R Z7747 u98 98) u104 104),(R u1 Z101 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4564 u36 36),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1996 101),(R Z6138 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2821,(R Z7001 u104 104),Z2821,Z2821⟩⟩,⟨⟨Z406,Z3784,(R (R Z7822 u44 44) u108 108),Z406⟩,⟨Z1247,(R Z4853 u8 8),Z1247,Z1247⟩,⟨(R u101 Z2316 101),(R Z6552 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2973 121),(R (R (R Z7130 u44 44) u98 98) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z647,(R Z4028 u8 8),Z647,Z647⟩,⟨(R Z1470 u30 30),Z5215,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2449,Z6728,Z2449,Z2449⟩,⟨(R u94 Z3193 94),(R Z7253 u98 98),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R u16 Z796 16),Z4284,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1650,Z5699,Z1650,Z1650⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6857 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3310,(R Z7376 u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3613,(R Z7764 u98 98),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,Z4640,Z1148,Z1148⟩,⟨(R u121 Z2096 121),Z6210,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2854,(R (R Z7017 u44 44) u108 108),Z2854,Z2854⟩⟩,⟨⟨Z475,Z3823,Z7841,Z475⟩,⟨(R Z1330 u30 30),(R Z4901 u8 8),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2358,(R (R (R Z6601 u44 44) u104 104) u108 108),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7147 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4084 u36 36),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u94 Z1535 94),Z5360,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨Z2541,Z6752,Z2541,Z2541⟩,⟨Z3232,(R Z7269 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u18 Z899 18),Z4348,(R u18 Z899 18),(R u18 Z899 18)⟩,⟨(R Z1788 u36 36),Z5829,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2690,Z6874,Z2690,Z2690⟩,⟨Z3351,Z7395,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3415,(R Z7665 u104 104),(R u65 Z22 65)⟩,⟨(R u18 Z1000 18),Z4444,(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6005,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2738 101),(R Z6909 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z287,Z3690,Z7787,Z287⟩,⟨Z1194,(R Z4712 u56 56),Z1194,Z1194⟩,⟨(R (R Z2169 u98 98) u108 108),Z6460,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2915 57),(R (R Z7046 u44 44) u108 108),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1391 91),(R (R Z5017 u36 36) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2398,(R (R Z6639 u44 44) u108 108),Z2398,Z2398⟩,⟨(R u57 Z3111 57),Z7169,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u16 Z731 16),Z4168,(R u16 Z731 16),(R u16 Z731 16)⟩,⟨(R u27 Z1558 27),(R Z5421 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z6777,Z2594,Z2594⟩,⟨Z3274,Z7292,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R Z7735 u98 98),(R u1 Z42 1)⟩,⟨(R Z1037 u82 82),(R Z4516 u36 36),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1958,(R (R Z6074 u44 44) u108 108),Z1958,Z1958⟩,⟨Z2794,(R (R Z6975 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨(R Z349 u69 69),Z3743,(R Z7806 u104 104),(R Z349 u69 69)⟩,⟨Z1234,(R Z4792 u8 8),Z1234,Z1234⟩,⟨(R u37 Z2281 37),(R Z6536 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2944 121),Z7067,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z605,(R Z3984 u8 8),Z605,Z605⟩,⟨(R u91 Z1423 91),(R Z5128 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2428,Z6692,Z2428,Z2428⟩,⟨Z3172,(R Z7230 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R Z773 u80 80),Z4236,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1597 91),Z5527,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2641,(R Z6845 u98 98),Z2641,Z2641⟩,⟨Z3298,(R Z7360 u98 98),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R (R (R Z7751 u44 44) u98 98) u108 108),(R u65 Z118 65)⟩,⟨Z1111,(R Z4580 u36 36),Z1111,Z1111⟩,⟨(R u101 Z2000 101),(R (R Z6144 u44 44) u108 108),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2830 u56 56),Z7005,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3792,(R (R Z7826 u44 44) u108 108),(R u1 Z424 1)⟩,⟨Z1253,(R (R Z4862 u8 8) u36 36),Z1253,Z1253⟩,⟨Z2325,(R Z6560 u98 98),Z2325,Z2325⟩,⟨(R u121 Z2977 121),(R Z7134 u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4036 u8 8) u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5253,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨Z2464,Z6736,Z2464,Z2464⟩,⟨(R u94 Z3197 94),(R Z7257 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),(R Z4300 u56 56),(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5747 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2677,(R Z6861 u104 104),Z2677,Z2677⟩,⟨Z3314,(R (R Z7380 u44 44) u108 108),Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z184,Z3632,(R (R (R Z7769 u44 44) u104 104) u108 108),Z184⟩,⟨Z1167,Z4656,Z1167,Z1167⟩,⟨Z2117,Z6232,Z2117,Z2117⟩,⟨Z2858,(R (R Z7021 u44 44) u108 108),Z2858,Z2858⟩⟩,⟨⟨Z483,Z3835,Z7850,Z483⟩,⟨(R u27 Z1363 27),Z4909,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2369,(R Z6605 u104 104),Z2369,Z2369⟩,⟨Z3070,(R Z7151 u104 104),Z3070,Z3070⟩⟩,⟨⟨Z702,Z4104,Z702,Z702⟩,⟨(R u94 Z1539 94),Z5372,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2552,(R (R Z6757 u44 44) u108 108),Z2552,Z2552⟩,⟨Z3240,(R (R Z7273 u44 44) u108 108),Z3240,Z3240⟩⟩,⟨⟨(R u18 Z906 18),(R Z4356 u56 56),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1813,(R Z5849 u56 56),Z1813,Z1813⟩,⟨Z2695,Z6878,Z2695,Z2695⟩,⟨Z3372,(R Z7646 u98 98),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R (R Z7653 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u27 Z941 27),Z4380,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z5930,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2700,(R Z6891 u98 98),Z2700,Z2700⟩⟩,⟨⟨Z189,Z3641,(R Z7775 u104 104),Z189⟩,⟨(R u85 Z1176 85),Z4668,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2136,(R Z6255 u98 98),Z2136,Z2136⟩,⟨Z2892,Z7026,Z2892,Z2892⟩⟩,⟨⟨Z506,Z3858,Z506,Z506⟩,⟨(R u91 Z1379 91),Z4940,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2377,(R Z6617 u104 104),Z2377,Z2377⟩,⟨Z3089,(R (R Z7156 u44 44) u108 108),Z3089,Z3089⟩⟩,⟨⟨(R u94 Z707 94),Z4124,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1544 94),(R Z5379 u36 36),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u18 Z2559 18),Z6762,(R u18 Z2559 18),(R u18 Z2559 18)⟩,⟨Z3258,Z7279,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3437,(R (R Z7671 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u18 Z1005 18),Z4464,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u101 Z1894 101),Z6055,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2753,Z6915,Z2753,Z2753⟩⟩,⟨⟨(R Z297 u69 69),Z3707,Z7794,(R Z297 u69 69)⟩,⟨Z1206,Z4732,Z1206,Z1206⟩,⟨(R Z2194 u44 44),(R (R Z6466 u44 44) u108 108),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2931 121),Z7051,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z555 91),Z3881,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),Z5076,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2407,(R (R Z6647 u44 44) u108 108),Z2407,Z2407⟩,⟨(R u121 Z3132 121),Z7179,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z739,Z4188,Z739,Z739⟩,⟨(R u27 Z1566 27),(R Z5467 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2606,Z6823,Z2606,Z2606⟩,⟨(R Z3285 u56 56),Z7337,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3538,(R Z7740 u98 98),(R u65 Z63 65)⟩,⟨(R u85 Z1072 85),Z4536,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 Z1969 37),Z6089,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2802,(R Z6992 u98 98),Z2802,Z2802⟩⟩,⟨⟨Z385,Z3752,(R Z7812 u104 104),Z385⟩,⟨Z1240,(R (R Z4803 u8 8) u36 36),Z1240,Z1240⟩,⟨(R u37 Z2291 37),(R (R (R Z6543 u44 44) u98 98) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2949 57),Z7112,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z618,(R Z4000 u8 8),Z618,Z618⟩,⟨(R u91 Z1428 91),Z5136,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R Z6721 u98 98),Z2435,Z2435⟩,⟨(R Z3182 u30 30),Z7235,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨(R u16 Z781 16),Z4256,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1626 16),(R Z5610 u36 36),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2647,Z6850,Z2647,Z2647⟩,⟨Z3303,Z7367,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R Z7756 u98 98),(R u65 Z130 65)⟩,⟨(R u94 (R u85 Z1129 85) 94),Z4604,(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6196 u98 98),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2839,(R Z7010 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z447 65),Z3805,(R (R Z7831 u44 44) u108 108),(R u65 Z447 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4883 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2345,Z6577,Z2345,Z2345⟩,⟨(R u121 Z2982 121),Z7139,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z671,Z4056,Z671,Z671⟩,⟨(R u94 Z1528 94),Z5297,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u57 Z2490 57),Z6742,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u94 Z3202 94),Z7262,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u18 Z885 18),Z4320,(R u18 Z885 18),(R u18 Z885 18)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5770 u36 36) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2683,(R (R Z6866 u44 44) u108 108),Z2683,Z2683⟩,⟨Z3321,Z7386,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3386,Z7657,(R u1 Z10 1)⟩,⟨(R u91 Z971 91),(R Z4408 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5983,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u37 Z2712 37),Z6895,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3649,(R (R Z7779 u44 44) u108 108),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1182,Z4684,Z1182,Z1182⟩,⟨(R Z2141 u44 44),(R (R Z6265 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2900,Z7031,Z2900,Z2900⟩⟩,⟨⟨Z510,Z3862,Z510,Z510⟩,⟨(R u91 Z1383 91),Z4990,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2381,(R Z6626 u104 104),Z2381,Z2381⟩,⟨Z3100,Z7160,Z3100,Z3100⟩⟩,⟨⟨(R u94 Z717 94),Z4140,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1548 94),Z5388,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨Z2568,Z6770,Z2568,Z2568⟩,⟨Z3263,Z7283,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z35,Z3445,Z7676,Z35⟩,⟨Z1022,Z4480,Z1022,Z1022⟩,⟨(R u101 Z1899 101),(R Z6064 u98 98),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6925 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3718,(R (R (R Z7799 u44 44) u104 104) u108 108),(R Z323 u8 8)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4751 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2217 u108 108),Z6475,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2935 121),Z7059,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u16 Z570 16),Z3886,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1400 27),Z5085,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2415,Z6657,Z2415,Z2415⟩,⟨(R u121 Z3142 121),Z7183,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z764,Z4208,Z764,Z764⟩,⟨(R u91 Z1580 91),Z5475,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2621,Z6827,Z2621,Z2621⟩,⟨Z3291,(R Z7353 u98 98),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3546,(R (R Z7744 u98 98) u104 104),(R u1 Z92 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4552,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1973 37),Z6095,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2806,(R Z6996 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3765,(R (R Z7819 u44 44) u108 108),(R (R Z403 u80 80) u104 104)⟩,⟨Z1244,(R Z4832 u8 8),Z1244,Z1244⟩,⟨(R u101 Z2310 101),(R Z6547 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2953 57),Z7116,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z642,(R Z4016 u8 8),Z642,Z642⟩,⟨Z1447,Z5180,Z1447,Z1447⟩,⟨Z2443,Z6725,Z2443,Z2443⟩,⟨Z3187,(R (R (R Z7250 u44 44) u98 98) u108 108),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z789 16),Z4272,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u94 Z1643 94),(R Z5689 u56 56),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2662,Z6854,Z2662,Z2662⟩,⟨Z3307,(R Z7373 u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3593,(R Z7760 u98 98),(R (R Z164 u8 8) u36 36)⟩,⟨(R u94 Z1136 94),Z4620,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u57 Z2076 57),(R (R Z6205 u44 44) u108 108),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2850,(R Z7014 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z469,Z3816,Z7836,Z469⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4890 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2353 u38 38),Z6592,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7144,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z676,Z4072,Z676,Z676⟩,⟨(R u94 Z1532 94),Z5345,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u121 Z2516 121),Z6746,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3211,(R Z7266 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u18 Z894 18),Z4336,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1765,(R Z5780 u36 36),Z1765,Z1765⟩,⟨Z2687,Z6871,Z2687,Z2687⟩,⟨Z3337,Z7390,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3403,(R Z7662 u104 104),(R u1 Z18 1)⟩,⟨Z985,Z4428,Z985,Z985⟩,⟨(R u37 Z1881 37),(R Z5998 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2732 101),Z6899,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3666,Z7783,(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1189 85),Z4700,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2165 u98 98) u108 108),Z6285,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R Z2909 u104 104),Z7041,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u27 Z518 27),Z3868,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1388 91),Z4999,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R (R Z6632 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3105,Z7164,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z727 16),Z4156,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u94 Z1552 94),(R Z5404 u56 56),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R (R Z2591 u82 82) u98 98),Z6774,(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3268,Z7288,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3470,Z7682,(R u1 Z39 1)⟩,⟨Z1034,(R Z4500 u56 56),Z1034,Z1034⟩,⟨(R u101 Z1940 101),(R Z6070 u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2781,(R Z6972 u98 98),Z2781,Z2781⟩⟩,⟨⟨Z335,Z3724,(R Z7803 u104 104),Z335⟩,⟨Z1231,(R Z4784 u8 8),Z1231,Z1231⟩,⟨Z2222,Z6488,Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z7064,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u16 Z582 16),Z3946,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u27 Z1404 27),Z5115,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2421,Z6672,Z2421,Z2421⟩,⟨Z3158,Z7187,Z3158,Z3158⟩⟩,⟨⟨Z770,Z4224,Z770,Z770⟩,⟨(R u91 Z1591 91),Z5506,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2630,(R Z6842 u98 98),Z2630,Z2630⟩,⟨Z3295,(R Z7357 u98 98),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,(R (R (R Z7748 u44 44) u98 98) u108 108),(R u1 Z103 1)⟩,⟨Z1095,(R Z4568 u36 36),Z1095,Z1095⟩,⟨(R u101 Z1997 101),(R Z6140 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2824,(R (R Z7002 u44 44) u108 108),Z2824,Z2824⟩⟩,⟨⟨(R u1 Z411 1),Z3786,(R (R Z7823 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1249,(R (R Z4855 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u101 Z2317 101),(R Z6554 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2974 121),(R Z7131 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z648,(R Z4032 u8 8),Z648,Z648⟩,⟨(R u94 (R u85 Z1475 85) 94),(R Z5218 u56 56),(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u16 Z2450 16),Z6729,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u94 Z3194 94),(R Z7254 u98 98),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4288,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1657 u80 80),Z5705,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2674,(R Z6858 u104 104),Z2674,Z2674⟩,⟨Z3311,(R (R Z7377 u44 44) u108 108),Z3311,Z3311⟩⟩⟩,⟨⟨⟨Z172,Z3616,(R Z7765 u98 98),Z172⟩,⟨Z1154,Z4644,Z1154,Z1154⟩,⟨(R u121 Z2102 121),Z6220,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2855,(R (R Z7018 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z478,Z3824,Z7842,Z478⟩,⟨(R u94 Z1345 94),(R Z4903 u8 8),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2366,(R (R (R Z6602 u44 44) u104 104) u108 108),Z2366,Z2366⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7148 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z684 16),Z4088,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u94 Z1536 94),(R Z5363 u36 36),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2547,(R Z6754 u98 98),Z2547,Z2547⟩,⟨Z3233,(R Z7270 u104 104),Z3233,Z3233⟩⟩,⟨⟨(R u18 Z901 18),Z4352,(R u18 Z901 18),(R u18 Z901 18)⟩,⟨Z1791,(R Z5843 u56 56),Z1791,Z1791⟩,⟨Z2691,Z6875,Z2691,Z2691⟩,⟨Z3352,(R Z7643 u98 98),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R (R Z7667 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u18 Z1001 18),Z4448,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 Z1889 101),Z6006,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2740 101),(R (R Z6910 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z289,Z3691,Z7788,Z289⟩,⟨Z1199,(R Z4716 u56 56),Z1199,Z1199⟩,⟨Z2170,(R Z6461 u104 104),Z2170,Z2170⟩,⟨(R u57 Z2924 57),Z7047,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u91 Z544 91),Z3876,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1392 91),(R Z5038 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,(R (R Z6642 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u57 Z3112 57),Z7170,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u16 Z732 16),Z4172,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1559 27),Z5461,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2597,Z6778,Z2597,Z2597⟩,⟨Z3276,(R Z7333 u98 98),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3491,(R Z7736 u98 98),(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z1038 u82 82),Z4520,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1959 37),(R (R Z6075 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2795,Z6977,Z2795,Z2795⟩⟩,⟨⟨(R Z350 u69 69),Z3745,(R Z7807 u104 104),(R Z350 u69 69)⟩,⟨Z1235,(R Z4793 u8 8),Z1235,Z1235⟩,⟨(R u37 Z2284 37),(R (R Z6538 u98 98) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2945 121),(R Z7108 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z612 u80 80),(R Z3988 u8 8),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1424 91),Z5131,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,Z6696,Z2429,Z2429⟩,⟨Z3175,(R (R Z7231 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨(R Z774 u80 80),(R Z4240 u56 56),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1598 91),Z5529,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2642,(R Z6846 u98 98),Z2642,Z2642⟩,⟨Z3299,(R Z7361 u98 98),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R (R (R Z7752 u44 44) u98 98) u108 108),(R u65 Z125 65)⟩,⟨(R u18 Z1114 18),(R Z4584 u36 36),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z6146,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2831 u56 56),Z7006,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z429,Z3794,(R (R Z7827 u44 44) u108 108),Z429⟩,⟨Z1254,(R (R Z4863 u8 8) u36 36),Z1254,Z1254⟩,⟨Z2329,(R Z6562 u98 98),Z2329,Z2329⟩,⟨(R u121 Z2978 121),(R Z7135 u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4040 u8 8),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u94 Z1483 94),Z5255,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z6738 u98 98),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨Z3198,(R (R Z7258 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨Z830,Z4304,Z830,Z830⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5749 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2678,(R Z6862 u104 104),Z2678,Z2678⟩,⟨Z3315,(R (R Z7381 u44 44) u108 108),Z3315,Z3315⟩⟩⟩,⟨⟨⟨Z185,Z3633,(R Z7770 u104 104),Z185⟩,⟨(R Z1169 u21 21),(R Z4657 u56 56),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2122,Z6245,Z2122,Z2122⟩,⟨Z2886,Z7022,Z2886,Z2886⟩⟩,⟨⟨Z484,Z3837,Z484,Z484⟩,⟨(R u27 Z1365 27),Z4910,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2371,(R Z6606 u104 104),Z2371,Z2371⟩,⟨(R Z3073 u44 44),(R (R Z7152 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4108 u56 56),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1540 94),(R Z5375 u36 36),(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2553,Z6758,Z2553,Z2553⟩,⟨Z3245,(R (R Z7274 u44 44) u108 108),Z3245,Z3245⟩⟩,⟨⟨(R u18 Z907 18),Z4360,(R u18 Z907 18),(R u18 Z907 18)⟩,⟨Z1814,Z5851,Z1814,Z1814⟩,⟨Z2696,Z6880,Z2696,Z2696⟩,⟨Z3373,(R Z7647 u98 98),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,Z7654,(R u1 Z6 1)⟩,⟨(R u27 Z945 27),(R Z4384 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5956,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u37 Z2703 37),Z6892,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z190,Z3642,(R (R Z7776 u44 44) u108 108),Z190⟩,⟨(R u85 Z1177 85),Z4672,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2137,(R Z6256 u98 98),Z2137,Z2137⟩,⟨Z2894,Z7027,Z2894,Z2894⟩⟩,⟨⟨Z507,Z3859,Z507,Z507⟩,⟨(R u91 Z1380 91),(R Z4962 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2378,(R Z6619 u104 104),Z2378,Z2378⟩,⟨Z3091,(R (R Z7157 u44 44) u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u94 Z714 94),Z4128,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1545 94),(R Z5380 u36 36),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u18 Z2560 18),Z6763,(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3259,Z7280,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3439,(R (R Z7672 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1008,Z4468,Z1008,Z1008⟩,⟨(R u101 Z1895 101),(R Z6061 u98 98),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2758,Z6916,Z2758,Z2758⟩⟩,⟨⟨(R Z298 u69 69),Z3708,Z7795,(R Z298 u69 69)⟩,⟨Z1212,(R (R Z4741 u8 8) u36 36),Z1212,Z1212⟩,⟨Z2207,(R (R Z6468 u44 44) u108 108),Z2207,Z2207⟩,⟨(R u121 Z2932 121),Z7052,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3882,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),(R Z5078 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2411,(R (R Z6650 u44 44) u108 108),Z2411,Z2411⟩,⟨(R u121 Z3136 121),(R Z7180 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z742,Z4192,Z742,Z742⟩,⟨(R u27 Z1570 27),(R Z5468 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2613,Z6824,Z2613,Z2613⟩,⟨(R Z3288 u56 56),Z7338,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3539,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),(R u65 Z66 65)⟩,⟨(R u85 Z1073 85),(R Z4540 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1970 37),Z6090,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2803,(R (R Z6993 u98 98) u104 104),Z2803,Z2803⟩⟩,⟨⟨Z391,Z3754,(R Z7814 u104 104),Z391⟩,⟨Z1241,(R Z4807 u8 8),Z1241,Z1241⟩,⟨Z2299,(R (R (R Z6544 u44 44) u98 98) u108 108),Z2299,Z2299⟩,⟨(R u57 Z2950 57),Z7113,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z621,(R Z4004 u8 8),Z621,Z621⟩,⟨(R u91 Z1429 91),Z5141,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,Z6722,Z2437,Z2437⟩,⟨(R Z3183 u30 30),Z7236,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R u16 Z783 16),Z4260,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1628 u30 30),(R Z5612 u36 36),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2649,Z6851,Z2649,Z2649⟩,⟨Z3304,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z141,Z3579,(R Z7757 u98 98),Z141⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z4608 u56 56),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u57 Z2067 57),(R Z6201 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2840,(R Z7011 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z450 65),Z3810,(R (R Z7832 u44 44) u108 108),(R u65 Z450 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4885 u8 8) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2348,Z6578,Z2348,Z2348⟩,⟨Z2998,Z7140,Z2998,Z2998⟩⟩,⟨⟨(R u16 Z672 16),Z4060,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u94 Z1529 94),Z5320,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u57 Z2493 57),Z6743,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u94 Z3203 94),Z7263,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u18 Z887 18),Z4328,(R u18 Z887 18),(R u18 Z887 18)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5773 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2684,(R (R Z6867 u44 44) u108 108),Z2684,Z2684⟩,⟨Z3322,Z7387,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3388,Z7658,(R u1 Z11 1)⟩,⟨(R u91 Z973 91),Z4412,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5990 u98 98),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u37 Z2714 37),Z6896,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3651,(R (R Z7780 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1184,Z4688,Z1184,Z1184⟩,⟨Z2150,(R (R Z6266 u44 44) u108 108),Z2150,Z2150⟩,⟨Z2903,Z7032,Z2903,Z2903⟩⟩,⟨⟨Z511,Z3863,Z511,Z511⟩,⟨(R u91 Z1384 91),Z4993,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,(R Z6628 u104 104),Z2382,Z2382⟩,⟨(R Z3101 u108 108),Z7161,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z719 u80 80),Z4144,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u94 Z1549 94),Z5397,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2578,(R Z6771 u104 104),Z2578,Z2578⟩,⟨Z3264,Z7284,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3446,Z7678,(R u1 Z36 1)⟩,⟨Z1025,Z4488,Z1025,Z1025⟩,⟨(R u101 Z1901 101),Z6065,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6927,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3719,(R (R (R Z7800 u44 44) u104 104) u108 108),(R Z324 u8 8)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4777 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2219 u108 108),Z6476,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2936 121),(R Z7060 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z576 16),Z3891,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1401 27),Z5086,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2416,Z6662,Z2416,Z2416⟩,⟨(R u121 Z3143 121),Z7184,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z765,Z4212,Z765,Z765⟩,⟨(R u91 Z1584 91),Z5488,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2623,(R Z6839 u98 98),Z2623,Z2623⟩,⟨Z3292,(R (R Z7354 u98 98) u104 104),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3550,(R (R Z7745 u98 98) u104 104),(R u1 Z99 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4556 u36 36),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1974 37),Z6096,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2817,(R Z6997 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z3776,(R (R Z7820 u44 44) u108 108),(R (R Z404 u80 80) u104 104)⟩,⟨Z1245,(R (R Z4845 u8 8) u56 56),Z1245,Z1245⟩,⟨(R u101 Z2311 101),(R Z6548 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2954 57),(R Z7128 u98 98),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z643,(R Z4020 u8 8),Z643,Z643⟩,⟨(R (R Z1468 u21 21) u30 30),Z5190,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R u16 Z2444 16),Z6726,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R u94 Z3188 94),(R Z7251 u98 98),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4276 u36 36),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u94 Z1645 94),Z5690,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2668 u36 36) u56 56),Z6855,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3308,(R Z7374 u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3594,(R Z7761 u98 98),(R Z165 u36 36)⟩,⟨Z1137,Z4624,Z1137,Z1137⟩,⟨(R u57 Z2083 57),(R (R Z6206 u44 44) u108 108),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨Z2852,(R Z7015 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z471,Z3817,Z7837,Z471⟩,⟨Z1307,(R (R Z4898 u8 8) u56 56),Z1307,Z1307⟩,⟨(R Z2354 u38 38),Z6596,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z678,Z4076,Z678,Z678⟩,⟨(R u94 Z1533 94),Z5356,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u121 Z2529 121),Z6747,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3219,(R Z7267 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u18 Z896 18),Z4340,(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R Z1786 u36 36),(R Z5798 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2688,Z6872,Z2688,Z2688⟩,⟨Z3339,Z7392,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3410,(R Z7663 u104 104),(R u65 Z19 65)⟩,⟨Z989,(R Z4432 u36 36),Z989,Z989⟩,⟨(R u37 Z1882 37),(R Z6000 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u101 Z2734 101),Z6900,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3670,Z7785,(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1190 85),Z4704,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z6456 u98 98),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z2910 u104 104),(R Z7043 u98 98),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u27 Z522 27),Z3873,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1389 91),Z5000,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,(R (R Z6636 u44 44) u108 108),Z2392,Z2392⟩,⟨(R u57 Z3106 57),Z7165,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u16 Z728 16),Z4160,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1553,Z5415,Z1553,Z1553⟩,⟨(R (R Z2592 u82 82) u98 98),Z6775,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3270,Z7290,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3472,(R (R Z7733 u98 98) u104 104),(R u1 Z40 1)⟩,⟨Z1035,Z4504,Z1035,Z1035⟩,⟨(R u101 Z1941 101),(R Z6072 u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2790,Z6973,Z2790,Z2790⟩⟩,⟨⟨(R Z347 u69 69),Z3739,(R Z7804 u104 104),(R Z347 u69 69)⟩,⟨Z1232,(R Z4786 u8 8),Z1232,Z1232⟩,⟨Z2276,Z6489,Z2276,Z2276⟩,⟨(R u121 Z2942 121),Z7065,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z3976 u8 8),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1421 91),(R Z5123 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2424,Z6678,Z2424,Z2424⟩,⟨Z3160,(R Z7228 u98 98),Z3160,Z3160⟩⟩,⟨⟨(R Z771 u80 80),Z4228,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1592 91),Z5507,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,(R Z6843 u98 98),Z2632,Z2632⟩,⟨Z3296,(R Z7358 u98 98),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R (R (R Z7749 u44 44) u98 98) u108 108),(R u65 Z115 65)⟩,⟨(R u18 Z1107 18),(R Z4572 u36 36),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u101 Z1998 101),(R (R Z6141 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2827 u56 56),Z7003,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),Z3789,(R (R Z7824 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1250,(R Z4857 u8 8),Z1250,Z1250⟩,⟨(R u101 Z2320 101),(R Z6556 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2975 121),(R Z7132 u98 98),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z656,(R (R Z4033 u8 8) u56 56),Z656,Z656⟩,⟨(R u94 Z1477 94),Z5235,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨(R u16 Z2451 16),Z6731,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3195,(R Z7255 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4292,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1659,(R Z5710 u36 36),Z1659,Z1659⟩,⟨Z2675,(R Z6859 u104 104),Z2675,Z2675⟩,⟨Z3312,(R (R Z7378 u44 44) u108 108),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z179,Z3619,(R Z7766 u98 98),Z179⟩,⟨Z1157,Z4648,Z1157,Z1157⟩,⟨(R u121 Z2106 121),Z6224,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2856,(R (R Z7019 u44 44) u108 108),Z2856,Z2856⟩⟩,⟨⟨Z480,Z3830,Z7843,Z480⟩,⟨(R u94 Z1352 94),Z4904,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2367,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2367,Z2367⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7149 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4096,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u94 Z1537 94),Z5366,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u18 Z2548 18),Z6755,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3234,(R Z7271 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u18 Z904 18),(R Z4353 u56 56),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨Z1799,(R Z5847 u56 56),Z1799,Z1799⟩,⟨Z2692,Z6876,Z2692,Z2692⟩,⟨Z3353,(R (R Z7644 u98 98) u104 104),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R (R Z7668 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u18 Z1002 18),Z4452,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u101 Z1890 101),Z6008,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6911,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R Z294 u69 69),Z3692,Z7789,(R Z294 u69 69)⟩,⟨Z1201,(R Z4720 u56 56),Z1201,Z1201⟩,⟨Z2181,(R Z6463 u104 104),Z2181,Z2181⟩,⟨(R u57 Z2926 57),Z7048,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u91 Z548 91),Z3877,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1393 91),Z5061,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2403,(R (R Z6644 u44 44) u108 108),Z2403,Z2403⟩,⟨(R u57 Z3117 57),Z7171,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4176 u56 56),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1560 27),Z5462,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2598,(R Z6819 u98 98),Z2598,Z2598⟩,⟨Z3277,Z7334,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,(R Z7737 u98 98),(R u1 Z44 1)⟩,⟨Z1040,Z4524,Z1040,Z1040⟩,⟨(R u37 Z1960 37),(R (R Z6076 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2797,Z6978,Z2797,Z2797⟩⟩,⟨⟨(R Z352 u69 69),Z3746,(R Z7808 u104 104),(R Z352 u69 69)⟩,⟨Z1236,(R (R Z4795 u8 8) u56 56),Z1236,Z1236⟩,⟨(R u37 Z2285 37),(R (R Z6540 u98 98) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2946,Z7109,Z2946,Z2946⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z3991 u8 8),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1425 91),Z5132,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,Z6713,Z2430,Z2430⟩,⟨Z3179,Z7232,Z3179,Z3179⟩⟩,⟨⟨(R Z775 u80 80),Z4244,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1606,(R Z5568 u56 56),Z1606,Z1606⟩,⟨Z2644,(R Z6847 u98 98),Z2644,Z2644⟩,⟨Z3300,(R Z7362 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R (R (R Z7753 u44 44) u98 98) u108 108),(R u65 Z126 65)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z4588 u36 36),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6148,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2833,Z7007,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z434 65),Z3795,(R (R Z7828 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2335,(R Z6564 u98 98),Z2335,Z2335⟩,⟨(R u121 Z2979 121),(R Z7136 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z668 u69 69),(R Z4044 u8 8),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u85 Z1487 85),(R Z5294 u56 56),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6739,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R u94 Z3199 94),Z7259,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4308,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5754 u36 36),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2679,(R (R Z6863 u44 44) u108 108),Z2679,Z2679⟩,⟨Z3316,Z7383,Z3316,Z3316⟩⟩⟩,⟨⟨⟨Z186,Z3635,(R Z7771 u104 104),Z186⟩,⟨(R Z1170 u21 21),(R Z4659 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2124,Z6247,Z2124,Z2124⟩,⟨Z2887,Z7023,Z2887,Z2887⟩⟩,⟨⟨Z498,Z3840,Z498,Z498⟩,⟨(R u27 Z1372 27),Z4914,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2372,(R Z6608 u104 104),Z2372,Z2372⟩,⟨Z3074,(R (R Z7153 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z704,Z4112,Z704,Z704⟩,⟨(R u94 Z1541 94),(R Z5376 u36 36),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u18 Z2554 18),Z6759,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3247,(R (R Z7275 u44 44) u108 108),Z3247,Z3247⟩⟩,⟨⟨(R u18 Z908 18),Z4364,(R u18 Z908 18),(R u18 Z908 18)⟩,⟨Z1815,(R Z5870 u56 56),Z1815,Z1815⟩,⟨Z2697,Z6881,Z2697,Z2697⟩,⟨Z3375,(R Z7648 u98 98),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3384,Z7655,(R u1 Z8 1)⟩,⟨(R u27 Z954 27),Z4400,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5962,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u37 Z2706 37),(R Z6893 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z191,Z3644,(R (R Z7777 u44 44) u108 108),Z191⟩,⟨(R u85 Z1178 85),Z4676,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2138 u44 44),Z6257,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2896,Z7028,Z2896,Z2896⟩⟩,⟨⟨Z508,Z3860,Z508,Z508⟩,⟨(R u91 Z1381 91),Z4979,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2379,(R Z6620 u104 104),Z2379,Z2379⟩,⟨Z3096,Z7158,Z3096,Z3096⟩⟩,⟨⟨Z715,Z4132,Z715,Z715⟩,⟨(R u94 Z1546 94),(R Z5381 u36 36),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u18 Z2561 18),Z6767,(R u18 Z2561 18),(R u18 Z2561 18)⟩,⟨Z3260,Z7281,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3441,Z7673,(R u65 Z33 65)⟩,⟨Z1014,Z4472,Z1014,Z1014⟩,⟨(R u101 Z1896 101),(R Z6062 u98 98),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2771,(R Z6922 u98 98),Z2771,Z2771⟩⟩,⟨⟨Z300,Z3713,(R (R (R Z7797 u44 44) u104 104) u108 108),Z300⟩,⟨(R Z1222 u8 8),(R Z4745 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2209,Z6469,Z2209,Z2209⟩,⟨(R u121 Z2933 121),Z7056,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z560,Z3883,Z560,Z560⟩,⟨(R u27 Z1398 27),Z5079,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2412,(R (R Z6652 u44 44) u108 108),Z2412,Z2412⟩,⟨(R u121 Z3137 121),(R (R Z7181 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z744,Z4196,Z744,Z744⟩,⟨(R u27 Z1571 27),(R Z5470 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2616,Z6825,Z2616,Z2616⟩,⟨(R Z3289 u56 56),Z7339,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨Z88,Z3540,(R (R Z7742 u98 98) u104 104),Z88⟩,⟨(R u85 Z1079 85),Z4544,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1971 37),Z6091,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2804,(R (R (R Z6994 u44 44) u98 98) u108 108),Z2804,Z2804⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3756,(R Z7817 u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1242,(R (R Z4809 u8 8) u56 56),Z1242,Z1242⟩,⟨(R u101 Z2304 101),(R Z6545 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2951 57),Z7114,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z639,(R Z4008 u8 8),Z639,Z639⟩,⟨(R u91 Z1430 91),Z5159,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,(R Z6723 u104 104),Z2438,Z2438⟩,⟨(R Z3184 u30 30),(R Z7248 u98 98),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨(R u16 Z784 16),Z4264,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u94 Z1634 94),(R Z5634 u56 56),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2651,Z6852,Z2651,Z2651⟩,⟨Z3305,(R Z7371 u104 104),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3589,(R Z7758 u98 98),(R Z162 u8 8)⟩,⟨(R u85 Z1131 85),Z4612,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u57 Z2070 57),(R Z6202 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2841,(R Z7012 u104 104),Z2841,Z2841⟩⟩,⟨⟨Z459,Z3811,Z7833,Z459⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4887 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2350 u38 38),Z6580,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7142,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4064,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u94 Z1530 94),Z5328,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u57 Z2499 57),Z6744,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨(R u94 Z3204 94),Z7264,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u18 Z890 18),(R Z4329 u36 36),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5774 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2685,Z6869,Z2685,Z2685⟩,⟨Z3326,Z7388,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R (R (R Z7660 u44 44) u104 104) u108 108),(R u1 Z15 1)⟩,⟨(R u91 Z977 91),Z4416,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),(R Z5992 u98 98),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2722 u21 21),Z6897,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z247,Z3661,(R (R Z7781 u44 44) u108 108),Z247⟩,⟨(R u85 Z1186 85),Z4692,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2162,Z6269,Z2162,Z2162⟩,⟨(R Z2906 u104 104),Z7033,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨(R u91 Z1385 91),Z4995,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2383,(R (R Z6629 u44 44) u108 108),Z2383,Z2383⟩,⟨(R Z3102 u108 108),Z7162,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z724,Z4148,Z724,Z724⟩,⟨(R u94 Z1550 94),(R Z5399 u56 56),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R Z2588 u98 98),(R (R Z6772 u44 44) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3265,Z7285,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3449,Z7679,(R u1 Z37 1)⟩,⟨Z1032,Z4492,Z1032,Z1032⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6067,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2778 u38 38),Z6930,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z331,Z3721,(R (R (R Z7801 u44 44) u104 104) u108 108),Z331⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4778 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2220 u108 108),Z6484,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2938 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u16 Z577 16),Z3914,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1402 27),(R Z5098 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2418,Z6663,Z2418,Z2418⟩,⟨(R u121 Z3144 121),Z7185,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z766,(R Z4216 u36 36),Z766,Z766⟩,⟨(R u91 Z1585 91),(R Z5490 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2626,(R (R Z6840 u98 98) u104 104),Z2626,Z2626⟩,⟨Z3293,(R (R (R Z7355 u44 44) u98 98) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R (R Z7746 u98 98) u104 104),(R u1 Z100 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4560 u36 36),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u101 Z1995 101),(R Z6131 u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2819,(R Z6999 u98 98),Z2819,Z2819⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3780,(R (R Z7821 u44 44) u108 108),(R (R Z405 u80 80) u104 104)⟩,⟨Z1246,(R Z4852 u8 8),Z1246,Z1246⟩,⟨(R u101 Z2313 101),(R Z6549 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2956 57),(R (R Z7129 u98 98) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z644,(R Z4024 u8 8),Z644,Z644⟩,⟨(R (R Z1469 u21 21) u30 30),Z5196,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R u16 Z2445 16),Z6727,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3192,(R Z7252 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u16 Z793 16),Z4280,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u94 Z1647 94),Z5695,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R (R Z2670 u36 36) u56 56),(R (R (R Z6856 u44 44) u104 104) u108 108),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3309,(R Z7375 u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3596,(R Z7763 u98 98),(R (R Z166 u8 8) u36 36)⟩,⟨(R u94 Z1141 94),(R Z4636 u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u121 Z2093 121),(R (R Z6208 u44 44) u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2853,(R (R Z7016 u44 44) u108 108),Z2853,Z2853⟩⟩,⟨⟨Z472,Z3818,Z7838,Z472⟩,⟨(R u18 Z1321 18),(R (R Z4899 u8 8) u56 56),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨(R Z2355 u38 38),Z6600,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7146 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z680,Z4080,Z680,Z680⟩,⟨(R u94 Z1534 94),Z5358,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨Z2537,Z6748,Z2537,Z2537⟩,⟨Z3220,(R Z7268 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u18 Z898 18),Z4344,(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R Z1787 u36 36),(R Z5819 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2689,Z6873,Z2689,Z2689⟩,⟨Z3341,Z7394,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3413,(R Z7664 u104 104),(R u65 Z21 65)⟩,⟨(R u18 Z992 18),Z4436,(R u18 Z992 18),(R u18 Z992 18)⟩,⟨(R u37 Z1885 37),(R (R Z6004 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6907 u98 98),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R Z272 u38 38),Z3689,Z7786,(R Z272 u38 38)⟩,⟨Z1193,Z4708,Z1193,Z1193⟩,⟨(R Z2168 u98 98),Z6457,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R Z2911 u104 104),(R Z7045 u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u27 Z528 27),Z3874,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1390 91),Z5005,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2394,(R (R Z6637 u44 44) u108 108),Z2394,Z2394⟩,⟨(R u57 Z3110 57),Z7167,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u16 Z729 16),Z4164,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1554 27),Z5417,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6776,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3271,Z7291,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3475,(R (R (R Z7734 u44 44) u98 98) u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1036 u82 82),Z4508,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6073 u44 44) u108 108),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2792,(R Z6974 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R Z348 u69 69),Z3742,(R Z7805 u104 104),(R Z348 u69 69)⟩,⟨Z1233,(R (R Z4789 u8 8) u36 36),Z1233,Z1233⟩,⟨(R u37 Z2278 37),(R Z6534 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2943 121),Z7066,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z593,(R Z3980 u8 8),Z593,Z593⟩,⟨(R u91 Z1422 91),Z5124,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,Z6681,Z2427,Z2427⟩,⟨Z3166,Z7229,Z3166,Z3166⟩⟩,⟨⟨(R Z772 u80 80),Z4232,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1596 91),Z5508,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2639,(R Z6844 u98 98),Z2639,Z2639⟩,⟨Z3297,(R Z7359 u98 98),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3569,(R (R (R Z7750 u44 44) u98 98) u108 108),(R u65 Z116 65)⟩,⟨(R u18 Z1108 18),(R (R Z4576 u36 36) u56 56),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u101 Z1999 101),(R (R Z6142 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2829 u56 56),Z7004,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3791,(R (R Z7825 u44 44) u108 108),(R u1 Z417 1)⟩,⟨Z1251,(R (R Z4861 u8 8) u36 36),Z1251,Z1251⟩,⟨(R u101 Z2322 101),(R Z6558 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2976 121),(R Z7133 u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z660,(R (R Z4035 u8 8) u56 56),Z660,Z660⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5251,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u16 Z2455 16),Z6732,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3196,(R Z7256 u98 98),Z3196,Z3196⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4296,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5734 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2676,(R Z6860 u104 104),Z2676,Z2676⟩,⟨Z3313,(R (R Z7379 u44 44) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z183,Z3620,(R Z7767 u98 98),Z183⟩,⟨Z1158,Z4652,Z1158,Z1158⟩,⟨Z2112,Z6228,Z2112,Z2112⟩,⟨Z2857,(R (R Z7020 u44 44) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z481,Z3833,Z7846,Z481⟩,⟨(R Z1357 u82 82),Z4906,(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2368,(R (R (R Z6604 u44 44) u104 104) u108 108),Z2368,Z2368⟩,⟨Z3052,(R Z7150 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z689,Z4100,Z689,Z689⟩,⟨(R u94 Z1538 94),Z5370,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u18 Z2551 18),(R Z6756 u104 104),(R u18 Z2551 18),(R u18 Z2551 18)⟩,⟨Z3239,(R (R Z7272 u44 44) u108 108),Z3239,Z3239⟩⟩,⟨⟨(R u18 Z905 18),(R Z4355 u56 56),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨Z1812,(R Z5848 u56 56),Z1812,Z1812⟩,⟨Z2693,Z6877,Z2693,Z2693⟩,⟨Z3359,(R (R (R Z7645 u44 44) u98 98) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R (R Z7669 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u18 Z1003 18),(R Z4456 u56 56),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨(R u101 Z1891 101),Z6036,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6912,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z295 u69 69),Z3694,Z7790,(R Z295 u69 69)⟩,⟨Z1202,Z4724,Z1202,Z1202⟩,⟨Z2188,(R Z6464 u104 104),Z2188,Z2188⟩,⟨(R u57 Z2929 57),Z7049,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z550 91),Z3879,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,Z5066,Z1394,Z1394⟩,⟨Z2404,(R (R Z6645 u44 44) u108 108),Z2404,Z2404⟩,⟨(R u57 Z3118 57),Z7176,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z735,Z4180,Z735,Z735⟩,⟨(R u27 Z1564 27),Z5463,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2600,(R Z6821 u104 104),Z2600,Z2600⟩,⟨Z3280,(R Z7335 u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3512,(R Z7738 u98 98),(R u18 (R u1 Z45 1) 18)⟩,⟨(R Z1041 u82 82),Z4528,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u37 Z1961 37),Z6080,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2800,Z6979,Z2800,Z2800⟩⟩,⟨⟨Z380,Z3749,(R Z7809 u104 104),Z380⟩,⟨Z1237,(R Z4800 u8 8),Z1237,Z1237⟩,⟨(R u37 Z2287 37),(R (R (R Z6541 u44 44) u98 98) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 Z2947 57),(R Z7110 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z3992 u8 8),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u91 Z1426 91),Z5133,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z6714,Z2432,Z2432⟩,⟨(R Z3180 u30 30),Z7233,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R u16 Z778 16),Z4248,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u16 Z1614 16),Z5591,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2645,(R Z6848 u104 104),Z2645,Z2645⟩,⟨Z3301,(R (R Z7363 u44 44) u108 108),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R Z7754 u98 98),(R u65 Z127 65)⟩,⟨(R u85 Z1124 85),Z4596,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6185,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2834,Z7008,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R (R Z7829 u44 44) u108 108),(R u65 Z437 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4865 u8 8) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2341,(R Z6568 u98 98),Z2341,Z2341⟩,⟨(R u121 Z2980 121),(R Z7137 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4048 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u85 Z1493 85),Z5295,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z6740 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨(R u94 Z3200 94),Z7260,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4312,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5757 u36 36) u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2680,(R (R Z6864 u44 44) u108 108),Z2680,Z2680⟩,⟨Z3317,Z7384,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z187,Z3637,(R Z7772 u104 104),Z187⟩,⟨Z1173,(R Z4660 u56 56),Z1173,Z1173⟩,⟨Z2134,(R Z6253 u98 98),Z2134,Z2134⟩,⟨Z2889,Z7024,Z2889,Z2889⟩⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,⟨(R u27 Z1377 27),Z4925,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2374,(R Z6609 u104 104),Z2374,Z2374⟩,⟨(R Z3075 u44 44),(R (R Z7154 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u94 Z705 94),Z4116,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1542 94),(R Z5377 u36 36),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u18 Z2557 18),Z6760,(R u18 Z2557 18),(R u18 Z2557 18)⟩,⟨Z3251,(R (R Z7276 u44 44) u108 108),Z3251,Z3251⟩⟩,⟨⟨(R u18 Z909 18),Z4368,(R u18 Z909 18),(R u18 Z909 18)⟩,⟨Z1817,Z5906,Z1817,Z1817⟩,⟨Z2698,Z6882,Z2698,Z2698⟩,⟨Z3376,(R Z7649 u98 98),Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38148 ok38148)
