import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s19791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 783712106733486108) (lf 57349) (lf 57349)) (node (lf 11879702671) (lf 8117360116132747804708) (lf 11879702671) (lf 11879702671)) (lf 16846135515) (lf 3391797)) (node (node (lf 87970662170764) (lf 9150422813661565763608) (lf 87970662170764) (lf 87970662170764)) (lf 4362543145) (lf 16175128777) (lf 3244397)) (node (node (lf 18144022454287) (lf 129751902421006) (lf 18144022454287) (lf 18144022454287)) (lf 12819226783) (lf 8855513644349823500462) (lf 954870333855924252)) (node (node (lf 8412526037914533249156) (lf 7231916387398939181068) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 647239) (lf 1139548161054703836) (lf 900827140340645946))) (node (node (node (lf 2483134469) (lf 1116979578671136798) (lf 2483134469) (lf 2483134469)) (node (lf 35737416622125) (lf 8707746005082144538672) (lf 35737416622125) (lf 35737416622125)) (lf 139103322218653) (lf 3375425)) (node (node (lf 1237015) (lf 6862999530218191224862) (lf 1237015) (lf 1237015)) (lf 172627486793754) (lf 1117024664419893416) (lf 3473785)) (node (node (lf 53328528793629) (lf 129753110380576) (lf 53328528793629) (lf 53328528793629)) (lf 1728707) (lf 2007157) (lf 878296496611885096)) (node (node (lf 1333096279248805926) (lf 6493992582353198022670) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 6107603027) (lf 8120967233) (lf 954873085252239432))) (node (node (node (lf 13355901063) (lf 900825488254632000) (lf 13355901063) (lf 13355901063)) (node (lf 106114751766673) (lf 130856648556636) (lf 106114751766673) (lf 106114751766673)) (lf 8634112179769926238370) (lf 3211601)) (node (node (lf 85232590831888008332066826) (lf 9298185936127558189114) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 16980074653) (lf 2056427) (lf 107214867136570)) (node (node (lf 123708011454621) (lf 1605700) (lf 123708011454621) (lf 123708011454621)) (lf 98531217785703672605851654) (lf 16980549845) (lf 878307491996762156)) (node (node (lf 59926672416781) (lf 120955809267726) (lf 59926672416781) (lf 59926672416781)) (lf 16443416773) (lf 3293455) (lf 1144030866671910996))) (node (node (node (lf 918828892453707908) (lf 1144037460319125600) (lf 918828892453707908) (lf 918828892453707908)) (lf 134702591025317) (lf 16443547813) (lf 3244381)) (node (node (lf 6241394717) (lf 90169349013516) (lf 6241394717) (lf 6241394717)) (lf 1135012671294636188) (lf 9298226494919463764140) (lf 878304192119652376)) (node (node (lf 1859747) (lf 8707502790911056789516) (lf 1859747) (lf 1859747)) (lf 1679555) (lf 16980599003) (lf 131954482987054)) (node (node (lf 11879686285) (lf 120956614574106) (lf 11879686285) (lf 11879686285)) (lf 16711868569) (lf 3440927) (lf 1117018065000661092)))) (node (node (node (node (lf 1204357) (lf 954848892573876252) (lf 1204357) (lf 1204357)) (node (lf 105015240155279) (lf 8117450188125295378468) (lf 105015240155279) (lf 105015240155279)) (lf 1810525) (lf 3359031)) (node (node (lf 96767761850508) (lf 9371657643955939688476) (lf 96767761850508) (lf 96767761850508)) (lf 8120639529) (lf 16712081637) (lf 3285391)) (node (node (lf 88521357615247) (lf 96767358402586) (lf 88521357615247) (lf 88521357615247)) (lf 4362477601) (lf 16175194349) (lf 1116999920441557020)) (node (node (lf 3154452519) (lf 7305793435686459179020) (lf 3154452519) (lf 3154452519)) (lf 5302181903) (lf 140204511707326) (lf 1135014320964337722))) (node (node (node (lf 4630814725) (lf 1134999474738790440) (lf 4630814725) (lf 4630814725)) (node (lf 1369129474381430828) (lf 108864805060676) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 9298167940976811278492) (lf 3178821)) (node (node (lf 10671562903) (lf 9371846801737359360040) (lf 10671562903) (lf 10671562903)) (lf 1564859) (lf 7315742819) (lf 3375485)) (node (node (lf 53330676293657) (lf 108862657576996) (lf 53330676293657) (lf 53330676293657)) (lf 11953940565910847266882) (lf 8121131061) (lf 900827139132686376)) (node (node (lf 11879653541) (lf 8707601871202370748430) (lf 11879653541) (lf 11879653541)) (lf 14295916691) (lf 3252619) (lf 1035937878545055816))) (node (node (node (lf 221195) (lf 1135017066924834888) (lf 221195) (lf 221195)) (lf 132504104607913) (lf 55531981545509) (lf 3375445)) (node (node (lf 981871590655615122) (lf 9371909869724328706120) (lf 981871590655615122) (lf 981871590655615122)) (lf 12953428125) (lf 1639378441399517284) (lf 123158389719136)) (node (node (lf 123708011454609) (lf 1622086) (lf 123708011454609) (lf 123708011454609)) (lf 8486466154191170060422) (lf 16443416757) (lf 1026927928967725100)) (node (node (lf 1450157) (lf 130851414065166) (lf 1450157) (lf 1450157)) (lf 188022327492630) (lf 3277077) (lf 1117010368419266646))) (node (node (node (lf 9961593105864873598986) (lf 139654084034686) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1564857) (lf 1892455) (lf 3514795)) (node (node (lf 88521223397517) (lf 120955675049996) (lf 88521223397517) (lf 88521223397517)) (lf 4228341807) (lf 13503584176538450182222) (lf 1008913529116033048)) (node (node (lf 29140078370853) (lf 8117261023746805940236) (lf 29140078370853) (lf 29140078370853)) (lf 1794255) (lf 9372081034554964132026) (lf 878307492533633076)) (node (node (lf 15906218149) (lf 90170691190816) (lf 15906218149) (lf 15906218149)) (lf 16711852233) (lf 3375401) (lf 1117019164512288870)))) (node (node (node (node (lf 1335431) (lf 1035913685866692636) (lf 1335431) (lf 1335431)) (node (lf 16040452263) (lf 8781541981979301953572) (lf 16040452263) (lf 16040452263)) (lf 53332555767837) (lf 3506487)) (node (node (lf 5704491027) (lf 8264979100320919928860) (lf 5704491027) (lf 5704491027)) (lf 12416622745) (lf 16711983273) (lf 3391859)) (node (node (lf 720663361889681550) (lf 1261594) (lf 720663361889681550) (lf 720663361889681550)) (lf 12953526433) (lf 1007733) (lf 878307491057238046)) (node (node (lf 11745435815) (lf 8117459182130410602508) (lf 11745435815) (lf 11745435815)) (lf 16040714383) (lf 8523849825) (lf 963877535526600768))) (node (node (node (lf 107763146522757) (lf 1008900884195442732) (lf 107763146522757) (lf 107763146522757)) (node (lf 106114751783081) (lf 8707854102468317904964) (lf 106114751783081) (lf 106114751783081)) (lf 794717) (lf 3342661)) (node (node (lf 1253401) (lf 9371846805035894243374) (lf 1253401) (lf 1253401)) (lf 12953542837) (lf 16040960235) (lf 3383707)) (node (node (lf 123705863954585) (lf 130852890460196) (lf 123705863954585) (lf 123705863954585)) (lf 125908377247941) (lf 7852564565) (lf 1026927928699289640)) (node (node (lf 102266259734690) (lf 96766553096206) (lf 102266259734690) (lf 102266259734690)) (lf 51132995625029) (lf 3195149) (lf 1144024269602144328))) (node (node (node (lf 1206988891270258698) (lf 1135023663994601556) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 8855301943827497320616) (lf 13134604253569890156580) (lf 3408215)) (node (node (lf 1286173) (lf 1144046260170244168) (lf 1286173) (lf 1286173)) (lf 16980025517) (lf 139104396091627) (lf 136352529252472)) (node (node (lf 8265006124671624773776) (lf 129757136912476) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13490512069) (lf 2039993) (lf 1144021519279570988)) (node (node (lf 11611185293) (lf 6493992588950267789338) (lf 11611185293) (lf 11611185293)) (lf 14430036119) (lf 3522841) (lf 131956428505099))) (node (node (node (lf 927828394321764486) (lf 6862945483724127797272) (lf 927828394321764486) (lf 927828394321764486)) (lf 1564823) (lf 16040911075) (lf 3539301)) (node (node (lf 121506572230797) (lf 84671925010446) (lf 121506572230797) (lf 121506572230797)) (lf 8523341855) (lf 140203907735783) (lf 1135014318682636312)) (node (node (lf 88255274378863047984037892) (lf 7305631306099873546252) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1925339) (lf 14020088513050675347548) (lf 1008913530995081268)) (node (node (lf 26941189316623) (lf 107762877497376) (lf 26941189316623) (lf 26941189316623)) (lf 16711950489) (lf 3522857) (lf 138554572824700)))) (node (node (node (node (lf 1597603) (lf 1144000076923781148) (lf 1597603) (lf 1597603)) (node (lf 131403384938639) (lf 130852890460196) (lf 131403384938639) (lf 131403384938639)) (lf 12839366271999406669852) (lf 3440955)) (node (node (lf 5704687645) (lf 9297996768450533867548) (lf 5704687645) (lf 5704687645)) (lf 16711688377) (lf 16711753897) (lf 3375481)) (node (node (lf 855771350710796430) (lf 107762877497376) (lf 855771350710796430) (lf 855771350710796430)) (lf 565315) (lf 2056437) (lf 131954482855966)) (node (node (lf 1384489) (lf 8781641047976964751372) (lf 1384489) (lf 1384489)) (lf 22549217352) (lf 8523620417) (lf 131954483134528))) (node (node (node (lf 4764852231) (lf 1135002773273673774) (lf 4764852231) (lf 4764852231)) (node (lf 132504104607919) (lf 120959567364166) (lf 132504104607919) (lf 132504104607919)) (lf 15101304993) (lf 3195211)) (node (node (lf 101165808427158) (lf 9150422829054728552500) (lf 101165808427158) (lf 101165808427158)) (lf 12550840477) (lf 16040943843) (lf 107213659177000)) (node (node (lf 106113677893785) (lf 129754184122416) (lf 106113677893785) (lf 106113677893785)) (lf 8412670170696942895236) (lf 16712114405) (lf 1135014319756378152)) (node (node (lf 128655344124066) (lf 107761669537806) (lf 128655344124066) (lf 128655344124066)) (lf 14832804051) (lf 3326221) (lf 1035944475614822484))) (node (node (node (lf 774704907479523460) (lf 1026943870007279712) (lf 774704907479523460) (lf 774704907479523460)) (lf 8855301943827363070096) (lf 16443613413) (lf 3539287)) (node (node (lf 1946378253) (lf 1144046261780856928) (lf 1946378253) (lf 1946378253)) (lf 1135012671697354924) (lf 9298240007368016167116) (lf 878294296514854936)) (node (node (lf 11208532131) (lf 130857722298476) (lf 11208532131) (lf 11208532131)) (lf 745551) (lf 8389615675) (lf 954870335063883822)) (node (node (lf 15906218125) (lf 96767358402586) (lf 15906218125) (lf 15906218125)) (lf 14430150809) (lf 3277083) (lf 1135030264486920288))) (node (node (node (lf 88520417992845) (lf 7896044216647034552344) (lf 88520417992845) (lf 88520417992845)) (lf 4362543157) (lf 1071983720075411622) (lf 3457383)) (node (node (lf 14832378013) (lf 107761669537806) (lf 14832378013) (lf 14832378013)) (lf 17114341567) (lf 132507191861423) (lf 878297595318222876)) (node (node (lf 125906229436549) (lf 7231862344203410636812) (lf 125906229436549) (lf 125906229436549)) (lf 13758931085) (lf 139104664527069) (lf 1116999922052169780)) (node (node (lf 11142328850567662002214) (lf 8707854082677108604960) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 1794139) (lf 3457327) (lf 1144052856904466556))))) (node (node (node (node (node (lf 548869) (lf 837755302262030364) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 96768029491236) (lf 16040468655) (lf 16040468655)) (lf 14832853147) (lf 3473717)) (node (node (lf 96766755192972) (lf 9297996766251510611992) (lf 96766755192972) (lf 96766755192972)) (lf 4362543129) (lf 16175128745) (lf 3309933)) (node (node (lf 18144022421519) (lf 130851414065166) (lf 18144022421519) (lf 18144022421519)) (lf 17114325167) (lf 9372026984762365821102) (lf 1008913529384468508)) (node (node (lf 8412526040113556504708) (lf 8117360102938608271372) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 909391) (lf 2089087) (lf 1008913531397734458))) (node (node (node (lf 4630618117) (lf 1134993977180651550) (lf 4630618117) (lf 4630618117)) (node (lf 35737416622121) (lf 120958090969136) (lf 35737416622121) (lf 35737416622121)) (lf 9298167940976811344076) (lf 3408193)) (node (node (lf 2080579607) (lf 9371846796239801221150) (lf 2080579607) (lf 2080579607)) (lf 172631513350203) (lf 1117024664285675688) (lf 3539321)) (node (node (lf 35736342749209) (lf 130852622024736) (lf 35736342749209) (lf 35736342749209)) (lf 1859779) (lf 8389599349) (lf 878297596123529256)) (node (node (lf 1333096279248805924) (lf 7231862345302922264590) (lf 1333096279248805924) (lf 1333096279248805924)) (lf 6107619411) (lf 3162371) (lf 963880284506996808))) (node (node (node (lf 13356032135) (lf 131954281414720) (lf 13356032135) (lf 13356032135)) (node (lf 132504104607917) (lf 8781713149551467921500) (lf 132504104607917) (lf 132504104607917)) (lf 1876069) (lf 3244369)) (node (node (lf 85232590957988797898440714) (lf 1080973874617188416) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12953493677) (lf 1941613) (lf 107215269789760)) (node (node (lf 106113677861009) (lf 129755526299716) (lf 106113677861009) (lf 106113677861009)) (lf 8486466157489772093634) (lf 16980549813) (lf 900827139401121836)) (node (node (lf 59926403915789) (lf 8707854072781503954958) (lf 59926403915789) (lf 59926403915789)) (lf 134705007206597) (lf 3326223) (lf 1008923977362178134))) (node (node (node (lf 1171471) (lf 1117018061578109028) (lf 1171471) (lf 1171471)) (lf 134152768102564) (lf 15369543845) (lf 3277149)) (node (node (lf 51129505521677) (lf 96766418878476) (lf 51129505521677) (lf 51129505521677)) (lf 4362592315) (lf 9298240007367613317292) (lf 878307490654584856)) (node (node (lf 1351717) (lf 5903651734897633214476) (lf 1351717) (lf 1351717)) (lf 1794253) (lf 16980598971) (lf 1116999921649516590)) (node (node (lf 15906250925) (lf 8707854079378573721626) (lf 15906250925) (lf 15906250925)) (lf 15101239497) (lf 3490079) (lf 1135032463510175844)))) (node (node (node (node (lf 1335429) (lf 963856091828633628) (lf 1335429) (lf 1335429)) (node (lf 131404458762415) (lf 107763145932836) (lf 131404458762415) (lf 131404458762415)) (lf 68725987057755) (lf 3408183)) (node (node (lf 1204243) (lf 6862945485923151052828) (lf 1204243) (lf 1204243)) (lf 8120639513) (lf 16175112393) (lf 3309935)) (node (node (lf 105014166282395) (lf 107762474844186) (lf 105014166282395) (lf 105014166282395)) (lf 11806208975238511067168) (lf 16175194289) (lf 1135014318951071772)) (node (node (lf 6912548903) (lf 8117450174931155845132) (lf 6912548903) (lf 6912548903)) (lf 7449731087) (lf 17114808510) (lf 1144021520219095098))) (node (node (node (lf 11074117765) (lf 837764098355052588) (lf 11074117765) (lf 11074117765)) (node (lf 1369129474381414440) (lf 8707755023276515573828) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 9298154428528259072156) (lf 3195205)) (node (node (lf 10671546515) (lf 1080969475228434476) (lf 10671546515) (lf 10671546515)) (lf 1532059) (lf 8255283307) (lf 3391869)) (node (node (lf 10625756967207516225564) (lf 120957285662756) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 11953868501719538221060) (lf 8389566565) (lf 954870334661230632)) (node (node (lf 12416524453) (lf 8781388847497343172622) (lf 12416524453) (lf 12416524453)) (lf 14698602707) (lf 3547567) (lf 131954818703432))) (node (node (node (lf 1155085) (lf 1144024266179592264) (lf 1155085) (lf 1155085)) (lf 132503030800529) (lf 64328745918533) (lf 3490133)) (node (node (lf 981886983952629915) (lf 9371954905720602493000) (lf 981886983952629915) (lf 981886983952629915)) (lf 16980123821) (lf 1639370194860933164) (lf 125357412974692)) (node (node (lf 7084274890716363292816) (lf 129755660517446) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8486466157489704943750) (lf 9298276040562678857908) (lf 131954482970668)) (node (node (lf 11879686285) (lf 7231844337501482516506) (lf 11879686285) (lf 11879686285)) (lf 1540278906820018198) (lf 3375385) (lf 1135024766928781398))) (node (node (node (lf 96217938927759) (lf 1135043455203901560) (lf 96217938927759) (lf 96217938927759)) (lf 1515687) (lf 1612349146651181094) (lf 3391845)) (node (node (lf 10805813403) (lf 1146892) (lf 10805813403) (lf 10805813403)) (lf 4228341791) (lf 13503516619794991923246) (lf 1026927927625547800)) (node (node (lf 55528357437477) (lf 84671790792716) (lf 55528357437477) (lf 55528357437477)) (lf 1925327) (lf 2072701) (lf 900827139937992756)) (node (node (lf 130303739076749) (lf 8707601881097975398432) (lf 130303739076749) (lf 130303739076749)) (lf 16711852185) (lf 3408169) (lf 1135033563021803622)))) (node (node (node (node (lf 1597575) (lf 131951865495580) (lf 1597575) (lf 1597575)) (node (lf 12819226767) (lf 120957285662756) (lf 12819226767) (lf 12819226767)) (lf 68725987057693) (lf 3522871)) (node (node (lf 3557007385) (lf 8412553052910864777244) (lf 3557007385) (lf 3557007385)) (lf 16711622837) (lf 16712081609) (lf 3473779)) (node (node (lf 855771900802187414) (lf 129752707727386) (lf 855771900802187414) (lf 855771900802187414)) (lf 12953460897) (lf 1007699) (lf 954870333990141982)) (node (node (lf 15503532199) (lf 108861046964236) (lf 15503532199) (lf 15503532199)) (lf 130855776862350) (lf 8523849793) (lf 1008913531800387648))) (node (node (node (lf 1105927) (lf 1026915282704957484) (lf 1105927) (lf 1105927)) (node (lf 97318524493969) (lf 129755526299716) (lf 97318524493969) (lf 97318524493969)) (lf 6510321697) (lf 3162439)) (node (node (lf 1261038684137005078) (lf 8264979113515059462196) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 12953542829) (lf 15906726115) (lf 107212585435160)) (node (node (lf 106113677910161) (lf 107763951239216) (lf 106113677910161) (lf 106113677910161)) (lf 8412670172896167502018) (lf 7852564533) (lf 1035935127954047016)) (node (node (lf 128654538801314) (lf 8707655914397899292686) (lf 128654538801314) (lf 128654538801314)) (lf 6241820741) (lf 3244301) (lf 963886881576763476))) (node (node (node (lf 9887652997285959254020) (lf 1008923973939626070) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 8855234388183685070992) (lf 15906676963) (lf 3424599)) (node (node (lf 2214830107) (lf 9372081006510169096264) (lf 2214830107) (lf 2214830107)) (lf 16980025501) (lf 139104396091621) (lf 138551552508028)) (node (node (lf 8265006124671624741008) (lf 130856648556636) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 13490512069) (lf 2056315) (lf 878300895061114926)) (node (node (lf 15906218149) (lf 7231862351899992031258) (lf 15906218149) (lf 15906218149)) (lf 118211594469526) (lf 3162395) (lf 131956428505155))) (node (node (node (lf 927837190414786694) (lf 6862999526919656341528) (lf 927837190414786694) (lf 927837190414786694)) (lf 1368215) (lf 15504007367) (lf 3359079)) (node (node (lf 14832345243) (lf 87970459942926) (lf 14832345243) (lf 14832345243)) (lf 12953575611) (lf 132507192058031) (lf 1144021517937393688)) (node (node (lf 125906229436579) (lf 8117288045344570212364) (lf 125906229436579) (lf 125906229436579)) (lf 1053962173398220994) (lf 139105067180253) (lf 1026927929504596020)) (node (node (lf 34637904994319) (lf 8707745996286051516448) (lf 34637904994319) (lf 34637904994319)) (lf 16711753881) (lf 3457325) (lf 139654084452478)))) (node (node (node (node (lf 873787397950718084) (lf 774706006990356510) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8781505959783715618958) (lf 8781713118765142343716) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 12839492374438441861148) (lf 3473723)) (node (node (lf 10182836931263069306884) (lf 9371846795140289593372) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 12416524441) (lf 1117024664420122792) (lf 3408249)) (node (node (lf 1318945) (lf 108862389141536) (lf 1318945) (lf 1318945)) (lf 581699) (lf 2056419) (lf 1116999920575774750)) (node (node (lf 10920724719606218145828) (lf 130851279847436) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 22549364814) (lf 8389599329) (lf 1116999922857476160))) (node (node (node (lf 10134610055) (lf 1008908580776837178) (lf 10134610055) (lf 10134610055)) (node (lf 132503030849681) (lf 129755660517446) (lf 132503030849681) (lf 132503030849681)) (lf 15101296800) (lf 3293515)) (node (node (lf 1269787) (lf 9297996781644673400884) (lf 1269787) (lf 1269787)) (lf 16980074677) (lf 16846282987) (lf 107213927612460)) (node (node (lf 123705863938201) (lf 130853695766576) (lf 123705863938201) (lf 123705863938201)) (lf 1630279) (lf 16712114389) (lf 1144021519011135528)) (node (node (lf 1417261) (lf 8707745986390446866446) (lf 1417261) (lf 1417261)) (lf 14295916741) (lf 3162383) (lf 131955624009812))) (node (node (node (lf 918820095555379332) (lf 1035951069262037088) (lf 918820095555379332) (lf 918820095555379332)) (lf 1482805) (lf 15906676933) (lf 3391835)) (node (node (lf 6241361947) (lf 78074720927756) (lf 6241361947) (lf 6241361947)) (lf 1135012671697354908) (lf 9298240007368016167084) (lf 878296495538143256)) (node (node (lf 1351843) (lf 6051171644292049518604) (lf 1351843) (lf 1351843)) (lf 876623) (lf 8523833435) (lf 1008913530592428078)) (node (node (lf 11879686309) (lf 8117450182627737239578) (lf 11879686309) (lf 11879686309)) (lf 15101255881) (lf 3326235) (lf 1144037463741677664))) (node (node (node (lf 97316511015053) (lf 8264979098121896673304) (lf 97316511015053) (lf 97316511015053)) (lf 3825639465) (lf 16175128805) (lf 3539303)) (node (node (lf 14832345229) (lf 108861181181966) (lf 14832345229) (lf 14832345229)) (lf 12819325103) (lf 140203773452463) (lf 878300893853155356)) (node (node (lf 6641602578041397330052) (lf 7305649320498383061004) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 15906611405) (lf 16980549869) (lf 1135014320561684532)) (node (node (lf 91277957943850287122137102) (lf 129753110380576) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 6241869851) (lf 3211569) (lf 711654512695427100))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864776900026302492) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318524477583) (lf 8707655926492527198244) (lf 97318524477583) (lf 97318524477583)) (lf 14698569883) (lf 3506485)) (node (node (lf 792721505079378060) (lf 9371846792941266337816) (lf 792721505079378060) (lf 792721505079378060)) (lf 8120705081) (lf 16711999689) (lf 3342701)) (node (node (lf 10551816850933027127318) (lf 87971265249306) (lf 10551816850933027127318) (lf 10551816850933027127318)) (lf 17114325151) (lf 9372026984762097385646) (lf 1026927927893983260)) (node (node (lf 8412526040113757855876) (lf 96766418878476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 647183) (lf 8523735103) (lf 131954483085370))) (node (node (node (lf 303109) (lf 900812294115098664) (lf 303109) (lf 303109)) (node (lf 35737416605737) (lf 130853695766576) (lf 35737416605737) (lf 35737416605737)) (lf 8265136760400524181660) (lf 3440961)) (node (node (lf 5838675991) (lf 7084324435803647606824) (lf 5838675991) (lf 5838675991)) (lf 1414197357364863002) (lf 1925227) (lf 3187075)) (node (node (lf 35736342732825) (lf 96768029491236) (lf 35736342732825) (lf 35736342732825)) (lf 1613893) (lf 8121131109) (lf 878300894658461736)) (node (node (lf 11342766245) (lf 7305649321597894688782) (lf 11342766245) (lf 11342766245)) (lf 14430150867) (lf 3195139) (lf 1008916280780783688))) (node (node (node (lf 106507) (lf 1008916277358231624) (lf 106507) (lf 106507)) (node (lf 132503030833297) (lf 130857722298476) (lf 132503030833297) (lf 132503030833297)) (lf 59930162520133) (lf 3293521)) (node (node (lf 102815008776339) (lf 1080987068756918336) (lf 102815008776339) (lf 102815008776339)) (lf 12953493661) (lf 59930565189677) (lf 109964250185800)) (node (node (lf 123705863905425) (lf 130855037943876) (lf 123705863905425) (lf 123705863905425)) (lf 7896134315035445444742) (lf 16443547861) (lf 954870334929666092)) (node (node (lf 1351106279510409228) (lf 8781641049076476379150) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1098999269653364932) (lf 3178773) (lf 1026938375871692886))) (node (node (node (lf 9961593097067773902854) (lf 1135032460087623780) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 466983) (lf 130307497435301) (lf 3342685)) (node (node (lf 6241361933) (lf 107761535320076) (lf 6241361933) (lf 6241361933)) (lf 4362592303) (lf 1957999) (lf 900827138058944536)) (node (node (lf 29139809902627) (lf 6051225687487578062860) (lf 29139809902627) (lf 29139809902627)) (lf 1925325) (lf 17114816731) (lf 1135014320159031342)) (node (node (lf 130304007577741) (lf 130852219371546) (lf 130304007577741) (lf 130304007577741)) (lf 16711950549) (lf 3326241) (lf 1144039662764933220)))) (node (node (node (node (lf 1597573) (lf 1008892088102420508) (lf 1597573) (lf 1597573)) (node (lf 131403519221903) (lf 8707745998485074772004) (lf 131403519221903) (lf 131403519221903)) (lf 51133398294557) (lf 3424567)) (node (node (lf 221203) (lf 6862972507520915324956) (lf 221203) (lf 221203)) (lf 12953526453) (lf 16175112361) (lf 3482023)) (node (node (lf 88521357582479) (lf 108861986488346) (lf 88521357582479) (lf 88521357582479)) (lf 12953575585) (lf 16175177905) (lf 1144021518205829148)) (node (node (lf 6912598055) (lf 107761535320076) (lf 6912598055) (lf 6912598055)) (lf 16040714439) (lf 17114710206) (lf 900827140743299136))) (node (node (node (lf 13221601413) (lf 900814493138354220) (lf 13221601413) (lf 13221601413)) (node (lf 106114751783085) (lf 8781541999571487998020) (lf 106114751783085) (lf 106114751783085)) (lf 9298167940976408625308) (lf 3227973)) (node (node (lf 14429708439) (lf 9371846803936382615596) (lf 14429708439) (lf 14429708439)) (lf 2056379) (lf 7449960547) (lf 3416479)) (node (node (lf 123705863954589) (lf 1343524) (lf 123705863954589) (lf 123705863954589)) (lf 11953940559313576148996) (lf 8389566549) (lf 963877533915988008)) (node (node (lf 12416589993) (lf 7231916388498450808846) (lf 12416589993) (lf 12416589993)) (lf 8043744303020015894674) (lf 3383707) (lf 1117002671837872200))) (node (node (node (lf 1206980094170578948) (lf 1008922874427998292) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 132504104607889) (lf 59930162274341) (lf 3539285)) (node (node (lf 981886983818403986) (lf 9371972920119112007752) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980123805) (lf 1639378441399517228) (lf 126456924602470)) (node (node (lf 8264866511433774596240) (lf 130855172161606) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1646665) (lf 2039929) (lf 1116999921515298860)) (node (node (lf 15906250925) (lf 8117288053041151606810) (lf 15906250925) (lf 15906250925)) (lf 188022327394326) (lf 3408153) (lf 1026943873429831776))) (node (node (node (lf 113811198713999) (lf 6862891440528599253016) (lf 113811198713999) (lf 113811198713999)) (lf 1515671) (lf 1612345298024710182) (lf 3424613)) (node (node (lf 121506840682651) (lf 129751768203276) (lf 121506840682651) (lf 121506840682651)) (lf 8523341883) (lf 13503584176538449985582) (lf 131954482806808)) (node (node (lf 55528894308389) (lf 6051252709085342334988) (lf 55528894308389) (lf 55528894308389)) (lf 1794243) (lf 8389615725) (lf 954870335466537012)) (node (node (lf 15906218125) (lf 96767761055776) (lf 15906218125) (lf 15906218125)) (lf 16711950537) (lf 3424553) (lf 1144040762276560998)))) (node (node (node (node (lf 1335443) (lf 1116978479159509020) (lf 1335443) (lf 1335443)) (node (lf 16040583343) (lf 8707854084876131860516) (lf 16040583343) (lf 16040583343)) (lf 68725718556701) (lf 3359035)) (node (node (lf 5704491033) (lf 8486340029205837201436) (lf 5704491033) (lf 5704491033)) (lf 12953526441) (lf 16712081577) (lf 3539315)) (node (node (lf 855771900802187406) (lf 130852219371546) (lf 855771900802187406) (lf 855771900802187406)) (lf 106115288670369) (lf 811091) (lf 1008913529518686238)) (node (node (lf 11745419399) (lf 120955675049996) (lf 11745419399) (lf 11745419399)) (lf 184724396556360) (lf 8523817057) (lf 1026927930309902400))) (node (node (node (lf 1543626759) (lf 1116987275252531244) (lf 1543626759) (lf 1543626759)) (node (lf 132503030849705) (lf 130855037943876) (lf 132503030849705) (lf 132503030849705)) (lf 6510321697) (lf 3227975)) (node (node (lf 10805780631) (lf 8412553066105004310580) (lf 10805780631) (lf 10805780631)) (lf 12953542813) (lf 16846266603) (lf 107212853870620)) (node (node (lf 123705863954577) (lf 120958090969136) (lf 123705863954577) (lf 123705863954577)) (lf 7822338331541218279556) (lf 7852433461) (lf 131954482937896)) (node (node (lf 128655344124076) (lf 8781442890692871716878) (lf 128655344124076) (lf 128655344124076)) (lf 7852433477) (lf 3260685) (lf 1008922877850550356))) (node (node (node (lf 95118293082253) (lf 1117010364996714582) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827497320592) (lf 15369789637) (lf 3473751)) (node (node (lf 18143888236557) (lf 1117024664016584800) (lf 18143888236557) (lf 18143888236557)) (lf 16979959965) (lf 132507057823917) (lf 139651064135806)) (node (node (lf 8265006124671490523280) (lf 1933420) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1646791) (lf 8523849851) (lf 878307492130979886)) (node (node (lf 1417357) (lf 90170288537626) (lf 1417357) (lf 1417357)) (lf 15101255893) (lf 3195163) (lf 131956429316192))) (node (node (node (lf 927837191354318991) (lf 7379535382582227583000) (lf 927837191354318991) (lf 927837191354318991)) (lf 104465954029718) (lf 16040911047) (lf 3408231)) (node (node (lf 10805813389) (lf 90169483231246) (lf 10805813389) (lf 10805813389)) (lf 12953575599) (lf 140203907735759) (lf 878294296783290396)) (node (node (lf 125905692598437) (lf 87970325725196) (lf 125905692598437) (lf 125905692598437)) (lf 14832738501) (lf 16980599021) (lf 1035935128759353396)) (node (node (lf 61026184060943) (lf 8707755003485306273824) (lf 61026184060943) (lf 61026184060943)) (lf 1117010369560772760) (lf 3408175) (lf 1135043458626453624)))) (node (node (node (node (lf 1089541) (lf 1008893187614048286) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 8117450194722365145136) (lf 1450033) (lf 1450033)) (lf 12839492374438441811996) (lf 3506491)) (node (node (lf 10182981046451145162756) (lf 1080987066340999196) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 9150449853405299277976) (lf 1080990369708572840) (lf 3424633)) (node (node (lf 18144022470681) (lf 120957017227296) (lf 18144022470681) (lf 18144022470681)) (lf 1614019) (lf 2056403) (lf 1135014319085289502)) (node (node (lf 1333091880732508196) (lf 8781713105571002810380) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 22549364808) (lf 8389599297) (lf 1135014321366990912))) (node (node (node (lf 11208351879) (lf 1116994971833925690) (lf 11208351879) (lf 11208351879)) (node (lf 106114751766697) (lf 130855172161606) (lf 106114751766697) (lf 106114751766697)) (lf 6913040483) (lf 3342667)) (node (node (lf 32437673631771) (lf 9371846808334429126708) (lf 32437673631771) (lf 32437673631771)) (lf 12550774941) (lf 1958123) (lf 107214061830190)) (node (node (lf 106113677893777) (lf 108864805060676) (lf 106113677893777) (lf 106113677893777)) (lf 56630687899719) (lf 16712114357) (lf 878297596391964716)) (node (node (lf 26941055082509) (lf 8781532962685419290638) (lf 26941055082509) (lf 26941055082509)) (lf 14832804037) (lf 3211535) (lf 1117009268907638868))) (node (node (node (lf 918828891648401540) (lf 1117015862554853472) (lf 918828891648401540) (lf 918828891648401540)) (lf 1387172460663054372) (lf 15906676901) (lf 3178845)) (node (node (lf 51129237069837) (lf 84671790792716) (lf 51129237069837) (lf 51129237069837)) (lf 1135012671697289372) (lf 8855504637150434525356) (lf 878297595049787416)) (node (node (lf 15235063971) (lf 8117206980551277395980) (lf 15235063971) (lf 15235063971)) (lf 12175328519692063621130) (lf 17114833147) (lf 1026927929101942830)) (node (node (lf 97318390243469) (lf 107762474844186) (lf 97318390243469) (lf 97318390243469)) (lf 16711950551) (lf 3490077) (lf 1035953271707844708))) (node (node (node (lf 97317584773263) (lf 8412553050711841521688) (lf 97317584773263) (lf 97317584773263)) (lf 3825639449) (lf 16711999717) (lf 3178861)) (node (node (lf 990879889489084556) (lf 120955809267726) (lf 990879889489084556) (lf 990879889489084556)) (lf 12819325087) (lf 9372026984762366017742) (lf 878307490923020316)) (node (node (lf 8412526040113757855906) (lf 8117306059743079727116) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 14832738445) (lf 16980549853) (lf 1144021519816441908)) (node (node (lf 11879702695) (lf 130852622024736) (lf 11879702695) (lf 11879702695)) (lf 12765696388745191374874) (lf 3309873) (lf 756690508969213980))))) (node (node (node (node (node (lf 1106053) (lf 900805697045331996) (lf 1106053) (lf 1106053)) (node (lf 131403519221927) (lf 7305793448880598712356) (lf 131403519221927) (lf 131403519221927)) (lf 16846119067) (lf 3522869)) (node (node (lf 96767761850510) (lf 6862900449926877265948) (lf 96767761850510) (lf 96767761850510)) (lf 3825541145) (lf 16711999657) (lf 3162479)) (node (node (lf 10551816850933027094542) (lf 90170288537626) (lf 10551816850933027094542) (lf 10551816850933027094542)) (lf 1581121) (lf 9372022478413690945710) (lf 131954482839580)) (node (node (lf 1368103) (lf 8707655913298387664908) (lf 1368103) (lf 1368103)) (lf 7449731143) (lf 17114808558) (lf 1116999922454822970))) (node (node (node (lf 565253) (lf 1008898685172187176) (lf 565253) (lf 565253)) (node (lf 1369121227842879528) (lf 8117459212916736180292) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 9298167940976811344028) (lf 3547567)) (node (node (lf 5838725143) (lf 6862999535715749363752) (lf 5838725143) (lf 5838725143)) (lf 172631513325594) (lf 7449976939) (lf 3219847)) (node (node (lf 53328528777241) (lf 107763145932836) (lf 53328528777241) (lf 53328528777241)) (lf 55531042054213) (lf 8121131093) (lf 878307491728326696)) (node (node (lf 11879653543) (lf 90169483231246) (lf 11879653543) (lf 11879653543)) (lf 14698586323) (lf 3227907) (lf 1026930679290298440))) (node (node (node (lf 122891) (lf 131954818285640) (lf 122891) (lf 122891)) (lf 106114751733905) (lf 59930162520101) (lf 3342673)) (node (node (lf 837756402579759250) (lf 9371900862525073948744) (lf 837756402579759250) (lf 837756402579759250)) (lf 16980123829) (lf 68726792429613) (lf 116561319952468)) (node (node (lf 123708011454617) (lf 120959567364166) (lf 123708011454617) (lf 123708011454617)) (lf 8486430125394151096454) (lf 16443547829) (lf 1008913530458210348)) (node (node (lf 11879686309) (lf 129751902421006) (lf 11879686309) (lf 11879686309)) (lf 1761367) (lf 3227925) (lf 131955758227542))) (node (node (node (lf 9961593105863866925062) (lf 136355549151352) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1396149973103722518) (lf 9003074083391570215076) (lf 3318163)) (node (node (lf 10478164982626875817996) (lf 108861046964236) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 4362592287) (lf 69826438291503) (lf 954870333587488792)) (node (node (lf 55528357404707) (lf 7231817308207136849932) (lf 55528357404707) (lf 55528357404707)) (lf 1695939) (lf 17114816699) (lf 1144021519413788718)) (node (node (lf 11611185293) (lf 7231862355198526914592) (lf 11611185293) (lf 11611185293)) (lf 15101239449) (lf 3227941) (lf 131956831969382)))) (node (node (node (node (lf 1204359) (lf 1026906486611935260) (lf 1204359) (lf 1204359)) (node (lf 11745419407) (lf 8117459195324550135844) (lf 11745419407) (lf 11745419407)) (lf 68725987057749) (lf 3473719)) (node (node (lf 14161240211) (lf 6862999529118679597084) (lf 14161240211) (lf 14161240211)) (lf 12416622761) (lf 16711983305) (lf 3359091)) (node (node (lf 105014166282383) (lf 120956614574106) (lf 105014166282383) (lf 105014166282383)) (lf 106115691323553) (lf 132507124990128) (lf 878294296917508126)) (node (node (lf 11342766243) (lf 8707745985290935238668) (lf 11342766243) (lf 11342766243)) (lf 13893165199) (lf 8523849849) (lf 954870336271843392))) (node (node (node (lf 13221798021) (lf 954857688666898476) (lf 13221798021) (lf 13221798021)) (node (lf 132503030849709) (lf 120959433146436) (lf 132503030849709) (lf 132503030849709)) (lf 1843297) (lf 3260741)) (node (node (lf 7895918115861830975622) (lf 9150422825756193669166) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845856923) (lf 8255299691) (lf 3539325)) (node (node (lf 106113677910169) (lf 129753378816036) (lf 106113677910169) (lf 106113677910169)) (lf 11953940565910645915652) (lf 8389566517) (lf 1008913530189774888)) (node (node (lf 828759099802173604) (lf 8117360104038119899150) (lf 828759099802173604) (lf 828759099802173604)) (lf 1744981) (lf 3178765) (lf 1135017070347386952))) (node (node (node (lf 1206988890263601156) (lf 1117009265485086804) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 7084346957107568115856) (lf 13134604257418382426148) (lf 3359063)) (node (node (lf 981886983952621714) (lf 9371981927318366765128) (lf 981886983952621714) (lf 981886983952621714)) (lf 12148121757) (lf 1639378441399468076) (lf 16107724944)) (node (node (lf 8265006124671624773784) (lf 1802332) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 4899528773) (lf 206716307144760) (lf 1135014320024813612)) (node (node (lf 1417381) (lf 87971265249306) (lf 1417381) (lf 1417381)) (lf 14430134471) (lf 3473689) (lf 1035951072684589152))) (node (node (node (lf 783713206245908614) (lf 6862900447727854010392) (lf 783713206245908614) (lf 783713206245908614)) (lf 1564839) (lf 1612349146650951718) (lf 3457381)) (node (node (lf 10537361549) (lf 130851279847436) (lf 10537361549) (lf 10537361549)) (lf 4228243487) (lf 140203907735787) (lf 1116999920173121560)) (node (node (lf 55528894341157) (lf 7231844329804901122060) (lf 55528894341157) (lf 55528894341157)) (lf 1925315) (lf 8389501021) (lf 963877534721294388)) (node (node (lf 1433647) (lf 8117450185926272122912) (lf 1433647) (lf 1433647)) (lf 15101141145) (lf 3457321) (lf 136355549569144)))) (node (node (node (node (lf 1597587) (lf 1134992877669023772) (lf 1597587) (lf 1597587)) (node (lf 16040452239) (lf 129753378816036) (lf 16040452239) (lf 16040452239)) (lf 12839492374438441861204) (lf 3391803)) (node (node (lf 5704687641) (lf 9150422815860589019164) (lf 5704687641) (lf 5704687641)) (lf 12953526425) (lf 16174882985) (lf 3252619)) (node (node (lf 855771900802154638) (lf 90170691190816) (lf 855771900802154638) (lf 855771900802154638)) (lf 869299194036617376) (lf 1666398940121808978) (lf 1026927928028200990)) (node (node (lf 15503581351) (lf 8707854071681992327180) (lf 15503581351) (lf 15503581351)) (lf 184724396556360) (lf 8523817025) (lf 1035935129564659776))) (node (node (node (lf 2617368583) (lf 1135001673762045996) (lf 2617368583) (lf 2617368583)) (node (lf 106114751783057) (lf 8781713136357328388164) (lf 106114751783057) (lf 106114751783057)) (lf 794657) (lf 3162443)) (node (node (lf 12416458905) (lf 8486340042399976734772) (lf 12416458905) (lf 12416458905)) (lf 16980123835) (lf 1941739) (lf 107212988088350)) (node (node (lf 123708011454623) (lf 1441840) (lf 123708011454623) (lf 123708011454623)) (lf 8412634141899923931268) (lf 16980582645) (lf 1116999921246863400)) (node (node (lf 128655344107682) (lf 8117450176030667472910) (lf 128655344107682) (lf 128655344107682)) (lf 12544308438262509879364) (lf 3293453) (lf 1026937276360065108))) (node (node (node (lf 112711552868493) (lf 1135024763506229334) (lf 112711552868493) (lf 112711552868493)) (lf 8855301943827497287824) (lf 15369789605) (lf 3490135)) (node (node (lf 51129505521691) (lf 1135039062526099552) (lf 51129505521691) (lf 51129505521691)) (lf 864793395117523100) (lf 139104396091565) (lf 878287699444989976)) (node (node (lf 1335331) (lf 1949806) (lf 1335331) (lf 1335331)) (lf 1646789) (lf 8389615707) (lf 900827139535339566)) (node (node (lf 1941677) (lf 8117360110635189665818) (lf 1941677) (lf 1941677)) (lf 16711868629) (lf 3244315) (lf 1117015865977405536))) (node (node (node (lf 927837191354310790) (lf 7822257240352062128152) (lf 927837191354310790) (lf 927837191354310790)) (lf 1515577) (lf 15503777959) (lf 3424615)) (node (node (lf 121506840682637) (lf 96766553096206) (lf 121506840682637) (lf 121506840682637)) (lf 12953575583) (lf 140203907735727) (lf 878296495806578716)) (node (node (lf 125906229469349) (lf 8707583855704349605900) (lf 125906229469349) (lf 125906229469349)) (lf 15906480325) (lf 16980599005) (lf 131954483036212)) (node (node (lf 11142112670088899641358) (lf 120957017227296) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 1117015867118911640) (lf 3440943) (lf 1144050657881211000)))) (node (node (node (node (lf 106501) (lf 131951999713310) (lf 106501) (lf 106501)) (node (lf 26941189365801) (lf 107763951239216) (lf 26941189365801) (lf 26941189365801)) (lf 123709890928797) (lf 3350935)) (node (node (lf 10182981059645284696068) (lf 9372062967922403770396) (lf 10182981059645284696068) (lf 10182981059645284696068)) (lf 1531963) (lf 1117019166727536808) (lf 3449251)) (node (node (lf 35736342749213) (lf 1310752) (lf 35736342749213) (lf 35736342749213)) (lf 1630403) (lf 137455329886418) (lf 1144021518340046878)) (node (node (lf 1333096278779019300) (lf 7231817309306648477710) (lf 1333096278779019300) (lf 1333096278779019300)) (lf 5839167571) (lf 8389402689) (lf 1144021520621748288))) (node (node (node (lf 13355835527) (lf 1135009370343440442) (lf 13355835527) (lf 13355835527)) (node (lf 132503030833321) (lf 8781713137456840015942) (lf 132503030833321) (lf 132503030833321)) (lf 15504023779) (lf 3178833)) (node (node (lf 50029859676187) (lf 9371846811632964010042) (lf 50029859676187) (lf 50029859676187)) (lf 16980074669) (lf 1925347) (lf 107214464483380)) (node (node (lf 123705863938193) (lf 120959433146436) (lf 123705863938193) (lf 123705863938193)) (lf 98530627489893313900199942) (lf 16980549861) (lf 878300894926897196)) (node (node (lf 59926672416805) (lf 8781541969884674048014) (lf 59926672416805) (lf 59926672416805)) (lf 16443482325) (lf 3260687) (lf 1135023667417153620))) (node (node (node (lf 918828892453732493) (lf 1135030261064368224) (lf 918828892453732493) (lf 918828892453732493)) (lf 12416622757) (lf 16443547845) (lf 3195229)) (node (node (lf 2214830093) (lf 87970325725196) (lf 2214830093) (lf 2214830093)) (lf 1135009372759752860) (lf 9298240007368015970476) (lf 878300893584719896)) (node (node (lf 1368227) (lf 78074720927756) (lf 1368227) (lf 1368227)) (lf 1695949) (lf 16980599019) (lf 1035935128356700206)) (node (node (lf 130304007577765) (lf 8781532969282489057306) (lf 130304007577765) (lf 130304007577765)) (lf 15101255833) (lf 3408159) (lf 131956697751652))) (node (node (node (lf 97317584773261) (lf 8486340027006813945880) (lf 97317584773261) (lf 97317584773261)) (lf 8120639541) (lf 16712081639) (lf 3195245)) (node (node (lf 1302559) (lf 1163278) (lf 1302559) (lf 1302559)) (lf 17114325179) (lf 9372026984762366017710) (lf 900827138327379996)) (node (node (lf 8412490009117514285188) (lf 90169349013516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 15906480269) (lf 16980484317) (lf 878307492936286266)) (node (node (lf 12819243183) (lf 7231916400593078714404) (lf 12819243183) (lf 12819243183)) (lf 14832853203) (lf 3326257) (lf 774704907478728732))))))
set_option maxRecDepth 524288 in
private def p19791 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2cb60e58a7082bb05745964b498cd619d25a3c00b03652d161d9832e9687199c2754b4181ca014259fc3fb167b02340614b1f963e296259dc38d167311d42804b2d88ae11c42204aff80fa08341c8807495a30dac0d94ac5871e00fc5674a9d871e00fc03b4a3d803e013a358c04f0002019a356c1f514b11aae25381f509d91a9e1aa83468d4b11d41a3469f807e189a34bc38f007e01c234ac64b076d1a4e1c88afe8d230114358468d808a2b122d4c0230b511a1e2948a9c8cdb0c64596432b86320caa197c319065d0ca618c8328865b0c6419640c38092030a1a0c31b0681030602480c080d3011c0344065808e019219fc31b067d0136022804c80a301140284053808a014a334c3811479189e1c68ad08be3189c2f845d18c4e1742305c69f0c15187e34f866c8bb7187c2ed45c38c3e170a1aec6a706b9001635380048caf19a432b464b8cd2192a2eec6690bb919be346866e8be71a342f9466b8d5a1a421fec6ad07f9196e35686aa8c771ab433546178d5a185a2d3c6970b4d18d634b86348c1f1a9430745a38d4a168a31cc6a50d0d145e34a85168c6f1a4c28b43fd8cb60ff21aec63906b9184631d835c8c1f18dc1ae42678c22099a306c60f04cd182e30682668b4b182c13340058b4a00122d3c5a70009168e2d1800494b30e240238a5895830c74560434b863e0d2a1a1c31f06850eb619083ac866b0c7419a4a498a6629221a4c31f06910d1618f834488830c8c2204333863a0cca19cc31d06710cde18e833694b70e3452d421987220862540c1d31501293618e8a4c94c701f401f838f14c52cde0e38a7e966b06a40bf4b3388062cc621c8aee965f0e341b94b1b88022c6a577c37515dd1a2e1af83690849199e333868a82cb115422f851e8137059404d468987221a22593c07f06fa2c9a596c023038611342d44b2b833211a424e4b2980fe0df407b8b278396017a592c4a709d929ee1ba807f14f529ce53984ca96430d3c0118b2107312c8e1ba8a7a94fb03b453e4b218c8216c40264b1f83de06ca58ec31d06ea0ef4017833494bf12f410181b2830b099c28b8a5f0c1505f60c2800b02f9086601e821900e52c6e1ff851e8c27099c31386128bab1a9c2ea4b1983a22b922d8c6a70b612c5e1908372962b0c74017833696271e4c3cf85950f352ba627b8ae8962315942c54213842609d2587c43508352c360e88a7096170744584c15b036d19de34f8676960f12f40da45ff8c3e17fa348c6910a2d2bfe10b84bd15fd178e33485e28cff19fc35386408c5307bc11445c78d2e171a2e9c5d30d4a18a2329c69f0ca52c1619184bf06e52c0e2608b01897e147a2f2c6470c3e179257fc1b9002201da51ec38314792bf600b837295f70a7c0db4aeb80562baa57cc3230a3d2bde25e81d114fd2bd60ad81b095e703a402d836301912bc600480cc8b73187c2dc4aef877a1092576c01100e52bae0e880608cbf1a9c32f4ae9897a06e400c837295cf12f41b94ae5842e12f453f4ae3863a0de40168463066d2b8625e81b895bf0d6c56a4add81f2055256dc07d0d13083403945d98d12176256cc1cf15af056c0bf4ad5809e2b4e2f384cc95a311d41a98346959f085c0394acd886228ba2fec6670bf91ac601186b09597011400f80df00992b26086810f04e92b1e0c58a46958b007c02985e709951a0e333868295870de40304ac1805e0ce2277c4f509de0dca54cc2ff153118f631e835c957f18ac3204abd8b72187c3234abb8d4e19fa55cc0bd054909c61388316956f18c4027462b8d4e18aa358c04d065618c62dc861f0c6118563588614956b188c1854ab388a6147a558c0a7073e0f2a557c58b04e20f4a556c3b90a3d2aae29f84d30b012a7613f8a9c95530c0c2804aa78a4e293c327c54f154e193a303c54304c516ae2d586068b0f15742c3497192e20d3c4b749cb81b6272a304c2670a9e1824553c6b10d312a961448aa48bdf1a342f7469d8d3e1a72552c1a11547153c550c5ef0d1a1a8254fc2890a5205a454ec54f022b0974300869a82230444138811492c7036c4b14a9b85f20c5a347c6550cf31a3433c45ad8b5a1a3c28b46018d5a180254cc5670b152a5e2d6860904cd17b634f85ec8ce71ac43394a5d84ce29742e545cf850e068405985ef0d1a173a54ac54704c51886310830a952705ec2334a918ace147a547ca210ade2872546c2e915171564151493d867a24f2544c16b03352a1e358864e950b15742c44a8391ca0d3c4734a81896e29fe0ad81b28b931a242e44a7d8806032253dc0f714f300b402d4a7785f2162a53ac1eb06fe00ac02e4a738d0218b634b862c949b00b452645f783f6099c2fb869f0c190d1e18f834694e300b41bc805c8bf31a342fc45fb844e16c435385fa94df080c28045a9809e16cc2d4862d065929b62da86638d12198a535c319089a00a41964a6989620dca533c1d909b929960fa806682e300840b8804f808a013a033c04700cd298e100807294c30a5c18b4a5f8d5a1a42319c6a50c652976358860894b700640088475068d296601c806694af0c1452ac55d0b15294e2d785bb8d4a16ea2f3c6830cce16da0b8c1710b661a5c2f34a5185c60a8a527c39f079129361bc833689f713ec525c19708f1292613c81ad82de09720d3c1ad034e09d2457c2e305ca22ba523c43d08d5) (ReplayFast.packedGroup 6 0x80c59b4c7781b2036c4cb4119815a04620cdc189033531d6294825c89db0c0c2c6428f871613b20bbc28f0a8e05dc1314c7388862d92638c57f09bd31be364801a95e704240748af300b6003c1af8070844f089c140822898db07546044c6b81f62baa5b5c02116d531a60dd8ae498cf100c5e64c658afa147a154c275041e0aa40d84c63886230ea630c69b0a9d317e0c1848d02f5317612f81ab02f5316e0f78af696972d2c5704c5983aa018262bc433073509ce27b850e835f09cc0d744ed89da019a62ac365036d2c2e14f8b0a98a70dbc00d4ba7974e0e52568c1cb15a131462e08398989f00d4081806496f30be42c645c196f21902276c5c10cce13b2626c1b1189700540664153816210bc0a94c498b622f5256ec31315b9311e07a81e100b131160ea8c4381ea0162620c03f16b930fe0f484b7185930f615d817c98772f7c5ea4c39870628d226ec36309b930de1c18bb596a22afc5da4c3585d6184a619c18b08db10f42364c3187060e6a5ccc2ab03692bf620382af15f918de0e98b08895f129c257863683d711741bf81eb16b12b4603d820117320174003800b15a201ca5ccc20106be0d945a38b9896df0dfc5b74c2f80460caa407c357077a203a616c15b055606da268c37b06e213442154c2b8382013a614c1c115bd309e22e84da984b029c52740438082010a611c3790669307600f8c1c98430c140674c1f853602e260ec04d18030e046004c1b8d46153a551caa303353066320839a830b10f40c24c17807e0e3c1a24343871a0d0a57ecafd019930561a8833298270e0c1cc433f87120cfa608c385072d303e01581d100b9203e1ba8332900f201c4048327101d2116422884d064e2162606c37d01ee017a605c3050b1930261be80fb00c1301e14580a30c15301607c82dc9807008c0274215870a019a108c211042a09d2600c5b117ff19041cc4b6580462d925fec54904c52fee1df8b1a97f30e141cc4bf7804e0caa5fac399004e2f4a354c6150d512ade0118ab706552fce1c0839897e30dc41b1806117df002c0db45a9863216a25f6c4a70706183a5f5c0eb17b52fa60728bd514da10625f3cbdd069e2f96320862b16a12f8e1eb8344885b00e41a04427884e0d8c2164be180462eaa569cad300a51996100831304a90cfe01c833e8bb30fec2ec45db8bb619925efcabd07352f761a78ba497b70d941b182ab17b303345ebc015036d2f5600f80e500992f4e55f832a97a303745e7c02300992f3615580cc9797062c0cf44e3891205fa26dc4db06ca138a2afc55f0ac20dca5e4c34f072d2f1e18e837506e52cde25e8b36978b15742c04bc38a52153a5e0c03f071e01ca4f9c9ef0ade27ca542c30309ee2a125dfc4f10b192ef61ad864307312eee1c283990c8e019a5dcc07f00bd2cd6017815b08c62cd25dbc0210386013a5dac43107292ece2b58422976312942b584de8cef109421683f90ad6183c33e84cc8a2b19dc329846b0a2a0f225d7c5ef0c052eb60cd8bad089d0436285810c89bb0dc426e4bad8c7617aa5d5c0e3009902d605b80b504e92ce627184dd0abe2ce25d4c45b16b1191e2e18646974f183c31f4ba588660e5a31ac6350c852e8e55e804c8bcf132c2f3804e97432af40274b4387f60d72308cb430c212e5e0df8b96973f116c1ab8a4c973b0d5c2218a4c96bf0dfc5af4b97894e2e5c5c34b9980f62e625cdc2e90bed2e660e5820100ba01cc1b2801103652e5e3418610865f00a4226832e972b00e41c48064972707d40344a65871629925c8c35516b92d460138b50971f13045aa4b8d877a0d4419a4b8b805a0de40e58060971300b41bc83bd06ae0cd25c3c44d16f52e161bd84dc84270c9c3ca420f841e084a5c1c17300351a3625384ea8b7f037c2d1c4a70d19026e04d85a2807b00ec01e827481830fec08085bf01812e0654b85e903412dfe281847b0a0d095e18f825696fb116c1994043808609d2529c0390712040406a806514a601325bdc4a70995132625384c896cb2d940264b798b622b2a5b8c37f16e12dde0d9800b00c12dd623a849c96e70dfc0f5802b00c12dc60ec806096df076402f4b6d8c622d125b5c1bd009d2da60b0844096cf0f1c1d783f4959f0e445674adb87222b6a5b2c63106592ce6259851e896b12d42598b54965f2c6c28f84b506e52c5610b81b895ff110c196469186321a42564c1cd09b908661bb821888cb12c41c6850916710c5600a817e84af12c4597421988ca2c52102c03f071e01f434b8073040a2b2418a80b702a9043e202851e821b01f457f820d0432043c0868ac9034e0c5412b4b638cea18ec2274b6186f6136458bc5790ae62c6c58b851e955b0dec22c8453163610a4212857315591a4607283b30d212d7e0ec805c96bb0e343524b53896e07345a942ff85fe159c2c44ab388b22aca31bc44f0cde18da33cc35f06d61372306c6790c192d6e22184dc96b312c428484dc96af08045404b5587760f0428f4b5386ee143422d84dc96a30ecc195429d83560a722ecc08d01b603022dfc5d90b7e01925a7c43908512d360e58a5e96972a64283434388ea0d0a57dc337066a0eec2a284550a3d175e03385c10bfa089a2d3c08d07f6011c06181ef00ce16f42ea8005167e055c57d40c3836606d40ab829f0b4e175c0614b2d80fe2cb253cc37914f1)) (q (ReplayFast.packedGroup 6 0x142c01181db0d4e310c4168355137d09660d48258961f0d545ba435b86b632fa12cc31304b12bfe1c28ba082ab05540548150821f043c067455b8ab62d22562cbd3073109660ed825894df0e3423a8a6e947f15bc58745e7894e179a353c383174102de0ad838f007e12bc1aa8477068a0f4405b46a581ca15bc569429d81f21a9c50b425f96f61a142dc8c2a818b031449b40b78552097c18880b70aa20a72112c53f08cd03160628225069a008c51f803f071e0d1c2348955038230ac2db85b10d06199c32086a5188a0e6c4ab84a7099a164427446a5871e0d3401f86a48bf717ec615468d87061a3251fccdd044b089449b49eb870632fa34bc0df164108960628023044a19b461585b10c82304c4f58a19018a1a5c11249eb818a08940118c2b0b6219041ce81c1156e0e64614840f0ad610bc5f98c13075e27ac51f8a45942e290251fcc850ad610bc51c8a1781f2109a4f5c0c5044a008c61585b10c8207041cc804b01121a5c3348355039e20b234bc023185616c43208bf319f5089606282250d2e27ac0de8a168d2f321434b4225818a089464289eb148a06ec320862b02b60e3c01f84af06aa2bfc23b834507a20aa24f5c0231a15089611280c513d628fc01183990c8216c40268a1b81b2244c4fac10919f927ae06280231a06252a112c0c50046012c04482250d2e2b1468581bd1436341c4f546978d2e2dac49746978b6219045f9894a844b0314025808913ea31a434b8bc106020e3c01f80231a1606ec257835508ee0d1442383d1090611ec412817d044a2104687c28d04e9342e02785b10c822912634c0c5147e0e6432085b1159624824fac0c5190a342c4fa8c691a1b008c682c04f0b6219046824d0b8702011459080df124134260118c429a0f17046094d05886e0e72681cae50376310e600804e95e700ac62140e981d22bca680c68316f52c2e5858b3e99fb30b415580eb06e2032a62ec2bf08511a9e163814e85fb154425040c5818a23ac62e82fd126d1846253861085fb33f41a7834d00f21a9c003802b188a25544a4838f17820d1c0f7846905f933fe32f8cf685fb255c49684a705f933f61a78cfb990a2522643ccfb16a103a6003800900f204240748c8699f718bc67cc66319ef0fec1d980db083131161c189569887079c62146a780f23112257c38f0d4d12b625684ae94fb042453e4cf5855a147a585c4a5161533ce25383870c1d33c6253838706b903160628c5d91d6317449b4a4598262912677c62d0c86304a671c04919c5317662e8955177a24b262ecb1918ba33b6609895699d7129c2664c5d8c82308c3158b51129d2b5e01581d115ad2d8e21e8b6308d52bfe0d5825f18ba05f400e8afe99d319ac33a8ac699cf19cc34c854e99cb0b3c0c04ce387f62fb251fc383070228fa670ca6b0c5a190c6584cb38c5a190c6594cdf839e2b925deca6b005211340df862d177a29ca66ec34f1291335e1fd8cd696ef0df407d81d516ed336e1be8cd981e22baa66bc0d708312e5e18c8b969683056c5a04cd580920fec62b8cd397da18fa5f8c64518ad03161a780c512912d0615581cf03612bc60ea82ab01de2f6c5f88af100c1169630b85a4818b23ac49b834d12aa310401f838f068a255c1c183d1123e03144968b410d06191454ec437073503160e8802b02b6031462e820e818b00fc18f81d10056056c062801a85fb334c5a040c5953a06c417e80c50225334e27586390cf933465fd84250afa2c6a5fdc42917f6109a104c20900ea0bdc12a49cd81b2037c07289cc970705e45c14ccf82fa0b1c12c431580120c52666c31305c1332e1b1837109bd13461bd84db09a21382664c3fb1221331e5a885d30bb133161c18a4099870e044a44cc183c62e12318c63116a132fe0118ba197420e6265ec43112392b2625b8ac8995f0dec2bf8caf1977078c6384b2f86f62cba65cc50d184d32de25b8201036932d625b8201173132ce1a7839899630d3c5f9410f880e043a657c371085132b61958abf0739326625b8c98993b0dec64e4cab97be0132654c00d003205ea653c3b908552d9606f8b649943008c1a78ca117e53296221856b09b531e65f08c75957a315a57dc35715f5030606b80c08b0f161c63c46b1870a1ac25eec38117b931ae292854e968b009c5a24c4784fe31d2579c07915e510b603f8c4687130e242164c2d839e30b259ac1c716692f0e13f8bc2967f036c59f4a7394e60cb2611c37d18d518de25b863697fb00b46114b69897e2da225cc29117f9057625c815c994732841cc4c7186f631c2650cabf0659327e17a821a993b12dc2bf84e099370dec2bf84b709bd32661558bd7018d325e1018254992b080c5cc4aa9955213f2085c10b061e05425eac01f00992db60118b6d17a9324e218839a958700b45614c91805e2e325c3cbe517492d060df8b86872b2afc1ca46318c622d02647c64117f1323634e8618991700640d94c89869e29aa643c0c906d201c2606c07903b230325c2c4b71709321601f8b9095f30c8457c439786b20e5a571c35715c52e3e62d8a58960b0c741b98b05171d29be25e850b14dd320e28084ff060a12ec2c540ed880603b45984c8188b6203a63fc37706a22df263ec4b703652e361ba8b8c98f706ec0d94505805a0ef461144ff8a0a0dac27f4c798b1a2a6417c82dc966f) (q (ReplayFast.packedGroup 6 0x2af60278abd18612ade00f802512f119fe33f8b7a94d733bc5354ab58706266a268c0230b6218ac026832d065603442684a73952a0b62340c68117b915de2bb8c64942f05b4343491b839206ca2e4cbdf009d0eb61d788c282a70ee41d6409d96a218bc33185c90766331c0468cf701fe054c04e4839865a0cac268c443075e1342412c1df14e518c61c08bc88afb20944df88250afa285c31889c0904b15f448d81bb0a1a20e43488023104a12dc06880d9121e2e645a48c9894e714340d4845d199e32e248dc691138a270241cccc114e6246a2e0c2ab189915f606a857d156a1704490457d8afa26fc55a457d956a03542be869112a115f641c81bb0626035406c8913080603e42be4ab581aa24022bec2ab180a03342bb857d002a023c58081b6954710c44a74a178046013c2d9862d142e0cb2539c0d118e5246e011850d123632bc221842f065a2afc60844dd89ba29162028ab2942f110c2868cc0942310341ae49eb8afe0dec27049c58a1a26ae25b8cba923714345c248c38afe1342420c389067e2e5452c818d148e1a3c6124207840e2102452c3af075901a60f780689083082c13a48398046209602685b1191d1a0655e8be08c4b03cc63345ed834e094a2d4c2ab173206c41b88c4a840b037c02940d5840a17b42d480d51a1916a62d48b37021619b448b45a9821616a410240d5837618943408ae5038606ec0228929097a0e0464a890701aa2c82340c6250cd23142312c1c30216245c59b85a88bdb17b45378acb0b62190467645ed840a29bc08585a992460e0c08580230cda0e6448b86410b6208045a0804d01b22412102c2050096042c04080230b522bfc336810b043a008c0dd85ed0352094c1278bf90c8218ac19684430896131c0be82c710722124414849303122a9443545ed922e17062e08bf88b53042c102804b0102008c4798d05021619b447a81a911e606ec127815b03622d9422182b102f9081610281ef021616a45fc8bbb0c8200e42d88acb123516a647d8381021623cc197c0450d2d08161aa804b02160204011866d11fe24b40d4882503de0874423823917f22eec56e88410c8200dc17382810b62067402685ed023e1894185410b840a22940858a63069e04344a64205914a0cbc08585a9094e008c10286a5129d16a60d488c2865f22942d484a70046011418c8205129e15bc6758ad30cfa1a045f6862d081a0cbc4964205869e042c21c894901f20812452c8a5038e06a4303810a934b0a24551468d8d1a22ae333864518252296452810d021522964d288a51156008c33689aa914b042c0e188a5126126ae6218a10934b16a44f548c38376181a455ca63021522960dd8adb0022297a303c07d0626080412744578c022ad216ec2dd0c0e0b5a1cec56f19d5042e1ce8b370215094610181c904a109660e48a5e8217042c1a7839d08ae008c02785b70b661a0c3168a6f1252113419784cf075e15ac2b78259128d179e53788fa873b255c22b80230bce0e740e3810b07060d3c22b8023009e16dc2d886670c820e6c3418ceb0352129c0b1821d0b3e16442748b25031a11b433d85f1033a0c4c452439d8392042c1a78457069a008c02785b70b6616c4341862d0c820e74226832f16f60ebc4818385099e0e6c2b5856f085e29121cec92912622dec67584430ade05541ce892a8d4f34042db44578b5206ec085834f1292042c1a68457073a23fc1c28c63129d115e22b81548b53070c496439d887203e4189839d199a096416e8549077233d21cec5770afa2c6c28f83b9079e1a2c1d6800f06890d6e15d81b682ab11cc5b4410b8cda042c0aa88f4853b334c60941ff870627220fec4690d1905560d4810b053a06ec011804506322cdc48184a7070630dc1cc88fd0c8203e42d8862b06ba013419683f901b2110c47883151799042e14e810b037619b4011804506320e145fc86410b6218ac026832d0656034426283af06ba0fe4206892b087210945ed80d9120d042e14e810b070a06a40dd8023008a0c645fc86410b6218ac026832d0656034422184c5075e0c540be835d07f210340aa823b01b2056c53f8b4103620d941ad890e82ab0c4c1fc80d104a207bc56e80ff017e0324487815503fa07fc05a435b857610aa14ec10b0cda008c2d4804f088616c432089bf053a1a9c4d589a517420e742858355161e2b7c2cf824711850a764df8ab7075e008c353804f0b6219045d0839d15be10c42cf856b0626076c12c88ab0a16271212cc439142d055621c829c821729cc0e182590046011418c8b750626042c495843106b62fe465689310c8218fc5f685b1081a0132085c313038606ec011843901f205540a880ff17f22b7432081ef0b62093c02681a701b2042c4834b7584b229cc5ba81a90376008c02283190626093c0f7838517f22b7432080ff0b6218ac026832d0656034422184c5062a0d741fc80bf081a03244874b75835206ec21c831301f2093c0a88b4983de03fc56ec38517f2191c0344a7384b226fe0118afe86b707244df425984b20d6c0e188f4937f142c64b435b84b2008c4df850b06b629cc22686a7135526fe12c8023137e11341ad8a72937f26941aa8846934b34244d24259937e096428581bb03520c4c1278b4903fa07fc61b80b515ba23f25a4c1fd03fe1a4405a89c515bb10e456e49bf84b2) (ReplayFast.packedGroup 6 0xb0c018886119e6201c42281c30382206c18a82c5058e0a4400480c7109209bc4ed4849958202e41898a00908b28c419c83331067002c62a481b852204bc05c4807862a33cc4308031058a0b1c4228807109220bc0978833098e206a419c8610062037c4fc482f85860b14158881b098e20bc06580c706e22f5a417c04b1059206e2cd8862862b012c679886100620b0c16282b1058e0a4429e83f119ea103c05c8263062604bc1868ac11a1e069418a80c7103620ac403882d038224d2416cc7713c520ae51881c11439206e416883310561ffc417881b064e02f44ed4cf5852232e265bc313196d33ce1488cb9058a21841f782c719df103c4a74ced906e20d4639c59b106128560628a2090cb28544cb81bf12f9006e1b6801a90932144432832710912186430889f828e32da430c2c5058e109c25c82c5058e0ac4430842906ca2c22430c3711611202642f885d0b1e2182018c031196e0c34687426f99d2227a018c2c7058600c426d82b1047231ca018c26f052200c40a18316881f20242074ce9992e339405e880d901a166c40b4ce5907e166c41d4c97903a166c411489f902a20f405e8820831f20342cd881482b30d841b784e080630b1c16184db04de063c01881590a120b1416184b911860a441638cd304c6146429e8589129e202464b889f101906c650c8a13186e282a018c2b10c6e0b145b784b9160200c20c7c2c30322063c15881b099a7051c18b4ab985d62ae2667c70500352a86550819f851206240cf4ccd85122a22663c21f1349227e2cd8591113d33061bf84d8997f17b4043480981a2202464b419585ea0654687415982b205fa65dc36106da109265cc143017132de14880b8934b06244d24cb586be0d1a657c2f91a1d065e17a81971a1d32b61b78c99803206e2426c41508261ed2404c41508262132207cc97101a103c4044c97902e2144208885e85370a2455341af853606bc60f45f58c2e17d2624cc490c8132565548a54969b002c5a640c1870a0302583c203160d2fa61d98be898eb064410d4a69872229a204ec0db013902ae54c83050222045c58880ab019931ce25b81b48a37146428d846698d302a40894bed972a191c3184aed97da2bb259ec07916e919fe33f8c308d4f11343534b21870a011459045db967a176c67b4c67802a033a1d4c3a9074e0332544c189043e2a22355c02d03b22dc453880f7010d10160eb8c9884c30e2c35541ab835609820a9c40502a512be01f84ae8b4f036c2d340c38092030a04dc025013531961c08aff0d5921062dd863310812ed618d8cf2937f0d3c4df4b6980462da222cc45308b12d7601686b096770d4410c45ed80f60312104c385176900ee344803b041a142c10485ec85fb19042058c30846713f45548b10840f2d7423a8b3b008208cc17e820697270e2c5c9409d804e0272584c1cf1611315e15a81b698a333940bf4c4d89ee0c0c2c44a15837a070450a4c4b989628ca16ec269061a0bec16e4c4b838607044ff4981946626040df8978988707545614b2380f22c8a602cad1018910fe21f834697e303140414be78886136a5f1c1ed18112f860808b9497bb028c61a8c1a97a709745d7819e979310f467444b3896611025dec3e917c52ece10b8464970f01cc1808070970b072c5dc4b7d807e0e3c1a341df83be06a422e817c89430d5423a84a096eb03d45b743b5876a2d8a5b4c34f18851ac61bb86b096cb0d5c10c4b5780f203d453c46b188b60d4c19b45e58c8218fc2d885bb0d6101d61c88074825717940954075811201d25a4c4fb09412d1e1bb845b09b118a631481b896830e045904b39869e2ef2597c38117cd2c360438b0c964b0d3c2be4b1d81c631d40264aff8b7618fc62b4aed8c7e30c2060c08d01812b7e0d4845d19720b4c0be4add8aea147a2bcc37b167215e426d445988b22cba353c1c30d4e2eda569c42907aa10aa536c5470a3d25de56e88ea923303844c54153879e054a130c26108c205f2482ca6d08392376671863e8d4b2d5c4a845d3869e03521c3c357075e2ff2029cad100a5054e0478152865f0d3458e405391d6174c0298387069e0cbc06a8b571241174e2e98053166a239234bcb1b1765174e2e9838715fd174e0298b351231014e02985d311c21a5c48b45d38d4a174c02988dd069e29ac47648dd8a1a0d3c0148387170e237447446a58ba6014c1a786a514d625da352c50d069e00a435288dd86f62b242218cef06591a961a78c3712e5174e02985d30d2f01141c386968ba7014c1a780d51242143435281bb15a612dc65a829f1976241448e8b510ba62cfa352c34f00521a92029c053070e245c57f88e08d4b0e1c5d0439d86660ce41b28b4680a72b7c5a983870636014c35288df11da23a41ce81bb0402335446e82ab173206c41b284c100162bea55ec2ab173206c41b58aec873b0e1c5f8868307391a961c38abd0042129c0e18b250d4a2472592c38701be2b940284abd9242254433bc4331875014e4758387164a0ef4010804506ea0e1c18d84a70386014c0688677085e2af2592caff1241014e01081c300a616dc3418b0f96f6110c4074b0186ee0d5c5be4aff95962b962d8864115392b7e48c88e515bb2b2c2d88adb8c82181e21b8c308b83100c07985c0838f071c3034205803e0812569c1cd196d2afe39f816d0e91)))) (q (q (ReplayFast.packedGroup 6 0x223c45d88b3116a0a1c209852b0166172c2e686730cb62b1c27285890aa60a842b8481b9046206c299852f1181208e049888a903709f40c58bd302da024c449481788fe205c45b46e18662093417c85d105662204370847f10fd1b86159824d05f21744161887310de0cc444082c910da208c43a86e107ae206c41346e190da1b84439482787ae122424a887910fa21c419e8c330d1e0f32411c3e90dc3026443b433185f209342e883310b1517460a18a6086630acc161833104fe0a2c439433185960b24159824d05f20b0c4118149062e0a545df88270ba221c443986e10aca1a1c0b1816d10fa026426a851b10ee143c19884ee8ba3174404988a08ba3047405180931176148c05985d11835209e447886d112a221c445818b0a52153c343869902da00c4449888d09aa09ca411c2cb05920acc1618823104e166c44c4827904e166c44148278126166c45d482385920acc16188b31122024c43d48218126225a40ec0a30bc5206e0538878903300a456248178126225240ac2e503120a045c048098ade10c440448138962142427e481182ea29fa406c80114d1202e0118c2a8b930e142e448099852110206cc0d9122120165ef8b6a88832f7c615440197f633441dc8576878712dc0eb8c7082cb036407289e080230dd41ff840102ca0ccc1e1836906e22c6c23980110881200e1bd857f155a2fec214847306d212cc008c011068d20061ff836908b11a1662b80608cc30bd40dc465d8aea137a321c36f003218be15c81b68aeb15d42bd8af88c5b03bc5c5460f86fa0182273c18d09ce291a2f1c2eb054a041420bc5e30c3901be03e8a7d0212003c03743978c5e18b43318643072e105a252c3b30632106432e86610c1e18b42528b5b1689106e32f835d1762106a33eccb316a116e60e08b7b0cfa1a142dd85b914ca000461547fd896e0dfc1b947fb8ab22ae2354c46306ae2b020dac1b3036a05841568b5485c3070417089fa8d3b13041568b0885c306f4170845d13d10b8617081bd13d10b860dd8c9d096e012c10e8a7f0c6e30fc4e680fd0d3a05f417082b70d52012c10e808910251aa60258a85092a022440c88050b2e2052170c4db05c20a54108469d809606ec64e8c3f01fa18dc15684b714fe0bec4e6821d05760ac426d8089102e201428485890b262062335c0c5010d18e625b863706fe2dcc22e82c109c117fe5c381128a07140c2b28b54845307d433e86850d0618e42ff864504c208a42cc8c3084bf110c12f403b872200ea329c2f9162118f6293839f0cd5189e297825c8c3f029405945df8a7a0a4c13145d78706324a2e2c0fb16dd14762218b448a27129c1c5863c897f2e340038b9089770d5c423440f871e00fc60b84810695102e2058bb487a7062c5e943a583ea0e2c2eb434381a2168a150c4c30a1d09be02a8088841f1b540bcc5970da102b618280ad0b1614741e941778c4e001c1a9834306ca12ec19a8337074a0592018c2ef01462a5a017c29119720a4405c802f052200c45798a94806304bc430889f006200bc1488a9502f20f6416282b1058e09bc16382c305620b14189817719da103c1078cfd12d1083e207820f19fa275a107c1c1041e21ac41f882910a2208c17582a10512149c153cc8d0a9d083e25f8ce50b36148c2ac82a7041e209a25fc83d109e1564153852d0d5215c20bcc02f05222a540b18177025e046c44f803105860b1415882c702f1065e49a80e511c505e60bc8817102a200c3fe880b0ff61ffc2918289014e0bac2a78cc70d32200454b8197031620420bcc17919ca20f20bcc179192e20820bcc0bd05d6063c42b8559017a2ae430c869d02f2217442f88270512148c2a7417985d6063c42a859b10ad05ce190831d06c210a41e2401b82f205cc2a38b8318a6006c25cc56915f10ea628684668673302421d431585ea08dc18b421185ea08e418b420f8c321a740cac2890a9d064e17482a280630a4401880b883230ce448c896e813f273418a896901a625ca018c3f107d6050c018405f92ce036c4c54031858a0b1c2138cee805f017c1f58291005e0c4c05c402f80be12e40b182c3058a0ac4163829119ea00bc05c83e707b2046c0978031013e20fc4118857017a0bac0c7c0a7020a17842ef86530c2e0f242898ab8813f104c42c881d1062214c41d885d0a4a131c05e82eb014e156440482a5195e18640c3861f0c16113c144843d104e064c42d4031831e205a017c2c300be12e415882911036064404f82c50586017c25c8cf5106a1524430803105620b1c148802f01720f141f3812f0752083c0ca81c119d2275a107c2c5058e2054435882f10b90656416880c832333d4419409f858a0b0c02f84b919ea20d4430898310c2017c2a484b9075e0b0c16282b1052202c412d8af516120bd40cb8195041e08441b584bf0982343c4ae89990a3e06441d483a515b225a41a5801d011a264404f86ad0b76171241ac02b00b120ce1618835058e20dc02f83e718e520ae07089ca80bf0a4402f80b8862b03844b1405f99ea0b141638147081e33d418a886105860b14158899500b220cc02f433981ca037c4f7431599ea0a4418a814701710c5618a82c3058e33b416282c7081e0ce240dcb0915ea2b6425e82f50322083c10d480790ca280219cccf310c200c4403881b067232dc415481b8562) (ReplayFast.packedGroup 6 0x1d1c37b813d0d9d1bde1b78019112a22041b680170dee032409986ce8e8f0cc408d819106da005c16482b305961c1c06687850fe21bdc32c813302921c643fd87d48def1c1c1b68361063a017c42b842886630dbc00c86f70366064419882370d9d1bde1988191107d1a160b786868cc3006452f44f386c2003402d824100c10cc60c8833105920b0c15984f3062e0a5c44344f386de00643304331801a00640c8836f06c21a141b7831d003206dc15a82ab110506461b78361003200340c8868503aa06463a384f3063a0db400b819105920acc16580cd06621c2c384858f0e1a01ac450419189e61bdc44987471132226c3a681910e9e163c139875083230c8c18e832103211bde279889900260d9c42c808900e50646166857703221bda446c2b303712166279889906da005c45482c90566033404288a08e8f13cc1b78019053208443a3824303651d1e279829904220dbc00c8859062d13ce27981d5111913ce44688930e8e090c159836f0032122424a82c303720b2c23f850f09e6085c04186b889e7224c2878217010613cc365488d912622041b6831d002e0c4c44d86bb027a04cc37b80c901b223923a3c893111a2204189889b0e8e052435d489b863a0dbc00c800d11362c241588c5e8e8f0c343a687470b2a166c3a88a550e9d22a61b78c8a91030d840068880911b090c44982c30592143c4548149028e2232454c2b305960dbc00c8891114f13dc0dc48a38e161c242cd870291430c7419886b4913f0c7402f84390661226e62589809133090c1b78019047206ca44bc36f003206cc0db831509ee0adc14c889080bf059402f4895856e06da449c3210aea075c4498159055a2aca449c36f0032075c0db48919122224c3ed858f0fb1224e2ca859b0ff122463fa87f70b221f5a447c2b1036d1b3638a87030f06207437444f38da61afc366818b09e5223635f86b31117024c35a48878eee1bb4442c0930e0d220e19887069103018409e805c8b9b1bb404b87ba89e709ec29785cc84cb20ec18184f70b19068e191831f09e6292a0cec1a304ca067243fcabf02d205ac3b9487b8f1a21ec247883a90fb21ec41d848f0f5521ee2458489108d21e643b87f90b321f6243bc59f0b261f6a43ac59f0b421fd21adc85d0fea16843ec42d185a20d6a439c3e30f7521c63fb85930fe921be2ce859318161fda436c79d0f36163c605879e90d70dbc00c8865856e218e16581b690c31cd414a879890bf04fc368485d8b3a167c3eb485b8dde1674371485985e606e242bc1490d9d21562ae8af88c4f09e4313450786de0d9c11882950422141a429c231027a0b7a428c7ad0f5e163c3d8475582421d52427c8490e71212e248817a8fd31fa43f545cb97f2172c31f48498e4e167439b47e98fd216743cb48478f1a1eb42ce87ae908b1fcc3f785970f3120fe12086ce907b0db41b083eb07e2108a41dc7f10fde16743cc483781021b3a41ac31d127d20c641887d490671b4c09f87d890631fc42cd87ee905f1fcc2c987f0905b01145a04829852a066a413c019001a004c00b8c6e889f0db4227422f80260d9c117824500e5208e16081b68cbb18bc0bd421384261e3a27ac36f09e919661b0800d00ba0b2402d465386c2003462c45fb812e1baa2f5c1bd174109c61b7836103c61972136c26d04e1172e2dd8b1e8b130dd41de8c148a6b12dc15581d718ce06da27ac019036d109e0758426889f005c06482bd019d109e084840487c30aac0eb8bd880df080403743a583820e940fa80010bf508c614a8249153504863b2859d0ec502e605182e7152d00be05c802f110a0b24161812081730f8405c419b85ea08c418b40b9853202e4456802f110a22a414388d10912084423f88cd1162233c0b58a89033610f42f588d30c7614ac263844e831f14bc0b4818f04b9066e16682c70243048444d418f975e066a090c093117902e60178885109604cc451813d1136046c04988bd056222fc17580bd031e025446483d7118d00be27a83f1119602e445e82c5005e226c05488a302420fac46382c70822109c4fb40b987d60a6405c827b1152212c1238271183d02e605c88cd0912234205cc8c7017222a41f0c49511a102e60b6853505320f8405c88c90152228c612825d0b56196227ac14310950c4602a80848337087c0cd40b3867a251a035c6530079015e1338657079900f62e5824d00ea0b0c15982c9059601ac059858900ae0c4404182f9007a13d45bc405783da015c287481b81b225a23fdc0bd08261fec30e85dd01cf036407345e3851631aa277c0bd0bc500f601e807680af015c27745898292093417c85d11036162428c855302e6046c41182a10e261b9c40ec0bd1039208e36b86fb1043025c380481b86c20d9c57442a18132025436f407583aa09340598085054213dc03a40b396f204cc17c824d062e09b416482b30166162a198c0d9066225ba40bc6ef0dc3024c384465b8a6617360b68bd28663034c4b340b389ee1594198406b85f209340598133062e09ac2e684f700d6086a2e6c0b302660be4126831704da0b24159858b0aca2de4198c113019a005457040b385920acc16183310dc202cc41088b88b97093427b82a183ae143a059c6e105960b2415982c3102e02cc05188a10126221a059c299092a12241268a9b0292046c17c881b114e)) (q (ReplayFast.packedGroup 6 0x16743df87e3087a149c228422f8fc21fd4295883e840b08bc0ba82db040a0214090817b112a058c3218019001a314423e883d0ede1bb43bb87350fce0a0c29783d2845f021416d876f092205d416d8205010a04840bd88950b3e058c32184090eee1f543ef85330c4e107c1ee86050f761f1c325839f076d05ee00c800d1096060a042c08502430b6c1b780190c5d02160ba864305b606444498323063a0c84090844302f6081441d835b1466107c2a5823f0fea1de443884c715221d340428857063a0c7c07c80f301f62adc117884902da281c4f389d312f2294c4d1422f86de0064117423f82f60484221820505b6190c0ba835b083e152c0c88323064216742cb87f9152220cc16c422f847e08bc0dc451b8faa16843f74447888e1f6c2cb87d6888f16842cc87f682f708140bd425d8fe616643ea417b824205d40bd877b04f214cc443873902da1fc423f87eb087a1144338819d8b5609720bdc12102ea190c16d859f02f6111c28d819d0ee1146e449831d1466048426381750c860b6c0ce873f010a1afa0cec31d02da189c07c860313ce17bc184819c888f14ac2cf84090eee1f541ee816d083e1f1c31387bb073e1a54302417b82ea167c32182db02f61ddc3ea841f0f760af604b83f10dd905ee090852b02ea167c321840905b6224c18e8a330ada1254392872f083e0f74395872d073e0edc324864d0b5a16ac2238626824305d432182db0322224c2bb812102f621643f187730b3e1f3420f83f1057317ec3db417b9076213c24687e30b3a1f82090c1750c86102416d889302421f8c3b9859d0b3e14bc3ef87e10f9a107c1ee87b70f8a0e7c36583b7010a193443f85ab0c4d04860ba82810c860b6c0c8889306da0d84191831d08ce146c42c85451076108c0bd87f510e21de46268121031e1d343688085827e02120bdc89302ea216416d859d0ef620cc54f874e82eb06444498323063a05d40bd844308ce216429f854710f61e6c3ce883b0ed2163c2cd8a33091a11ec5e1879f0e4e1e5c34c8a9f03161fec339867f08dd05ee0c8879502f61e74102c5770c8505ee449831d0cba28cc0ba864305b606442638741040a1e6c2c7879f057205ec39342b98c860b6c449836f003208fc07c82bd010a06e442b822f860613dc63a42058322224c32e81750c860b6c0bd84950e4d05ee18e8a33063e2084503831d1466131c3a0836f003203e407980fb057a20844f38ab713a625e41028a530b6e268c2fe822f0c5227fa0bac65d05b605d40c8879511260c7451982b90ed214cc0bd876f0f350ae616982cf0f3a131c3a0417b8f2a058c00c800d0ed2060462384830c061e5c337883e82eb058c16d819102f60b5416781750f3a1da4393852f04f60974300869b0cba1dbc0ca879a82f70b6c0c8836f0eea05ec15c8b0882f71e741b78019001a05ec248879b1076163c3cf887510211dd61b782c11611190e16d864306de06443ba88230f392086263816d0e820b3c3b447fb869a0644449831d06420c7c234833d093e1e4428d8aae8eeb224c18e8a330ade20d23b7c019001a122424a8c508cbb06443cc462f859e18ba321c2db1042190c167876f039e19723b7c643063a224c2ce856b032220ec3b78a8f048a1b423b7c893063a167442e830910be27ca32ec31d11261fec3b7859f10b219743ea87df0eee0f743e3816d0eea1cd23fdca0d0ade28223bac3ed090e1eac19e87e68edf0c7418f8a2b0ade289a32ec89310b2167c18e831f146615bc5138a09092a197423f84930ede05b439787330e520cf41ee872c8edf1dc43ba876b067a0f743b7465d863e0c7451387cd08fe124c3ee87a7067a0f743e24643912619744568643092a21643a587df098e1fea321c89310b20c74519856f141222c432184c710fe1cc2458c31d1412224c42c87210bbe21fa32ec36f0032003432e836f0032003445684910c5e060a456c59d0ad606441b78019107622b4438482186de208416d882385aa0064411482190420b6c3fa85970ff2064441d836f003220cc456c87503652286191831d02d205ac3bd87e30a8e119a43ac36f003231342b381b690af004c1b3807100e613dc605408586de00640424833832220ec449836f003220cc369808580aa0914042850f057a2c52419c8751065208616d882110ae0b3c44a88870ef6224c42c87e30e7205b418e8a0a913714ec1e2485986460c7442c48959106006400682cf110e060242bc8210032003442b888302fe221e24a87f0910712243f8485785b6224c191831d0c86215c42cc53908cd215e41087e30e9e0dbc00c877b0a6629240b786030cde1fc40d981a30fd620fe21e845090430b6c449836f003214dc2c0856305aa06da3fdc31d14651d1e191831d08ce124465442db8322224c37e87470ff61c2416d859f0b321c2c386853717890b6e16d86fb0ff61c2429e8af90d3a177a16dc7030ff61c243a3831d064220fc36b82db0e1614dc1e2882085b7096c3fd870903221bf419183210ad6164c38682db152214ec410483f8ff60fc438447fb8e8e064437e88930b3a16842cb870b0e061c345e285410a861c0437d80970dae10ec38181450d691d1e0c886fd0e8e15de19183210aed1d1e1b6836108521c2c215859d07ca1c2237bc7ef0fe6163c3f843318b2a1fba0b9c36d0a7605ca0c8c3310322) (q (ReplayFast.packedGroup 6 0x48c0fb83ed034604b41ee84f7189a302c2a9856707e212540c2813b05ce07e439587b90dce015c3d941f9864e1cc43ee86eb0f8a015e140818b014a0cf402b41858e521e843d386e50f461e043d48281031614b4052839f05c606120fbc12300be04940fb4123860e0c8c19084910a7211f41f88489105e1eec39a86ed0fce0f74548828103161f1c3c2839f014a0b8c133865707960cf443e40b9810a02a402f80b902460f940fc81fb105e0fb4244812c83f7017c1b7836707ba302c1db855307e20fb40fd847d091214020fdc4e503f61eac39487a10f4e1e8c278852d073e08165e487a883f70814193875d0e621bac0fd87c4840b1d6439586e70f6607ee11180a5102907e61f68495040a1eaa096c7b10fca0c9c3e041238b3e0c7c43c854b0eb602b43e184950a961cbc1408189044611fc24484930f9e1f343d2833d08da19ec2f881a081730214054859f0172152c3ad8715092a1cbc111854b09261e9414883eb0dd2028c40a40b9810a02a405c8495010a02a41f280b9025a12241f6805f08fe048c3db875d0e2e1e9c39887dd07ba088414081890f8a029c1cf833d079619542f781a0824714ac2638123064e07e2091c7290eae048c3d441f98eb21cac3dc812384420a040c4816b087a2eb205cc0a90ec21c641f282e50f7607e43ef84910e6a0fc4140818904461bb409180b90c4107e602f832703ef0fb43d5412d810a02a402f8019001a004c00b83ed025a1bfc2448ccf064e0f94380412d810a02a41f6801306ce01dc09681f90e8607dc36241f987ca017c0fc86c7064e122436541f980be021c122848907ca1d24193874482771c5c1938712825b04fc35e813f0d6e0214054813b027e046c35980a3092a1ae40c482230b9d045e3d484830e5102a62ce830700260d9c384883b06b60b6405481170f0e159c6268077025a1d3442f86d103ef0914188412d86de006463d411781520c1c2ce836f00320a7c2ac811710b604b413c877903270b3c0db412d825a0b64276812d06b604ec38d82e7060e20ec191831f0eaa1b4411f874d0442064c30c861b0c2e17e4311830b03ee061c0c684790fd107de305810303ed04b61ad813b0e360b9c16c83071076139427884f70fd21d540c686d1047e1d3411081930bea07e208bc559060e167416c80a90e360b9c41d82830246028c08b860b020f041c27884f70fd206343aa4107830e20ec191831f08f21fa40c6818b0eaa213c18182350436018c08384170545045e2ce80a90e360b9c30c8a8a81530b641ad83071076167418f8305025a21bc54c80ad177e139427b87870f921fa43aa88af0ab20634299830710760d6c16c8305177e1fa40c68131015202ec08b82a500c6186c60f85f9109e088c0fd45338dde0a0c052860b0c322a32098c305026231a21dbc3050b150a4602f854b0f6a122419387cc840b017c2488495024b1f7c19387ba810b03441b7836106ce0814092856d010a14f42a28af915fa0364148884d11d10a461b080d10a8a0dbc1b3853d15f22bf406c831d063e0fc41f68291012a2a0c3d04291863a0c7c54186e4824b03442ce830700be0d6c16c822f01b2049415787bd012a216c14885470fc20c9c1f7884685230a441ad80d106c2098c575809f028a1b42157c31d06420a862a483c4824b03441ad82d9045e0c1c41d805f06da0d84191831d001a0c8418f842b0a922a443c3843907ce0f8c3778847024a273c4b880bd00b61c6c60581110a1217b2102c0d10b3e0814042819107e21dc404c87b4840b1674183835b0ef2024c04c885b07ce1ef20c8c2a10eda024c37341758f7602643bb408587ca05ca02fc191010a0edc10282af00be0b4429983e502e914ce02f8533010a0abc2c9877b0b56024c37845ab876e081402f819107e20b42299c085076e0abc0c887690126026437183eb0f1d0b4643c879f0f3a16443c9425d84ba1e62157c36f00320b4415782050b560edc417847f09260c7418f87f90f5e1fac2cc87d907ba24f43e542af840a16ac1b7836d076e14f457c856910ee0abc29945ab876e14f457c8205010a03440c8836f06c20d9c3cf879d0b221e4c57e8532840b08141db856f8a6e2152102c08501a20edc102856d86da0d8421483e50855152e3f8859f0fa9151657585de8a670edc04280d106c2177c575889e88a3150c42a4447888e2c4a1dbc08501a206441b7801900be20ec1db879b0f3a163c2cd879f0f2608bc2288567189a06cc0ea889e88a302140688191076e017c3ce879b0b361e4c2c7879f045e224c18e883b146615bc2b6836f0032114438888a710d911463bf80d106da0d8418e80bd1572276c30e842b0bba039c08e83d387ce1b8a1dbc08501a20d840068c59010a034402f835b05b208bc44f42db86de0064453422f86da005c11742d990e216742cb87f884df0514361405f8aee017a102c08501a20db400b8205045f2a64066405f810a03441b0831d001a017c04280d106da005c5e64205863a03441b0800d00bf316402f41758f8202643be4121812a1bba042c19105b6190c0ba8085040a04842bb81630032003441d835b083e08bc4278181050211ec3f4818b04de1674343877a84df1de43de87f50a5a2f4a11fc24504dd08be41d848d09061fa411786710c7616ac34d823f0ef2189c3fa423f8b3a2f0c3bd422f845e) (ReplayFast.packedGroup 6 0x1e3205cc0b90f1d04be02b805b015e03e4097413589121e5402f83eb0f1e0c9c1f9878c825f1e64244879500be04d43c7832709261e32073c057015e039c057805700b60f9413786fd0f1e041e04a86e2815f016c083830d0282005c1f2800d028e052409b82990032004c1ee80af04ea045416185df034a138c3674115822a1b7c37d80950ed904560c88701012e1b5a083c115025e0b2402d817305661224083801b06de00640dc81d70926017c139812c825f016c0838881025d04d618e8321113504be244815900360dbc1b68361003206dc15882b503f205ec214870d0fb61d443be87e5082605bc403411586de006408a81b7056a0dbc00c888f00361fcc54c82de822b016c16482c302e605d43834107803622643f9830f0b1a0dbc330822d1932006c44c8a990fe5016e08a8107026a016c2cd801b025e209a09ac24d029220c2083c11500ae20ec083850b10d9041e02b805b0b361e4c083801b00ae2a643cf41158036015c08a879f1532016c2cd8057022a1e4c09c81350d8504e602b811500b6166c3c981078236028c073c13f0d85028e00b836d019e015c388877f0ab2166c3c986fd157202f430c861d0bba039c20a878f07a60bac00d80570f3e20ec0518107180d045602d859b0236006c00c800d0026005c08a80d1025e22444188c6f05f204cc2e881f90f061564366412f8b36045408d81370292051c36786b70daa1acc09781f90d8104be051855909dd045608a814102921ad208ac019001a004c00b8703027a31ba02dc05706de00643cd805b0586223a02dc0570f361de40fd805b022a1bba02dc8310fae015c3cd801b0fee0db41b0800d002e050c09781390e360324384842900b6104c0fc8787017a206a0fcc36f0032159c1598123989a06ca08ac6d1027a1b8200dc0570b06048c44886f70036163c3cd811503f207ee0a486d083f3163c09481f905e61de418b82b5052e205a0fcc58f0ef215541b7836d0032005c3c382ed025213d41648709019a07e439b8295042206e20fcc27b03f61d8c0c481f9062e0bdc38d8ab9017a18644e7860b023a026405386ef0f7a0f643e441fb842207e614b80930ddd045609180570036163c3cd85830dee22441b78019051a045410882b1037104a612686d0822b163c08d8137028e050438d86ef0e12028c08a82b10f0d04562aa84ee8037048c2c1889100ae1e7409487bf00360fbc3788115028207de04a870a822b015c3ce8115058a048c2c1889102520db41b081a1885610ea00dc1290f7e015c3ce8115051a048c2c186f71122017c191831d0026005c42883270fc6151c0b482c50342334c1d482b10035068638587bf012a1bc2094c12300ae1e742c186f70252093436941298b06048c02b879d022a15240b48891051a04a418b416986de0db417984b882530524369411582461fd402b879d0b061bdc448877b04fe045414a824909061fac24687e318d61a6433984e70eca0bd40cd8cd302821bc4049870a822b1ce4091877b02521ce43f1816d0fea14a413f811518d504a609487bf02461fd43bd852904fe160c37b889108f6122c3f5885103160f9c1ea854f0de21f2c34c80a5067a19cc54b858508dd04a63bd81690fd6068409487388343048c2c186f700be123424b87e3064e21420b4c1230b061bdc02f847b02d106560a4831682d31f8c19384810f5d04a609187f50a52065435085ef04fe2f2c0b4874f00ae1e7404c82c90e15048e2c18123030e04a40d083e50f760af43bb41a18fe216443ea41298926122409487e300be0c7c3d783270f7e11fc1eb87eb03ee1f2a094c4890246160c2c881290f9a061c1f884890ee60f9415c41298926164418f8129033a06843da83d70f8611fc3e781f7867a25220d0c1230b06061c1f2876d034205b40fb41a187ca0f743d98489034207de24a872a83430064006831f03320604494833d08fe1ee20cec7a507ca1e82094c5910246160c02f83270f4a11fc24a87a90e52061c3b5812907ba1e8a094c16d04f614ac2aa839f033a04a20c3c36f06da14f40c2caf9056215a2094c43d0a2d048e2c1805700be0b441f287990f1e12241f6879501730c9c3c6405780be0c1c02b85830b260b4416c882f07da0f9424480a98f5e1efc19387e280af015c3fc80a9060e1fd414280b90fc614940918ce70251048e02b87f901520d6c18387f5050a02e43f18185108e0f6c3e5852518161c7417380a70c1220ec0918497109d06163fa805f064e1efc63586990d4619cc543812918161c7417f8789030a0f543e54185814e30d4191831f030e11e43f4833d079904a641d84e509ee13c43aa87e9031a291a05cc0b9060e02a402b82650ff102e618380a900ae1fe43fa80b9109e048c3aa8223050a068414285e90be21854351854f06460c84288852114a22a443c441239076062c0c487e903461d5205cc48d107502a602b888300ae017c3f180a90172152a054c0570fc6017c05487d901730fb43d7832707ca1efa054c0570ff211fc3f587e300be0c8c190849509261ce43d783270f7e0fac29d86f1152204a43c4818b05c60fac378828307ae1f2c0528a5d0c3d021629d812280af0c8c18f859f010a02a405c80570e0621e42a584fb189a12243e785190f9a125439782810316196c3b8812385261dbc131405781720214054805f07ca))))) (q (q (q (ReplayFast.packedGroup 6 0x63c546877705621e12050c08500b6006c3f980570a46024c10e80a106de00640cd891a81430c8c18f8861154a06240c5876109f61f9a049c08500361fcc17c805b00ae0c5c14b828d10c21bb43bb8a9f0e960b244424031805e021402d801b00be00c414a82490462120c0cd83170fee1fb43b382f705e605a4291818d0e3e1e2c246812d0a921df413f8bdd01cd00c6017808500b602bc05c847b01421cdc39980ad0a460be418e8321153609b405d8277052e0a3439186d90e4a06342a7869900621c3c04b83b701261cac08985190dea03cc1e240a188f6041c14b82111536087412686d10a460284552410788f6041c377828702520dbc00c8a9b01760a343b18779031e22343a64107801a148c144812f0312041c54d828d02622a9410f813500d60ce404441358d7e1aec164888a82630a3436f818f0db601d4359412f8a4604bc10e82390ebe062c552412f95360a3405d87530dba2a7c39e82c901261be205dca9b04d60dbc00c8c4d09ee159c64f81b700ea215a05cc0af005e021402d801b0fee1cec05c877d01761d9c10882970de62a7c3a882c9024f024c38640bb803602bc01787f70a46016c02f873b03122a9410e821f0daa1d4404484d5197d02e6042836f06da0ac42a384b8815f00bc042805b0036017c05787f7025a1f9439d8523017208443b3818901761df42a48169062e041e10e8aa4817705b405d80e787ce1bca05dcaa10bc502e63f287f70e760a5c14686f30efa178c0b686a1093e17bc0d1819f0ecd02be05c808500b600bc02f80af00d602240ac8cbe815f02bc14686d10d721b2c50b86be8173226404240af84222a6c121824d0da21ae436586bb0d7a148c0b58cc6805f021402d801b00be0a6401783e5015e12241f6812d1536093405140af805e0fb405740b390fe1cc4392816f0e4102be01783e5010a006c05781870f821df41f880970de502be01783e5010a0a6402d805f153609c405c80af09e6196402a82c5062a05ec42c80b2815f016c042802f05322a6c02f827101720f9405d80e7045a028c017808500b614e43a382c5045e02bc35a40e784e2094c0ed8859014502ee02d808505322a6c01783e500be0db41b0801306ce0c54040824100ee302c641843b08fa10ac16280b38176039c19387430eae1ca4059876a81cf1d74398874901661dca05dc72b0eb21d14059876c81730f9402f8491048e028e36586c5064e1b1a017c0850532016c00d802f0fe62a6c05182470d9d028e04280b90a760fac051805b0532006c01787f3153609c4191831f01761ddc0b982c90e961d1c24e84fb0dda1cd43b0827d031d02ee19083230a762a441b78019058606da05cc02f01461eac02d80850532006c3f98a9b04e20db41b08423017221640ed817b0a720db41918321002e2a4416280cd09e6027c38340b9824a017a051c3f3010a0fa40178019001a028c3bb82c30932123c0bf85de81471734017c08500b6006c05180b9017600bc1f983e90de6025c3e040bb85322a6c12684930d8902e604282990172124c05d40a3810a0a641a680a3017202ee24480850036017c1b7836d025a1df429d81848173021402d821106de006448d8a9a81470d34042829900b60844244801b00be028c1d78327025a1d7454d823104861cc4059874881470d34042829900b60844244801b00be028c1f5812d0eb22a6c11882430e561d14059c27b031d028e042829900b6084400d849501461bcc36e86d9153609ec0c782430db5028e13e80850532016c10884890036125423f80b301461f943ae8a9b031e090c3a440b38e762a6c056c24d0d71028e13e865b014306240c5875e810b015c042876901421e64244847f026a1e543cb86e304fa1254393818b0cb5028602b80850ed21e6c2cd879301461e441ef83d50141028e02b801b0f3e02143b4852f10761e6c13f859b0f262a643bf8559015a028c436813109ee02ec3aa82e9054e0a92051c0ad00ae1e6c04287690a5e20ec13f859b0f26028c423805f0e220f9c3c783270f2a11ec3f4833d0c9e2ac2056c05700b602143b4879b0b361e4c05186e316ce1e3c21d8769083e024c37e40a387de0f8c050c6e3012e1e3a042c05706420c8c00d879f01662a443bf805b010a1e6c291859b0f2602b457c8553045e20ec02f80a30e2221b418281310222139427b84f102261b8c03187550fd2028414582e9031a184c21d85f70d5e102410e857109860312051c3210646006c02b879f01662a4402d80850f36148c2cd8793015a1bf41b6836101fe028c08e86e307ce0682059c057010a1e6c291859b0f2602b437e805f0a92151c3c78795064e211c1f78106815b015c00d879f01661e3c056884707b61e4405c8519076e1c4405380570f3620ec24b829b109d02e63cd884707b61e4441d8af90aa621ec24b84810f2a213c3f4843d051218f463040ad80ae02cc056878e81670c74190841f054102b602b801b0f3e017c1b7832300320c8419387950a8e2a440c9408580ae02b43cc805f0912124c04280b90f2902b602b8799092602b43c640af86da0d841f2842b0a8a027a056c0570dfa016c02f836d06c2122409a87950dc60c9c3c783e50f2610a420981271239016e00d805706da0d8418f805b015e1e7c07387930f3211fc3cb8135025e1bf40a78429082602b43c884930166) (ReplayFast.packedGroup 6 0x49417c8247032904be03581131061049602b82950945048e1a7894a822f0c8c19081308227025c03580cd01ce049204bc139012d02f627d81b2815b00bc018814905f2090416482b30ba209b4385822f0f121bc405681130e39025e01787f100d700c404b82f9049a1744017811702721bc43fa806b0ef60a3415880bd15361e242a9811b026604f438e881d0e1501ae018813900d60dbc00c811f0ace048a08fc25b006201ac017874f10a62a7c39c4117812e00bc018824d05f2174403581170e9e1bc43fa87e30516178c292869b0c02047c0d6877a823f00c4035836f0032223a08bc031012e01ac04cc36f00322a140d94097819a00c408b8057150a2154073813914ae14842a1813b0146084c14282e7012e1db43db875901321c0408f812f0e8a091426b850f09ca13c43dc818d19ce291a097c22108ae292204cc2d50d0a1d1204bc0cd0a8600c419381410d0e025c0b18147028a026409782d50166092c0d7412f8e020c9c3824117822e04e402b4117822e03343ca8327025e1e3a08bc0cd022e04d41ad81398a7e215209ac7cd064e1ed4097c0e700ad045e1ad85a110aa150429f80a2819b045c066812f026a15bc02b4135819a045c3c687a50b421eb2097c78d0f4a16643d84117819a00c408b8073025e0be42e888550a8214dc1fb412f822e03343d2832306421ec42ca87ad0a6e147c2b1836f0032218a093c061011101ce0398030817308dc05c4073846e01cc01840cd819a1eaa08bc02f0f5d033608b8729024e1eb4144802f0f5e03343d385250a9e1a842f7812f026a135c287849f09e21ec42cb82cb0f1904d63d687290f4e1d0c66687570346127a097c031047609143ab8a890e85049e3948031085e0c8c19083f109120f740ce802f0dca1e9c3d185310f5e0a1c052839f0a6e215428f87b10aa6158c3c082ed024e1e34097823b0eae06242d28a50825f00bc3d78575005e1ebc19183210a6e147c2a984890f4e143c272847f0409049e0188361001a09340a48089059a0b2c0304117822e12543d64117890600c4125802f0f5e03343d381170f1a052428385750a1d045e292802f0f5e066408b803104960a142cb854f0f621a6434d8a8510aa19cc30087570a8606343b58a47149213943a184d70a1d033601883610a7e04a442a87b10b2e1e341268149059a2bac04440a3825e1ef2018c6cf024e033405186c70062150442a820f026903361f280cc825f1eb419387e081470ebc02f8139024e05641f8812f0145056609c812702b20f740b4812f075e04d402f86cb025a0c9c2cb87ac82d300c4190831f0aba2aba097c13502f200c429f812e82b304e41d786cf024e03341fa41478dca0c9c3754139826a049c1f683ef02720a0c14286ee827300c409c81470a7e1b2a0a3c1350d9e051c2cb848b0fc1051e367803110aa122c3f241418a7e150c3b941398a6204d401881390132025c36b86ef05aa153c36d869b0c02292209cc03102721de4377809505a61c2209cc1350b2e04e401886df08a21bca09cc031012a1ad416986be8263150c28f412986460c742698466824f049c09886c302521b2209bc51b0f3104c6018853702621b2209ac1270d8504c609386c300621664097c8550da904a62d086d0824f21ac018411d863a0c841e2410786621f52073c54110a9033602f848907da028a05ec323064229b205dc28b05061e6a02bc057005e1e7200dc02f00361fe2057c163114102ae25b83e08143074431c409385322a6a042c377175100be2b5802e80eb142c103405d87fe329a02dc31b19e100c6369802f80ba00bc01888311122021402d836f003201d444b82ff036d01d601780310032003400980170da2166c637405d810a00bc01888911062016c1b68361002e0b2403a88a30852196415980cd013d00c601883ef010a006c02e86f301260ac415a81270ef9024e00d805b010a024c02e86f309ea03fc16482b3089e1c34056878a80bb024c07f805d010a016c05082c900ea0acc22786b30d8202b435a40a180b6021402e802f0062028405d88a8814308c410e8243049a08e436886b90d7a1aec2458523134a05ac365409380ba00bc042805b01260284118822f058a02ac121824d0da21ae435d8a9f0d7d02ae11780bb056a32b2050c03100ba00bc042805b00361fdc38f80a105ee0c5c14a828d0e761df4245868702da1f92049c05d010a016c00d80930e3e0bdc050826d0225028612686d481270174042805b012607e405d8cac8127093435b850b18150176018808500b6006c00987f307b601743e38093043a02843bb82b1058a1e14383822f07de1bb414580a5015a1c6460584e50156018c344820d048e1d8439a8189173502b608e80bd139d028601880a107de1bb2050c031012e21ca039c36f003202e202ec02f0fdd00c6017808500b6006c191831f00621fcc17c80a100ba0c5c14a807316921d8a039c02f010a006c3f982f900b60c5c1468779052e1bbc02b886104ee063c3a582c90dc1017601780310142021402d8361001a004c1b380ad0e6e0a54123819b047a01cc02e8836815b00bc01880a100361fcc042836f0032066405680af017309040d940af805e1b42056c323063e2d22050c085003600bc01887f306460c7c291809301421cd4144854f0d3218540568b490ec102b636782410e96)) (q (ReplayFast.packedGroup 6 0x30144e3413782760312036c13f00da2b4409b406d8b8a021c0ec84b706fa15fc07d85c516ee27ac02e806d024504fe48f8437069e18c4097c6410c5604ba09bcb8911f104be2bf81ed17c603ec00e883880af04bc02b88ea812b2cbc4dd4057923e04dc4a7805700c604fc04a81458c5a03bc0438a78812b00e40608433012a24546328c310c7e16ec52c81ef1212072c0a0c02d06f20d5c57d8bfd098206d204ac02d06f2018c0ea8a71012a021a09fc91f0072030406bcaf11215015e48f894f026e0e0418d895501ae015c66a8141027e051447b862d11e105160298af1121104fe48f8433027e30c20a0c38106363354578890680af05040a2805711fd051649d814395a2240a0a0c21d028200f6043803c82830e0448f8433073619040a0805786f20e4425e821700ae04820a0c65f08662bc448a838719ad035e48f84330702306432f8af11216035c1fd8a3e827f190455d81bf173a2dea09bc91f165e04da09ec9010277014c4ac4137826e284a09cca4300a6270a09bccb10c8218ac6448950826b079403d413386fe12dc533413188e212ca097c12f11d62e7c4a0412f923e2cbc4a7412d80922d0a094c2ad036d049e2188caa801b00343fe4125801a29a2091c00d08b104860068ae6823f00342af411d801a0dca08bc4a7008a00840e18bb715aa16bc2d882fd1769045600f84a7008a0e042208c2b15aa102c2d741138afe044c0dd8b6882271344083c641196103f60f48c2681cf0d3c10440cf91ba304a066cbe5196102f61a78381063632c4651864102ce001205dc1f5177502e63568647196102ce1a78ce0815f0d3c64340ad804a169a054c381069e19f2052c8410c7d028e1c0834f0052328a02fc00d09620dfc53485090722017c40084711982026664a8812812f07845a68c08812b2bec1568b0680f701ec01d40938102209203bcb7303ca2b7a039cca3158a14c45b1406b96322c3202fc00d09620e441bd880d16c1015e1bc802d06ae2bec526856516fd01561708c02807b07545384031943e03144d8402f9746181a00dc03f17820e3c0f781fd0695006606c808d0135004e25382290995003602f800d0026015a00bc3810c6218d41a04013805e004c00680170fea0fa40664017802615340358019092e005c24582af001a1ce43f18a170ef5005e00983bf0a9a00341b6801706c210a4162877b00320c8c19088911522047a00cc54d007a005e00983e507c601aa009c307001a00c400982f9002e0064039801b015a0654017874f051a21843fa8a9f0ef500f6006883080370064006801710610066009800d00620dbc00c80b9005e1efc17c80310126174409e81f70de1005e009800d00620db401e824d005e005c24484930151005e017800d06de0d8403587f5092e122c270850f09ee1ce43df87650e9e02bc2938cc68027006c006c0cd0026005c03b82cd012a015400b8013019a0db41b0800d020e097429b82cb15f20fa40308425012e1c1a04ac0cd0926015400b801300620d8400684470596093409340558ca6015400b8cbb002e004c066803106de0d84191836707d20254083824d162e2fc204ac0170026111a02ac01700260334018805502860fcc2234055802e004c066834d06de0c7400c800d06ce02540a78055020e1264242848f09fa0b1c0c081b1059602ca02ac0cd002e004c02a8095029e0d342b580310032003424b848b049a2fc426b817f058e04740598122812b00c4099807784ba124c22340558062005c0098537020e111c126857b17e1005e066801300aa01dc04c83ef07c60b1c1f68125002e02542cb8120812b0254379409980aa03341f783e3058e1b8c3c783ed01760f6c3c880a5058e2a9c3cd4077884200c409f843a80ab00c405180cd07de0f8c08a40178f821ef42cb878e802703341a6803106c20064006801306ce0c7c2ae811700aa02642178a57002e05241668061045e04e40448183048e08dc05980770afa25ec4ad896512da04045f640178aba015408b801715320b5a00bc09914ae0db400b82c1019e02f4018813f084203f205ec09900aa00c41b0800d00c2028e09f81128133033405184990062026402a8575017a091c09b40bd80620d8400680c517e2021c07a8060814715bc02a855d022e15d465480a301320dbc1918019063e02f424d40a386460c741124099813201562ba803100aa091428782bf05b501562ba855d019a015429b858105aa0fa41f68cba80ab15d405180c50aba00c4041805514ee033401885750cd6157408b81370e0e0f8c0a281908147157408b80cd0062090409b80e707de0b540514123863e06440918a0f183a25f2091c3b316a210c41cb40cd819a0c7c66e4113884210ea051c1910e0d025e1b7836106ce2bf404f406b80d600c40098367014621140838149012e091c4148295032a0bdc03b8086812f01ac0518097108a006c29f8323063a006400682cb058e15d454940a3812e01ac00d853f019a0dbc1b0831d06ce0c7c2698129091a044c55580a3025a2bf45758125025e027c091810b150504be5f88030825b0b541698ca8824b1c3438485970df9028e16582c71951025e04b80a30a820c7419083c5022715dc0514107820e1fca051c06b0035025e035801b019a01ac09680a306de00642cb8865042501ae097809700d6044c251803100ae) (q (ReplayFast.packedGroup 6 0x9403c804b067603dc02b402580ae00945938078804b00941a78941069a141403c402580f20094078804b0676009c5b980cb00f20094013806b0191009e02f8065011a028403c80b300d6017c0328025004e247c074805b136901ae060802500d6247c04a802680d7019402f8079004a03c4201837d070203a44d68439084a0ebc5fa405f80f20094078837d15d6017c012804b067601ac02b8079067603a4061406b811a0094025833b00d6032e0748056811b01e401280f106fa2bac19d804b00f20234591805680bf01e401280f106fa2bac03c8025019603a402f40cb818201ac03c837d004a100c078804b0676015c21c842508520ee403c8573004a100c1be84b1023a03c40ec8b71001631f427c8ab30af101ae032806b1201030603c802501e229e4201837d0182040c04340c180f2030401240c98676030e20183930019023603c802501e2100c04640c181e22cca059c37d19b20092032c07906fa00940788aeb00c9025666d807880cb01e401280f108060e0401c83990c7e16ec03280ff0192002430780cb0676012c02b837d08723172046ca791662021a03bc077138501e6046809500f102be1c080ad8c82324a04ac34f1281023e22d8900811b012c19d80a7002d01e65788024804f046c0604025811e00941be891f01ee2e140468025123e03dc013807906fa02cc499408f8236025203cc02500f2046c0474079923e009403c8a7b064a009c09f8b2314f61aaa03cc079123d028650a89b2812b0094047c33b0096308c02b4027804a308c013408d97120092013c33b014200945c4808d0986009407b821d06fa2bac013806b018a2502013c941007202ec013408d814e01e64aa8025181a01e447c8025025e32c203cc02503b203dc5b8800b096e172a012c04b0676005c05380af145e012c19d8017004a2cb403c402580960cec00b80af13ba01e404780af004a01fc579402581b602341fd831b124e250c01280cf128a043447c80390396080c25e80c2811f01e4025833b002e021603f8b7480f30214057804b0676005c03c8ae3126501e604a8ae300f2267c01c808e80f301e4579408f81762eec0f7808e812b0e0418d8bff0baa0252042c0af00960cec00b8085143e029e07a8c42812703d45b8408580960cec00b80af010a024c4858b5711e1024e042804b0676005c05780cd01262d5c47f409387020e6447c831b0c8217542ec8b3f01fe0a7c4a18693019e2512042c04b0676005c0428381073218fc31985bb007202ec08d80a6810b024c0428955007202ec1c0831b01ad021601c80bb07020c6c25b81d9015a021449840d787322eec320863f03e207cc2ea812d0c662cfc25584a9071211ac33a8617054503365cf8092814b254c08688fc804f0e0401380a4814f2e5452c8389067e0bbc0c680a7020a14542f040af9222253c21880ae816702cc575892481830cec050c04b00ad024e0668940811f2bdc4ef406b91f22ce447a405b935a29ac4d0401780ae016c4758017123e023c59b806b123e005c050834f08660e04049839a8143005c48f8381174a2cbc049c6410baa0e0418d8093012b2c2c09640939632267c25e8c2c802f005c571803b0072316c5dd401795c6005a01dc34f127d005e00b8b3700762c644db403b8986031447e4017923e00ec00b808f87022bfc5c7401795c607ac2728163086e00e4518834f1822005c320863f0c5616ec52c818d004e2fdc1da832c80772b8c58c891f007607ac04a403b807607ac4e1403b95c607ac51880770bda077401d4077818a28c202dc057123e028403b805b011e236c47488ef18ca2cd44c2408f824223a202dc91f15c6024c01c805b01822cbc06b405b8126254c49f8039008e0d3c05c8cb1177624d4320863f03de07740d4862b00b616ec3198ad714fe0fe45f0833f08861184581890f078e0ca404788a4812723f40498381063633545978af1133d024e59789bc80ef028402b80770126247c5b2899d132e25846328b35130d024e02b80a100ee247c0498997165e263a049c057014201dc48f809311b602044778c65104a238a049c99912ba262c05c8093130501de5718135123e01dc5978942826b254403bca7500ee021a050c057014223aa090cb2f11c9028648f812101422b8c26183810636255c66a814901ad028657180a1026e250a090cae30242130c5208149127d048657180a11462018c09c80c482070e44090405780ae23aa036c40300d903ce25b81d713d501b607980aa80af015c036805f80be040c0a7407b83c201ea081c103004e0d3c2728381014b32c465180a51589040e05984c3180a269a02fc91f00be053c272810280bf04d40a38b8900be26e209ac159027604d447f415982b205a606289c682b3017c47f406d80ae01b40a7cb89128101b6036805708120e0448f834f029e011c0ac84a70172304c53586410c7e2aec02d85bb0c662f84627833f07460f2432a86510be60ff42ab81c5099905660598a18829f0d3c261814f14d605244d3414f89863014481406d92aa015c036814f03ca018c1be850d096e04cc26f845307262c5a0a7c063010e1712081c92d086e0d3c01c802917da18c400b81030c8218fc31585bb0c660cac1968a59067e11240c68a4f0d1e11aa0a4c053018904fe5c48a2080db01b409f81479712250a09fc06d0277) (ReplayFast.packedGroup 6 0x1a9447e4031804e00c203bc057014224fc0728077014224fc02b83811266070403c8050814301dc261805707020d3c01180c5004e1a444d74077814201dc02b800502ca029461f8a30814b039402b4077814202a403b80a3800a015c61f80d88143028449f805f80be015a050c82d00ad026e06f80d913ea247a04acb65000901f659b800480df07bc52c85bb0c7e324a035c69d16a9014e0d481c6809f077c01cc2bb0c6d009625b81d7173100260e68024800b015c0028acb001216c432084370c61001648f800500120d3c2be85d30d2200e45e780d101b20424037840512a100e600485b1020d00264968941000a00240e1802196a62552004c009004200e4027400980a625040028009129e2d4c002891f0042013c2d785bb14b207bc03584bd0a160d5c0e4831304b209440ab819902e2110c0da839c80d7008402785b10c8201ac2eb895880d7045c4ab405392820014004802100fa046c0358053012a143458083af01be01342da8663013610cc20e856b096a2d1a04dc35708b60ddc19b800b160214344a984b50722083409281310a050256002807d012a0e044a88ae5176d01ae0028009128201f4010806b0a1a116c580837711fa0ebc25a84d901be2eac219856b120901ae0028009128201f4035809580420e0458e406b80d6270a03ec91f16a60254050807d021a255a03ec07d0042080404d804d009e03640dd8abc8143254405280c3176d025647e8901176e02462d880ae811b038c017406b80722eda012c07d0cc90026012800500d6070c48f8021011a294c048837519020ef41ab8913066a00243124091838606ec4a1850d193502360dd808d01220dd41de8357066a002c52f40918a1626ac4a1408d811a320409e408d938a28dc02989ba80d700840278025123e00e62d8864107022a72012c0951281005e06c8caa800b00940468039004a001400b834f00e61a445004039800a005c0118045004a0d3c1c0831b140a03144d089bf164232846588ac5007213143208a11140100e60dd8b21007201141a78381063632846588bbb098a190431f81ef06ba16ec2e08b95017e2742002c017000a01ac0484005800a009400b891f0d0201cc49a4091802e0094002834f07022da44168ca1103206ec0688443075e230c47b893501ba109c484406b964226fc01c8023008a0d3c0354073869e044a002c017069e19b40128325014200144df406b8702206404880bc800b0c941a7866d01422c8401c8023008a0c6c0518c8f02ce18ac0028091185d009602b8017004a01ac039806b017200941c08017069e008c01380c716d206ec4168ca101a2110c498892b16b203745ed8906817301ac00b80b916d1031e06289a8817306ec1c0834f0046009c4168ca1158a034422183ad125d01ce1c0834f0046009c1a78381196218fc2dd863314b20e240f8807280d70e0400b834f004617aa012c381002e0d3c0118027008a02e45d0882d19422b140dd81bd02d201ac4958531069e0e0418d83b108221034012406b87020d3c0118ac5075e3284221882d01a2230a012c4ad174d005e035808d00d6005c49d806b124a01ac0638021126a00940cb809b0099031e0358a03018e01ac064891f101e32042218939038616fa064c095018f01ac50f409b8b6219042eb406b9282015c04d806b018e2dac0de85b70d062c3c6408954818f2dac061c5b10c822a8c61840c18a1e167c2c8822b165613a2035c0570136005c5b585b70d0606f401080c100d632044ac406b86ea0e04220842f077a203c221845f08aa01aa060ca41070202c603c8b6a8137282c02b80171262026c0588c81125d02ce07680d881630e0402d409b8382026c058891f101e110c2df40b1901e03b422180d90b4502b600f84408137070408a892a811f129c0e0838100721ab40fa85bd051e179455d839b0b2233aa00bc0171281022e00f8caa80f316c4056401780ae005c045807906ae0dd41de8335000e009404a8089159e23da03cc35706ea0ef419a801d000e203c22a845f0886009403c809501122b3c0474095901e115422f8439163603e4577408b802e015c04a808b00bf10c402f408b86ae254447e84b10a122c041bb845b168e0e440454095926e24b41c0802115461102045c11f066e022c5aa408d804a2612045c00b0261005e00b8057126e25041ba83bd1902203c1ab844308be115419a801d12aa01e61c081c1088230ac21785b70d0601ae34b84ce80cb06f401084310b91017e1c08c3a802f253c00b8c490702006200bc017004a239447683770962116c2848b4700be0d34199833707760f04005813115b9017e01288e50a12018c04184ba802f0e0400b80d100ae017c00b805701a20e040e080510b62190400ccaa30735005e19d8019002e247c1c080df00ca017e49a805f1249019602d8021086e110200cc0250702015c00c8935124a065c02fc021024d00660128063010600e402383810636070402d8bb7004216dc2d785b3088217f42dd85c7085e2e5407f8151029a0c1c058822b00be019400c890e80cb0084404405f87020094031808300b62edc0108441085e16bc2dd8b9501fe05440a680b10072011c18d894f176e16dc2fe81c1060e08ac2d985c70b5e03943ff809b0566022c063405b98c624aa02bc02511d5009e0e08ba0804b01e4611804b0676)))) (q (q (ReplayFast.packedGroup 6 0x6e60b834d1156006a031c38f00222f1c1a98c170b120f3c22f8b0280ab2e3400383510b120ef41ba80f908721004345843e808b10dc4f44003926e000c035402f800a2532001c941008a2b444a080030d3e0112001c941008a01545318b5312ae33240338409013e018c001802e80c725dc46f4055928201144ab8a6300a900be476892101ca007c01740558706019c10081c90b5203444bb808b11bd0116022804112ad01160228b2d03c2051456180d11992019c1c1839b0c82197c0398418808b23ac2048aa300a9000e022838315da000c6554041871a142c23a81771552010202ec38f007e0f44031400f8a1611d41c68b910082003c10580a1155213fc1b88c2080b32e44003806100b20d9403a40258356147a00ac1d7096e009415581b7002a057c0b0821b193e09a41808535021e0d8c2bd8a7309c1016e02d8431000a30ec4028a0e80b70014507809b100900a62db80290b5d01461c0834f072a3222026c005147501260028a2880870e140ff40298bfa199c2dd8028802706fc2268012806b2c0c5e340298382129c0fa838b0b720e9453282610d5a2e4c11384eb031630cc01a82f10c190026018802900ca00c40248009004e10ec5788957086e0dfc0f687d10706010c18488c5096e137c16682b717de2dc2021c9d9143e288c06d83fb094900c61e18009009210ec026802700860e0c02e86070c8216c431580311596016a018c43700a222744c2899500622d1416482cd17cd010e21b8a351336290401180e3008632aa026c0090092009c4ba89fd13da27c41c1804d0786023a037c437020204ac3034051804600ba024c3c30012009c047843b00a2019402480ef113a03844a7404983ca0dfc02489570fa2253c0708383063233240374049987228d451789dd105601241fd87d300df106c56d40658012247a028c05111d5016e070899480a30024047805b004e01441c1805d00bf008c00c405d931a19dc5174051946a266c520802301c62eac2da866300a1016e004808f004e25d44fe89f700ab0e0c61d404d97be0152014c37b009a15fc07d81ed06d6017409184da8033037c0174009878600642138019004e2cf40048995131a266c59e896b0862175c67f864080130064013800900de008c014838300b62a8c4028cab13aa0374509405b800a016c03c809a80b70e0c01180168053009c52089e50862017a004c01900520e0c0048a23143e021c4ec802301ba32aa014c019004e002451240198786009c014895712820e0c00c86410c56253c28e813280530f0c014404f8872020a014c04f00b6009c04c80a30706029401489b112be02c44e040298052014c4ca84310bae190432f809119ee25aa029c065129d00a60148383010e288c4c285c9037632ac06e805313b102961c1897f1426008c2188cab01ba02444ea40a3944a28644cd8a4100ca272204cc04f00b6009c5668c39073619042d88a1f131a2dac505409183ae014a02dc08500b60dec2bf80f903c6332c5a7405381d6014c055405b8122013c049805b11d600a41c18aa31956034406c81e317d602ac56484071489016e470838300b5024e013895681232634013806f959a30e461d893e809f013c01380fd0c6e2a0417d8c7503a618dc22e8c3c809f013c07e404386b233145f48ab4804f01bc02180270122024a02bc4c100ad020e1aa880280eb0d5403a4079839e02da03bc38319a900461a980108073011c28940278a12010c0f58077010600e401380788073142402180fd08ba07a433c8099090e00e204cc5090962026201cc509008611740f480fd007205f2050ca9905f613fa04dc431147102562b2851f07560e9c1fa40938a1203f4021407d91aa01f446b4091856e18da047c4371979021e2188a2280fb163c46c40799086219c2cb886880ef2cdc0214073875e0d445fe40718af6147a021c0051292010c1bf8257071a12c428484750465019e219891e808724b403788eb00d6010c47f838508ca07bc49b8b6b0b5e16ec0338033172101be5d9806a808729bc03540419722010402181a70aa21282035c005129101460f1805080c717fc0384051876601445b6405f97a233e42da405783ae04a2029c40709b90146652841c809b07b4638403b8126021c5af4031861210d44624027953218da002c02700ae0014018803b065e013402f805112a6023c59a893480a3009c00286a902ba01aa026c005004e013402f8b3500ae00140138031065e007c01d8953094e0d342318219070224d40e08c2b08822b542db85fd0cce0302026c00519be23fa01dc005004e00c41a6821912a900c65f986410b6200ec02b8a3d037600c201dc03b000a2cd4013403b980200ec02b804d147a015c00281c1013623da01dc03b00ae0014026805114362402028c095004d01365ea80568077015c565891e8063015c00f86410c7e16c42dd804d14b2034401840279282009c02b89bf03762c840688cb10c7e16ec52c803183de16a406c402780ae0d3c0028381004e00c406a8b2500fa014c09e4031804600c40b4402780ae01cc03b806300ae014449f803b0afa015c5908023070224d401380a312a1014603b80e700ae312402885d712890146073800500a22cdc499405180ae039c072806f12860704048805080df00141c0806f150101de4a080a9069e01dc02b80d5000a) (ReplayFast.packedGroup 5 0x540068383063233244a48039172e18442e1892d08d2085401581e701ea00cc65a8060803f002400c80168003005c0008014802f0034578800d126e078400f80fb1846005400b803509ca00840888023004a190455d8587122224b4080844d01a601bc2648593111100963038023806a247a010c01711fd007e0068af1129e005418c801f00ee244200fc0350632002427280410c7e009200bc0170019006e02e801a800307d4023800507060c6460980bb053a1a343228001006e199c6518ac504c2112c222846d0742156a006c8eb0012007c10e80c5001a0e0c011801518561104014843711e5007e002800d001e239c02f891e8033087406288fe801b23ac0048021043a031401188ff001a00560048954801b00a46154009800a25240498015070600245f1801d000e03ec2bf837f01e60f0c221847b19460d341a3834906d22b4a004c94f002a0024006821d0076002c0f684b715e206dc14f8cc91222036c55185da801b005459e806718621904315851d001900261928009126d005e5688936802b009c4ab88eb00320e0c00a802300da247c21b8016803323ac1c180150046253c58e891e802b009c4ab801501f2013a00ac8eb001e007c0118383043a009c00c8c3f0029007e0118383084e00665518016801b12dc0eb838f06fe003409984e102aa103c2b083ab00e1003e01a893700060154475801f0102247c00c88ff001e142c48881110202207a00cc0230032255a00fc9c5003e25dc028401f924203541a68c1716fa0f441e7847708e6310449186a7003e245a02ac8eb000600d402a891f129e011463c4055807e00d448f805512ee2e444a940558006008c0468051990a255a020c923139e338c4904035926e000c020802119ba2bc403f8af316520214189803500aa2a8c028892c80ab251c04e890c808b0e1447f4041926e000c0108af1085a001c0f080f517720d7c020834d068a0d1c03f8af306262b4423b804505ba0954241824e808b046405a814a8083078407a807f15e62ca4042831315e201fc01a804500b20102022ca6b186e24aa020c915013a254a01ac913013a2542018c0050bcd00262868008804b019c6184021926e000c010810b11d500864aa8003126e0c9428680308007000c49b401f82b61a740e78025055100460088034800725040358003003e00b45c6804115a22cb40108b5d12a100864a9891d086e0d445268443123a23f41c18c310cfe18fc0dd81450b76243c0a0810100d1007e0208003129e007c03188fe803f0084001894f00aa23ac4ab8c91003e10bc2c48443008a00440e1834315dd007e00f83851956172406f81c3122d)) (q (ReplayFast.packedGroup 4 0x6c0478153000e1622007cc45001b00040018009015a002e035800b11d60004001821d014e00f2005c8eb06ae293422f845517fa2e241bc802d007e0e3c5ab84af182e2ef457d847b07b20f5408f8b05012a023c03e4009801201340058c8100020024024400b8002002c0048b9f0091002e0058b650012000400180051326009c334805a8017002400080051312009c0028a2d0706318c513400992aa0024640800c8013002c0048b3b0019002600480010006003c47e88e900a624aa007c009004e010c5518c3b11d5002e5ae800c80132554006835116fa1ac463f847300160022006c0011281002602b8b54800f117c0084001800a25240008b91000e004c636800512920054000800d00120d5400b400d801a003c2de400d926e004c00080970019004e4a7806b0002004c0048aa3070a0e6c31f85bb069a005e1c684bd172211d452d8033042a07bc5a540018002255a009c2090011003e2d8880b11d500260048019126e0034007807b0061003e00689370002050a006c00f00d50006006802106fa005c00f821d001200043358c0f0025008600f8047000200540068319011e2bb44a78af11991004e009892c8003007c0098001001a03dc1be8aeb1259004e00b8013002900060068af1003e00044a7834d002e007c00281f5008e) (q (ReplayFast.packedGroup 2 0x252400184bf15460032001c0070002000c005800500120704007802f11f600a451e400f8002000c00580090382255c0078b8d0b12007412f400780d6001c00580110166003e551800e802300244ab800f0002000c00581c10b46110c2c48aa2800f00144a4800b00960004001821d0112255c0078009071e) (ReplayFast.packedGroup 0 0x44a0800319860012001c005000632140224005800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19791 : (runProg 6 (evenMask 217) (s19791,get4 s19791 0) p19791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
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
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h10 h38 h47 h56 h68 h74 h85 h94 h104 h108 h111 h116 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6009 u4 4) u47 47) u68 68) u111 111)
  have u89 := (R (R (R (R Z6010 u4 4) u47 47) u68 68) u111 111)
  have u59 := (R (R (R (R Z6011 u4 4) u47 47) u68 68) u111 111)
  have u123 := (R (R (R (R Z6012 u4 4) u47 47) u68 68) u111 111)
  have u40 := (R (R (R (R (R Z6858 u4 4) u47 47) u68 68) u104 104) u111 111)
  have u64 := (R (R (R (R (R Z6877 u4 4) u47 47) u68 68) u111 111) u128 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4754 u8 8),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 Z1177 85),Z7506,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u101 Z2310 101),Z3564⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4999,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,(R u27 Z1399 27),(R u116 Z2679 116),Z3813⟩,⟨⟨Z726,(R (R Z6745 u4 4) u68 68),Z726,Z726⟩,(R u91 Z1596 91),Z2855,Z4156⟩,⟨⟨Z933,Z6972,Z933,Z933⟩,(R u40 (R u37 Z1959 37) 40),(R Z3205 u128 128),Z4476⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4781 u8 8),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1203,Z7649,Z1203,Z1203⟩,Z2371,Z3614⟩,⟨⟨Z512,Z5235,Z512,Z512⟩,(R (R (R Z1468 u21 21) u25 25) u30 30),(R u116 Z2698 116),Z3862⟩,⟨⟨Z781,(R (R Z6790 u4 4) u68 68),Z781,Z781⟩,(R u101 (R u65 Z1703 65) 101),Z2946,Z4256⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z7083,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,(R u57 Z2070 57),(R u64 Z3283 64),Z4556⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4849 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1241,(R (R Z7835 u47 47) u111 111),Z1241,Z1241⟩,Z2537,Z3690⟩,⟨⟨Z640,Z5696,Z640,Z640⟩,(R u94 Z1536 94),(R u101 (R u85 Z2746 85) 101),(R Z4004 u8 8)⟩,⟨⟨Z819,(R (R (R (R Z6843 u4 4) u47 47) u68 68) u111 111),Z819,Z819⟩,Z1788,(R u121 Z2978 121),Z4328⟩,⟨⟨Z1111,(R (R Z7158 u47 47) u111 111),Z1111,Z1111⟩,(R u108 Z2157 108),Z3388,Z4620⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4888 u8 8),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1348,(R u116 Z2582 116),Z3745⟩,⟨⟨(R u10 Z684 10),(R (R Z6717 u4 4) u68 68),(R u10 Z684 10),(R u10 Z684 10)⟩,(R u94 Z1552 94),Z2804,Z4076⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6898,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u101 Z1890 101),(R u121 Z3137 121),(R Z4408 u56 56)⟩,⟨⟨(R u94 Z1135 94),(R (R Z7383 u47 47) u111 111),(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R u108 Z2259 108),Z3463,Z4684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4759 u8 8),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,Z7525,Z1182,Z1182⟩,Z2329,Z3572⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z5072,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,(R u27 Z1403 27),(R u116 Z2684 116),Z3823⟩,⟨⟨Z752,(R (R Z6767 u4 4) u68 68),Z752,Z752⟩,(R u64 Z1626 64),(R u116 Z2886 116),Z4180⟩,⟨⟨(R u27 Z941 27),Z6992,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u37 Z1971 37),(R (R Z3259 u123 123) u128 128),Z4508⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4797 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z7736 u47 47) u111 111),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,Z2379,Z3632⟩,⟨⟨(R u91 Z544 91),Z5381,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u94 (R u85 Z1475 85) 94),(R u37 Z2706 37),Z3873⟩,⟨⟨Z796,(R (R Z6797 u4 4) u68 68),Z796,Z796⟩,(R Z1733 u38 38),(R u57 Z2950 57),Z4276⟩,⟨⟨(R u116 Z1028 116),Z7092,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u121 Z2100 121),Z3322,Z4572⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4866 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1245,Z2551,Z3707⟩,⟨⟨(R Z666 u69 69),Z5767,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u94 Z1540 94),(R (R Z2774 u38 38) u56 56),(R Z4024 u8 8)⟩,⟨⟨Z823,(R (R (R (R Z6851 u4 4) u47 47) u68 68) u111 111),Z823,Z823⟩,Z1815,(R u121 Z2982 121),Z4348⟩,⟨⟨(R u94 (R u85 Z1123 85) 94),(R (R Z7165 u47 47) u111 111),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3417,Z4640⟩⟩,⟨⟨⟨(R Z324 u8 8),(R (R Z4900 u8 8) u56 56),(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1379 91),Z2594,Z3763⟩,⟨⟨Z699,(R (R Z6725 u4 4) u68 68),Z699,Z699⟩,(R u27 Z1564 27),(R Z2827 u56 56),Z4096⟩,⟨⟨Z894,Z6926,Z894,Z894⟩,(R u101 Z1895 101),Z3155,Z4428⟩,⟨⟨(R u94 Z1139 94),(R (R Z7406 u47 47) u111 111),(R u94 Z1139 94),(R u94 Z1139 94)⟩,(R u108 Z2263 108),Z3508,Z4700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4763 u8 8),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1187 85),Z7537,(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2342,Z3578⟩,⟨⟨(R u10 Z466 10),Z5131,(R u10 Z466 10),(R u10 Z466 10)⟩,(R u91 Z1423 91),(R u116 Z2688 116),Z3835⟩,⟨⟨(R Z772 u111 111),(R (R (R (R Z6774 u4 4) u47 47) u68 68) u111 111),(R Z772 u111 111),(R Z772 u111 111)⟩,(R u94 Z1644 94),(R u57 Z2915 57),Z4212⟩,⟨⟨(R u91 Z967 91),Z7003,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z2000 101),(R u64 Z3267 64),Z4524⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4806 u8 8),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1232,Z7756,Z1232,Z1232⟩,(R u64 (R u40 Z2449 40) 64),Z3641⟩,⟨⟨Z565,Z5550,Z565,Z565⟩,(R u94 Z1527 94),(R u101 Z2729 101),Z3881⟩,⟨⟨Z810,(R (R Z6804 u4 4) u68 68),Z810,Z810⟩,Z1755,(R u57 Z2954 57),Z4292⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z7113 u47 47) u111 111),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2122,Z3373,Z4588⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4874 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1249,(R Z2565 u52 52),Z3718⟩,⟨⟨Z671,(R Z5785 u56 56),Z671,Z671⟩,(R u94 Z1544 94),Z2781,(R Z4040 u8 8)⟩,⟨⟨Z827,(R (R Z6871 u4 4) u68 68),Z827,Z827⟩,(R u108 Z1846 108),(R u116 (R u108 Z3098 108) 116),Z4368⟩,⟨⟨(R u85 Z1127 85),Z7308,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u108 Z2205 108),Z3439,(R Z4657 u56 56)⟩⟩,⟨⟨⟨(R Z348 u69 69),Z4940,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u91 Z1388 91),(R u116 Z2621 116),Z3783⟩,⟨⟨Z706,(R (R Z6732 u4 4) u68 68),Z706,Z706⟩,(R u27 Z1572 27),Z2837,Z4116⟩,⟨⟨Z906,Z6937,Z906,Z906⟩,(R u101 Z1901 101),(R Z3183 u30 30),Z4444⟩,⟨⟨Z1154,(R (R Z7448 u47 47) u111 111),Z1154,Z1154⟩,(R u108 Z2268 108),Z3515,(R Z4716 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4767 u8 8),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1193,(R (R Z7559 u47 47) u111 111),Z1193,Z1193⟩,(R Z2351 u38 38),Z3593⟩,⟨⟨(R u10 Z478 10),Z5136,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u91 Z1427 91),(R u116 Z2693 116),Z3858⟩,⟨⟨(R Z776 u111 111),(R (R Z6783 u4 4) u68 68),(R Z776 u111 111),(R Z776 u111 111)⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2931 121),(R Z4240 u56 56)⟩,⟨⟨Z989,Z7025,Z989,Z989⟩,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R u64 Z3274 64),(R Z4540 u56 56)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4824 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1236,(R (R Z7782 u47 47) u111 111),Z1236,Z1236⟩,(R u108 Z2474 108),Z3663⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5595,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,(R u94 Z1532 94),(R u101 Z2738 101),(R Z3988 u8 8)⟩,⟨⟨Z815,(R (R Z6826 u4 4) u68 68),Z815,Z815⟩,Z1762,(R u121 Z2974 121),Z4308⟩,⟨⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7132 u47 47) u111 111),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R u108 Z2144 108),Z3380,Z4604⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z4883 u8 8),(R Z294 u69 69),(R Z294 u69 69)⟩,Z1253,(R u116 Z2578 116),Z3724⟩,⟨⟨(R u10 Z676 10),(R Z5849 u56 56),(R u10 Z676 10),(R u10 Z676 10)⟩,(R u94 Z1548 94),Z2800,Z4060⟩,⟨⟨(R u65 Z859 65),(R (R Z6881 u4 4) u68 68),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u37 Z1879 37),(R u57 Z3112 57),Z4388⟩,⟨⟨(R u85 Z1131 85),(R (R Z7338 u47 47) u111 111),(R u85 Z1131 85),(R u85 Z1131 85)⟩,(R u108 Z2253 108),Z3446,Z4668⟩⟩,⟨⟨⟨Z381,Z4994,Z381,Z381⟩,(R u27 Z1395 27),(R Z2646 u123 123),Z3789⟩,⟨⟨(R u94 Z713 94),(R (R Z6738 u4 4) u68 68),(R u94 Z713 94),(R u94 Z713 94)⟩,(R u91 Z1586 91),Z2842,Z4136⟩,⟨⟨Z929,Z6949,Z929,Z929⟩,(R u101 Z1938 101),Z3201,Z4460⟩,⟨⟨(R Z1170 u21 21),Z7476,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2276,Z3540,Z4732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4756 u8 8),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 Z1178 85),(R (R Z7507 u47 47) u111 111),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u101 Z2311 101),Z3568⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z5000,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,(R u27 Z1400 27),(R u116 Z2680 116),Z3816⟩,⟨⟨Z729,(R (R Z6746 u4 4) u68 68),Z729,Z729⟩,(R u91 Z1597 91),Z2856,Z4164⟩,⟨⟨Z934,Z6976,Z934,Z934⟩,(R u40 (R u37 Z1961 37) 40),Z3211,Z4488⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4782 u8 8),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1206,(R (R Z7673 u47 47) u111 111),Z1206,Z1206⟩,Z2376,Z3615⟩,⟨⟨(R u27 Z518 27),Z5276,(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R (R Z1469 u21 21) u25 25) u30 30),(R u116 Z2699 116),Z3864⟩,⟨⟨Z783,(R (R Z6791 u4 4) u68 68),Z783,Z783⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2947 57),Z4260⟩,⟨⟨(R (R Z1015 u4 4) u52 52),Z7085,(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,(R u57 Z2076 57),Z3317,Z4560⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4855 u8 8) u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1242,Z7840,Z1242,Z1242⟩,Z2541,Z3691⟩,⟨⟨Z643,(R Z5713 u56 56),Z643,Z643⟩,(R u94 Z1537 94),Z2753,(R Z4008 u8 8)⟩,⟨⟨Z820,(R (R Z6845 u4 4) u68 68),Z820,Z820⟩,Z1812,(R u121 Z2979 121),Z4332⟩,⟨⟨Z1114,Z7160,Z1114,Z1114⟩,Z2160,Z3390,Z4624⟩⟩,⟨⟨⟨Z300,(R Z4891 u8 8),Z300,Z300⟩,(R (R Z1357 u74 74) u89 89),(R u116 Z2583 116),Z3746⟩,⟨⟨Z686,(R (R Z6719 u4 4) u68 68),Z686,Z686⟩,(R u27 Z1554 27),Z2805,Z4080⟩,⟨⟨Z883,Z6917,Z883,Z883⟩,(R u101 Z1891 101),(R u121 Z3138 121),Z4412⟩,⟨⟨(R u94 Z1136 94),Z7385,(R u94 Z1136 94),(R u94 Z1136 94)⟩,(R u108 Z2260 108),Z3465,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4760 u8 8),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1183,(R (R Z7526 u47 47) u111 111),Z1183,Z1183⟩,Z2332,Z3574⟩,⟨⟨Z406,Z5076,Z406,Z406⟩,(R u27 Z1404 27),(R u116 Z2685 116),Z3824⟩,⟨⟨Z753,(R (R Z6769 u4 4) u68 68),Z753,Z753⟩,(R Z1627 u30 30),(R u116 Z2892 116),Z4184⟩,⟨⟨(R u27 Z945 27),Z6995,(R u27 Z945 27),(R u27 Z945 27)⟩,(R u37 Z1974 37),(R (R (R Z3260 u111 111) u123 123) u128 128),Z4512⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4801 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z7738,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,Z2380,Z3633⟩,⟨⟨(R u91 Z550 91),(R Z5460 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u94 (R u85 Z1481 85) 94),(R u37 Z2708 37),Z3874⟩,⟨⟨(R Z801 u8 8),(R (R Z6800 u4 4) u68 68),(R Z801 u8 8),(R Z801 u8 8)⟩,(R Z1734 u38 38),(R u57 Z2951 57),Z4280⟩,⟨⟨(R u116 Z1030 116),Z7093,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u121 Z2102 121),Z3339,(R Z4576 u56 56)⟩⟩,⟨⟨⟨Z247,(R Z4867 u8 8),Z247,Z247⟩,Z1246,Z2558,Z3713⟩,⟨⟨(R Z668 u69 69),Z5773,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u94 Z1541 94),(R (R Z2776 u38 38) u56 56),(R Z4028 u8 8)⟩,⟨⟨Z824,(R (R Z6853 u4 4) u68 68),Z824,Z824⟩,Z1817,Z2998,(R Z4356 u56 56)⟩,⟨⟨(R u85 Z1124 85),Z7297,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R (R Z2194 u44 44) u59 59),Z3432,Z4644⟩⟩,⟨⟨⟨Z334,(R Z4901 u8 8),Z334,Z334⟩,(R u91 Z1380 91),(R (R Z2616 u52 52) u59 59),Z3776⟩,⟨⟨(R u94 Z700 94),(R (R (R (R Z6726 u4 4) u47 47) u68 68) u111 111),(R u94 Z700 94),(R u94 Z700 94)⟩,(R u27 Z1565 27),(R Z2829 u56 56),Z4100⟩,⟨⟨Z896,(R (R Z6927 u47 47) u111 111),Z896,Z896⟩,(R u101 Z1896 101),Z3158,Z4432⟩,⟨⟨Z1140,Z7408,Z1140,Z1140⟩,(R u108 Z2265 108),Z3509,Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4764 u8 8) u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 Z1188 85),(R (R Z7552 u47 47) u111 111),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2345,Z3579⟩,⟨⟨(R u10 Z471 10),Z5132,(R u10 Z471 10),(R u10 Z471 10)⟩,(R u91 Z1424 91),(R u116 Z2690 116),Z3839⟩,⟨⟨(R Z773 u111 111),(R (R Z6776 u4 4) u68 68),(R Z773 u111 111),(R Z773 u111 111)⟩,(R u94 Z1646 94),(R u57 Z2924 57),Z4220⟩,⟨⟨(R u91 Z971 91),(R (R Z7004 u47 47) u111 111),(R u91 Z971 91),(R u91 Z971 91)⟩,(R (R Z2009 u104 104) u111 111),(R u64 Z3268 64),Z4528⟩⟩,⟨⟨⟨Z88,(R Z4807 u8 8),Z88,Z88⟩,⟨Z1233,(R (R Z7760 u47 47) u111 111),Z1233,Z1233⟩,(R u40 Z2450 40),Z3642⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z5591,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,(R u94 Z1528 94),(R u101 Z2732 101),(R Z3976 u8 8)⟩,⟨⟨Z811,(R (R Z6819 u4 4) u68 68),Z811,Z811⟩,Z1759,(R u57 Z2955 57),Z4296⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z7115,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,(R u10 Z2135 10),Z3375,Z4592⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4876 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1250,(R u116 Z2568 116),Z3719⟩,⟨⟨(R u10 Z672 10),Z5788,(R u10 Z672 10),(R u10 Z672 10)⟩,(R u94 Z1545 94),Z2790,(R Z4044 u8 8)⟩,⟨⟨Z828,(R (R Z6872 u4 4) u68 68),Z828,Z828⟩,(R u116 Z1847 116),Z3105,Z4372⟩,⟨⟨(R u85 Z1128 85),Z7310,(R u85 Z1128 85),(R u85 Z1128 85)⟩,(R (R Z2222 u111 111) u123 123),Z3441,(R Z4659 u56 56)⟩⟩,⟨⟨⟨(R Z349 u69 69),Z4979,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1390 91),(R u116 Z2623 116),Z3784⟩,⟨⟨(R u94 Z707 94),(R (R Z6733 u4 4) u68 68),(R u94 Z707 94),(R u94 Z707 94)⟩,(R u91 Z1580 91),Z2839,Z4120⟩,⟨⟨Z918,Z6940,Z918,Z918⟩,(R u101 (R Z1904 u69 69) 101),Z3192,Z4448⟩,⟨⟨Z1156,Z7450,Z1156,Z1156⟩,(R u108 Z2269 108),Z3531,(R Z4720 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4769 u8 8),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1199,Z7564,Z1199,Z1199⟩,(R Z2353 u38 38),Z3594⟩,⟨⟨(R u10 Z480 10),Z5156,(R u10 Z480 10),(R u10 Z480 10)⟩,(R u91 Z1428 91),(R u116 Z2695 116),Z3859⟩,⟨⟨Z777,(R (R Z6784 u4 4) u68 68),Z777,Z777⟩,(R u37 (R u1 Z1672 1) 37),(R u121 Z2939 121),Z4244⟩,⟨⟨(R Z1011 u52 52),(R (R Z7029 u47 47) u111 111),(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R u64 Z3276 64),Z4544⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4842 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1237,(R (R Z7788 u47 47) u111 111),Z1237,Z1237⟩,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3668⟩,⟨⟨Z618,Z5596,Z618,Z618⟩,(R u94 Z1533 94),(R u101 Z2740 101),(R Z3992 u8 8)⟩,⟨⟨Z816,(R (R Z6827 u4 4) u68 68),Z816,Z816⟩,Z1765,(R u121 Z2975 121),Z4312⟩,⟨⟨Z1095,Z7134,Z1095,Z1095⟩,(R u108 Z2145 108),Z3382,(R Z4608 u56 56)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4884 u8 8),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1307,(R u116 Z2579 116),Z3735⟩,⟨⟨(R u10 Z678 10),(R (R Z6713 u4 4) u68 68),(R u10 Z678 10),(R u10 Z678 10)⟩,(R u94 Z1549 94),Z2801,Z4064⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6887,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u37 Z1880 37),(R u57 Z3117 57),Z4396⟩,⟨⟨(R u94 Z1132 94),Z7356,(R u94 Z1132 94),(R u94 Z1132 94)⟩,(R u108 Z2254 108),Z3449,Z4672⟩⟩,⟨⟨⟨Z382,Z4995,Z382,Z382⟩,(R u27 Z1396 27),(R u116 Z2674 116),Z3792⟩,⟨⟨(R u94 Z717 94),(R (R Z6739 u4 4) u68 68),(R u94 Z717 94),(R u94 Z717 94)⟩,(R u91 Z1590 91),Z2850,Z4140⟩,⟨⟨Z930,Z6950,Z930,Z930⟩,(R u101 Z1939 101),(R u94 Z3202 94),Z4464⟩,⟨⟨Z1173,(R (R Z7480 u47 47) u111 111),Z1173,Z1173⟩,(R u37 Z2285 37),Z3546,(R Z4751 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4757 u8 8),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1180,Z7509,Z1180,Z1180⟩,(R u101 Z2320 101),Z3569⟩,⟨⟨(R Z403 u104 104),Z5020,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u27 Z1401 27),(R u116 Z2681 116),Z3817⟩,⟨⟨(R Z747 u47 47),(R (R Z6764 u4 4) u68 68),(R Z747 u47 47),(R Z747 u47 47)⟩,(R u91 Z1598 91),Z2857,Z4168⟩,⟨⟨Z935,(R (R Z6977 u47 47) u111 111),Z935,Z935⟩,(R u40 (R u37 Z1962 37) 40),(R u64 Z3220 64),(R Z4500 u56 56)⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R Z4789 u8 8),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1212,(R (R Z7680 u47 47) u111 111),Z1212,Z1212⟩,Z2377,Z3616⟩,⟨⟨(R u27 Z522 27),Z5316,(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R Z1470 u25 25) u30 30),Z2700,Z3866⟩,⟨⟨Z789,(R (R Z6794 u4 4) u68 68),Z789,Z789⟩,Z1712,(R u57 Z2948 57),Z4264⟩,⟨⟨(R u116 Z1019 116),Z7086,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u121 Z2093 121),Z3319,Z4564⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4861 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1243,(R (R Z7846 u47 47) u111 111),Z1243,Z1243⟩,Z2547,Z3694⟩,⟨⟨Z656,(R Z5734 u56 56),Z656,Z656⟩,(R u94 Z1538 94),Z2760,(R Z4012 u8 8)⟩,⟨⟨Z821,(R (R Z6846 u4 4) u68 68),Z821,Z821⟩,Z1813,(R u121 Z2980 121),Z4336⟩,⟨⟨(R (R Z1116 u21 21) u30 30),Z7161,(R (R Z1116 u21 21) u30 30),(R (R Z1116 u21 21) u30 30)⟩,(R Z2168 u74 74),Z3412,Z4628⟩⟩,⟨⟨⟨(R Z322 u8 8),(R Z4892 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,(R u27 Z1364 27),Z2586,Z3749⟩,⟨⟨(R u10 Z689 10),(R (R Z6721 u4 4) u68 68),(R u10 Z689 10),(R u10 Z689 10)⟩,(R u27 Z1558 27),Z2806,Z4084⟩,⟨⟨Z885,Z6918,Z885,Z885⟩,(R u101 Z1892 101),(R u121 Z3143 121),Z4416⟩,⟨⟨Z1137,(R (R Z7390 u47 47) u111 111),Z1137,Z1137⟩,(R u108 Z2261 108),Z3475,Z4692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4761 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1184,Z7528,Z1184,Z1184⟩,Z2336,Z3575⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z5103,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,(R u91 Z1421 91),(R u116 Z2686 116),Z3830⟩,⟨⟨Z755,(R (R Z6770 u4 4) u68 68),Z755,Z755⟩,(R u94 Z1635 94),(R u116 Z2898 116),Z4188⟩,⟨⟨(R u27 Z954 27),(R (R Z6996 u47 47) u111 111),(R u27 Z954 27),(R u27 Z954 27)⟩,(R u101 Z1996 101),(R (R (R Z3262 u111 111) u123 123) u128 128),Z4516⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4803 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1229,Z7739,Z1229,Z1229⟩,Z2381,Z3635⟩,⟨⟨(R u91 Z557 91),Z5472,(R u91 Z557 91),(R u91 Z557 91)⟩,(R u94 (R u85 Z1482 85) 94),(R u37 Z2712 37),Z3875⟩,⟨⟨Z807,(R (R (R (R Z6801 u4 4) u47 47) u68 68) u111 111),Z807,Z807⟩,(R Z1735 u38 38),(R u57 Z2952 57),Z4284⟩,⟨⟨(R u116 Z1033 116),Z7108,(R u116 Z1033 116),(R u116 Z1033 116)⟩,Z2112,Z3341,Z4580⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4869 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,Z1247,Z2560,Z3715⟩,⟨⟨(R Z669 u69 69),Z5778,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u94 Z1542 94),(R (R Z2777 u38 38) u56 56),(R Z4032 u8 8)⟩,⟨⟨Z825,(R (R Z6854 u4 4) u68 68),Z825,Z825⟩,Z1818,Z3052,Z4360⟩,⟨⟨(R u85 Z1125 85),Z7301,(R u85 Z1125 85),(R u85 Z1125 85)⟩,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3433,Z4652⟩⟩,⟨⟨⟨Z336,Z4909,Z336,Z336⟩,(R u91 Z1381 91),(R (R Z2618 u52 52) u59 59),Z3778⟩,⟨⟨Z701,(R (R Z6728 u4 4) u68 68),Z701,Z701⟩,(R u27 Z1566 27),(R Z2830 u56 56),(R Z4108 u56 56)⟩,⟨⟨Z898,Z6932,Z898,Z898⟩,(R u101 Z1898 101),(R u64 Z3160 64),Z4436⟩,⟨⟨(R u94 Z1141 94),(R (R Z7429 u47 47) u111 111),(R u94 Z1141 94),(R u94 Z1141 94)⟩,(R u108 Z2266 108),Z3510,Z4708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4765 u8 8),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1189 85),Z7554,(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2348,Z3589⟩,⟨⟨(R u10 Z472 10),Z5133,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u91 Z1425 91),(R u116 Z2691 116),Z3841⟩,⟨⟨(R Z774 u111 111),(R (R Z6777 u4 4) u68 68),(R Z774 u111 111),(R Z774 u111 111)⟩,Z1649,(R u57 Z2926 57),Z4228⟩,⟨⟨(R u91 Z979 91),(R (R Z7022 u47 47) u111 111),(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R u40 (R Z2032 u38 38) 40) u56 56),(R u64 Z3270 64),Z4532⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4810 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1234,(R (R Z7761 u47 47) u111 111),Z1234,Z1234⟩,(R u64 Z2451 64),Z3645⟩,⟨⟨(R u108 Z598 108),Z5592,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u94 Z1529 94),(R u101 Z2734 101),(R Z3980 u8 8)⟩,⟨⟨Z812,(R (R Z6823 u4 4) u68 68),Z812,Z812⟩,Z1760,(R u57 Z2956 57),(R Z4300 u56 56)⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z7116,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,(R u10 Z2137 10),Z3376,Z4596⟩⟩,⟨⟨⟨Z287,(R Z4880 u8 8),Z287,Z287⟩,Z1251,(R u116 Z2570 116),Z3721⟩,⟨⟨Z673,(R Z5847 u56 56),Z673,Z673⟩,(R u94 Z1546 94),Z2792,(R Z4048 u8 8)⟩,⟨⟨Z829,(R (R (R (R Z6875 u4 4) u47 47) u68 68) u111 111),Z829,Z829⟩,(R u116 (R u108 Z1852 108) 116),(R u57 Z3106 57),Z4380⟩,⟨⟨(R u94 (R u85 Z1129 85) 94),(R (R Z7315 u47 47) u111 111),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,(R u108 Z2250 108),Z3443,(R Z4660 u56 56)⟩⟩,⟨⟨⟨(R Z350 u69 69),Z4992,(R Z350 u69 69),(R Z350 u69 69)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u116 Z2626 116),Z3786⟩,⟨⟨(R u94 Z711 94),(R (R Z6734 u4 4) u68 68),(R u94 Z711 94),(R u94 Z711 94)⟩,(R u91 Z1584 91),Z2840,Z4128⟩,⟨⟨Z922,(R (R Z6941 u47 47) u111 111),Z922,Z922⟩,(R u101 Z1936 101),(R u94 Z3193 94),Z4452⟩,⟨⟨Z1158,Z7458,Z1158,Z1158⟩,(R u108 Z2273 108),Z3538,Z4724⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4777 u8 8),Z35,Z35⟩,⟨Z1201,Z7646,Z1201,Z1201⟩,(R Z2355 u38 38),Z3595⟩,⟨⟨(R u10 Z481 10),(R Z5174 u56 56),(R u10 Z481 10),(R u10 Z481 10)⟩,Z1446,(R u116 Z2696 116),Z3860⟩,⟨⟨Z778,(R (R Z6787 u4 4) u68 68),Z778,Z778⟩,(R u101 (R u65 Z1692 65) 101),(R u121 Z2940 121),Z4248⟩,⟨⟨(R (R Z1012 u4 4) u52 52),Z7034,(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,(R (R u40 (R (R Z2037 u8 8) u38 38) 40) u56 56),(R u64 Z3277 64),Z4548⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4846 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1238,(R (R Z7789 u47 47) u111 111),Z1238,Z1238⟩,(R u57 Z2490 57),Z3670⟩,⟨⟨Z621,Z5616,Z621,Z621⟩,(R u94 Z1534 94),(R u101 (R u85 Z2742 85) 101),(R Z3996 u8 8)⟩,⟨⟨Z817,(R (R Z6839 u4 4) u68 68),Z817,Z817⟩,Z1773,(R u121 Z2976 121),Z4316⟩,⟨⟨Z1107,Z7135,Z1107,Z1107⟩,(R u108 Z2154 108),Z3384,Z4612⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4886 u8 8),(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1329 u25 25) u30 30),(R u116 Z2580 116),Z3742⟩,⟨⟨Z680,(R (R Z6715 u4 4) u68 68),Z680,Z680⟩,(R u94 Z1550 94),Z2802,Z4068⟩,⟨⟨(R u65 Z866 65),Z6895,(R u65 Z866 65),(R u65 Z866 65)⟩,(R (R u37 Z1888 37) u38 38),(R u121 Z3132 121),Z4400⟩,⟨⟨Z1133,(R (R Z7357 u47 47) u111 111),Z1133,Z1133⟩,(R u108 Z2255 108),Z3456,Z4676⟩⟩,⟨⟨⟨Z387,Z4996,Z387,Z387⟩,(R u27 Z1397 27),(R u116 Z2675 116),Z3810⟩,⟨⟨(R Z719 u74 74),(R (R Z6742 u4 4) u68 68),(R Z719 u74 74),(R Z719 u74 74)⟩,(R u91 Z1591 91),Z2853,Z4148⟩,⟨⟨Z931,Z6953,Z931,Z931⟩,(R u101 Z1940 101),(R u94 Z3203 94),Z4468⟩,⟨⟨(R u85 Z1175 85),(R (R Z7481 u47 47) u111 111),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R Z2299 u47 47),Z3550,(R Z4752 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4758 u8 8),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1181,Z7522,Z1181,Z1181⟩,(R u101 Z2322 101),Z3570⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z5061,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,(R u27 Z1402 27),(R u116 Z2682 116),Z3818⟩,⟨⟨(R Z749 u47 47),(R (R Z6765 u4 4) u68 68),(R Z749 u47 47),(R Z749 u47 47)⟩,Z1606,Z2858,(R Z4176 u56 56)⟩,⟨⟨Z936,Z6979,Z936,Z936⟩,(R u37 Z1970 37),(R (R (R Z3258 u111 111) u123 123) u128 128),Z4504⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R Z4792 u8 8),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R (R Z1224 u8 8) u56 56),Z7735,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,Z2378,Z3620⟩,⟨⟨(R u27 Z531 27),Z5340,(R u27 Z531 27),(R u27 Z531 27)⟩,(R (R (R Z1472 u21 21) u25 25) u30 30),(R u37 Z2703 37),Z3868⟩,⟨⟨Z790,(R (R Z6796 u4 4) u68 68),Z790,Z790⟩,Z1726,(R u57 Z2949 57),Z4272⟩,⟨⟨(R u116 Z1022 116),(R (R Z7090 u47 47) u111 111),(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u121 Z2096 121),Z3321,Z4568⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4864 u8 8) u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1244,Z2548,Z3696⟩,⟨⟨(R Z665 u69 69),Z5760,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u94 Z1539 94),Z2771,(R Z4016 u8 8)⟩,⟨⟨Z822,(R (R Z6850 u4 4) u68 68),Z822,Z822⟩,Z1814,(R u121 Z2981 121),Z4344⟩,⟨⟨(R u85 Z1122 85),(R (R Z7164 u47 47) u111 111),(R u85 Z1122 85),(R u85 Z1122 85)⟩,Z2170,Z3415,(R Z4636 u56 56)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z4898 u8 8) u56 56),(R Z323 u8 8),(R Z323 u8 8)⟩,(R (R u27 (R Z1377 u25 25) 27) u59 59),Z2592,Z3756⟩,⟨⟨(R Z695 u30 30),(R (R Z6722 u4 4) u68 68),(R Z695 u30 30),(R Z695 u30 30)⟩,(R u27 Z1559 27),Z2824,Z4088⟩,⟨⟨Z890,Z6922,Z890,Z890⟩,(R u101 Z1894 101),(R u121 Z3144 121),Z4420⟩,⟨⟨(R u94 Z1138 94),Z7401,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R u108 Z2262 108),Z3491,(R Z4696 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4762 u8 8),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1186 85),Z7533,(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2341,Z3577⟩,⟨⟨(R u65 Z450 65),Z5115,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1422 91),(R u116 Z2687 116),Z3833⟩,⟨⟨Z758,(R (R Z6773 u4 4) u68 68),Z758,Z758⟩,Z1640,(R (R Z2909 u104 104) u128 128),Z4192⟩,⟨⟨(R u91 Z964 91),Z6998,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u101 Z1997 101),(R u64 Z3265 64),Z4520⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4804 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1231,(R (R Z7754 u47 47) u111 111),Z1231,Z1231⟩,Z2435,Z3637⟩,⟨⟨Z560,Z5529,Z560,Z560⟩,(R u94 Z1483 94),(R u37 Z2714 37),Z3879⟩,⟨⟨Z809,(R (R Z6803 u4 4) u68 68),Z809,Z809⟩,(R Z1737 u38 38),(R u57 Z2953 57),Z4288⟩,⟨⟨(R Z1036 u68 68),Z7112,(R Z1036 u68 68),(R Z1036 u68 68)⟩,Z2117,Z3372,Z4584⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4873 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1248,(R Z2563 u52 52),Z3716⟩,⟨⟨(R Z670 u69 69),Z5782,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u94 Z1543 94),(R (R Z2779 u38 38) u56 56),(R (R Z4036 u8 8) u56 56)⟩,⟨⟨Z826,(R (R (R (R Z6869 u4 4) u47 47) u68 68) u111 111),Z826,Z826⟩,(R u40 Z1819 40),(R (R (R Z3076 u44 44) u52 52) u59 59),Z4364⟩,⟨⟨(R u94 (R u85 Z1126 85) 94),(R (R Z7302 u47 47) u111 111),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,(R u108 Z2198 108),Z3436,Z4656⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4925,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u91 Z1387 91),(R (R Z2619 u52 52) u59 59),Z3780⟩,⟨⟨(R u94 Z705 94),(R (R Z6729 u4 4) u68 68),(R u94 Z705 94),(R u94 Z705 94)⟩,(R u27 Z1570 27),Z2834,Z4112⟩,⟨⟨Z901,Z6936,Z901,Z901⟩,(R u101 Z1899 101),(R u64 Z3172 64),Z4440⟩,⟨⟨Z1148,Z7447,Z1148,Z1148⟩,(R u108 Z2267 108),Z3512,(R Z4712 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4766 u8 8),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 Z1190 85),(R (R Z7558 u47 47) u111 111),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R Z2350 u38 38),Z3591⟩,⟨⟨(R u10 Z475 10),Z5135,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u91 Z1426 91),(R u116 Z2692 116),Z3854⟩,⟨⟨(R Z775 u111 111),(R (R Z6779 u4 4) u68 68),(R Z775 u111 111),(R Z775 u111 111)⟩,(R Z1657 u128 128),(R (R u57 (R Z2929 u25 25) 57) u59 59),Z4232⟩,⟨⟨(R u91 Z980 91),Z7024,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u64 Z3271 64),Z4536⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4811 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1235,Z7766,Z1235,Z1235⟩,(R u64 (R u40 Z2455 40) 64),Z3661⟩,⟨⟨(R u108 Z610 108),Z5593,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u94 Z1530 94),(R u101 (R u85 Z2736 85) 101),(R Z3984 u8 8)⟩,⟨⟨Z813,(R (R (R (R Z6824 u4 4) u47 47) u68 68) u111 111),Z813,Z813⟩,Z1761,(R u121 Z2973 121),Z4304⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z7131,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R Z2138 u44 44),Z3378,Z4600⟩⟩,⟨⟨⟨Z289,(R Z4881 u8 8),Z289,Z289⟩,Z1252,(R u116 Z2571 116),Z3722⟩,⟨⟨Z675,(R Z5848 u56 56),Z675,Z675⟩,(R u94 Z1547 94),Z2794,Z4052⟩,⟨⟨Z830,(R (R (R (R Z6876 u4 4) u47 47) u68 68) u111 111),Z830,Z830⟩,(R u116 (R u108 Z1858 108) 116),(R u57 Z3111 57),Z4384⟩,⟨⟨(R u94 (R u85 Z1130 85) 94),Z7337,(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,(R u108 Z2252 108),Z3445,Z4664⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4993,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1394,(R u116 Z2630 116),Z3787⟩,⟨⟨Z712,(R (R Z6736 u4 4) u68 68),Z712,Z712⟩,(R u91 Z1585 91),Z2841,Z4132⟩,⟨⟨Z924,Z6943,Z924,Z924⟩,(R u101 Z1937 101),(R u94 Z3194 94),(R Z4456 u56 56)⟩,⟨⟨(R Z1169 u21 21),(R (R Z7474 u47 47) u111 111),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u108 Z2275 108),Z3539,Z4728⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4780 u8 8) u56 56),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1202,(R (R Z7647 u47 47) u111 111),Z1202,Z1202⟩,Z2368,Z3613⟩,⟨⟨(R u10 Z483 10),Z5191,(R u10 Z483 10),(R u10 Z483 10)⟩,Z1447,(R u116 Z2697 116),Z3861⟩,⟨⟨Z780,(R (R (R (R Z6788 u4 4) u47 47) u68 68) u111 111),Z780,Z780⟩,(R u101 (R u65 Z1698 65) 101),(R (R u121 (R Z2945 u89 89) 121) u123 123),Z4252⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z7058,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,(R u57 Z2067 57),(R u64 Z3280 64),Z4552⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4847 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1240,Z7794,Z1240,Z1240⟩,(R u121 Z2516 121),Z3689⟩,⟨⟨Z622,Z5671,Z622,Z622⟩,(R u94 Z1535 94),(R u101 (R u85 Z2745 85) 101),(R Z4000 u8 8)⟩,⟨⟨Z818,(R (R Z6842 u4 4) u68 68),Z818,Z818⟩,Z1787,(R u121 Z2977 121),Z4320⟩,⟨⟨Z1108,Z7143,Z1108,Z1108⟩,(R u108 Z2155 108),Z3386,Z4616⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4887 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u94 Z1344 94),(R u116 Z2581 116),Z3743⟩,⟨⟨(R u10 Z682 10),(R (R Z6716 u4 4) u68 68),(R u10 Z682 10),(R u10 Z682 10)⟩,(R u94 Z1551 94),Z2803,Z4072⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z6896 u47 47) u111 111),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u101 Z1889 101),(R u121 Z3136 121),Z4404⟩,⟨⟨Z1134,Z7360,Z1134,Z1134⟩,(R u108 Z2256 108),Z3462,(R Z4680 u56 56)⟩⟩,⟨⟨⟨Z393,Z4997,Z393,Z393⟩,(R u27 Z1398 27),(R u116 Z2678 116),Z3811⟩,⟨⟨Z724,(R (R (R (R Z6743 u4 4) u47 47) u68 68) u111 111),Z724,Z724⟩,(R u91 Z1592 91),Z2854,Z4152⟩,⟨⟨Z932,(R (R Z6954 u47 47) u111 111),Z932,Z932⟩,(R u101 Z1941 101),(R u94 Z3204 94),Z4472⟩,⟨⟨(R u85 Z1176 85),Z7502,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u101 Z2307 101),Z3551,(R Z4753 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19791 ok19791)
