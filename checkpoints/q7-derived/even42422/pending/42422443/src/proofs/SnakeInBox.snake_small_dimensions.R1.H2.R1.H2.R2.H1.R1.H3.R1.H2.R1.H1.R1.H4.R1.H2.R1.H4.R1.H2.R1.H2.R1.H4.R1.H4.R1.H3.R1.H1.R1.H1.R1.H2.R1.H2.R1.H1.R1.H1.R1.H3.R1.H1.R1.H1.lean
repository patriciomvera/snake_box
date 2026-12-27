import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37246 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391797) (lf 10334978062) (lf 57349)) (node (lf 1017911383462019235) (lf 878304193596047406) (lf 15838576720) (lf 1017911383462019235)) (node (lf 96716463925156082222497824) (lf 1008905283046899740) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15503794345) (lf 1466428) (lf 15503794345) (lf 15503794345))) (node (node (lf 7379454317793767399556) (lf 3342687) (lf 8590589966) (lf 7379454317793767399556)) (node (lf 11342749833) (lf 116561655455828) (lf 999920069864292422) (lf 11342749833)) (node (lf 7449747535) (lf 1035951070872649768) (lf 7449747535) (lf 7449747535)) (node (lf 140203773452495) (lf 135804450734160) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429642899) (lf 117657408987222) (lf 8707863086577828479002) (lf 14429642899)) (node (lf 106114751766673) (lf 1135043458626453624) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101141145) (lf 138554573062268) (lf 15101141145) (lf 15101141145)) (node (lf 1693423836756623416) (lf 120955406614536) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1302559) (lf 1135014318951071772) (lf 8781442902787499622436) (lf 1302559)) (node (lf 16711688377) (lf 136354475409528) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918371161129118) (lf 84665818103822) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3252619) (lf 8117288045344570212364) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204359) (lf 3195197) (lf 1071944679626637326) (lf 1204359)) (node (lf 125906229436579) (lf 1144021519413788718) (lf 8191237171017337569328) (lf 125906229436579)) (node (lf 1459221260487139394) (lf 1026943870812586012) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1117024664285675688) (lf 16577708126) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 7527046280383705464964) (lf 3309933) (lf 90170288537626) (lf 7527046280383705464964)) (node (lf 59927477723149) (lf 139651399639166) (lf 8707863122861712195676) (lf 59927477723149)) (node (lf 6107603027) (lf 131954818514988) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 7231754255613330292744) (lf 974947) (lf 974947))) (node (node (lf 88520954929289) (lf 139651064135806) (lf 10737991712) (lf 88520954929289)) (node (lf 1482931) (lf 123155906691102) (lf 1482931) (lf 1482931)) (node (lf 104576584825608357357961242) (lf 9127780360) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17114816731) (lf 8117450172732132589576) (lf 17114816731) (lf 17114816731))) (node (node (lf 122606352326811) (lf 1135014319085289502) (lf 90168543985700) (lf 122606352326811)) (node (lf 68723570860085) (lf 8486258962213521129496) (lf 68723570860085) (lf 68723570860085)) (node (lf 8634112179769926238370) (lf 84670381785114) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293453) (lf 107761535320076) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 655374) (lf 4630814725)) (node (lf 3154452519) (lf 878307492936286266) (lf 8781713125362212110384) (lf 3154452519)) (node (lf 13490495625) (lf 9150341752166807830558) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441399517284) (lf 96762392371248) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1204243) (lf 3506553) (lf 122056126218266) (lf 1204243)) (node (lf 61026049777679) (lf 125359359549540) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482325) (lf 9150620984139798331438) (lf 16443482325) (lf 16443482325)) (node (lf 8389599349) (lf 6051225685288554807304) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590831888008332066826) (lf 963853892469833752) (lf 8191237162221244547104) (lf 85232590831888008332066826)) (node (lf 1515699) (lf 1116987275252531244) (lf 1515699) (lf 1515699)) (node (lf 1567320846287716380) (lf 738667312688955404) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139104664527069) (lf 1071931486695702536) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10625612834976808796184) (lf 1026927928699289640) (lf 11811651632) (lf 10625612834976808796184)) (node (lf 95509714830349899919687708) (lf 9298194924635115274264) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 15369789605) (lf 1062937480237834272) (lf 15369789605) (lf 15369789605)) (node (lf 3162395) (lf 76970512056332) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4764852231) (lf 3408215) (lf 120952453562382) (lf 4764852231)) (node (lf 31339370061833) (lf 963875882702389312) (lf 107760730030148) (lf 31339370061833)) (node (lf 1794243) (lf 1135030262003892254) (lf 1794243) (lf 1794243)) (node (lf 9298226494919463764140) (lf 135804450734140) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 810733705035399300) (lf 86871083409438) (lf 882790194729222170) (lf 810733705035399300)) (node (lf 35737416605737) (lf 1135032463510175844) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101255893) (lf 1135039059975962682) (lf 15101255893) (lf 15101255893)) (node (lf 16443547861) (lf 720650715760164872) (lf 16443547861) (lf 16443547861))) (node (node (lf 51129505521677) (lf 878300893853155356) (lf 96768029491236) (lf 51129505521677)) (node (lf 4362543157) (lf 109964048859200) (lf 4362543157) (lf 4362543157)) (node (lf 69825364418591) (lf 135799081844748) (lf 69825364418591) (lf 69825364418591)) (node (lf 1148555360443678942) (lf 6493947545257412608012) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 106113677893777) (lf 109964250415148) (lf 1048636) (lf 106113677893777)) (node (lf 12953575583) (lf 6641602571436743295004) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365639) (lf 90165322604580) (lf 61029808365639) (lf 61029808365639)) (node (lf 3195173) (lf 990868890010124300) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 84667093172238) (lf 155655)) (node (lf 55528357404707) (lf 109964250431534) (lf 129757136912476) (lf 55528357404707)) (node (lf 106115624272048) (lf 7084387479601361141788) (lf 106115624272048) (lf 106115624272048)) (node (lf 16711983305) (lf 16577495108) (lf 16711983305) (lf 16711983305))) (node (node (lf 1155211) (lf 3457381) (lf 1062971565098647566) (lf 1155211)) (node (lf 12416524425) (lf 15034024075) (lf 1062971565098647622) (lf 12416524425)) (node (lf 5302181903) (lf 6862999537914772619308) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762366017710) (lf 135805524607056) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7895918115861830975622) (lf 15033983120) (lf 90170691190816) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 774702708455473176) (lf 132504104607913) (lf 132504104607913)) (node (lf 1008923978503880856) (lf 1144046262049292388) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8523849851) (lf 9127854088) (lf 8523849851) (lf 8523849851))) (node (node (lf 52229017165851) (lf 878296495940796446) (lf 1062939679261163556) (lf 52229017165851)) (node (lf 94905178124558541550665754) (lf 136355549151352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212065) (lf 1466382) (lf 123710025212065) (lf 123710025212065)) (node (lf 3482023) (lf 6493992581253686394892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335435) (lf 3408193) (lf 882795691481792526) (lf 1335435)) (node (lf 125906229469349) (lf 109963243511860) (lf 990888681219342384) (lf 125906229469349)) (node (lf 125908377247941) (lf 1144037461124431900) (lf 125908377247941) (lf 125908377247941)) (node (lf 8255283307) (lf 16577822828) (lf 8255283307) (lf 8255283307))) (node (node (lf 9961593105863866925062) (lf 3309935) (lf 738675005982015514) (lf 9961593105863866925062)) (node (lf 130303739076749) (lf 1026937276360065108) (lf 130303739076749) (lf 130303739076749)) (node (lf 8043744303020015894674) (lf 1117024660526923820) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 111830139851395718072385586) (lf 8190984947447971807240) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 756688309610414104) (lf 129753110380576) (lf 12416458905)) (node (lf 1482805) (lf 864783497096069160) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 98415418146824) (lf 14832853147) (lf 14832853147)) (node (lf 9372081034554964132026) (lf 74772159971336) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 122608365592731) (lf 878297596123529256) (lf 1071946878650286116) (lf 122608365592731)) (node (lf 35738221977645) (lf 8486313005409049673752) (lf 35738221977645) (lf 35738221977645)) (node (lf 55531981545509) (lf 84670986248218) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244303) (lf 122055186694156) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3178833) (lf 15972810766) (lf 13221568645)) (node (lf 15503515811) (lf 123158390063162) (lf 1071964470836232252) (lf 15503515811)) (node (lf 876623) (lf 1080959578684112926) (lf 876623) (lf 876623)) (node (lf 1639378441399468076) (lf 990888683031461936) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1237139) (lf 3375485) (lf 7231916395095520575514) (lf 1237139)) (node (lf 131403519221927) (lf 16107962507) (lf 131403519221927) (lf 131403519221927)) (node (lf 2007253) (lf 900822192135553076) (lf 2007253) (lf 2007253)) (node (lf 8389566565) (lf 8117261021547782684680) (lf 8389566565) (lf 8389566565))) (node (node (lf 8043492070650799079562) (lf 131951597019160) (lf 87969520730144) (lf 8043492070650799079562)) (node (lf 2023609) (lf 131953073455150) (lf 2023609) (lf 2023609)) (node (lf 123709890928797) (lf 16577036300) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105000063196) (lf 792710503452491788) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1297071879269613592) (lf 131954482937896) (lf 120958090969136) (lf 1297071879269613592)) (node (lf 1564735) (lf 6862900449926877265948) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1071944680231256096) (lf 16443613413) (lf 16443613413)) (node (lf 3326235) (lf 882782498147827724) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122313) (lf 3539287) (lf 107756837699598) (lf 1122313)) (node (lf 10920724719606218145800) (lf 1026926277485690944) (lf 8707854102468317904964) (lf 10920724719606218145800)) (node (lf 1925259) (lf 1135039058096914462) (lf 1925259) (lf 1925259)) (node (lf 69826438324271) (lf 1112511166905303108) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 954862087519223940) (lf 94567664803884) (lf 882790197950447642) (lf 954862087519223940)) (node (lf 106114751783085) (lf 1117019164512288870) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711950551) (lf 1135030264285593664) (lf 16711950551) (lf 16711950551)) (node (lf 991351) (lf 7231862342004387381256) (lf 991351) (lf 991351))) (node (node (lf 10478164998020239958028) (lf 109964250284060) (lf 11006509092) (lf 10478164998020239958028)) (node (lf 4362543145) (lf 131954281414720) (lf 4362543145) (lf 4362543145)) (node (lf 123710025195735) (lf 1112510063635562508) (lf 123710025195735) (lf 123710025195735)) (node (lf 9408965512754617893054) (lf 693631313797922828) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123705863905425) (lf 123158389948460) (lf 122058944790596) (lf 123705863905425)) (node (lf 17114325179) (lf 7822194192156302082076) (lf 17114325179) (lf 17114325179)) (node (lf 16040911075) (lf 990890335318802468) (lf 16040911075) (lf 16040911075)) (node (lf 3424553) (lf 76974404534284) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 548883) (lf 3506487) (lf 84670985486350) (lf 548883)) (node (lf 55528088969221) (lf 1035923581135798318) (lf 130856782774366) (lf 55528088969221)) (node (lf 106115221553312) (lf 1080966175619760156) (lf 106115221553312) (lf 106115221553312)) (node (lf 16712081577) (lf 655411) (lf 16712081577) (lf 16712081577))) (node (node (lf 1206988890263601156) (lf 3424615) (lf 130850474541070) (lf 1206988890263601156)) (node (lf 26941055082509) (lf 126457260105830) (lf 130850474541126) (lf 26941055082509)) (node (lf 16040845519) (lf 7084387488397454164012) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 120958292590684) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1261025489527685128) (lf 126456924602470) (lf 738678305187987488) (lf 1261025489527685128)) (node (lf 8855234388183685070992) (lf 109961632940060) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1117015867118911640) (lf 806221308240166920) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8523833435) (lf 8707655911099364409352) (lf 8523833435) (lf 8523833435))) (node (node (lf 17044242358287) (lf 109961767116830) (lf 8117450188125295378468) (lf 17044242358287)) (node (lf 1126004372998078618) (lf 6641530511643681980440) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859683) (lf 129754385448974) (lf 1859683) (lf 1859683)) (node (lf 3178761) (lf 738667310071709708) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3195205) (lf 999889283538255886) (lf 1597603)) (node (lf 6641602578041397330052) (lf 1026927929504596020) (lf 990888681219424304) (lf 6641602578041397330052)) (node (lf 8412670170696942895236) (lf 9150620974244193681436) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726115) (lf 2023552) (lf 15906726115) (lf 15906726115))) (node (node (lf 97317584773261) (lf 3473779) (lf 8781388854094412939290) (lf 97317584773261)) (node (lf 129754184654988) (lf 123159665205334) (lf 129754184654988) (lf 129754184654988)) (node (lf 12544308438262509879364) (lf 9372062976718496792620) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007251) (lf 693629111150690312) (lf 2007251) (lf 2007251))) (node (node (lf 1515673) (lf 783709907374686232) (lf 792721500716531744) (lf 1515673)) (node (lf 11363716797751741530148) (lf 783720902826508332) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 1071931486091722760) (lf 14698569883) (lf 14698569883)) (node (lf 68727731888189) (lf 1062924286098538504) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 999903581619609754) (lf 864783496760524840) (lf 8781641061171104284708) (lf 999903581619609754)) (node (lf 68723839311917) (lf 1008908581313396760) (lf 68723839311917) (lf 68723839311917)) (node (lf 64328208785445) (lf 12013797408) (lf 64328208785445) (lf 64328208785445)) (node (lf 3358995) (lf 7231916387398939181068) (lf 3358995) (lf 3358995)))) (node (node (node (lf 1351813) (lf 3293521) (lf 96761721257998) (lf 1351813)) (node (lf 8486285992611741450374) (lf 1116994971498381370) (lf 130849266253884) (lf 8486285992611741450374)) (node (lf 1679555) (lf 9150395795362336374814) (lf 1679555) (lf 1679555)) (node (lf 139104396091565) (lf 1071953475719815216) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14161240211) (lf 3473791) (lf 8191147086930162090010) (lf 14161240211)) (node (lf 130853696299174) (lf 138553498624124) (lf 130853696299174) (lf 130853696299174)) (node (lf 1761367) (lf 9150422829054728552500) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 6051252706886319079432) (lf 7852564533) (lf 7852564533))) (node (node (lf 1286173) (lf 1134990678310223896) (lf 1071944679627030560) (lf 1286173)) (node (lf 1564839) (lf 131953476108340) (lf 1564839) (lf 1564839)) (node (lf 8265136760400524181660) (lf 135799081762828) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023824959) (lf 990868890009583628) (lf 70927023824959) (lf 70927023824959))) (node (node (lf 106113677910169) (lf 1135014319756378152) (lf 11812208688) (lf 106113677910169)) (node (lf 8523358271) (lf 9150296715071022415900) (lf 8523358271) (lf 8523358271)) (node (lf 16443547813) (lf 792723702357032996) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 8781532961585907662860) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110511187370119) (lf 3195229) (lf 1071964470836232206) (lf 110511187370119)) (node (lf 97318121824393) (lf 131954281373760) (lf 8781650085962545086532) (lf 97318121824393)) (node (lf 13758931085) (lf 6862999535715749363752) (lf 13758931085) (lf 13758931085)) (node (lf 13503584176538449985582) (lf 12013142086) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 2080579607) (lf 107214464483380) (lf 84670985846810) (lf 2080579607)) (node (lf 97318524493969) (lf 136355549110392) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711868569) (lf 16107962568) (lf 16711868569) (lf 16711868569)) (node (lf 2040055) (lf 8707601867903835865096) (lf 2040055) (lf 2040055))) (node (node (lf 10537361549) (lf 123155772432412) (lf 130852890460196) (lf 10537361549)) (node (lf 8120639529) (lf 15034024080) (lf 8120639529) (lf 8120639529)) (node (lf 123710025097375) (lf 1071933684510515212) (lf 123710025097375) (lf 123710025097375)) (node (lf 70926889590849) (lf 8781343810401557757964) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8264866511433774596240) (lf 131954482970668) (lf 655430) (lf 8264866511433774596240)) (node (lf 9371810785588751483038) (lf 9297933718055750565916) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16711999717) (lf 1071946878650048548) (lf 16711999717) (lf 16711999717)) (node (lf 3440943) (lf 990868892426141708) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 87964957016078) (lf 1204357)) (node (lf 88255274414894044026257412) (lf 1116988374428614702) (lf 882802288551755824) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 123158725361692) (lf 1728707) (lf 1728707)) (node (lf 1117024664420122792) (lf 14765416540) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 95118293082253) (lf 3178861) (lf 720660608143589402) (lf 95118293082253)) (node (lf 59926672416781) (lf 136352864755832) (lf 120954869743696) (lf 59926672416781)) (node (lf 22549241934) (lf 9150449846254446313516) (lf 22549241934) (lf 22549241934)) (node (lf 16175177905) (lf 6051162634893771505672) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261038684137005064) (lf 136352529252472) (lf 738678308409212960) (lf 1261038684137005064)) (node (lf 434227) (lf 1116978479159509020) (lf 434227) (lf 434227)) (node (lf 8255152219) (lf 806234502379896840) (lf 8255152219) (lf 8255152219)) (node (lf 16980599019) (lf 990866690986704904) (lf 16980599019) (lf 16980599019))) (node (node (lf 86441664369572614550798358) (lf 131951999672350) (lf 90165322760228) (lf 86441664369572614550798358)) (node (lf 35738222026781) (lf 9297861658262689251352) (lf 35738222026781) (lf 35738222026781)) (node (lf 7181492323) (lf 12013748250) (lf 7181492323) (lf 7181492323)) (node (lf 3178765) (lf 8781388846397831544844) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 11811553294) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 1116999922052169780) (lf 8707854091473201627184) (lf 8412526040113556504708)) (node (lf 12027736546106338197510) (lf 9298275991627431346204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941613) (lf 96761721282608) (lf 1941613) (lf 1941613))) (node (node (lf 96766755176584) (lf 3375481) (lf 107762474844186) (lf 96766755176584)) (node (lf 26941189316623) (lf 1117010368419266646) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916741) (lf 9150422825756193669166) (lf 14295916741) (lf 14295916741)) (node (lf 2056403) (lf 74770817335304) (lf 2056403) (lf 2056403))) (node (node (lf 12416393353) (lf 864774700667502616) (lf 1062937480237908000) (lf 12416393353)) (node (lf 466983) (lf 954857688666898476) (lf 466983) (lf 466983)) (node (lf 51133398294557) (lf 806229005090111500) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 990866693402886152) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18144022470681) (lf 954870334661230632) (lf 999889285820432420) (lf 18144022470681)) (node (lf 68723570810909) (lf 1026943870544150552) (lf 68723570810909) (lf 68723570810909)) (node (lf 13134604253569890156580) (lf 87968916668448) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424537) (lf 8191147079233580695564) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1006706695) (lf 3473749) (lf 1062946276330831886) (lf 1006706695)) (node (lf 26940786663433) (lf 1144021520219095098) (lf 107757508804676) (lf 26940786663433)) (node (lf 1695939) (lf 1008923974879068190) (lf 1695939) (lf 1695939)) (node (lf 9298240007368016167116) (lf 135802839924796) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295474329) (lf 83572548526104) (lf 84667093450778) (lf 14295474329)) (node (lf 1450033) (lf 131956697292900) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 1117002671233892410) (lf 14967038163) (lf 14967038163)) (node (lf 16712114357) (lf 720650712538939400) (lf 16712114357) (lf 16712114357))) (node (node (lf 33537051025421) (lf 756690508633669660) (lf 8781650066171335786528) (lf 33537051025421)) (node (lf 2023591) (lf 123157785739322) (lf 2023591) (lf 2023591)) (node (lf 9298167940976408625308) (lf 1112496869495832588) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 115457101795695841518534718) (lf 76974403993612) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123708011454623) (lf 878304193461829676) (lf 14764703804) (lf 123708011454623)) (node (lf 4228243487) (lf 8486258964412544385052) (lf 4228243487) (lf 4228243487)) (node (lf 130307497435301) (lf 882795691481915428) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277089) (lf 999876089399001100) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7379382255801213173892) (lf 3162463) (lf 122052099489806) (lf 7379382255801213173892)) (node (lf 97318121808009) (lf 1135012668542779456) (lf 122052099571782) (lf 97318121808009)) (node (lf 1062970472097415308) (lf 9297996775047603634216) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192058063) (lf 129749620408371) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 5838725143) (lf 107215269789760) (lf 8191345245313766752282) (lf 5838725143)) (node (lf 132503030849681) (lf 139654083887115) (lf 132503030849681) (lf 132503030849681)) (node (lf 16711852233) (lf 1135039061855010902) (lf 16711852233) (lf 16711852233)) (node (lf 2039929) (lf 9127297032) (lf 2039929) (lf 2039929))) (node (node (lf 14832378013) (lf 131954482839580) (lf 792723699739787300) (lf 14832378013)) (node (lf 12416622745) (lf 123159664787542) (lf 12416622745) (lf 12416622745)) (node (lf 140202699579551) (lf 76974404296716) (lf 140202699579551) (lf 140202699579551)) (node (lf 1729453183732744256) (lf 6493974566855176880140) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 1335331) (lf 1135014320024813612) (lf 15972810822) (lf 1335331)) (node (lf 70922862567473) (lf 9297942725255005323292) (lf 70922862567473) (lf 70922862567473)) (node (lf 16175128777) (lf 12013928496) (lf 16175128777) (lf 16175128777)) (node (lf 3211569) (lf 8781713105571002810380) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 155653) (lf 3473717) (lf 792718200033984526) (lf 155653)) (node (lf 1351717) (lf 864786795295408174) (lf 15972810832) (lf 1351717)) (node (lf 106115691323553) (lf 8486313007608072929308) (lf 106115691323553) (lf 106115691323553)) (node (lf 16712081637) (lf 974908) (lf 16712081637) (lf 16712081637))) (node (node (lf 106507) (lf 3514795) (lf 999920069864292366) (lf 106507)) (node (lf 101716705222793) (lf 116561655914580) (lf 1062970465587003462) (lf 101716705222793)) (node (lf 5436465167) (lf 1117015864165466152) (lf 5436465167) (lf 5436465167)) (node (lf 140203773452463) (lf 129749620490291) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546503) (lf 117660831580246) (lf 8781650062872800903194) (lf 10671546503)) (node (lf 132504104607917) (lf 1144050657881211000) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950489) (lf 139654084690046) (lf 16711950489) (lf 16711950489)) (node (lf 2040053) (lf 122054918258696) (lf 2040053) (lf 2040053))) (node (node (lf 18144022454295) (lf 1144021518205829148) (lf 882795691481989156) (lf 18144022454295)) (node (lf 1531963) (lf 138553498665084) (lf 1531963) (lf 1531963)) (node (lf 9371954918370892693662) (lf 90163376324622) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3326211) (lf 8191075021639542636556) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3309885) (lf 11006148622) (lf 1335431)) (node (lf 99517413531813) (lf 878304193998700596) (lf 8707746005082144538672) (lf 99517413531813)) (node (lf 1459212463387459588) (lf 1035951070067343388) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925227) (lf 15838576691) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980976582794) (lf 3342701) (lf 6493992588950267789338) (lf 7527046286980976582794)) (node (lf 97318390243469) (lf 139651400097918) (lf 1071977666184069212) (lf 97318390243469)) (node (lf 5704933395) (lf 1008923975818592300) (lf 5704933395) (lf 5704933395)) (node (lf 811091) (lf 630578719320277000) (lf 811091) (lf 811091))) (node (node (lf 10805780631) (lf 702645114081869848) (lf 10738073632) (lf 10805780631)) (node (lf 1532083) (lf 131951999713310) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 16577003528) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 8707745983091911983112) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326807) (lf 1144021518340046878) (lf 990882084149657636) (lf 122606352326807)) (node (lf 33539064438813) (lf 6862972505321892069400) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 135800021286938) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 9395814412) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 14764703758) (lf 9463472261)) (node (lf 6912548903) (lf 109963646165050) (lf 107756837699644) (lf 6912548903)) (node (lf 13490495625) (lf 6420241643651337650206) (lf 13490495625) (lf 13490495625)) (node (lf 1639370194860933164) (lf 98418102501424) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1812127763) (lf 3539321) (lf 129752707727386) (lf 1812127763)) (node (lf 61027123585039) (lf 126458870718566) (lf 61027123585039) (lf 61027123585039)) (node (lf 1810645) (lf 9298194936729743179822) (lf 1810645) (lf 1810645)) (node (lf 8121131109) (lf 84671522357256) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590957989897477251082) (lf 123155503996952) (lf 882793496485330976) (lf 85232590957989897477251082)) (node (lf 1564857) (lf 1135001673762045996) (lf 1564857) (lf 1564857)) (node (lf 12839492372788973043740) (lf 9395658764) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1139548161054703836) (lf 693631310173945868) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1297054836638056472) (lf 1035920282600914984) (lf 107763951239216) (lf 1297054836638056472)) (node (lf 95509714830349899919622172) (lf 1144046256949018648) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 130307497681093) (lf 1062937480976498720) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195163) (lf 990868890009960460) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 122052099407886) (lf 10134560903)) (node (lf 10920724719606218145828) (lf 963877535526600768) (lf 990899676335702084) (lf 10920724719606218145828)) (node (lf 1925315) (lf 8486529181489698734110) (lf 1925315) (lf 1925315)) (node (lf 9298240007367613317292) (lf 130849870561340) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 954848893111255172) (lf 107212988088350) (lf 8117450182627737239578) (lf 954848893111255172)) (node (lf 1369121227842879528) (lf 1144039662764933220) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711868629) (lf 123158725656640) (lf 16711868629) (lf 16711868629)) (node (lf 16443547829) (lf 90169080578056) (lf 16443547829) (lf 16443547829))) (node (node (lf 51131384602653) (lf 878304192388087836) (lf 11006345252) (lf 51131384602653)) (node (lf 3825639465) (lf 954868683783176256) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357382577635406) (lf 98415686582284) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 1148555360443678910) (lf 693631312455745548) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 123705863938193) (lf 963877534184423468) (lf 13153910852) (lf 123705863938193)) (node (lf 17114341567) (lf 6862963500321660567580) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 98417297195044) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309861) (lf 999876089399083020) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286727) (lf 3408183) (lf 999883785980035086) (lf 286727)) (node (lf 29140078370853) (lf 123156980391982) (lf 130856648556636) (lf 29140078370853)) (node (lf 106115624272032) (lf 900822190524940316) (lf 106115624272032) (lf 106115624272032)) (node (lf 16711983273) (lf 573491) (lf 16711983273) (lf 16711983273))) (node (node (lf 1269899) (lf 3539301) (lf 1071978764487606286) (lf 1269899)) (node (lf 6789194545579406164104) (lf 15034024131) (lf 1071978764487606342) (lf 6789194545579406164104)) (node (lf 7449862223) (lf 7084360466799689891884) (lf 7449862223) (lf 7449862223)) (node (lf 8855513644349823500462) (lf 8590590003) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1253401) (lf 125353990381668) (lf 6493992592248802672672) (lf 1253401)) (node (lf 132503030800529) (lf 109961364504600) (lf 132503030800529) (lf 132503030800529)) (node (lf 1117015867253227672) (lf 1144052859924365436) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615723) (lf 7231916385199915925512) (lf 8389615723) (lf 8389615723))) (node (node (lf 18144022421519) (lf 783713205909569566) (lf 1071946878650122276) (lf 18144022421519)) (node (lf 138001528610971) (lf 138554572406908) (lf 138001528610971) (lf 138001528610971)) (node (lf 15101321377) (lf 96760446189582) (lf 15101321377) (lf 15101321377)) (node (lf 3514795) (lf 738667308729532428) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 3440961) (lf 90164651393038) (lf 1597579)) (node (lf 99517413499013) (lf 109964250480692) (lf 999895880608301104) (lf 99517413499013)) (node (lf 8412670172896167502018) (lf 8486529180390187106332) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449960547) (lf 15972810803) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961593105864873598986) (lf 3482023) (lf 738675006653104154) (lf 9961593105864873598986)) (node (lf 96768634421388) (lf 131955624009812) (lf 96768634421388) (lf 96768634421388)) (node (lf 1744981) (lf 1135039059036438572) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 8707493781512778776584) (lf 2023669) (lf 2023669))) (node (node (lf 1319065) (lf 878294296514854936) (lf 130852622024736) (lf 1319065)) (node (lf 64325255864357) (lf 109962438246440) (lf 64325255864357) (lf 64325255864357)) (node (lf 14967070931) (lf 74774777298952) (lf 14967070931) (lf 14967070931)) (node (lf 2072701) (lf 74775381196808) (lf 2072701) (lf 2072701))) (node (node (lf 855771900802187414) (lf 878300894658461736) (lf 90168544067620) (lf 855771900802187414)) (node (lf 35738221977629) (lf 9150395792063801491480) (lf 35738221977629) (lf 35738221977629)) (node (lf 64328745918533) (lf 738678303241830432) (lf 64328745918533) (lf 64328745918533)) (node (lf 3260687) (lf 129751768203276) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1155205) (lf 3211601) (lf 1048590) (lf 1155205)) (node (lf 11745419399) (lf 1035930178205564986) (lf 107760730013756) (lf 11745419399)) (node (lf 876635) (lf 6862999530218191224862) (lf 876635) (lf 876635)) (node (lf 139104396091627) (lf 1112511165563125808) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1269907) (lf 3416479) (lf 792718201510559770) (lf 1269907)) (node (lf 131404458762415) (lf 16107962563) (lf 131404458762415) (lf 131404458762415)) (node (lf 134705007206597) (lf 1008908583192444980) (lf 134705007206597) (lf 134705007206597)) (node (lf 8389566549) (lf 8707556831907562078216) (lf 8389566549) (lf 8389566549))) (node (node (lf 8043618172539944263818) (lf 131954482806808) (lf 990879885126402080) (lf 8043618172539944263818)) (node (lf 1564851) (lf 864790094165835828) (lf 1564851) (lf 1564851)) (node (lf 139103322218653) (lf 792710503654096908) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 76969840590860) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357631633) (lf 1116985075893731368) (lf 122057602613296) (lf 88521357631633)) (node (lf 4362592315) (lf 1008893188418813980) (lf 4362592315) (lf 4362592315)) (node (lf 15906676933) (lf 12013830180) (lf 15906676933) (lf 15906676933)) (node (lf 3375389) (lf 8117450174931155845132) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061028098481635332) (lf 3391835) (lf 107757508788238) (lf 9740061028098481635332)) (node (lf 10920724719606218129416) (lf 1026927930309902400) (lf 8781641078763290329156) (lf 10920724719606218129416)) (node (lf 8634058124478226382986) (lf 6641611585233067819048) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 69826438291503) (lf 1112519962998456388) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 954862087519273092) (lf 107213927612460) (lf 84667764621338) (lf 954862087519273092)) (node (lf 97318524526737) (lf 1135033559263707238) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101255833) (lf 1135039060378615872) (lf 15101255833) (lf 15101255833)) (node (lf 1040503) (lf 738665111048454152) (lf 1040503) (lf 1040503))) (node (node (lf 10805813403) (lf 954848892238331932) (lf 120957285662756) (lf 10805813403)) (node (lf 4362543129) (lf 1116998270368809024) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862875) (lf 999876089398845452) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023841401) (lf 8117261023746805940236) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 123708011454617) (lf 1026927928967725100) (lf 129755526299716) (lf 123708011454617)) (node (lf 12819226783) (lf 1008900885000323100) (lf 12819226783) (lf 12819226783)) (node (lf 16040911015) (lf 1112510065246175268) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 8191345237617185357836) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 738678302235164686) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1035935128356700206) (lf 130857722298476) (lf 55528894341157)) (node (lf 565315) (lf 900825489059872796) (lf 565315) (lf 565315)) (node (lf 16174882985) (lf 1466448) (lf 16174882985) (lf 16174882985))) (node (node (lf 1206988891270258698) (lf 3457383) (lf 87971265249306) (lf 1206988891270258698)) (node (lf 59926672416805) (lf 126457260564582) (lf 999920069864292432) (lf 59926672416805)) (node (lf 15973728463) (lf 1080966176693501996) (lf 15973728463) (lf 15973728463)) (node (lf 16175194349) (lf 130850474614894) (lf 16175194349) (lf 16175194349))) (node (node (lf 1261038684137005078) (lf 16107307147) (lf 8117306070738196004896) (lf 1261038684137005078)) (node (lf 8855301943827497287824) (lf 954848892573876252) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1794139) (lf 630578722608611336) (lf 1794139) (lf 1794139)) (node (lf 8255266875) (lf 8781442887394336833544) (lf 8255266875) (lf 8255266875))) (node (node (lf 52228882915343) (lf 963857191004717086) (lf 8191237164420267802660) (lf 52228882915343)) (node (lf 137451504287898) (lf 8412417942723020161048) (lf 137451504287898) (lf 137451504287898)) (node (lf 6913040483) (lf 129750358917134) (lf 6913040483) (lf 6913040483)) (node (lf 3211529) (lf 8117306059743079727116) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 1062939679260966926) (lf 7158066364012550996100)) (node (lf 8412526040113757855906) (lf 1035935128759353396) (lf 999895880608383024) (lf 8412526040113757855906)) (node (lf 8412670172895966150788) (lf 9298194926834138529820) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846266603) (lf 882802288551682096) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773257) (lf 3506547) (lf 738675009874329626) (lf 97317584773257)) (node (lf 129753983254668) (lf 1026938375871692886) (lf 129753983254668) (lf 129753983254668)) (node (lf 1531287651155091538) (lf 9372080991117006307372) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2007219) (lf 738665108095483912) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349897) (lf 810731505138958360) (lf 8707655924293503942688) (lf 101715631349897)) (node (lf 12416622757) (lf 837764098355052588) (lf 12416622757) (lf 12416622757)) (node (lf 16846119067) (lf 76969236611084) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 1071931485487497224) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 999903581619609750) (lf 878307491728326696) (lf 990882086565675044) (lf 999903581619609750)) (node (lf 68723839311901) (lf 8412553050711841521688) (lf 68723839311901) (lf 68723839311901)) (node (lf 13134604257418382426180) (lf 10738393120) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391763) (lf 792710504929165324) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1613957) (lf 3342673) (lf 96762392346638) (lf 1613957)) (node (lf 1384489) (lf 1116999922454822970) (lf 1062970465587003452) (lf 1384489)) (node (lf 1794253) (lf 8412553054010376405022) (lf 1794253) (lf 1794253)) (node (lf 132507057627309) (lf 107756703416371) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12147957907) (lf 3178881) (lf 8707655920994969059354) (lf 12147957907)) (node (lf 130854635831471) (lf 138553499082876) (lf 130854635831471) (lf 130854635831471)) (node (lf 52232641470535) (lf 900825490670485556) (lf 52232641470535) (lf 52232641470535)) (node (lf 7852433461) (lf 87970057289736) (lf 7852433461) (lf 7852433461))) (node (node (lf 18143888236557) (lf 1135014318682636312) (lf 87969520812064) (lf 18143888236557)) (node (lf 1564823) (lf 864793392700719162) (lf 1564823) (lf 1564823)) (node (lf 9298167940976811344028) (lf 882782497342382092) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023726687) (lf 999876089398542348) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123705863954585) (lf 1144021519011135528) (lf 13153894460) (lf 123705863954585)) (node (lf 4228341807) (lf 6346436651858344083484) (lf 4228341807) (lf 4228341807)) (node (lf 15369543845) (lf 90163980427300) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 882782501369053196) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110511187435657) (lf 3277149) (lf 107760730013710) (lf 110511187435657)) (node (lf 11879653543) (lf 131954483134528) (lf 999906878006476868) (lf 11879653543)) (node (lf 15906611405) (lf 8486313014205142695976) (lf 15906611405) (lf 15906611405)) (node (lf 13503584176538181550126) (lf 7986610246) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5838675991) (lf 102264246198330) (lf 990876586591518746) (lf 5838675991)) (node (lf 132503030849705) (lf 136355549569144) (lf 132503030849705) (lf 132503030849705)) (node (lf 15101239497) (lf 138553499123836) (lf 15101239497) (lf 15101239497)) (node (lf 2089207) (lf 8781388844198808289288) (lf 2089207) (lf 2089207))) (node (node (lf 14832345243) (lf 123158389817372) (lf 11006902308) (lf 14832345243)) (node (lf 8120639513) (lf 16107765904) (lf 8120639513) (lf 8120639513)) (node (lf 140202833862815) (lf 1071955127001006092) (lf 140202833862815) (lf 140202833862815)) (node (lf 1729453183866994808) (lf 693631317019148300) (lf 1729453183866994808) (lf 1729453183866994808))) (node (node (lf 8265006124671624773784) (lf 1116987274916986924) (lf 14764703814) (lf 8265006124671624773784)) (node (lf 1581121) (lf 7084333436405832597532) (lf 1581121) (lf 1581121)) (node (lf 15504023753) (lf 1071946879254511652) (lf 15504023753) (lf 15504023753)) (node (lf 3457327) (lf 8707863078881247084556) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 882793492458504206) (lf 1335429)) (node (lf 88255274414894044227608580) (lf 1116999921649516590) (lf 882802288686039088) (lf 88255274414894044227608580)) (node (lf 1859779) (lf 131954818383900) (lf 1859779) (lf 1859779)) (node (lf 1080990369708572840) (lf 16577691740) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 112711552868493) (lf 3195245) (lf 8117288053041151606810) (lf 112711552868493)) (node (lf 33538124849165) (lf 136352865214584) (lf 1062971565098647632) (lf 33538124849165)) (node (lf 22549241934) (lf 9298023798844391161900) (lf 22549241934) (lf 22549241934)) (node (lf 132507124990128) (lf 76974940848136) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805780631) (lf 138548129915004) (lf 96767761055776) (lf 10805780631)) (node (lf 483379) (lf 1134992877669023772) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 738665113665699848) (lf 6241869851) (lf 6241869851)) (node (lf 16980599003) (lf 1062924286098374664) (lf 16980599003) (lf 16980599003))) (node (node (lf 86441664369572614550765582) (lf 131954482855966) (lf 990882084149575716) (lf 86441664369572614550765582)) (node (lf 68723839311931) (lf 1008893188150378520) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504023779) (lf 16577151002) (lf 15504023779) (lf 15504023779)) (node (lf 3195149) (lf 738667313292935180) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 491534) (lf 4630585349)) (node (lf 8412526040113757855876) (lf 1135014320561684532) (lf 8781641067768174051376) (lf 8412526040113757855876)) (node (lf 12027736550504384708614) (lf 6641584558137745408030) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792478821) (lf 98418102419504) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 96767761850508) (lf 3408249) (lf 10335338522) (lf 96767761850508)) (node (lf 34637904994319) (lf 1135024763170685014) (lf 34637904994319) (lf 34637904994319)) (node (lf 1745107) (lf 1080969475362652206) (lf 1745107) (lf 1745107)) (node (lf 2056371) (lf 990866690986328072) (lf 2056371) (lf 2056371))) (node (node (lf 17044376608787) (lf 878307490654584856) (lf 1071944679626866720) (lf 17044376608787)) (node (lf 466967) (lf 123156846215212) (lf 466967) (lf 466967)) (node (lf 68725718556701) (lf 1112473779751305228) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 8707863076682223829000) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 35736342749213) (lf 963877533915988008) (lf 8781713118765142343716) (lf 35736342749213)) (node (lf 68723570745373) (lf 1117015863091724312) (lf 68723570745373) (lf 68723570745373)) (node (lf 13134604257418382180388) (lf 87966299349024) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473689) (lf 8707655913298387664908) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4764803079) (lf 3490133) (lf 1071953475719790606) (lf 4764803079)) (node (lf 31339370061861) (lf 109964048818240) (lf 990899676335620164) (lf 31339370061861)) (node (lf 1794255) (lf 1026943870946803742) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167084) (lf 4698112051) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147957893) (lf 107212585435160) (lf 990876586591354906) (lf 12147957893)) (node (lf 26941189365801) (lf 131956697751652) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430134423) (lf 1035951072080609338) (lf 14430134423) (lf 14430134423)) (node (lf 16980549861) (lf 8117288043145546956808) (lf 16980549861) (lf 16980549861))) (node (node (lf 51129237069837) (lf 878294296783290396) (lf 8781713116566119088160) (lf 51129237069837)) (node (lf 2023575) (lf 131953878761530) (lf 2023575) (lf 2023575)) (node (lf 1826911) (lf 76970511982604) (lf 1826911) (lf 1826911)) (node (lf 140204578824415) (lf 5903651734897633214476) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88521223381137) (lf 864785695783780396) (lf 14898937916) (lf 88521223381137)) (node (lf 8523341855) (lf 9150341751067296202780) (lf 8523341855) (lf 8523341855)) (node (lf 134705543946405) (lf 882803944261713956) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326241) (lf 1062926485121712140) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7379454313395251101828) (lf 3211615) (lf 129749620408334) (lf 7379454313395251101828)) (node (lf 11879653541) (lf 1135014321366990912) (lf 129749620490310) (lf 11879653541)) (node (lf 1695823) (lf 9298023796645367906344) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 129750358917190) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671562903) (lf 13422952587) (lf 8707854079378573721626) (lf 10671562903)) (node (lf 106114751766697) (lf 139654083993726) (lf 106114751766697) (lf 106114751766697)) (node (lf 14295834777) (lf 1135032465456332900) (lf 14295834777) (lf 14295834777)) (node (lf 1693423836756623476) (lf 107761266884616) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 121506840682637) (lf 1116978478823964700) (lf 8117360116132747804708) (lf 121506840682637)) (node (lf 16711622837) (lf 125359359131748) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918371161194702) (lf 98415686975500) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3162371) (lf 720652910220017676) (lf 3162371) (lf 3162371))) (node (node (lf 10699552943005363372067) (lf 1144021519279570988) (lf 1048646) (lf 10699552943005363372067)) (node (lf 70922862567457) (lf 6862999529118679597084) (lf 70922862567457) (lf 70922862567457)) (node (lf 16175128745) (lf 11812134960) (lf 16175128745) (lf 16175128745)) (node (lf 3309873) (lf 1062926486464200716) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 84666422083598) (lf 286725)) (node (lf 24741763391523) (lf 878307492130979886) (lf 1048656) (lf 24741763391523)) (node (lf 106115288670369) (lf 1080962877084827676) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175112393) (lf 2023484) (lf 16175112393) (lf 16175112393))) (node (node (lf 122891) (lf 3375461) (lf 1062970465587003406) (lf 122891)) (node (lf 12416589993) (lf 117661167083606) (lf 1071977664975962182) (lf 12416589993)) (node (lf 6375989319) (lf 8486529186987256873000) (lf 6375989319) (lf 6375989319)) (node (lf 131407143362735) (lf 129754385449040) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 14429708439) (lf 15033565323) (lf 8781713113267584204826) (lf 14429708439)) (node (lf 132503030833297) (lf 1144052853146370172) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711753881) (lf 9150621013826612281444) (lf 16711753881) (lf 16711753881)) (node (lf 2039993) (lf 129751499767816) (lf 2039993) (lf 2039993))) (node (node (lf 18144022454287) (lf 756691608145297438) (lf 90164651589668) (lf 18144022454287)) (node (lf 11584834534455804051482) (lf 139653010292862) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9371950412022486253726) (lf 90167939727374) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3416479) (lf 720652914783420428) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597575) (lf 3350935) (lf 792723697592205326) (lf 1597575)) (node (lf 95119098552453) (lf 864790093830291508) (lf 8781532981377116962864) (lf 95119098552453)) (node (lf 1459221259480481796) (lf 131956428996636) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449976939) (lf 15839158380) (lf 7449976939) (lf 7449976939))) (node (node (lf 7527046286980775231620) (lf 3162479) (lf 738675005310926874) (lf 7527046286980775231620)) (node (lf 130304007577765) (lf 123159530528852) (lf 8781713150650979549278) (lf 130304007577765)) (node (lf 6107619411) (lf 131956429127724) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 630578719991365640) (lf 811059) (lf 811059))) (node (node (lf 10268893321) (lf 878287699444989976) (lf 120957017227296) (lf 10268893321)) (node (lf 1466531) (lf 774711504548495400) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 98415418064904) (lf 14832853203) (lf 14832853203)) (node (lf 16846250171) (lf 8781532959386884407304) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365609119) (lf 878296496611885096) (lf 999889283538616356) (lf 122608365609119)) (node (lf 68723570860077) (lf 7896017195049270280216) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930162520133) (lf 1112510064575086618) (lf 59930162520133) (lf 59930162520133)) (node (lf 3162383) (lf 9395896332) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1122437) (lf 3293515) (lf 14898937870) (lf 1122437)) (node (lf 6912598055) (lf 109964250529850) (lf 990899676335603772) (lf 6912598055)) (node (lf 1646729) (lf 7084324430306089467934) (lf 1646729) (lf 1646729)) (node (lf 1639378441399517228) (lf 96765009854512) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 5570256915) (lf 3187075) (lf 130852219371546) (lf 5570256915)) (node (lf 11142112670088899641358) (lf 126458871177318) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 16443416773) (lf 1144046258425413678) (lf 16443416773) (lf 16443416773)) (node (lf 8121131093) (lf 693629113432489992) (lf 8121131093) (lf 8121131093))) (node (node (lf 102815008792731) (lf 123158389784600) (lf 87966299504672) (lf 102815008792731)) (node (lf 1515687) (lf 837765197866680366) (lf 1515687) (lf 1515687)) (node (lf 1567320846287667228) (lf 12013633548) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 139105000128748) (lf 738667307118739468) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1297071879269629980) (lf 1035935127954047016) (lf 11811733552) (lf 1297071879269629980)) (node (lf 95509714816837451367415836) (lf 6198817663272125448220) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 130307497681061) (lf 1112518861070893088) (lf 130307497681061) (lf 130307497681061)) (node (lf 3244315) (lf 1071933684510588940) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11208302727) (lf 3473751) (lf 129749620326414) (lf 11208302727)) (node (lf 10920688686960707141640) (lf 123158188351552) (lf 1062957271447371844) (lf 10920688686960707141640)) (node (lf 1925339) (lf 9150620975343705309214) (lf 1925339) (lf 1925339)) (node (lf 1957999) (lf 107764152664132) (lf 1957999) (lf 1957999))) (node (node (lf 954862087519273106) (lf 92368641548328) (lf 8707745992987516633114) (lf 954862087519273106)) (node (lf 1369129474381430828) (lf 131956831510630) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14430150809) (lf 1144024269400817728) (lf 14430150809) (lf 14430150809)) (node (lf 16443416757) (lf 6493992579054663139336) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569869) (lf 878307490923020316) (lf 107763145932836) (lf 51131384569869)) (node (lf 3825639449) (lf 1026926277821235264) (lf 3825639449) (lf 3825639449)) (node (lf 12913148743045081579550) (lf 135799081926668) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 1148555360443547838) (lf 7231817308207136849932) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123708011454621) (lf 123156845395979) (lf 13153992772) (lf 123708011454621)) (node (lf 12819325103) (lf 7084324429206577840156) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219110) (lf 90167940087844) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375401) (lf 1062926485121794060) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 1062934181702746126) (lf 548871)) (node (lf 55528357437477) (lf 123158389964846) (lf 14764998748) (lf 55528357437477)) (node (lf 106115624206496) (lf 1008908581581832220) (lf 106115624206496) (lf 106115624206496)) (node (lf 15369576617) (lf 1466438) (lf 15369576617) (lf 15369576617))) (node (node (lf 1155085) (lf 3359079) (lf 1071986461069115406) (lf 1155085)) (node (lf 1417261) (lf 125357748478052) (lf 122054381387846) (lf 1417261)) (node (lf 6375989263) (lf 1008905284120641580) (lf 6375989263) (lf 6375989263)) (node (lf 9372026984762365821102) (lf 12013535312) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 18143619768329) (lf 125357412974692) (lf 738678303845810208) (lf 18143619768329)) (node (lf 132504104607889) (lf 756690508969213980) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117010369560772760) (lf 98415686901772) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8389615707) (lf 792708306576998408) (lf 8389615707) (lf 8389615707))) (node (node (lf 34636831121423) (lf 837756401438113822) (lf 882795691616272420) (lf 34636831121423)) (node (lf 104466155454618) (lf 139654084034686) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101304993) (lf 12013060110) (lf 15101304993) (lf 15101304993)) (node (lf 3547567) (lf 7231862344203410636812) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3547567) (lf 90165322481678) (lf 1335443)) (node (lf 125906229502117) (lf 123157383045172) (lf 1062946276331012144) (lf 125906229502117)) (node (lf 7822338331541218279556) (lf 9150611967044938924060) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8255299691) (lf 15973376110) (lf 8255299691) (lf 8255299691))) (node (node (lf 88520417976457) (lf 3359091) (lf 8117306067439661121562) (lf 88520417976457)) (node (lf 129754184655012) (lf 1117009268907638868) (lf 129754184655012) (lf 129754184655012)) (node (lf 51132995625029) (lf 1144046258291195948) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056437) (lf 8781280757807751200776) (lf 2056437) (lf 2056437))) (node (node (lf 12416393353) (lf 774702708119928856) (lf 10738466848) (lf 12416393353)) (node (lf 93091568025198314593337380) (lf 123156577779752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16846151899) (lf 135798813491208) (lf 16846151899) (lf 16846151899)) (node (lf 70926889607277) (lf 990866690986868744) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 999887088878043286) (lf 837761898996252712) (lf 8191345250811324891172) (lf 999887088878043286)) (node (lf 68723839311925) (lf 9297969744653746339864) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918501) (lf 738678307805233184) (lf 64328745918501) (lf 64328745918501)) (node (lf 3293455) (lf 130851279847436) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3244369) (lf 96761050169358) (lf 11074117765)) (node (lf 15503581351) (lf 131953878720570) (lf 120952453644348) (lf 15503581351)) (node (lf 12175328519692063621130) (lf 1008905283181117470) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091621) (lf 1062946276330856496) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1728659) (lf 3383707) (lf 792718202181648410) (lf 1728659)) (node (lf 104465417232550) (lf 136354475368568) (lf 104465417232550) (lf 104465417232550)) (node (lf 14832804037) (lf 8412553066105004310580) (lf 14832804037) (lf 14832804037)) (node (lf 8389566517) (lf 8781343808202534502408) (lf 8389566517) (lf 8389566517))) (node (node (lf 8043618171440365453450) (lf 1116976279800709144) (lf 999887084515360800) (lf 8043618171440365453450)) (node (lf 1466535) (lf 109963243552820) (lf 1466535) (lf 1466535)) (node (lf 139103053717661) (lf 792710508217499660) (lf 139103053717661) (lf 139103053717661)) (node (lf 139104597410012) (lf 882782497342078988) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 106113677910173) (lf 1116999921246863400) (lf 129754184122416) (lf 106113677910173)) (node (lf 4362592303) (lf 8486213928416270598172) (lf 4362592303) (lf 4362592303)) (node (lf 15906676901) (lf 11006828580) (lf 15906676901) (lf 15906676901)) (node (lf 3490077) (lf 8191237151226128269324) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1188963496369373188) (lf 3539291) (lf 990899676335603726) (lf 1188963496369373188)) (node (lf 92919941079177) (lf 1035933476740448320) (lf 990899678751719492) (lf 92919941079177)) (node (lf 14832738501) (lf 6862972514117985091624) (lf 14832738501) (lf 14832738501)) (node (lf 13503584176538450182222) (lf 107764153057348) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1237015) (lf 95667176431662) (lf 990876586591436826) (lf 1237015)) (node (lf 132503030849709) (lf 1135033563021803622) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711868617) (lf 1144046259633373248) (lf 16711868617) (lf 16711868617)) (node (lf 974951) (lf 8117306057544056471560) (lf 974951) (lf 974951))) (node (node (lf 88521223397517) (lf 954870333855924252) (lf 122056797306916) (lf 88521223397517)) (node (lf 8120705081) (lf 1135012668878323776) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862871) (lf 999876091076919308) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841345) (lf 8191048000041778364428) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123708011454609) (lf 1035935128222482476) (lf 130855037943876) (lf 123708011454609)) (node (lf 17114325167) (lf 8412490002516081475612) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846502) (lf 1112511164757819428) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3522857) (lf 8707854071681992327180) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 10737680398) (lf 1106053)) (node (lf 88255274414894044227608610) (lf 131953073414190) (lf 15838740588) (lf 88255274414894044227608610)) (node (lf 581699) (lf 1080969474154692636) (lf 581699) (lf 581699)) (node (lf 16711753897) (lf 974928) (lf 16711753897) (lf 16711753897))) (node (node (lf 9887652997285959254020) (lf 3506535) (lf 720660606801412122) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 16107765899) (lf 1062970465587003472) (lf 33538393350157)) (node (lf 22549241934) (lf 900825490133614636) (lf 22549241934) (lf 22549241934)) (node (lf 132507192107185) (lf 630578715562180616) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261038683667218440) (lf 16107724944) (lf 8707601881097975398432) (lf 1261038683667218440)) (node (lf 8855301943827363070096) (lf 123155772473372) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6376104027) (lf 1112466082901360648) (lf 6376104027) (lf 6376104027)) (node (lf 8255135803) (lf 882780298319200264) (lf 8255135803) (lf 8255135803))) (node (node (lf 52228882882575) (lf 123155906650142) (lf 8781532974780047196196) (lf 52228882882575)) (node (lf 35738222026805) (lf 8486204919017992585240) (lf 35738222026805) (lf 35738222026805)) (node (lf 7181475939) (lf 135805524606990) (lf 7181475939) (lf 7181475939)) (node (lf 3227913) (lf 8191093036038052151308) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1071946878649925646) (lf 1089541)) (node (lf 8412490009117514285188) (lf 131953476067380) (lf 1062946276331094064) (lf 8412490009117514285188)) (node (lf 12027736550504854511682) (lf 1135039057962696732) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943843) (lf 882802291974373424) (lf 16040943843) (lf 16040943843))) (node (node (lf 792721505079361672) (lf 3539315) (lf 96767358402586) (lf 792721505079361672)) (node (lf 1062946280693858444) (lf 131955757768790) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531287650685304900) (lf 8486313017503677579310) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2056439) (lf 9126920200) (lf 2056439) (lf 2056439))) (node (node (lf 10805780617) (lf 837753102903230488) (lf 882793492458733600) (lf 10805780617)) (node (lf 16443154597) (lf 864785696119324716) (lf 16443154597) (lf 16443154597)) (node (lf 1810525) (lf 98415686041612) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 74775381278728) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 999903581552459926) (lf 109962438205480) (lf 8707863092075386617892) (lf 999903581552459926)) (node (lf 33538661785629) (lf 9150422813661565763608) (lf 33538661785629) (lf 33538661785629)) (node (lf 13134604257418382426148) (lf 16577200160) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3375385) (lf 792710505600253964) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3375445) (lf 990888681219162126) (lf 13221798021)) (node (lf 26940786663461) (lf 1135009370007896122) (lf 1071977664975962172) (lf 26940786663461)) (node (lf 1925325) (lf 9150422816960100646942) (lf 1925325) (lf 1925325)) (node (lf 139104127590573) (lf 107764152565820) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12147990675) (lf 3277185) (lf 8781442897289941483546) (lf 12147990675)) (node (lf 1071961176731410598) (lf 139653010251902) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12618104422856248672278) (lf 9150620987438333214772) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980582645) (lf 6493974564656153624584) (lf 16980582645) (lf 16980582645))) (node (node (lf 33537319477275) (lf 1143997877564981272) (lf 990879887542419488) (lf 33537319477275)) (node (lf 2023615) (lf 109963646206010) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811278492) (lf 882803942651101196) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 69827243663455) (lf 1062926485121253388) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 106113677910161) (lf 878297596391964716) (lf 573500) (lf 106113677910161)) (node (lf 4228341791) (lf 6862945485923151052828) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079493) (lf 98417297031204) (lf 134706081079493) (lf 134706081079493)) (node (lf 3178785) (lf 76971183226892) (lf 3178785) (lf 3178785)))) (node (node (node (lf 110512261177481) (lf 3293533) (lf 5369282574) (lf 110512261177481)) (node (lf 11342766217) (lf 1116998270033264704) (lf 1062957272789778500) (lf 11342766217)) (node (lf 14832738445) (lf 900822191330246696) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735787) (lf 120952453644339) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080563219) (lf 107214867136570) (lf 999883785980477466) (lf 2080563219)) (node (lf 106114751783057) (lf 138554572365948) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711950549) (lf 1026943874570682452) (lf 16711950549) (lf 16711950549)) (node (lf 2023655) (lf 738665114269679624) (lf 2023655) (lf 2023655))) (node (node (lf 121506572230797) (lf 1026927927893983260) (lf 7231916400593078714404) (lf 121506572230797)) (node (lf 12953526453) (lf 136352864796792) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 1071933685114978316) (lf 140202699612375) (lf 140202699612375)) (node (lf 1729453183866994752) (lf 6051252709085342334988) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 8265006124671624741008) (lf 1116999921515298860) (lf 14898937926) (lf 8265006124671624741008)) (node (lf 35738222010401) (lf 1008901984511967260) (lf 35738222010401) (lf 35738222010401)) (node (lf 15504023721) (lf 98417297588260) (lf 15504023721) (lf 15504023721)) (node (lf 3522863) (lf 8781650055176219508748) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 999887084514967566) (lf 1597573)) (node (lf 95119098552483) (lf 1135002772938129454) (lf 882802289357127728) (lf 95119098552483)) (node (lf 1613893) (lf 1135017067730141212) (lf 1613893) (lf 1613893)) (node (lf 1117019166727536808) (lf 14899634270) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 6346382602072256233604) (lf 3244397) (lf 8707583863400931000346) (lf 6346382602072256233604)) (node (lf 59927477723173) (lf 138551888011388) (lf 1071978764487606352) (lf 59927477723173)) (node (lf 2752593) (lf 9371810775139363586092) (lf 2752593) (lf 2752593)) (node (lf 958563) (lf 6493884492663606050824) (lf 958563) (lf 958563))) (node (node (lf 10268893321) (lf 138551552508028) (lf 10737909792) (lf 10268893321)) (node (lf 417827) (lf 783713206245113886) (lf 417827) (lf 417827)) (node (lf 8255168603) (lf 9127223304) (lf 8255168603) (lf 8255168603)) (node (lf 16980598971) (lf 1071931485487333384) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357615255) (lf 1116999920575774750) (lf 1062939679261245476) (lf 88521357615255)) (node (lf 33539064504365) (lf 6862945483724127797272) (lf 33539064504365) (lf 33539064504365)) (node (lf 15369789603) (lf 792718204798894106) (lf 15369789603) (lf 15369789603)) (node (lf 3244301) (lf 96766418878476) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3211591) (lf 13153894414) (lf 2483134469)) (node (lf 1368103) (lf 1144021519816441908) (lf 8707863098672456384560) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 6862945487022662680606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 59930565189677) (lf 96765009772592) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 96767761850504) (lf 3449251) (lf 10335420442) (lf 96767761850504)) (node (lf 61027123601455) (lf 1135024766928781398) (lf 61027123601455) (lf 61027123601455)) (node (lf 14832804051) (lf 131956429144110) (lf 14832804051) (lf 14832804051)) (node (lf 9224480056518695862450) (lf 1062924286097997832) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 32437673631771) (lf 109961364463640) (lf 882793493264105504) (lf 32437673631771)) (node (lf 319511) (lf 1026915282704957484) (lf 319511) (lf 319511)) (node (lf 1567320846287716436) (lf 738667308125552652) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 114852675792889672658288700) (lf 8781650052977196253192) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 35736342749209) (lf 123156577738792) (lf 1062939680603734052) (lf 35736342749209)) (node (lf 95507501207548606221221916) (lf 8486529178191163850776) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15906676963) (lf 87968916832288) (lf 15906676963) (lf 15906676963)) (node (lf 3490073) (lf 8781442889593360089100) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543626759) (lf 3539285) (lf 107756703416334) (lf 1543626759)) (node (lf 26940786647049) (lf 109964250579008) (lf 999906875724578884) (lf 26940786647049)) (node (lf 1925327) (lf 1035951070201561118) (lf 1925327) (lf 1925327)) (node (lf 8855504637150434525356) (lf 7986528316) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295670937) (lf 85771571781660) (lf 1062934181703024666) (lf 14295670937)) (node (lf 35737416622125) (lf 1117018061242564708) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967038103) (lf 1117015865373425722) (lf 14967038103) (lf 14967038103)) (node (lf 16980549845) (lf 8707583853505326350344) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569883) (lf 783712106397941788) (lf 1062937481580478496) (lf 51131384569883)) (node (lf 9076653869361316282518) (lf 1116994971833925690) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 52232909938719) (lf 98415686500364) (lf 52232909938719) (lf 52232909938719)) (node (lf 140204578824383) (lf 6051225687487578062860) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 106113677893785) (lf 878307491996762156) (lf 15838576700) (lf 106113677893785)) (node (lf 12953575611) (lf 9297915703657241051164) (lf 12953575611) (lf 12953575611)) (node (lf 9003074083391570215076) (lf 882795694904606756) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359011) (lf 1071933684510670860) (lf 3359011) (lf 3359011)))) (node (node (node (lf 7379454317793297612932) (lf 3277151) (lf 130849266253838) (lf 7379454317793297612932)) (node (lf 101716168319113) (lf 1144019867797536832) (lf 130849266335814) (lf 101716168319113)) (node (lf 5436465223) (lf 123158725460008) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735759) (lf 8590508083) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429659287) (lf 13423370384) (lf 8781641055673546145818) (lf 14429659287)) (node (lf 97318390276241) (lf 139654084452478) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711852185) (lf 1117019166458445926) (lf 16711852185) (lf 16711852185)) (node (lf 13872528070710259515448) (lf 9127378952) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14832345229) (lf 1116999920441557020) (lf 8191147092427720228900) (lf 14832345229)) (node (lf 12953526441) (lf 126458870759526) (lf 12953526441) (lf 12953526441)) (node (lf 8265145767599913156766) (lf 76974404853772) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3195139) (lf 7231844329804901122060) (lf 3195139) (lf 3195139))) (node (node (lf 11208532131) (lf 878300895061114926) (lf 14764703824) (lf 11208532131)) (node (lf 70922862534705) (lf 7084360458003596869660) (lf 70922862534705) (lf 70922862534705)) (node (lf 16711999689) (lf 16577331248) (lf 16711999689) (lf 16711999689)) (node (lf 3326257) (lf 1071933685718958092) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90119) (lf 3522869) (lf 882790193923571726) (lf 90119)) (node (lf 55528088969251) (lf 109962840858670) (lf 122060555403356) (lf 55528088969251)) (node (lf 869299194036617376) (lf 9150395794262824747036) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16175112361) (lf 13154803780) (lf 16175112361) (lf 16175112361))) (node (node (lf 221195) (lf 3391845) (lf 120954869743630) (lf 221195)) (node (lf 11879653513) (lf 117661167542358) (lf 120954869743686) (lf 11879653513)) (node (lf 7449731143) (lf 7084333445201925619756) (lf 7449731143) (lf 7449731143)) (node (lf 9372026984762366017742) (lf 129750358917200) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14429642887) (lf 15033565251) (lf 1062934183045595162) (lf 14429642887)) (node (lf 106114751733905) (lf 1144052856904466556) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117015867253227720) (lf 1117024664285020260) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2056315) (lf 130851011411976) (lf 2056315) (lf 2056315))) (node (node (lf 34636831121435) (lf 878294296917508126) (lf 990882084149493796) (lf 34636831121435)) (node (lf 11585104751533025091634) (lf 131956697333860) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15101321437) (lf 417806) (lf 15101321437) (lf 15101321437)) (node (lf 3449251) (lf 90169349013516) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 3375425) (lf 90163980304398) (lf 1204363)) (node (lf 125905692598437) (lf 878307492533633076) (lf 96762392526896) (lf 125905692598437)) (node (lf 11953940565910645915652) (lf 1117015863360159772) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742819) (lf 15838666860) (lf 7315742819) (lf 7315742819))) (node (node (lf 9961593097067773902854) (lf 3285391) (lf 7231862351899992031258) (lf 9961593097067773902854)) (node (lf 130304007577741) (lf 123159530987604) (lf 1071978765695696990) (lf 130304007577741)) (node (lf 6107586579) (lf 1144037462198173740) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 8117197971152999383048) (lf 679987) (lf 679987))) (node (node (lf 10805780617) (lf 711652313336627224) (lf 122056528871456) (lf 10805780617)) (node (lf 1466515) (lf 837761899331797032) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 74772159815688) (lf 16846135515) (lf 16846135515)) (node (lf 16846119099) (lf 882780302345797640) (lf 16846119099) (lf 16846119099))) (node (node (lf 122606218076311) (lf 783718703467708456) (lf 1062939679261327396) (lf 122606218076311)) (node (lf 68723570860061) (lf 8412526029114077249560) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930162520101) (lf 84670985691162) (lf 59930162520101) (lf 59930162520101)) (node (lf 3211535) (lf 120955675049996) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3342667) (lf 15838576654) (lf 11074084997)) (node (lf 11745435815) (lf 123157785698362) (lf 1062957271447273532) (lf 11745435815)) (node (lf 745551) (lf 1008900885134540830) (lf 745551) (lf 745551)) (node (lf 13429788191944845590572) (lf 990888681219186736) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10109185075051814371347) (lf 3219847) (lf 10335813658) (lf 10109185075051814371347)) (node (lf 11142328850567662002214) (lf 16107962379) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1745093) (lf 7084387492795500675124) (lf 1745093) (lf 1745093)) (node (lf 8121131061) (lf 693629114774667272) (lf 8121131061) (lf 8121131061))) (node (node (lf 6862900449933387776138) (lf 1026904287253135384) (lf 1071944679626948640) (lf 6862900449933387776138)) (node (lf 1515671) (lf 864786795630952494) (lf 1515671) (lf 1515671)) (node (lf 139103322218709) (lf 9396215820) (lf 139103322218709) (lf 139103322218709)) (node (lf 139105000128732) (lf 9395355660) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1297071879269629976) (lf 131952670761000) (lf 11811815472) (lf 1297071879269629976)) (node (lf 95509714830349899516968988) (lf 6420178592157042720796) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 125909316706469) (lf 1071944679626792992) (lf 125909316706469) (lf 125909316706469)) (node (lf 3277083) (lf 882782497476739084) (lf 3277083) (lf 3277083)))) (node (node (node (lf 91269532549255) (lf 3490135) (lf 130849266171918) (lf 91269532549255)) (node (lf 10920724715757726105608) (lf 123158390112320) (lf 107760730112068) (lf 10920724715757726105608)) (node (lf 1794187) (lf 9298194927933650157598) (lf 1794187) (lf 1794187)) (node (lf 61030076833839) (lf 1112510067393658948) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 954862087250788484) (lf 107213659177000) (lf 8781532969282489057306) (lf 954862087250788484)) (node (lf 1369129474381414440) (lf 131956831969382) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101255881) (lf 131956429291584) (lf 15101255881) (lf 15101255881)) (node (lf 9298276040562678857908) (lf 738665109706276872) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10478164998020239958042) (lf 109961632899100) (lf 11006427172) (lf 10478164998020239958042)) (node (lf 8120639541) (lf 1035933477075992640) (lf 8120639541) (lf 8120639541)) (node (lf 12913288357382577569822) (lf 990890333708189708) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 1148553160883421374) (lf 693631313126834188) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 106113677861009) (lf 123156846174252) (lf 120959433146436) (lf 106113677861009)) (node (lf 12819325087) (lf 900814493943431196) (lf 12819325087) (lf 12819325087)) (node (lf 13208400238163494748198) (lf 135800692539428) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3408169) (lf 1071933684510752780) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 286739) (lf 3473719) (lf 1071941381091704846) (lf 286739)) (node (lf 55528894308389) (lf 1026927929101942830) (lf 129757271130206) (lf 55528894308389)) (node (lf 869299194036617376) (lf 8412553052910864777244) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16712081609) (lf 974918) (lf 16712081609) (lf 16712081609))) (node (node (lf 1206980094170578948) (lf 3408231) (lf 129750962896910) (lf 1206980094170578948)) (node (lf 33538393350181) (lf 125357748936804) (lf 129750962896966) (lf 33538393350181)) (node (lf 7449731087) (lf 1080962878158569516) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762097385646) (lf 8590909520) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 31338296188937) (lf 126453502009446) (lf 7231862355198526914592) (lf 31338296188937)) (node (lf 8855301943827497320616) (lf 783712106733486108) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867253129368) (lf 630578718045208584) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8389615675) (lf 8117360100739585015816) (lf 8389615675) (lf 8389615675))) (node (node (lf 52229017165839) (lf 878307491057238046) (lf 882795692287361060) (lf 52229017165839)) (node (lf 137451705688242) (lf 6198808653873847435288) (lf 137451705688242) (lf 137451705688242)) (node (lf 123709958095008) (lf 129749620252686) (lf 123709958095008) (lf 123709958095008)) (node (lf 3383707) (lf 738667309400621068) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3178821) (lf 990882084149297166) (lf 1597587)) (node (lf 125906229436549) (lf 123158390014004) (lf 1071953475719970864) (lf 125906229436549)) (node (lf 8412634141899923931268) (lf 9298185919634883772444) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040960235) (lf 1466496) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316510998665) (lf 3391859) (lf 8707601877799440515098) (lf 97316510998665)) (node (lf 1062946280693858444) (lf 1135023667417153620) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 64327672045637) (lf 9298276000423524368428) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007267) (lf 630578723212591112) (lf 2007267) (lf 2007267))) (node (node (lf 1253513) (lf 878296495538143256) (lf 7231916398394055458848) (lf 1253513)) (node (lf 11363716799950966136882) (lf 131952670801960) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14967070875) (lf 1071931485487259656) (lf 14967070875) (lf 14967070875)) (node (lf 70926889607261) (lf 999873890375827464) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 8191210140627843104918) (lf 878304193193394216) (lf 8707854084876131860516) (lf 8191210140627843104918)) (node (lf 35738221912093) (lf 7896044216647034552344) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162274341) (lf 10737836064) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326223) (lf 9396289548) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3260753) (lf 882802288551657486) (lf 13221601413)) (node (lf 15503515783) (lf 131954483085370) (lf 129749620408380) (lf 15503515783)) (node (lf 1695949) (lf 8486313008707584557086) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 1062946277069520944) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10403111059) (lf 3441023) (lf 8117360110635189665818) (lf 10403111059)) (node (lf 1071961176731410598) (lf 136354475827320) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16443482325) (lf 1080966177230372916) (lf 16443482325) (lf 16443482325)) (node (lf 7852564565) (lf 693629117995892744) (lf 7852564565) (lf 7852564565))) (node (node (lf 8043618172539877081226) (lf 1116999920173121560) (lf 1062937480238071840) (lf 8043618172539877081226)) (node (lf 1466519) (lf 123157383086132) (lf 1466519) (lf 1466519)) (node (lf 9298167940976811344076) (lf 98415686418444) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 76970511679500) (lf 2089087) (lf 2089087))) (node (node (lf 123705863954589) (lf 1134999474403246120) (lf 130853695766576) (lf 123705863954589)) (node (lf 4362592287) (lf 1080950782456741916) (lf 4362592287) (lf 4362592287)) (node (lf 16443547845) (lf 792723697793630244) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 8707745985290935238668) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1188972292462395396) (lf 3178845) (lf 1062957271447273486) (lf 1188972292462395396)) (node (lf 11342766245) (lf 1035935129564659776) (lf 8707863109667572662340) (lf 11342766245)) (node (lf 15906480325) (lf 1008901985317273640) (lf 15906480325) (lf 15906480325)) (node (lf 13503516619794991923246) (lf 5369282611) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1677910035) (lf 107214061830190) (lf 1062934181703106586) (lf 1677910035)) (node (lf 106114751783081) (lf 1144040762276560998) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430052505) (lf 123159531028564) (lf 14430052505) (lf 14430052505)) (node (lf 974935) (lf 8191093033839028895752) (lf 974935) (lf 974935))) (node (node (lf 121506840682651) (lf 963877533110681628) (lf 129753378816036) (lf 121506840682651)) (node (lf 3825541145) (lf 116561655496788) (lf 3825541145) (lf 3825541145)) (node (lf 140202833862863) (lf 1112518859728715788) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023808577) (lf 8707556834106585333772) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 7084274890716363292816) (lf 131952939196460) (lf 13154385988) (lf 7084274890716363292816)) (node (lf 17114325151) (lf 1080958479038251036) (lf 17114325151) (lf 17114325151)) (node (lf 16175128805) (lf 1112518861339328548) (lf 16175128805) (lf 16175128805)) (node (lf 3408175) (lf 8781641047976964751372) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 792721498568917006) (lf 1138821)) (node (lf 88255274378863047984037892) (lf 131954482987054) (lf 15972958318) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9298023790048298139676) (lf 1614019) (lf 1614019)) (node (lf 1117024664420122824) (lf 2023504) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 95117487743109) (lf 3539303) (lf 7231844337501482516506) (lf 95117487743109)) (node (lf 59927477755949) (lf 16107765955) (lf 1071977664975962192) (lf 59927477755949)) (node (lf 22549241934) (lf 1080969475228434476) (lf 22549241934) (lf 22549241934)) (node (lf 16175194289) (lf 5682227753418909384712) (lf 16175194289) (lf 16175194289))) (node (node (lf 10330428900450345598984) (lf 136349106659448) (lf 8781388857392947822624) (lf 10330428900450345598984)) (node (lf 1466419) (lf 131951865495580) (lf 1466419) (lf 1466419)) (node (lf 6241869907) (lf 738665109102297096) (lf 6241869907) (lf 6241869907)) (node (lf 17114833147) (lf 74771488800776) (lf 17114833147) (lf 17114833147))) (node (node (lf 52231030431759) (lf 123158389833758) (lf 882795695508586532) (lf 52231030431759)) (node (lf 35738222026797) (lf 9150287705672744402968) (lf 35738222026797) (lf 35738222026797)) (node (lf 6778806307) (lf 130849870561294) (lf 6778806307) (lf 6778806307)) (node (lf 3326217) (lf 8707601870102859120652) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3293509) (lf 90168543707150) (lf 872488965)) (node (lf 8412526037914533249156) (lf 131954483036212) (lf 1071953475720052784) (lf 8412526037914533249156)) (node (lf 12027664488512300269574) (lf 1144046257217454108) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846282987) (lf 1112496871911751728) (lf 16846282987) (lf 16846282987))) (node (node (lf 87970662154376) (lf 3252619) (lf 10335256602) (lf 87970662154376)) (node (lf 1433647) (lf 131955758227542) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 8412553062806469427246) (lf 14832804051) (lf 14832804051)) (node (lf 2056419) (lf 792708304429236232) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 878304192119652376) (lf 990879885126238240) (lf 12416458905)) (node (lf 1098979476296319140) (lf 109962706681900) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725718605909) (lf 135799081385996) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889361469) (lf 8707854069482969071624) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 1318945) (lf 109964250382376) (lf 8781650068370359042084) (lf 1318945)) (node (lf 68723570810925) (lf 9298023787849274884120) (lf 68723570810925) (lf 68723570810925)) (node (lf 13134568224772871192612) (lf 87964957171744) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408153) (lf 8117360102938608271372) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1105927) (lf 3391829) (lf 999895880608120846) (lf 1105927)) (node (lf 22542605918217) (lf 1135014320964337722) (lf 1062971565098647612) (lf 22542605918217)) (node (lf 1679499) (lf 9297996769550045495326) (lf 1679499) (lf 1679499)) (node (lf 139104127393965) (lf 107760126033980) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147990681) (lf 3309953) (lf 882790193923850266) (lf 12147990681)) (node (lf 130854635823270) (lf 139653010710654) (lf 130854635823270) (lf 130854635823270)) (node (lf 12618104419007622332438) (lf 9298276004821570879540) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712114405) (lf 720650711196762120) (lf 16712114405) (lf 16712114405))) (node (node (lf 51129505521691) (lf 878288799225069596) (lf 8707863089876363362336) (lf 51129505521691)) (node (lf 1368215) (lf 954865385248292922) (lf 1368215) (lf 1368215)) (node (lf 9298154428528259072156) (lf 882782500765073420) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711704186634616894) (lf 1071933684510212108) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123705863954577) (lf 878300894926897196) (lf 655420) (lf 123705863954577)) (node (lf 8523341883) (lf 1008898685977034780) (lf 8523341883) (lf 8523341883)) (node (lf 134706081079461) (lf 90167939924004) (lf 134706081079461) (lf 134706081079461)) (node (lf 3211553) (lf 990868890010042380) (lf 3211553) (lf 3211553)))) (node (node (node (lf 6198790635083801870468) (lf 3342685) (lf 120952453644302) (lf 6198790635083801870468)) (node (lf 101716705222821) (lf 1116999922857476160) (lf 120952453726278) (lf 101716705222821)) (node (lf 15906480269) (lf 9150422822457658785832) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735783) (lf 120954265763910) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2080563207) (lf 105562781081664) (lf 1062934181703188506) (lf 2080563207)) (node (lf 132504104607919) (lf 138554572824700) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101239449) (lf 9150621006130030886998) (lf 15101239449) (lf 15101239449)) (node (lf 2023639) (lf 96766150443016) (lf 2023639) (lf 2023639))) (node (node (lf 10805813389) (lf 1035935127148740636) (lf 792723699068698660) (lf 10805813389)) (node (lf 12416622761) (lf 123159530569812) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579599) (lf 1112519959240359948) (lf 140202699579599) (lf 140202699579599)) (node (lf 1729453183866961984) (lf 87970325725196) (lf 1729453183866961984) (lf 1729453183866961984))) (node (node (lf 8265006124671490523280) (lf 1135001673426501676) (lf 15838576710) (lf 8265006124671490523280)) (node (lf 35738221944865) (lf 8486285986010308657180) (lf 35738221944865) (lf 35738221944865)) (node (lf 16712081639) (lf 11811577904) (lf 16712081639) (lf 16712081639)) (node (lf 3178801) (lf 999876091680899084) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3178813) (lf 1062937480237678606) (lf 1138823)) (node (lf 99517413499043) (lf 1135014320159031342) (lf 8117450194722365145136) (lf 99517413499043)) (node (lf 55531042021381) (lf 1008923974744850460) (lf 55531042021381) (lf 55531042021381)) (node (lf 1117024664419893416) (lf 14899142750) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 7526974222789667537028) (lf 3260781) (lf 720660611364814874) (lf 7526974222789667537028)) (node (lf 59926403915789) (lf 138551888470140) (lf 130850474541136) (lf 59926403915789)) (node (lf 5839167571) (lf 123158725492780) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 630578718649188360) (lf 958547) (lf 958547))) (node (node (lf 1253527) (lf 139647641542782) (lf 107762877497376) (lf 1253527)) (node (lf 417811) (lf 864777999537930270) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 12013600776) (lf 6376087579) (lf 6376087579)) (node (lf 17114816747) (lf 882780299124572168) (lf 17114816747) (lf 17114816747))) (node (node (lf 105014166282395) (lf 1134993976845107230) (lf 1071946878650204196) (lf 105014166282395)) (node (lf 33539064504349) (lf 1008898685708599320) (lf 33539064504349) (lf 33539064504349)) (node (lf 15504007331) (lf 1112485875318915098) (lf 15504007331) (lf 15504007331)) (node (lf 3260685) (lf 9395732492) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 573454) (lf 4630618117)) (node (lf 2751782947) (lf 864793392365174842) (lf 8781650074967428808752) (lf 2751782947)) (node (lf 1646789) (lf 8486258965512056012830) (lf 1646789) (lf 1646789)) (node (lf 68726792429613) (lf 135801497763888) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 792721505079361672) (lf 3473785) (lf 120956614574106) (lf 792721505079361672)) (node (lf 61026184060943) (lf 125359359090788) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804037) (lf 8486529190285791756334) (lf 14832804037) (lf 14832804037)) (node (lf 2007157) (lf 74775380738056) (lf 2007157) (lf 2007157))) (node (node (lf 50029859659795) (lf 109964250251288) (lf 8117450185926272122912) (lf 50029859659795)) (node (lf 93696104730989123072213014) (lf 131952939237420) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1567303803656110108) (lf 806234502648332300) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 139105067180253) (lf 8781713103371979554824) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 35736342732825) (lf 123158389915688) (lf 1071946879858491428) (lf 35736342732825)) (node (lf 95509714830349899919687724) (lf 9150620972045170425880) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15369789637) (lf 135800424103968) (lf 15369789637) (lf 15369789637)) (node (lf 3522841) (lf 882782497342455820) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2617368583) (lf 3359063) (lf 4698112014) (lf 2617368583)) (node (lf 31338833158153) (lf 954870336271843392) (lf 1071964470836248644) (lf 31338833158153)) (node (lf 1695883) (lf 1117015863494377502) (lf 1695883) (lf 1695883)) (node (lf 9298240007368015970476) (lf 120958292295740) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295670941) (lf 107212853870620) (lf 1071941381091983386) (lf 14295670941)) (node (lf 35737416622121) (lf 1117018065000661092) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951382) (lf 9150611983537613340730) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980549813) (lf 8781370829800298774536) (lf 16980549813) (lf 16980549813))) (node (node (lf 33537319477261) (lf 878297595318222876) (lf 1071944680835235872) (lf 33537319477261)) (node (lf 1515577) (lf 1135009370343440442) (lf 1515577) (lf 1515577)) (node (lf 69825364451359) (lf 76973800472588) (lf 69825364451359) (lf 69825364451359)) (node (lf 140203773386943) (lf 84671790792716) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123705863938201) (lf 109962706640940) (lf 15972810812) (lf 123705863938201)) (node (lf 12953575599) (lf 6420241642551826022428) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 98417297113124) (lf 1892455) (lf 1892455)) (node (lf 3391779) (lf 76974404452364) (lf 3391779) (lf 3391779)))) (node (node (node (lf 7379454317793767399558) (lf 3318163) (lf 8590508046) (lf 7379454317793767399558)) (node (lf 12416524453) (lf 1144021520621748288) (lf 8590590022) (lf 12416524453)) (node (lf 6376005711) (lf 1144024267790204968) (lf 6376005711) (lf 6376005711)) (node (lf 140203907735727) (lf 8590909510) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546515) (lf 116561319952468) (lf 990876589007536154) (lf 10671546515)) (node (lf 132503030833321) (lf 1135043454868357240) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950537) (lf 136355549806712) (lf 16711950537) (lf 16711950537)) (node (lf 1693419988264583224) (lf 9127460872) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 990879889489084556) (lf 1134992877333479452) (lf 8707655926492527198244) (lf 990879889489084556)) (node (lf 12953526425) (lf 16107962512) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161194654) (lf 135799082319884) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3227907) (lf 720652911562194956) (lf 3227907) (lf 3227907))) (node (node (lf 15235063971) (lf 837765197531136046) (lf 14898937936) (lf 15235063971)) (node (lf 70922862469153) (lf 7896017197248293535772) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711999657) (lf 491571) (lf 16711999657) (lf 16711999657)) (node (lf 3375413) (lf 738675003700232206) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p37246 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x293418d83d3067e20243c787ff15ea28d436083a1065d4dc60f689129287022401480170606193c11b82aa8e931e1c0448029002e250c9b889e727361d249b18ac907c60c0c15882ab0812193c1ba82368e93279c9cd8717159219443a4539b95a22b249ccc6510e994e5e04480690172246a55dc0f301e22aec98e899ea72b1b743a353938d261d329b8c78726e24e0456a878726e24d8c4a18717137a29949c8936114594e461d4936895a32b543b58ad0a71f0bdc9bf538d8dfe1a742f2538b861a246a9c4c027002e1c5c3a386dd0dbe039a9c3c6db0e8d4dc69c5938726fa291c045897107462b249c4937106ea10241f08995027a42da9b8c027002e03824a1c7870df2119c22b8027002e130c2a8854f0a1605e407386df26e2250c9c5c40d15924e261868904a6f70c3448f4943a7020a340148017137a250c5328ad50e2e4c745648745132a19340de8235157e0834884537188ae119c2a786df26f64e044f38ad50e2e4dc4564537b881a4dec4f3538783c224129c2c9b511814e0e1ce9368a7031dbc532537f8cfe0b429bec08b26b30c8c9ac537b860224129bcc2690dfe4dde3f588ab117d4dd632882b0a6e724b41818948a6e319443a2536f8c9a1d129b6c5c104694dae8849129053e3dda9b4c3710dd20c64363820b26cf1bfc1969365a69222ea9b1cad10ee229920d8c027002e130c07441ad835a0d4c0d8531d87de4c729b0c6df0e8d4d7e36f890ea6bb0c3405d535b87c6103a3dcc8bd0f714d661ee838ca63b022c082931ca6af0dd437283210052005c19b84c30e9a19343288234a6ab21949a9c8ab11254d469a58112a69f232c3db48ad8f1e22b4354534da6361ed29a5c7b72693232c4005347868e0d0c04581ab0b1606d29a2c7230ec94d0e3c78809067d1fa645e87e8a6832334446533f82264cf619f92cd0f694cee1d7811308021ee445e882aa67304f41d190b6a6671aec1ae4aff86de09a408b8add8fd622ac3dd4a75804e007c26e81a30211294637983ed0eca1d9c35d82c906b92866281891693e7007c00b8445139704d403e490f8e2e1d1a472c08b0112009c00b817f01c51e1e4728787121d26d63c587bc921f286450a860f140d1e1e48782d9011602244da89cb15e2090454c84450c0a2b7448b8305061a02dc4f98a75036e08341b483cd04c61fa43c3882b08020ec41cb8aff0726294298ec57903694ad619192b495130c8c37987230d7928a68b3829f23ed26d698e860f136a007c487931d0c1e005c16c824114524ccc03e893d06de09a43f587890f762a2404484e9150a03cc08b81b7266f02dc47d53338a064cca99ac7170e894cce3078a889453183c30187030e0a28a449e850315114cc6534820d13b528a6034824105b20224014801706de23ec5468305061a02dc11a89df14b606dc10683cd04c61fa43c3882b08020ea4514932f86420cda994c7b50225243e4879328a65b04bc03e532ba2c2473414f8f9ca6430a848e0531f8e1e0e1e18d838695b3111403d490f8112007c00b8ad9121e4c8256cd32b26412396044931f0cca2b6499486930cf6239403480b911f6022403480b90c1e245a472c8e5265a4cac48b532d8112007c00b8917121f02e4222807c91cb022400f80170c06183c996807d01722394485890f0dda022405c8243044a22343c787e5265e0dbc46c532f811202e41338203041a0abc474532d91f64cae044932d01714ca6044801f002e4ca4995807d00f64cb609a80baa65702245725329811211145725327911a23343da4ae58172244a56cd31f0cca1a5c4e38af1152a0b642fe86090a0a2b9456c89490dda090c1b7822512262234175878f13de1f94992c20d04c54c8e44688cd0fc94c7e168931f05f24c8648b860f11f54c7e578931d952a13fc564531b919a217a169c7170ec50b46168835105a54c662c6812b02f207da98bc1fd04a14c562948148a627067c0ce814d26230c8c1c786b506b91d363a686ad0e910e4e191871d07254c3e191838c904f1b743a54411867e4b34413440d88220d0c206530d82f24c2e2668550a6130f8c3b2530782ee4c0a982c0d926070224025809ea60302241548477009a028244ec89d106722dc41952ff86a2102297ec475009605f404f52b3809e4aca97dc8bd10194be6044804f08e2028297bc2a301411fce45587f2a5eb00f4148809125e70b8c3fcc79b118e1fe23c0c0910f3a1e044198424a5e30dd420552ef8f3e4bb64538872a5d7104c2d78424a5d3104c2d7804108494b9e09380e0a5cb20dc3f1c87f0fc54b8e29586bca5c30afc96b52df8a5e11aa96ec73b0c8d02460418090a5b7010496cc25d00b601ba96bc08501514b561bf840ea5a71354354886125a3232c457483b918a20ea967c33f0ffe4b364668808a5970f7c16b52c980c202a2963c28100f54b161f78717256d4b0e3cc92c1918a1e92090c12106b91f0646287c0a57f1f0c46387a6a57b228443f87a0a5770f2c18d8397070d4ae624f84d4a56f1bcc2b98764870b0c6c1cb8384a56b0fa41c8c72307214ace238842ea5631bcc34192af849a17b207ec4df01fa1442956c5930b690bf617e809905690a161b0831904260ea41964273850a09cc1ae52ab8dda1bbc67b52a987960f3465c42258b26179210ec21d044a00ca37dc6e90df52eae1b0836b1755) (ReplayFast.packedGroup 6 0x3e424f84d6933f4d941974999848e0bbc1664995863223b24c6c31b07aa04f44c648ed8d8e23b24c6c6e906e603c44c64985826a07ca25bc4b70d7925fe1f0840e91db1ba41b39366912704ac070485f87da19fc12382d6816b03b44498611112603b405a86df11da1c5c42f874709862612476c893016a03b419083770dbe0cdc111808b072625fc184840d081204ac1f088ed01be26124b8c6b90e8d23b60458a4712e2279c99c8994912703b405a832106ee1b7c4768336816b03b405a86150c222a520edc3ed0d1502d6564808b072603b4014801711261c5c4c580b505fe06c411c8999148e28b455f81db13cd266600b8029047228fc5128a6913b6084c1ce916283b70e54109916283631b6c9b740b581da06c44cc8029002e02d41a881db06860a2c303823883b702249ba40b591261c5c37981b108ce115c3b180b50aa24e4a05ac0ed0362266405a898503b6241205ac089016a24124ccc027002e04bc073498b86fa0f8c1848408912706c4076897f0612103444981dd130b184c288497f93162b320d8c0ed01160224014801f002e1b740d8854d0e8e1d340bf871701b225fc566898b06fa0784564864d0ca20c2411c840906a20a2c309807892ff03b43088ac891db0224140827b15c906c60d88027002e2b3427e80e083631b740768027002e06c4070812b081a0c2456441b193161c5c0d887469127009c00b80e890bf119c22b86df0e8e035c06e85508f13130c2a846a58dd21b1495c86ff0d4a217a3c3c6950e8503b644987870f122b244cc88930f0e03b44c289ad0f1225fc564837f08ce115c014801706421b7c9ab80d7066e15449cd88ed046926664de8a2d26fa250c523938313cd1fae1f1840a8f131e1c44989bd06e2261407686e90112262c5328ac91332267c4d886ff117e1e243f582630406271c516939113ce194415783051209271e10189c386421b7c1bc833693631b143638aa501ba28b24d6c12b01d9269e131833f259a1f924cfc2df05c2282c4f989e6933308f412182411586280c505498d83320cfc97d87d093174e0456a498581da04ac076878711264d8c568897f87c625061bf840a900f0fa49ce478d8f1a201a197c319065d224e0768501112607a447d489381da1404097889292531bcc38b87609127022499b47499196215a076c78701da224c3a48027002e2504582877114fa2bec49480e303ca4dec2064951a70a04524a0c78711261d243b7876b15ea29e401380171282038c0f2938b081925062798a9c91271d244498949004e005c4a080e09293152c0f289309283224c3a48027002e25040f289489283224c3a48027002e25044a4c0e309e64d5c54a49418a9624c6045808902fd23ce37487bd0f16230437f48938e92224c49888f3004e005c07181e311ed24c63a480ed0f0e009c00b876f1252038c0f1891e925313cc550489381da1d243c3889311ca13cc479876f154123ce2798a5a9127009c00b889281db1d24013801701da224c9c480ec91db19343a648e9860a0aba449c54b0a8e038a404c245267d1a9646688b881db1bcc3a487870dd223b41f188e9273a16342c3939f26121d9c35c87070cca23cc9c7867711261b043528929124e24c449a837104820f4c18d86ff11721e3c404833f01da03e426f89408d4b1a944c2898b131a0f4c18d895101da137c4c946a58dd203c44bf89ad13fe292c4a4824107b21e3c4a8888d0d4a17924bfc0f106e61ba418d83d512a2269c4e1824526e525461b986e912921e3c404833f04860904508494986e624ce374931c91271ba44e789511576285452a899f15d60dc418d83d5067e2024407878f0f1222e4449938c91e71d243c38a4d15ea0c6c4e383710dd202244a4899901e20f54489893301760904180833f13de202c1d28785102e0e1a476c78711da2bd43b88a7091db1d243c3808911e623b44d889cf12a22aec53c837105c229845368069272e246c17c80b7143a078c1e6933b12fd29b650a8abb15fd29860db81bd273e267a50ac23d048609045758a1d140719dc1f682d693631d243c386e90ee21b044d8893906e21bfc460878b0f7a298450a82d905b64dfc5014a61811201a447b8a5b09ce02dc53081b7146b03cc0894a1586e21ba437f88bf0f121fac50a826b04864cc42f78a6c942b0dc4374937891e71e1c479891b0ee223da4fbc8ab0fd527ce176937e91e7022418280bb13e602e2476c9db0ee227da474c749011228d447689ef11d207b49ae48ed87c61d24479893312261d241f188f312664e3c4764933811207b4499935d142924ce17a840f068a0b32479c7490f0e24cc479937103da13cc47253718e9207b4044801f002e01f405a830d152923ce1f1939d06e61ba448d88f30d820e9438783d3070e4dc440a539f811615cc0d6539d81160e461918390926728d41f1874912924e3c498939d125a24a416d8933061a2362499c92d1252022c0148017081e0dd49a382311266249c105902522160614851539d83da23629b9c33f10124dc63c7931d91721bfa51ac3e326e228d44e3830326394dc6146894926e64c764a18ab586ea102251ac78707c64e743a48a3506ea102c204830326e1264e07980f1132528d64a18a15048228d407980f1156a4c744cc539d85d20b341a28408928702241818943056128d61b8937d0dd2)) (q (ReplayFast.packedGroup 6 0x3829c6c37701c14a7629286bc95e32bc4242848725394e2e2228078a66f0a241ae5099a132057c99b50999efe056484c4813867e20b440947c3918e1f0a9c4d38902ba058c84c5389a296055487953838c42187c2cd85eca7031b543a248d9882e11b4221804911b14dfe84a8f7b1ec6055c7e15095a12a054c0b090daa12b44dc0ad9094a6fb0a647cf537b8f261e6e463879a9cbf397c730835ca6f310642355375853247729b8c41700aa10ba925d2450e66492a439c873114e20d29b7d36f1fd605747b6536f82b2059487c53678e421d9284dc73b0c893e063fc82e49ed70ac46554f5b9eb6057c0aa81631ed53d6e7c0816502ba3d6a7c0cf8102b2426a9b1c09911f1421e39a873b210d4d7635e92cd083611aa0e0c7d903814d5e1fb82e4a69f174c11b534782ee04ac0f84891917a22423fec8250ff94d1619982308f13161c3c448af915e1aa253cca79182d4cee0258171019603a299cc02304691f4e44187d2a66f05547b4533196d2325c04c8c14a63b14fc986c8711095226e44d88c71095218e45e8862848f091c167438f86460e3a4c8c52313214bee42987db904a1f6a966c6370c6a1af2582c73725052bfe1fb81c495f7005401182b104692bd620b8049088210ba578caeb24fa122c93c4aeb890211fc9454857a69e215a572c1790aa12b5608580e295a31d7c2c04acd88da4c32561c71d071d2afe20d86bc9043231c4104abb899a038a552c33301cd2a863a68b42953b0a5c14a8fda8f4720943d14a99824e038a54ac84b09391f6645387d890e3231c4384a91a5da1502546c5230b012a160b185409503105c238804f0ba610ba53ec08b01964c5253ccc9b01322db2538c17b013d29b601b809094d312741738a658ff62142530c449147d296e37b86f30b092956229844f149b1bdc379857a949700dc03747c7914e1f1a523c04900f9290e1668690947f28440484a2d898e038a50cc73b143128960958a1d898e032c02980e294330a840b28645257a024a50ac327064a00ca508d2bd0c89282e39586448ff721fc3fd4807807e201a503c027003211dc0524a0380a611b446c49ff84860892450c87f114127ce23880a48b070154218457f8b06116c2bf49e788ba11942be49df8e421bcc2b587608ceb19f433a846a93b71bcc1f493448ecb1bcc3b2438d8e3a1d1219bc323066e0e34028821f019600ca4e3c049088210c249ac323126926f603687a58f4a23143c84993868e0d0c0da49918b1215524bfc5eb04a1211e423844c92cf20c44254955807e25360488947892e24f63d1882510a524e62c68554926b0f9c1c64931870224b61f184088f2b22dc3ca49278f4e246e463889a8e03474438081b7124e02d448d4927811202ea48bc6110a1d1c0638081b7011202ec4824701836e02243808917036e1032491c4eb0b090e2618d813d0711247e18d8388922f02ec47b48e1868e0d0c0d54701836e02248e8876d0e024e7c05d891e8e0323848e88771030206dc04480bb14321c02470c1b7011202ec470490f8a3e064c0a0490b83ca1032480c1e1081923ee400809091cb1e9c418c8c71061236625f842c911b0f842078347035520563e08798900f023c21188018f46209441c478f907e22dc3d4478790f22314424470191c206f446c4469825e01e21c2c8cd1029045e3748700816b03b404480b508d218441c281b70b161e1c403830b03d202e403480751532200452d893d0c0e1ba43b7836d01e22a34550811710be24a433b87b5140e1994548878f048a2234112480791f603b430984688f7b0fac166478783da184c47d438581da11a43c380ed08d20e1430880b50f7a156c472880714b62a64540876f06da2a842b68a8501f21a92403c587100d23962c38801100f1404472480194b62a644c8876f258a2a823dec0b50b1e152c04480ed08d21ef41c28027002e23ec28080e28f7b0c2c05d47878612103222fc1eb08190e1607684690c2202d436e84f70a8e138422f81b70c0e1ef40f681d703c61e1c49c8927128e2534491876f06da0f3c36186e912aa1bfc38b880711721d0c49a878f0ca204f440a838512591e1e3c380b508be022407684690c221b7427b854709e613840db86070f7a02e403481e303ae07b44c98a5b153226444b3876f06da0f3c55081170e2e201c3da874314861e3c328813d102a0e144ef47bd922e240446c890b0dd20dcc07986c30dfe1e2e460878b0f7a044a3c3c0b501da11a436e854708be162c3088309061624c438b87871251117e05a85470b1e02d42a386dd121e03b423480b509c2117c30884670b0a4d1c4008309061624c647b89170ede247a400c0890176245c48f876f12fe23da234c0b501da2004538846909ea1b742a389bc88d302d4013801708d2152c0718501152911a64e380ed016a11a422b8027002e24c40ef80e70e9a0c841bb86df066e088c114865c938f03b405a880114e2009c00b80e301d2140c36f89bd95e21dbc4878afa9293009c00b812b01c520060138017129226f44e38801139f07ac07148018e9a0df42348457004e005c205834b01d21b7c40049c78b1a10341838912937b13dc2a386dd129211a422b8027002e1d1c3a686bb100203824ccc3df133120061be8801066e088c32e48018db60df41908229066d1e163c28801065d26c62de86bc935b) (q (ReplayFast.packedGroup 6 0x512e2d18424a893123495c544784a601ba516c05314594dc62379370a8471234a115445819a12a2a21c02d04694dc62ec9370a8830a4412e9429a8524b423c7c43901d71e3c96440e581d60064072543fa5ee50da09bc405026e07daa1ec28d012150ee29886bca873164c12185e50d9e223c43c85b4a86f11cc32c94358e824de639f929d26f21af2a19c2a504f650c60288235005a038aa17c4730b9216f494e85550aa21cfc25b542d87ca220aa07c62f054a503aa15c29125b650a69bd8a6ca84f1e9c3d4879b284b20c43ca9403a80629b2a11c193014d4ef602a85d9277950863cd8094a83f235403b537d854a4df2a0ec5cb087e4acaa0dc0550bb210ca3b4c3e90e461da24d8c5c9136120462da888710215066227845d0cb9505e9a987dea82b014c2e59413887e10baa08c62f281f1a5432e540d815a02829f1c48f27c5502e31786930cb950269fc86330c62501e25c84c50d794df60238695016609e418893b1062a0b24090937c8267145429f412182660482a02c7a3011d500e01f92d1041a1092a00c5cd04694ffe34c85cd0cb94ff602484c727d94fee41e879b011d4fe623786990b9619729fbc04b01d14fd602682a3013903fe07f810300654fce96080a68f8f1f1c3d580a6a7e31ccc32453ef804201e296fc49125bd4fb6220842ca7d71ccc32253c5a78a10929f4c0e30dc608b41bc932ea7cf04d403f53e588e2013c04f53e380b24b8297bc1ff25ed4f8643f888ea7bf05ac9e453dd8bbe134421e53db8a2a211a0a1c51b02854f660298432a7af19149eac44b0a814f4e0b58af08bb7171c2ed86bca7a3065440953c780a24f1a9e7c7c10a360504008880aa79b110c03f53cb808e09e403b53c9819605229dbc403276d4eee01b808ea76711b402993baa7430164053537da76e01da989c29914d904a608d812906b94bde2e085e90b414ae602c92d695e3032c0714aeb8a4a149c2e386bc95a3024400092d695870a0403e49ff8e460fa41c749ad857e4b224d3c1931156263600480a6921f189415f867091af162429184910b012356138828306b9233602c879925824b5a465c037134d231e0459312900f020c4034781807e1e0207ec6f701f9231623e93a0917b11f424c48b7852e4df245ac1b9131922ce20993b29163124456848af8dde26b2455c087121d229e37689fe914b022497b42258dda08922f3c6ed0bcd179637685e48847104c21144278826109a210c41308411096209842489ab1bbc26a48898dde4ae237ec6e90df91bfe37486fe89af1bbc26b47578dd61d5a3acc6eb0eb110f620a843c8287021c0a14435882a10d221dc415087510e620a84388283021c0a040ab810a02aa196c31906590cc618c8330814f02140534437882a10da047c083011d024e0418092812b020c04a488386462b0a416caf1104b11f457547f5905a1fd23f6c82d0fd91efe41687be8fbb22f43ee4783904a1e0a3e4c8250f911ebe41287ae889b231c2264013918e004a3f0c8c70fc1219e441886690b7220c42d47cd91061f32443c8ab111121fe46588ae901f232c40747b191961ec23bec8cb0ef921e64658886902f232c40b41fb919a07ea063c8cd018d1f3e46687ce90db21fc46b482390fe208a435c8a711a91dfe45b877e907f22dc41f480b918a202a3bdc8c50ef5211646288a49087231443c46a9916a1aa2420c8b30d51204645886a88a4321b4290480f90d61482226c84308992036422844c90172104226433f90220cfa3efc80f067d1f76406833e8f67202c19f41fb8fba07ea3d8c7df03f5031e3d880c68efb1ecc06340138efa004a3c1c78300251dfe3bf80128ef71dec00952c9891202149644a75809210ba4e3c417138d27ce04489f285a71bcc1694583882e160a091c12314e94c263799308a62b022c98a414b8116052a0a3c08b028d0536045814c829f022c0a747618de61d825d5c36d17551da637987688ec71bcc3b1414981160522254c4190951028e04480a2814b0224052409d81120272216c41708591d9e3798766a55f1bd495745ed8dea17b2142c6d10509168620d85a08857105c2154433882e10ca218c417086110be20b842e84030c9410040a18112028204fc089013d137e37b84de8997105c2654a03882e280a97ec08925f94aae37492aaa567105c959487d914e21f29e3c35d02520ccc07053c590621e4a265c05508da132c2ed8432a7871634985529d8a4e4a72985c46d26154f06227845b0aa122a643f88a8a77f16fc2e786bca77b11b49ddc417097e10ca9dcc7530ce14e9e09393a6a76f10149d65397816611149cb53b580a208d2054c061010a10543c987a7107a01b403780a7015210dc07983d90482269a9d9c03f053e16bc3c053ad80c64eb29d8c40305960c4a9d7c5df0c354e8604193a0a74702b49d153ad80ca0d729d3d3a701c529c604480b108ea29c24d3ca4b00da0dbc4d353ab8b4619229d4c4910a4616242be53a7804201da991d32304c54e9644e8642a747022423a817b0086027a9cec03f27394e8601b939c8f2f20943cb539da73a12629cfc4d1021614229cec84b0f36023a9cdc29f22c54e5e09a8081850e01fe03f801501014e4e20b846d097e0154216538f8e761502968c05b149509fe19f86a925a2202a11dc27f06b908ce11d801b0465101e203837506fe) (ReplayFast.packedGroup 6 0x52a38cc7190e3611aaac7c47502f61542ac6c6c70dfd562e0f2840aab131b2c1b583ad065d561e1f6867f05a54e163628113270a1bf2ac2c6770ecd54c607881128f0f11fc24a87870ac511262249530ab07120c24c954125ad5606317865eaaff1c5c3b254f78a2a1502975c0850326147ca7b80a6907b1e743cd883325d620f4212557d8a461244235557b807a0a7c0485547aa5a22f26ffd1d72a8e37fc77c556185460292a52c161284f54ac24b510d895251526ffd4272a4237fc8ea4e018c461cac32f4dff9c0244348e09563007610942d18dff1c064764ab791dd092e21c4153869910922134331804b10761e5439580a529f65582886ce01221a558ca5291c0aa63213424b54a5a07600ec9758dff1c064764ab79163092e21c402682a31092213405292c110761e540a894a4a21b4704a98803b114a55e4975953d2219229602688a49c03558c70091c0aac720c4ab748919122218c2f286a309a9380601d84250846168c25595631c01279e4f3857b07de1d8a700c05b1c0a38048ee82a70d32198c32e874108ca515c24b8849107610dc2689444aac700ec9759163297301341519562907b016c3c9883d00da01bc21c836f297155e6419947b909a22f2a13d4272a4251ec7cf55778f2a2b52abad3e1114d53ee02d851529f555ce2808550aae327dc401547baab651ec8ec54e3a9c64f22a3dc03b28f51f9e13187e70b6951ee261956f0f36023c0a8815328f642daa13d1c12a424754a138f9f010600ec20991d92ade1e6c418808f01221094211828d0b4614e422686230c7a521c8ee556f9096125a993c113264e229aa13c4c300b600ec7cf8e051c0244740bc858d025615442ac80e5207614a429385230a4a1b7c85b91db0d7a064c05387a7284e1e6c8b1809100a209ec2e081ff051a08d2ab6c4650cb955ae2948550aad3098c95687e790f21f9aab3c4650aa15596025956382fa0292ab0c1510a81557e297955d82e24f22aadc9472ab300dcaabc161011d5556a9a8496aaa74fcc3c8555182d606849e454338b9a50caaa7c6f10c315156331865d0e325152aa6c5cb276551462979450aa9709ec1528314aa93172ca055547887e474aaa2d3f31091550e0c2953b890654ec24b55418f5e214aa9fc80b109154f60589306aa77212496093a0aa730614053553790921252a9ac79710a554ce009877d8efa1ecaa98d1c101624472a97c0c1002554862419520aa5b20fc426552b927a023aa94d30d0a89549e01b86432a4b4af404855238a361132a90c47d20bd547ea4b84d48fef4b043fb551d891a063c055551ba58253f2a8cc02100f9545e29781b2aa2b02bc9fa5513845a0392a88c8310845543e317868ca9ef1ebc42348e5807612249d088e508494fa602793e8906f1b8ca7b47e3884a20dc41c87e30f2e085ca86c00b00dd1c961c7872508d54e2e097938aaa171cac33054a9887e52a2a84c4c701cd4b969728216aa0f094c1885505809611c4a5355038b0a139c2c0480d91422032a80c52d08d553fe02085af084d53f60308489014d2b5601d842315aa01b2a7dc5190a2e00ec21b806d01e653ea56ac4ab15a953ee2118425086e10e4257859325a553e6222807e8f13148c0be8788a7d3032c99d93e913e553de116932ea94f10fca5354f5887e280aa79c2bf015553c60a69477029153be1408236a5c3123c97054ed88ea05d404f54eb908621baa74c5550aa21b7438c86bca9cf12ac21154e58e460fa43b154e387ce0532a70c0af29bf0a9c05054938302070a2eac18f2925170e2e185d50d795376099948f29b71ebc43b54d9830a4e823e2c83f0f89535e0278471097e10fc21654d58492167c10054d38b0e153aa68c51310154cde3128642827309d499b4125827204941ae54cf8916202aa66c8010129532e29185870aa153260b994c781960532a62c46b029a1c941c754c38f261e6c9dd54c18f460242a5fc42d085e16fca03400f8182003c0748329043152f61108032a977174c2c14aa58312147c0a0413182622a92a39c46f28e5210642d884090b3127c2c984b30b6a221c42c54b984864c8c45354b7893e1354259874910c152d623793fca9671b64382932ea96327fc0a754af829e52b64ff8584a957014ca5454a580b201bc03680590912029c0c5810f294952a623794a7898e10b2a52d48f09124b2421b80a704820634a51c81310d2135444485170a7d528628d81850f8e0502a4fc12d27595276011823684d34d0c3f28268a59b4b3496f549b8d1a17bc3485499821e525e4098868a92b06040535493a91e070ca48c7d90f554cb6022932c95e305cc578548f891a063c053548d8196522e0229489898604bc07154878d321972a42c4d90951520e0308489030a054ca40c0a72586023aa3fc4730e82133c2ab547d8c5e4b7e04592dea8f714a49e480cb28f3155c0a6947787ce220aa3ad4450d7951ce2ec940ea8e30164036546f9002023aa36c043015a027aa35c47705520134052546988ee02c415380a2a8cf0a440485465829a075c2aa819f1105518ea2c92c8810302cc0405461891a064c055545f81c21b94071545d86ee4cbaa2dc0911003200421254598f4e1e6c04854578c66515631886bca8a7038407186e5265d51460d08148a89f10e415b85df0d155136395853ca87f1a4c31785cd287d)))) (q (q (ReplayFast.packedGroup 6 0x159a9c5c04527155bae0b5819f2d5e0f740f956e99096575ab73c045024e4f4a0edc1db0d0d5a6e023969aadcb16242a856e38e561922b70c413100d5b7e2418413010a0c7c18e8059007612643c1885293e7013c4f94a7d82e629f2b6ec05b2bc55b6e23e963aa9a7148ca6956d9824e4f2a97ac2bf25e95b5e2f6861aadab049403e5489825e5222b69c2992da3125c49e9680ad9f0aaca0556cd81a600cab65c059291d2326441838f0c66197a39ec8ad11921cf2b64c46b157f106455f547988ea05f4065852928f25572b63c1712d8b032c56a550b8a82188ca8556c385521982b60c43f15015916b2288bcad7f00e4b5ec25d2cc9541e15b9506ad77105428a84851015504e0299412aaa314bcaa856b98b9610aaa0dc46f283555ae23a956aa5cb4b9421256b784ba599a440c18f091a145444056b58196053ab59c48d014d533e28a94ce8d1f07444a046898d1e117434456b188ee0292b57c0cb028d5ab626e857cad571b44197537f9eb64dfa37ec6c306e21bf2b54c3b704260cb2b53d1d1052a47821f2c3e505995a961208262ad471b3419756a18d8e0cb2b4fc3752d3b1b7c997569b84f208d2b4cc54b0e995a5e387891ead2b0fb43b3569387ca1a329f9d3f3277559a62479668ad235504a30565d90a2126a40ac51b2cba20540494abb802e009c55d54c3806e0164a61806ead1f017402f87dcad1b0f84205544f8912513a3f8c7dd0fe20b1ab45c89b0c895a26484890500655a1e001814088d30114234488191021592b42c8710a815226022951929115a0e1fc87370ee95a060b0809285c70b8c1b482e4a48f491c14a8fceacff0a3c9ab567d852a0594049567b80f2184c03b5467807a519a061c0c301e20502b3cc1712605592e147964aacef4f8c15f9674abd71234af556758fee0b8ab39c4630d21599602d9665117959a6b3492d6ace302cc9f3566f82160722986d30d0a8159b62ab84f30aa9589e95c824100b2029c01b806d01e20f64b13553faa7e1252b35c05d0316029aaa9c12f00fd4ce6aa9806c802b005499c56698f5a22a4338488191021ebc05356678906016424c9665aa6a01ba968c8bd2a6a4b42b31c47502ea57eab30c0cf033a0522b2fc16315fd59760ad81408baf4bbc04945c58bae171435e565b890211fc938556f88fa55baab6c4532ad959660248430acaf0d9c1984a118e761894508565586360f544095653848659462c985e6ac9f06349d055a589125692467c6250c5a20423abc8cf0ead59362e684770552502aa27c061258220eca2792d6ac970fdc17356498a36055c0a053ed808611c49f6564782c614549c756459136190ab21c03b0845590601f8422ac7f164c31493e10449569641d92c100c2569405384d12b7158f602c959d041a292ab1dc05b087158e63958640ac6f0a64048563585322982439c42310e614f2b19c5cd0cb550162a0940510ed58c600b842cab6756cc049433b86ca044a08cc0f91111044608c833b022158be01b9620ac5b11c4216556b82ea55aab15c47d128d58a602c84830f321e74960879525ae029c03795e301e20f64120962786de4cfab12c159134d588e0278432ac4301642419555aaaa01b2b0fd541093558760978510ac37121c21b561984f608cab0bc26326ef4ddc37f561581320ac2b09c30d0819584624f84b2ac1f1f644278496a87b1e6ca1e560d88fe125a54ac79b1529582e12c9372ac13016424193a10f4a578ab03c59304fd581607c94b6ac070c1c31056018f2a213424e55ff8dfe21e445d55fd841a083c1e355fb8086027aafcc015293957de2408498abeb1634ac755f386021032af8c05101ce57be0168236abdb1224ad255eb83264e82af4c29b0129331e236842a97cb15cc1f7876697c71ba41b980f10fb9176e2ed8be296a32d445b4839516b52f8e02a8432875f0ebc1da83a3198d2f865f18c8b17c20e545f24c8b97c60e641cf8c8aabcb0a84af24c9180b2554c0374c899ebe0a848614be397c632241d58c90abcf0a5499091ccabcb0a6c8b748ed86320e7c47653c580764f14af147f58fea225aaf1c03b00d9578601f8090abbf120c96b49bd890601644de92d6abbb016402d8d8ca7ef0c8419393f6934f1f04960848d134d50862de929ca57f518495f87a700065082a37c03f28dd04060808032abb7120c05555d9808a012c05c55d789061262aeac2992ba70a4c14b8f8a91f700fc47d8422aba3119422d95cf8dea1bcc34355cd8072572e02c806eab93056404955c780a203823c0c4130f0157162308467069e570e0338a14ab834b0496452bfa8c24afc45555bfa75a01f2adec019002a0422addc6250902202a9f9c05927e61e62adcc1810af956de4c68140ab6b010c0568078ab674bbc29f55b18a361502ad7c51508fe1132ad6c06108711566ace8a6c8aa7154c2298558ab5700fcaab54e180865382ad4c7530acd569e00c809e9423284404a531582de4c52ad2c061086d568e0d281f4ab43108c439853ea83f049c0228403080a514c9d680c9283d567e23b9302ab3b00dc02c92b9014e292c03683d901e20b6c12088caa83f02cca0f559b80b610daaccc9670845565e0ad9595807e023aa70c47729c1564e198934b0229198e30182348cb7196c22a86628d3f03cc1b281130f6a1edc98d934909aa1a7c19755918a5e) (ReplayFast.packedGroup 6 0xadc18886972bae5b7c42588511092213441888a925821e54212959d0c7a19b4731537b854240ea799ceeb2eae3cca465c03f14da22cc6f08de5119646a241ec48910794a7e536937b28e13a3e53687a11142571c3224e8b9e6a3a2c747929f3013232c536580789564f4aa2dc5a328b529864aa873514c14f9e059827927cd232e24780590f321e749608795014e4b5c465806caa4b00fca92580580a24f4ac01c2b7061d60064598ee2afff50ec0a757fd8a661af29f0c71127c15fee2559599ab321262bfcc61b0bbe56b2bfbc03f2feb120c4a657f3a72e3ad2508c16514215fc62e886df04655fbebf582b7061e5fb61299666afd70164ac15511895654422cdc6210c3e166c2ee4e6f80b21e743ca8799258239bc739927d091e029c95c88cb81e20f6416088caaf9b00fcbe657e98b5e191a25bc4c1096d19b637586ed0cd95f9e381833509921b9aba3c1732e8d5dee01f84252c82168cbbd57e58902558abf1c48112995f862ef861cafbf05640a99138ae7f05bcb9f57dd8b1a130c2a957db825616340bc855303e65a7c07257a58256130cbd2413180a204c2becc3730dfd5f5e19080e6afab16bc8b4451d8c5a147440555bd89ba56f2be9c6db0bb95f461299758af9f134428652f3a5e658dab77c4812ddd50e609784c30a215096425884d284a50e2be6c47d10795f2e148919caf930984be3c0f30226215cb0857c586ea0d72be1c29f22c150f601f970f117a168c425943d04695f06b158090af7f04bc56152c7808e4b1abdec29122dd5eeeae88a5aaf73122cb9357b78b12148c45857b582565ece0bb80e0af63132419a80e68d0719fc3418618af5f05dc04e57ad82ee07dabd5c03b2cca22f412e9438af531bdc379857eaf4f04e4090807eaf4b05e407157a390d25e863df8112919f016c01d88ceaed35844bb488a6af031c141ae48cfacca566c21c96dd01e65e02315c62b119d5e7e1ef8408af3b09d422281392e2a5e6e378850eaf335a740725797884a5e5644e8646af270fe48a95791882620eca7d880a890f1894243880aaa1b1894243844ca5cb00ec97485af0526097441c92e50f2e5432bc7c86702314b4e25784ad25a55e361f18766af0712ecbc1578baac64ba2991c8a70486043c9915789856e1a22bc3c4d90d7950e602d847d0076212c424884d106220ec3ca9643084a58eca1c806eaf0b191439a912caf070334a42477987fe1ccc3bc578191124d544534a0baaca5db41468a0aaeff05c4065805b15a95df63679778aef712acaf8577984b24ab2bb2c0872ec9210624f88412c215dde14b97758e765dce3128644aee30a5c39d93d782c64f5abb7c75b0e515db623a817d0aad531e0b894c68dfb1bf49a988beaed74d04499576990b62252bb3c6cf255b4ab411293411109571e3129202825b04b4ae34ac3808e111456157658a3656eabb1c8a10c915d5e2d79756819f033c019411d86420c9411b40c9808a047406480e2aec30ffc671575f888a1882baec70d04fd09f613e826d06b90efe1fc8735077d5d6e34d8620ab8f0cccae35759888a4cb29abc29726ad5b5622296d4aea704740648108a74b0624ba94449a5d201042d78293106611249d257578c4a4e92baac4ab08414d16023827d26895d4e0aa8afea1370a5c84d453f8a3614fa552c8a127e1003e3e187e1001e2a9229fc1570a7d5d462619478ae9f021c28d84972e9b56ec424423b84de08eaba5c0cf029d5d260ba97478a52155aba2c8170f655d0e065817101c55d060ba973f8a52052ab93c0872e4d5ad629796b48c8716bc1498642a9d353a4235573d82e25abaa64c52929915cee1fd81c4a97b08bca5e54438032510a13bc277066608ca84ac08d1eb64252b9cc15f02ca452ab9bc29b22d15cd6b5a817eae674bbc04a57318a36056c2a0525588a6119432f50fda4aa05640b290fca4ab437c0ad9254ae5f45c414d91dea28f120423e914682670584099572d88e61964232854eae13113cb84572b890e566ab94d7052c195c9e28f880aae4b1a64b1957238a36145487a57218a82111c24b56f5864e0c8c0a64d87adea361aa1dc53328755c7e211896792ce1272b8ec84b2c195c6e00e803104615c661ee8882ae2f1b8c99757158dee04141ae554f8dea553ab89c3752d195c463bd8790a773122c9dc570f807e5c1445e56bbad762122ac9c9672c194b9602092e494230a8450854bf86ca564a975c48d25d5528621f94bea79f055ca504c8b810e4f3a568c48315a120560ad8814875f0ebc645538586e64e12a98c3652a614fa69f496229433020c50c540f854a503ab54c6c92d515c3636186feab930a84ae4570b85324c829cdc2a1273557161a695c4aa971a64aa5558b86ea562a9ffc2a527fd031e18f80c683f70c740fd47b1863a1ec2347c3e10d1d5a861b396a0ab5b1224ad656578d8e595aa53c053294d56361b3958ca90b14aca42478988ea1e229d2d3a50849559623a9564ac5b013cb16562388e2588a97bc63525ed5c2622e865eae0f1264b82c9670849503e23982870d32011c2e6940f046a07f4b81c1ff2e031114b6b56f59c165bd470856ff87be2502b7ec17329195bee294816f0aa9521e2d19486adf30ffc17256f787be0b52b7ac31d007e0214209831f00c21decb79c8492bad5bc6140807eaddf189433756ed8cd2)) (q (ReplayFast.packedGroup 6 0x419634c828d14fa53241f390650b465dea832c8830cb5418e9bd803f24a641940b99062a0cb00fca469063a1ba520c9275019888a522278dd03b01ea0a3414391d709063c6c34c911d00ef011401f80b3024e0c4403b82b700ae4b5c3d3879b1062023c211815109564e9a78dc83d272e44e276bc0572eb136f62e68db9802a5efa4b3c967084936de03b93b7062920e61ef840a81eb03d48eb8839207526f66de808e90733be4241803f0413609c24b40f5a3ae0a3441e803f011a03d4101827b1072406405b91391dae36dc6dc84830d32602c18882090f360adc211808f137a12ac0a8810b286520e613d91d7051a00fc41c8f1b2e4a1cac831906502a205ac0bc808f1d8a3c643cf851b1521419614691d702565d1cc0f506384f6014414691d71e36173411a81fd0d32553c2419809007e418c8328151011e1e643ce92c10f2a4ae4a8382b703c20c3a832c28d1b0e080c8eb803f20ca607a831c12920c6100c18a5065890620c4701980aa0c7042c0f3980313793c6e41e91dc90730a3441e803f20ca5c94395883902a205e404790610f3e1e6c6ebd2ed10965c8241cc27b107a419441c906120c612ac09594329073014414687978b9a510cbd240f581ea4472104c82f10724b043cb950681eb475c81d8f1b1df200fcbbd8d87090600fc07a8151011e530c3cd820d1bae602a07ac699051a168cab68d87090600fc0419189230e082410694c3192203d40ad8181279242da8c3c0590906375c8c3980b0f36565c8529545279146262d1828d1b0e120c01f847328225cbcafb96671092213410692c10f2a375cace4f1b907a00fc8c48f1b2ef6120c01f84130106082410694c32b965c443ca90dd109a5544b069256a0c700fc2098423100e20cc0ad884d200a58348315507ab96541c95c5545abae0604aa240f58826016407a806f0f2620c400984a3084560c634c9418b04b20f48235821a5824ae23e5d7830d7903d602c806f0f26004c648971101ea059c06387caaff3123c28f81932b515c4602c8c9100de04ecb8857c5831e53f2bc4d2c12f895bfe022949f80f6527c03f4e0586225bfc18a4a118bbe5e2241ec03f1c0a6094c1091d702be02543ce8833084a108c3cc883b258220f43328a1120820184ad695ed29fa4b24a47978f848a0894bc78894942360848f8483db04247c4901883d2ff2011c702803f11f612acc1091d7304a04bc8209483217a284457891fcb05f0d74a3b8313305b0f8c3465825b0426092c14c4452aa560867029820b037015cbdf4e058542475c702884b30513816c0d883d2ff2011c143828d30120a8401f879b106256ac0478425084605440a985a3095609dc11a9443019207f470290b723b20d7429494e2b0530a84aeb903ab03f1094c0f8422b0370a8431e911caff322cc41e844530361a5cc14939b107a0a1c01f80910f021e642d19199205a20ecbfc581b91664e6cc14803f01221e84450981ab05740b4ad69198b03746a48eb981b235560a69cd9821807e6082c11d4b301cd51de1649476afaf0c9cbeb580d8dea1bc430f580986420c9411857c594fa0604a7e577b884a5d1e41996e9909a575aa3bc2cb06b94deeaeb893d927a56aa39ec4a70e793a3e14f91089cdf29f4a6494772e8d398e07994b69bcb0c84be24dbd8f365ba26ddc5010aa520f67318eff1cc60b6401f841320820164459980d253e29b43c088fb02161e843cc879d0b56208c9608795106601bc1298de51b760434a478dbd107a5dec8eb832902be608c93f4dbd8f3220ec94f82d901061994312848f1cde566c40594b70a6e3a3a6ddca6d116618f416c803f1b7636f48a2980910793cce1f183810815379601f8a6d11660b646f08de530123cca731c03f26f660a473197f4b0533ad49bdc03f26f65fd49bd8483116618f401f95d72dbe2124426982725821e546d9959cb04f120c4258849109a1e6c960879527764e840dc9470a6f700fc9bd9820b04b18f489158238e6a0fec1e35821952a0242c0fc5a3095650c2c0ec16502b243cabf5c16b2fd5606e39a9772ac2f0dc4b0b56efadde22a4c0cc8512bed227644e97ccaf2f16bcbcb5525aa4a1922c0bc7332ee560569cb8f06aec75d8c3d058138e6657dc44d97ccb0234e5c771580184f20054b6cc0b32db15fb69db93caaf9b1894320574d8e6a192299cc0592671374e379868894c3145429e48cbae9a57da31eca61119618f445980b32f9a6004bf684830542375c6e995d710922134960980f8f2a5672be6c8cb0c7a09ecc079811051a00fcaeb884b109a1e6c4188795011e1094211947102a2168c25597ccb0230a840598ef8b01f232cc06c2a123ad602e3c987a72b395fb64599168af9b042ca184f33907a466231eca6111964e5c15091d70c7a398a745c44b0a79232e7458a6105b200fcbfa97cd11964e5c7995799825605e426197992fb95fae06593c69d175f349cb820314c20b6401f97eb2fea3a2abf5d7cd272e298401f97f523ae1cd401f97f51d1e3bfa41ec03f10795f36332939714c20b6401f97f501223bfc41e91f0aa4305e49d34081824e0202530d37b272e410416c803f2f9a2984a9057cd807e3afcbf5866501225f3483f57ebafc64242a90d52112a9571e4638a7ca0c75544831463d807e5fb431e4e6385423be231ec48305420a7c146803f2fd6) (q (ReplayFast.packedGroup 6 0x609e3498762b04b14a4b7a581f81c60de4074580b88e651543a0865aab77001c00695baac53058cb1456398542191a663c46d097e534cb1c8cc6b0135dcc45088511179600e01b894cafc700dcbf15765aeca2122290c8130a41600639b83fb0ee950862e49420ac8b1894b2257ed853e5f8abefc5d32eaf014c263843f0861505622d8556a82711bca0a45d98bb211bca09486ba9b23eaa427c86b109d5cde13d9808ae67535c77d4f23a9ae3c8aa3dc79528f55cbe255956aae5b1bb4b1d49e78b0213842c2445d88ba161c26c89e68a8b1cac2a257218ba64ecab88c5df2dc95ba602d884b10922134418883b0f2a1094b6d806f0b46177c1298618ac73168cb1c5409a812592244dd5f71136605ab72c43f0c355ae61c1814eac9311bc21f96b8a9bf11dca6f541f8e6a507ab1ec37104c558a639d8544abd30564af24469888211a2af2c03d2bd1571e8b2829f1f4155164eb820f13d554868e9829b22c9541e44d9336a9b35f9497454cb80825d5a69dcd3b1a720d72a46cd491a8a0d72a3fc0473011159e2258566a8eb0a1ca7c431387c20c4a4b8c0fb28a51ac63588970a8b71bdc28554338b1a340aa12c47329954ebeb8b969d0cb524f649e88bca6671ad4999539ba7364eba929c4bd019a038a572c47315c9437686e815902ca43ea86ed0dd02b6494a84ed7df21ba057c84e541f87f60f0aa01d51702994ebeaf291dc931b06144c69648a3135cdc8eb513988fa125c23e803f0106212c424884d0f3620c43ca9403284a109421197911baf1b3c256862a906720cc182830316c120ce59b830d192908fe103823e8b2f056c4d343e78a32202a014c3e70b2e00a489c43e79bae00a41f391892fee3bfcbfb8d87007e4a7c53680590f321e7447d92c110761e5441995cb084a1b3c8eb9739275e507ca19873123e21224af6963b01ea03cc2c9948f25a550ce536879f25da1e7441987950f3220ec8f8848929f61502a0fc059229649dca47810d296e57b28c4cdd70052462477f81b71b0e00fc94f8a6d0f321e74960883b0f2a572c9d780f5091247c207ac36f00b24ae4053824101e94ebe37695ad1ce54e9e36a8746a67f032c8c3c16b02990f9e6eb8597005200fc0469187016e516c34c803f07ce5fdc8eb933f0f421e643ce8823258220ec3ca8833084a108c77f84ab0d3200fc02c95cb274e5cb4891948f0b0e47fa9d3c03f253e016436791d7011a426429a872b22460434a4794b72bda4e9c2c39278a74f2cec90282a507f657f48cc5187805200fca2d80290b2e1a6401f83e72312475c99f879d1066108c2559186a67f00fc536809502b23b1a8c3c473221a05e40959433230d495e239947f0aae1cfca3a524fa8aa03344de518980525fdc6eb5187af32264cbed5139807e024447d879d095620cc21285a3050e1a640228445025e5d6431080210046039ca5982a52d35443629181792dc9425601f81652e6636da6ebc0291bad36de39b94f687cf11cca648a7d07ce36da6ebd03f007e02443cd956f2081373623e89549b6f0e3c44186330cb1364623285569193049cbf6941e9073168c9d74797808a02cca9045978052609441e97f7240108fe11f85970fcd12cea6c964f0ef903d6078808187b24cfa03bc4a301de12cc42b81128053020407a828d00520a1c6de82870d320a6c01f902300ee057ca37808f0b461e643cd883b1096575c22293af305501de146829b0d32442414380770912120c8cc4029919209ec14680810b9a09dc34c808d005206dc41c4029851a03d404088c90f2e09ec14d8029107a00fc047879b1096014414685cd046a07e46c38d912bae3bfa6c8c03f011e1e743ca8799107651bc20988070d9e020c02c94c328e21dec1b784a301de044c3da87bb2636031c44389a70b6a222435095ed2c5247c23cbc27b0b9a09dc34c808d02a205640b28797107302dcaa5883906211e5e02885cd046a07f4a21956d0f2e42fc463c8c727911e5e0288796919303d414d828d010200a46c3803f1192023c3cd97371dc63734241980a91931a6414d828d02b20594850916b299229f423983e7119100a634c808d1b2206dc0af80b72046014413d85cd2e4a6024aa583113062553c11a872b07be00a40fe90411d6a0b5c9dd943f0f3e1e6c6eb90429b231a64811805104f61734b929809306255b4aa78235288609dc395802903fa410480a8eb51b224eec3cf879b25da212c6db9721208536dea1f95f7209136460a8815902ca4004ae39042810303d414d828d107a00fc2099095050e02040af9825100e51bc04786cf0b461e643cd9201258220ec425848326f659acb0694b72bda36e48ce4081907a0a3414d8d91050e02049009129090601da040c83d22de0204c009128810320f401f85a30c0a109404088332dd2453a6c8c287008a407c6c88d95206602cc0938081300218146db5095a12a609441e803f28de023c3cc879d25821e549008f051c46389c241963ca12b03d441e815902ca411c41e8f05107a023402c920124123224241954514f941960658f1b82d603824ded56d221903d607a903b137a3c6a831c1852c9126f641e803f23ae418c83281511379419634c937b051a00fc8329095011e1e74419913921b6520c9265095836e00fc84a97472273032c21285a32ada53c432d5065807e419485b81531379) (ReplayFast.packedGroup 6 0x2134418883b0f2a108cacd806f095a03cc1b797a309a962fe01d880114d91e3e03084890f1d5ea624181852de7029c96096f2af2f063ca794a4ba5821e5407a8a4aae2b088cc505671873e5aaab0ec71f0ec156f61409828aacf131cb0e54cd807e0594a665529863a0c7c3c14283aa52125a138c1352ce20a0c1389567034a068cb8a979b11a9559eb38813501665ea40fa93b7080601e4ade88d49ef7006401083dd027201f27b1cf4b1ec63f047bd821b8906061424c954129f9085622a9566800b086c0028214a60b4c14b16459d8b3a0802548d2e92f2e20d42258a90af2f0104bcb58bd8d5a1adc2ee58bb81f615cc0d758b9a61e0e3c0658533298962de1a8834305151c96297955d298e06a439258b589066174aeb58b388fa62c6041939cb15f53f4b64d5411179192e39f864b0e825b22886c4c322194fee01b93fb2b5955de4189576b15705e4c5558ad813252cc0725849898605e42c680c924a6137cc2458ab82565ecc2c6931903e20dd4c54c3e10811013e027987d08e21244a805507aa0e57dac53c05b2aa96296ad28465289d130626094d2b14713742c25501882e5404a50587d88aa61f2992c24105b64c921abc6b70d72137c1ab85ecb1430ddcb4e4ca786420ddc1ae4ca3844652ca623cca3188e1584653589fa7363e7ac4ec0613137523caa0960cb11312ac29e52d980724b62af3d5e731115f9e1489858afb71744bf357b180a25ec2be1c2992f85538e26197daa7d305c49f4490f891e243a9a7c0cb29c5302602a934e8da71b4c604577188ea5dc2bdbc1a52f6d5eee24897baafbb05e4bee575380c65d4ab92c2a52e493a164038e8481531224054560b8dd2582ab1fc5ab2c7d531604594c4b1331c7c2354a478092174c140843104660374523589788fa6256b0f89aca73f12fc9cf589380a604ac26393d2af5b04acbd65891807e520ac47c0cb02e214bc0c081488f1f1a3434382b70bbe1e3ac46c48d010a4b04405800d291d622e03f93ef28a6088c0704487882a121a645c15b091e061464587992aae000400193ceb1135c2c8ee5887aaa2435ac42c13531071114b784a8188862a02c2ec84b30ba2122c40c03904ba01bac3fc7d10331573612e95ccb0fb18dca50587b82ee4fd2b2ec8a12cb9555623e9554b0f30aa432e4927a66e249c4d6587783b60b32c3ac3ff23c153ce24794f2b0e71cccc38c73b23c15f2e14c97caa7df00649f757bd85325ef2c37c03d012161b686492210326413ac35c67f07da1d8ac34c019004201ea179c023003601ea123c2f3048d619e14f829922e959d6b3a92d6b0cb11dca3658638a5205cc2a8413382660584a6e887700021e8caab546d82da51b2c30d31902f25eccb4f97dcb0bf168cb11544d89565132c2ad8550c46331ab9ad7352b2161763e192c11319616e3cd984eaee305ec04f52bd892e212c438891b2ee1204695e96808c77165431d870b102155d601d8424a7cb056c9dd53d5830a53f2323c0930f421e7c45092ed27aa191a6d1c177015a4f92133c32d2ae2099a604c36506612ff637685932ae92fee5fd82950522460a5fdd219053645d25f0c15b1b450ebe5f083af18122fec1cb8bfc98130ea41ce8c08b0b30a6c8e058578c621682bb0c40d2ec1615620b846d2af952769709541093915be023949d00f915ae2b7856b08d5614e0bb946cb0a305dc05e584f82b6023ac26c47d2ab555860269560ad670164b595547aa8e5b6ac23c3dd0e51610619188070c7a5ed47034d899b120c8c403863d1c0e372cbdac05504f64d3a6c4c807053e00f4bfa8d88aa130c8c0299508af6705e40958e3a82831f0c0a04f1b808a3c6aa54c471260d3c6e1908327024e3c6a403d4a9100e381aad0c321064e224a973c04525cd38ee26180e4900f389440380291a8a0c8c6efc17728d13496152827b0b9a08ca5a9c321064e012cbd94807900e38945a98d252b423462692cb53007634925a9c5cd1bbe38ec1298d1f00762d4a6efd5a11a3200eca778d3f30825f046ef55a180823496a7796f530825f0469254ef86460c84193804b2f6938ee192832100a208da6b3d5f72a824f8a692cd251c76599c6c64807808a201a69cc62f08e655f2403ce25308e53bc19181272fae12ac193832101c205ac0bc81510826201c69f8d671a72010428d95a0a9df0c9419085cd29dd612e09a9849888a1422c23c323308b02b423b930696b32d645a783a1170554260939508b087024c0a892e6b07b2d545a6839516c138eec1e8e3aa953014ca548e24aa9311bcaa458419bf20a446e5583f8b965b92568c84b10921e6c9608ad0add300ecb744e1d88de172c32c4db1946e36661ca8a4e864736c47068d8909060c8c193806109322124960948f014e38746cc4bc787ee277258ecbc701322c725a9d6651c192d2e191832116962d4c1d08b6c9b33029c0c28d98b07b349412e8dde8fef1fdc9ab583b8b462bd250ac089082e013c50a5839898e58b2c1bd2c32b2960d601b97f48413120c01b82089c3b06040a7852f1c395cde151804d2e6d5bd61a58341069e0d34a46551786960d3c1918327028e545cb7a547f854a51faa8dd51b0f31570e0278089082e570a9a7c32506424d3aa3fc27928fd542619083272a1160ce2c78508b04b05d4c12582b898660aa9fbc17d27ed60ae022812f2fad))))) (q (q (q (ReplayFast.packedGroup 6 0x20dc58682f505ee3812586c0dd028e035c101897b025e04ac37c80db016e0b64586495f92b625b44af86c518f2585c121897696332f4c5f48be717bd257e4af895b17ce25b24bdc0d7028e20cc2828501184d25ae095895d86a225024acc96b12f625645f3895c81b74c0c18080db0149119ec5c80d70d1e5aba110c2e91619051e09581511632051c186824f317220cc302868f2d5e08849d9869901ba250484c83e31622154c9e086df0e8a149c2c084ef17ba3d8c2338c471eda05547c14b2582be056484b4467991205547bb424f81b60272110c3793172051c186868f044220cc30286970d322ce458c810b26fe100c09380db1bca08bc3a6824f166647847e191dd23ae3f14c4f889a849f1d3486e939b21fa2ccc8f08b251136475a117c1fd046908860a886ab265e4fd4b57822f04422f84730422182ca05646d2414796720544c5c8379049e5c5c2e685d3028e0d54110868f12825abc0f393f5045e119c31e90dc88cf39640b28e66845f0d641aa8d691a7605746a8422186f22ce412797170dc6051c58886b50b9a054406e87450aa5051e1bc8b39049e1b8cb8b85c104422c642338151106603741908147253a08bc18883df1bca092cb6684512ae508be593814786f22ce412780d32e2e08bc58c846702a220ccc5c8b4500e6051c1a88c0f014a114403394bc828f20cc59c8379049e5c5c2e98b4500e6079c277850131722c6417a80d302a217cc304822f0b46042c6f280b7262e029402b844f08a630bc0a3857d16aa475c8ed8b7916be44725bcd24d226e62748304b5fb1362d760ab900496ab4e245aa8b5782c605748494b5596aa055489f8eda96ab43b48718ec921f25ba4b064b4581a62c640a898b906220f7c0958c1c96732c640a88833317203741bc8321060e09ecc50932f0a02036c3558553013a303c139424f9066093c2828618849f2c642338151106631e418881e700e6036c05b80a5089e114422a824f1eb6019c34696cd1663167c2f64b2783ce20cc03998ca963304ac58c4b259e3200dc94f906096330544c5c8b1908a62c94069814c964b2c6422a8451089e0c0c17d830108ce05441bc8321164a4dfc9fa9717265e52ccaa786af0c32093cc1785ec964b2c64228830305f6119c0a8883301ba0de458885532d3a08b410f96cd00e2141430c824f00cd2c661808151164a4c0c9bf8b1902a220cc06e8dba964b0544c5c80d319c12c660a898b906f21b7cb4e82a501a62c64a64814d0a661d2a58cc15106020de4b4e93f516220a9436f80dd26fe154438d874496231404419446781ba20cc23384570116022428081510aa232a2419cb7931722d7c06b830d07e62c4441983a316a92c4e5868b1316322c945f38b3907462d5a592cb4107462d7258ccb4507462cc2589cb2507462c9a587c2412c2d2c365868b13161e2c645f3c2412c7a0dc4362937696f304ac5bc837917ce62e45af932f01ae0c349fa91d70d32174c34796af1ec6477441e91d296f30de45f38b5f06064cbc1868309276a07f40ff8f5b0d1e306c27885030afe2de48ed4be796be1b7c63480db06060c3406b809d066a62e434c868f2d5e04ac9bf8be699c35abc656c1d1185d32a6095937e98d31b8c06e86d90dbe1abc5af830901ae154c0f5894106a2306e34b85ed0c39302e22a8d90970b571c8f54b5fb17203741908b850d561b7c36c86e301ae302c60d85530c424db417d83e107c6161c2758c6919592cce5998b5f07462d0a599c3bb074e2cca634cc6919520eec1d38c92995332ac1d18ce098d3196c8ee91db23c232a4634856119f132a63b58ca90c7e341a656c65b1a163424656863f0776477284cd09923ad580e2b0811898172e1437186d92c06302a9b6c2730c41302e5c286e301b6035c36c86ab31720c8431082fb04e602746078b1097cf302cc4f8be691ab2354b7f4b8582560de4997936d170a140c5b84b8584f6188430f822d18f20c425bccb8516f21584590536da6da04bcc65c3012aca02da9e2c5cd0c414db69e2894107be0f8c1a8835501ae62e49b68c0f1835500e3a69403186a492ec65924b23b9632e39b873524d1500e3a691e124da49d4c658fd2a7070a848f5536d86f2034c06d80d7265e0374190956128d60a8c227845308aa1d34346938309e242740ff936ca78b0de413d932e983b4fd40a3937e9817307460583a517cd44fe9e2913e985f0f8461751418afe307c8ed509d89521ca435e4f5b8de60f8c6f24c7987be1bd41268de4985f051c0d54c0f87c2100cb57937e97bb15fc014909d17ba311c15091d297bb476c0af914097ab303c5ea8bdd074a2f4a607c57f26de311c1dd83a318f1051ea01814697db3d6c6178c0f074a2fb2127c249049e5b32548c163053a1cec54858b987ba62e44a04b778a762ddac65c2a10e762fc2323c2a10e76191ac5cc1d103ba0f74c5c93c9261d62e622d8461317130a61ee838e983f2f2c60f8561185163261b886a4a48f491cc63c29705323efac62d4bd2e2d5b3606d96ccb187205c3f7562780761234a61808f0f3a1e543cc92c12c4d622e0ad98b2a79b04d49e654f9826a53e29c6c07f27de4e34c45530588e24c12c60c73329ed62e622998b8ae5f5cbc21155b9810a4b0440580a70a2656e2bd1c2a90469516601f9459291d555623e803b00b622f4aaa884b1092) (ReplayFast.packedGroup 6 0x311e14c93371132228c96087a325c20004b1b4c3982e614a453e934f036530be14991c0984f0a4c610c25d2ced307e0658171009655da60ec70f0711160e2e9843f0b0505060a087a698370a5488e4c19935a405231dc6c90c7519ce24682bf0ea619ca607d31d0929303615495648f4b0164ae587a525c13026221939297f3005411980d727951fc6b3395830932588412b825f10924b0405383d901e21fc25f6d60d224d2fae1b686c5037a54c49a5832e97d30f8c9b34be18d8a127c43f4bdf8d9a0eb41964935a76a52ca0a2c52d0af5041e0a289348203041c0804bdd81e604525eac0f3093e135c9a6811497a75874494865e96bf12acc2f407b80f6019403197a680f701e403d827502412d565a5834f1c0d2d2e5a58b30908f189424788469697384c6fc83230c7a53bc6a24a1596964e5c6fc4967aa12384a466c51528090d3e7098df91b120d3a44ec1e119d50d3e70983231a8a0c9605894a8847309e405993cc823b10fc5b94035823a00d46fc411d96aa08e408e8e250526372a11ccb55023a227408e828d069a0d2c1a08325069e0c844b38607119a08e24b3c11d051a0d341a58341064a0d3c1908231119b0134a46489d8532389201ac6991d0a00d408e889d29de384a44ec89d053e0a846ea489d9a7e0a746a74035823a0a3419283210d2e1a64b9b97b504f63a141188233006a168c4668d731aaa35ec6a784250e6a2272466c83d1c0d0c5e4668a6c823b384ca778807023a0c5ca8344a79142606218bc317023a201c3128b5f094e16bc6aa8e6d007a28fc39a8e54894f201c191834d06960d041a78bd50c7a523218bcbd3023a201c3128b5f062e5ed46fa8d1912ce34fca938037147e168c39993b31bd10c5e08e8807062e61bc3d088a1266e168c9d9880730de1e84450803d0c4a28fc1a6834b06820d3c2538e910e6a397a253c807302e38ba18bcbd3023a201c1a68317069e019c50a8d111a6a34346ae96450072577445e9547010a1054b3285ad0b4e212c121825f040e560cb10891b2a1a004c16180ef2ee61c34253827e97ab3554c208dda97a70c8c9cb8b5e823b04747164757857e123cb3a43d18902189444c88450cda228c3fe92c1057e243c97080ab05ca0b8c1e895bb0abe5a3c38887568e131204312866d25820afc48792e101560b94171870907a256ec2af968f0ead2de6190832725cd2dde0308489057e59d25afc11d0d362d5631c8b31900e384a2bcc9210ede246208ec6970d263a142bc8b31023a384a4b3c34d069e570a08ecb551bf2347caee8d1f0076112424e8967109a168c3ca8dcb00de0134129811c96ab0d341a795c31c0d2cc6709834d06960d041a7948d1a3e2d5453646b3806e5f022bcc6930d2e15e435982811812384c706834d06960d041a78e071b9a5232359c2810d761acc3a28b31015a2d2e1918e1296630d041a5840929f20c8c7218e8d1696475a2bcc6930d2e2cc42bc4b4b87f22d2a598ce851c260c8c9d180ad0d761acc3a18e2f1c321ccc1568b428af315e470996f516622d563cd884b2bae22f46c64b3186460c8419398428af3012401a96f51c26381cbfa8dcd1b1904162bc83ef020a2cc43b24b398076016424184992b065884b33884904820dbc9608b3926492d16ac196212cca2124120836f2582098c59cc0a70fca2cce1ec80f126852cc635c84de964f337409e8c5e9633631c8e14b158e522afa1e9c3710dfd0e1e1e983868df71b1437d4b139f4e4724588c29122d52c3639092e284db011c136496b92d630624bdd5d3265525ae677853b19e5257e021809c92bb4724149916a92b33a3c894494191761bfa491c8bf1176221c3a485b90d4612c20a3c14718412376bde932a9067188430e85e90d3509b6136822e8d1f010cb58459f802a4b1a2c0c9230b1d036e06d8b148aff11442318660886711bc219438987aa0e222a9c4592ce5119e23793d885df0dc4992424f85b62c3a125c4770cb109262279414828f33d429d8cfa80e301c4095840c81b72ddc5c140d3889e114c2c04073a6de476a038c3791066036c22b845101a6141403898c5049625ac03980db106613bc58898b901ae034c65680710a0a114422b814705b203747ad914104920c0c184824f04062c4a127c379265e5b3435782008493035c58898b901a632b441984ef028e3d6c60f807301b6114c227857d01ba0de412482fb049e09ec7d4969f275e00a42a9843f280509267ad80db08aa113c34680d31066114422b837900e2631428296cd16621862039c0db08a2115c1bc80d300e26314419850509de115422998b901ba0c840f38307061a01cc05b96cd08ea11dc30c86f50492167ca6a8f5b066a1d3484e424b85ee0bbc63c861880e304ac4ae883300e2019a110c3df0496379206dc57f06120bdc181837904424cbc35f969f29665c5c06b80db08ce051c41982d93172037428085530d1e13bc095894107c645045f68bd511ba30341d28bea91bb30e45f88bf9041a2c3a2bfc0d7028e20cc2808c2484431a3c110812f106613bc280897b0df20cd410180d301ae036c0a382d901ba0de4190827b12be37fc46e89592d9a631410f81fd16323d6c60f857f1f520a84710920f0d3226f246ec2f505ee31e430c88dd2979088613d897b0df2080c06b814705b20374586801506020882586c12b06f2)) (q (ReplayFast.packedGroup 6 0x28ce470968c933f1c5c9c0499586fa0c249ad499186ea262e17b979e87a30f44bb9474b8e3a1d2a4bbca1f0ee2286a067c08b00c6033a4a8c37312a225d20d7c0fb07de15cc0d789db2992163a4bac6c50dfd215e07883cf268512d624f8bdd10ae12d24adc303081922d6366820b065a55c445a494382262b741314721827a1c8219dc0f3067524de022938c92670df417d840891db152c9cc48b585b65a923dcc94701251e2e0f695f28e435a5c0b387cd10391c7e09e8cf88d3f04e422295be8cfb1ee4089465386ca5a8a19ec13d0679193e96796a28aef256c4b0820f12e9099e368820f04cd15d6376824516650ee61208b3282d3079c96a411b8cfe1a6a07bc30d07c62ad4af98409126224040db81ed03ce07541af89ff02361c5c07b8cdd077224cc66540f78aea046c38f8721061a0f8c55a898b1202250caf981e703aa27fc204835f03da24c407b81690cfa5e320b4c7170e0e06dc2ad875b0dda1a6c31c864f02d22f6c5e88c2d180e2e5c121820f0b261b443c5888b0b6905a60b48c5f164e2eec19ec0f119f105a61d3839f19ad03de2ba830d07c6262c55a894308120d1408d87210e3e1c5c38389012be6079c0ea835f03da23b4bc681690ab627fc0a581b70ca615dc34d82d50c9e0cf434f88b523822e6c8eb813d19f2437c80280f7293922d61d3839f17591a7e5c78b9317322e4410783a113290cf618d833d0d3d1e2e07896548d3f1bb45fa8bcb1802091459988b92b190cf619e88b5189a31641cf869e867b0cf412182450f1631aa476c71f0e4219f633e8bbd0ca711ac017801d01c115d618683e313162ad44a18409068a046c35b87210e3e23b438b89012be627fc1af81ed1262336c2ba867d177a24dc2354575861a0f8c55a893113162404af981b703da079c0ea840906be250c4ff834502361adc390871f11da336c38b978d0ab61a6c329893708d615dc16a89910aea25dc5df869f19ed26466278ba918e525de2ba899e926f25dc5748aed14660e9c4cf48ed8cee17b20b4c6530d35046e18683e3156a262c48095f303ce07544ff840906be07b40db89310eca61ac3b1855b2b2219dc5de816919b623b432781b11322320467e811b126e0e9c1d08c02926f47848ee873321b6317409e8c22823730cc6338cc302362f022bac39f074230ca0b4c30d07c62ad44c58901128657cc0f381d513fe61ac3b18bbd0eca10241af81ed036e24c40b48575036218141dc8cd9199224ce5d880f10f171e2cac643b9989631545e48c570772267a2bac665126615d46258c5518a619d6453820f111e4d24b2b457584861bb4332857519be33445da8cb9114e0c6407886748aeb19942ba8ccd114e1b0cbb545758cca0c645ce85748ceb0f64a0b457584861bb43328bb3174624dc45383d90cea225c2ba881301f22eba5cec31904861bb4ac688b926822ccc4538cb692671bb461e8b9d18ee31c463686c7063209145998932972b0104acc416987c6609c18683e3156a24c44c589012be606dc0f681e708120d7cc3587630eca156c4a181d50cca05a45ca8bbd0de600d415882ad012e4bdc5cf867500622afc2e88d3e973f080c12183d506361bb42ad86f30aea2c345cf86bf0ba22e945dc80f126861ffc1984ba5974e0f5418d86ed01e2204c19f889710d21f4c2f281990d4604f426a8bfe973f090c37688a7112e595407880f9173e2e925dec09b0ca60ac25cfc8a7268222e44479349041e1b44196839f2b1a2e5a5cacc8317ae2e7c6378245116905a60b48bc518822e8461d4169972a313462f86c71796316c1cf864f036247848ee8c61065e1ccc40287cd02d202341584ba1873e267e363899f2b192e56453888f26824d2445c8b952e1a31425cac6d1041e0cb41cf958d17a123b63b186770eca56442ad986b19b62e546328c3f189e2f34631820f11d92e565ca8bd918e62e84642967101e24d425cacba9172a34145de8cbf023630aa5cac3d506362e546608c31177e09041cf813d2ce203c46d092ce972b083c5fb88ed17292fde37483d5063603c44768cfb17ed2ea665a8cd518062ea408dc241116901c608d8070849b1a1c126868c879b00f414d809084d30f34120836904d136463998d728d3b18bc34986868b77144428487032f0d133e25e84cf26b916de2db869d0b75327615f91ec91bb25ec46e8faa92f723744bd4c99993232726c6c6f72f353626b2e93f095d75a44b064acda7662b342658aea9af7149c38c85569ae758d46ae4d69928e519a6aec9472c6d355634995809aa34b04312880b001a4b826a7d29d29d132ce96192e099631a54ac04caf868e0d0c0d94c99995e326c3b58c98995f1dbc3b68cae993b32cc64e8771196134fe1ba837d046d34ee1d68a369a6b0dc4121976b0449347e22586409a331454399853c8fc700ec3f14d1184ba00e43d24d0d890620ecb1d805925824b5c042803b2f22590c2128667119d342e23b804b02e259e467080bc9a1311d40524d07848a19ac1124cfb8482204c461958c99f30f5448f81990fa62072385c24105be098a354c3f9051e0b922cac6c90e1616543544cf589065bca679c287305133be438844d1c021502670c2a72d6132b628a953e995302c4c3d4c898a5e0522138c4410b1609c2179c27905e601fc06b823098f312448ed4c698d2e0a1c05993b100f5) (q (ReplayFast.packedGroup 6 0x20dc12542eba6c629044b28ba9073e5c5451341078f4e55dc3d440eb8186105c00e864b23a203ac67094e1020e0bac8a141078c96474407594e1020e41fc75f803b2af20bc2083c64b23a203aca708483020e3cac01d956305e1041e241864b23a203aca7082a7003a041c670957905e200ecab281711e723b3cc2e88bc85e3192c8e880eb054e118c22882f0820f030c23184511dc200ec08382f1a90e1092083c0c32af24522075c64b23a2114420b80eb020e2294ab080af05e20bae0b882ea85e3478432591d108a2041cab088a5015e0a8c07583ad05e20ec40b895d7109a1e54425883110e22124241985d220e43c47678da71b52591c68643b182a2423c83f9087117a05c4425901110e256c21d6c64b23a21144a5c810685e300c400e92871e7200ec13d9579289608d2175cf2720e6550c87441078c9647441d680af01d6114420b801d23c20ec417580a505e2498493a8f27232e41cc02d829d31362784939846108b227fc083950285e34784519864b23a20eb4228801d05d602941d880eb13c2118422c89ff020e26241789037031e540c8dc42f193c2118c22c85810d2e1a3434382f105ea17cc4d289dd2a8a06f406b892e8b03160490a42eb875a192c8e88305013225e4075864b23a20eb418282eb06020ec44ff8a7308b2118c34680af082e06fc0dd86fd24c23c9c8cb907308fa00e499c46fd8dfa160494798af211d1bf68d098af206d1606a6c9216876347841d6864b23a203ac0618461005e16041d88099029a1bf43e2896502aa431a3e2c39907360e544c089612d3a23841bc8957037a249237ec02f08c20534520896302aa06ec87898af20210ec6228801d014a1f144ec8a4107621bf452b47c588a200740528baf01ae2e7c5218bad0f8a0e961d28397073627e21d2c9dd074a29ea521ca43037a27741d2969914f52ebe5d789dd073a289a5d7c397072a275a5d6c989072e263a5cfc93b072e24ba521c1bd14cd160606195f3061a114400e80a50dfa293c8f0858113f228ce90a829d22e516061d289f0875b030c228801d013e47841d68107148623d447c9713146623c4a7683a10e9a24721d6c64b23a203ac228801d0142478404f88e3075a23d45cf858111f12e7e0de839517590eb647180c30c9647440758451003a478404f89ff173e23e40de83ad175b236c06b88f0973f114400e80a10b030c0c48a43ad91c61184018801d004a116401781bd075a5a2446d891d0a961602521c451003a027c08388f507360e5448e88f10f8b1d34b4e817511c11bf60be874c8c97030c89682d90f8a192c34d86650dfa478251ac6f506aa0d643798a428dfb0b6406183f7081a297430286130bf2183c53589b314de29dc37e88a68c970b6406191e1081a0fdc3258a3512ca058c9064a358c9647ec23e87c50932212c43880c305b210348f083f711f202645cf81510e5605c490695b1218d192e3e280c305b210348f083f711f20c8c23084510056116451a8099173e38c43254b9f94ba118c22886050cc128d61fb8a5d08c2114400e80a50ca259b23e2c0c3225a0b6406191e1081a0fdc53947a588c611442e6987881d744b4061d04b01d63ebc06180ad1e1247ec51a92050f4a1f148e888cf8076599c12c826100765d1c211842500c2120c45e96df2a8e560c424884d0dda229c15d92c110761e54467889727a24e823d2c7c523a228d40618665057e2e7c034803b1a224f8c05c87a52582094c42495f723562eb434d82d1142d2eb6018801d0b9a5e8a5cfc48f0f8a474407580c3176226b4960884909323cd40568fe88f8b03ac06180b11f5d045e59987e504c503ae51a8029240a045c075904b146a007401786fb0f8a054425580e28f8b122401f95988df71224c584117811a030c09a80b881d7023406180b9026a03ac04680c30172009456140eba4fe47448d082911759030e20b91ef240a045c8e8846308a2007401480eb29be4ffc7cd804101861bec21140c3822e47445aa80eb0d3200a400e94df0956030c7f88d7f08c61184228841b00561164a1b85c926f22e7a061c4ab240a045c8e88029003a03aca6f8f5909063f7c231845127fe06dc017812b27a64e5c07380e31ee63abca5981510a36246446d938501e6030c3e2959a81d71144983811723a248140148b551ff64e5c8e880291fbe3d640308d7f00620074757803b11fa1bec21192e9084a03ac7cd85a30e0e09ec11b8abf176a239a37dd5791fbd03ae8e885af1f3609ec47385a501d62ebc48c40eb9af235f437d8be711762f840754bb58dca1b6447f891917ce560a5d9c135088a56d25d8c4511fbe614c7954a35882e47ba08bc8fd036e00c400e8025005e04ac46d8bb111ce28d41b7811702212ec63098914946b236c47e8031003a00940178a34822f1efc4618117123213fcb444a3591ce2ebc13089192d12045c27388c1120626d451a4baf8c1e24525d6c41723de00fcbe091fa9753259452083a714f52e9e14b91c6974b01140578171013908ae10f822b00652e8e0d09590973f16342a74b9d8f4e20c42134b9b890a01840c780a71733524457f45c58a9e037c2aa4327aa8257da068c32701a217120cec19d2e952e5e25b9484972748945c8cc9d20e103ae7ac8fdf01d657b25c7c6f10a0d2c9e14c8757057e00049794add923621c43998e8b27d5) (ReplayFast.packedGroup 6 0x16ce1b6876f15c62bbc36185932bfe16ca4d4c46308a219745c88af287630b3c32580c30c9a0ec43258639082e10643798717138a26c2167c2cf136629cc3098a5c8c970b3c061864b13512c0e581876d160126a616780c315d2272430789b685d703ac17589a9082e272434983a897271bc42318451083600ac22c871d286a4e9a5c8c7710ede2c1c3288afc94470fbc16949ed81862f143b8876d17ca2c0a4eac0c314f629dc3b58a7f17ca299a175c2cf01860bac325c64b1272184c4c4464b88c61144308860b0cb115fe20b8a05075340f464e91c285d7030c07582cf13da15fc228841705d627fc4418393316e51b43258bb914e6281453f86930bf62e4c3358a6e85d727b406180eb059e15fcc5084170752474c175841717910ea620b89d523a62ebc52083a91445275620b89d513b22ebc4f8921920ba1a4c64e457f882e0aac5dd89870afe27744fa98a10ede27ec4ff89d9175e474a4f6c28101d6114400e89ed05520284c2880a493db0a045c889ec97930fe48e14bc7977248641ff913497730fe41fd912e97230a0430980b911f9274e05c8bb88f4b24741a5c77112310b3e07580c308c611842288419059e0df43d2840906aa0d2c1f183dd0e5226c432c86130c222ed22bfc46308a2197c303857e8f4b0b3c1be80eb0f4a10224c3c46308a21844305865c8f4b03ac1a883df07c610344e989870f4a0a044f6c0b91229261e075837d06a20f8c20683df004a274c4c3828b17660aaa4c3c46308a219742e6898713e1274e20b86930ca217ec4e989ed13f627543358b9293a70df44c3828113a60784a3580b893a7105c4778911175a24824c3c451082e0074145940d17750b3e075841b082e00c400e82cf130e272434986510c9a26944e082352d3e26ac109917508120d442f68b90938b201c7324987859e03ac1ba840d1392114420b801d0ca22694b8d8bbb014207b44df42cf81d6030c20d89d113921a4c5e389cd0ed6274c4df83e30ec62f943918987135e0c6c496834506be0dfc1ba85ed125626ac4e2958d117215d416789a8978f03ac4e48693082e17dc1c089c508125e7c4988b911352274c3359224978b1dc45674a21929e1dc449d4a1b943e28843b58a1a9723271420b83df07c626a44e985530cd62e425e0c34525fd2efe3798717157d2ef61b08bde97772fec7df8fb1051e3e325dcc91d12321dc447c4bb595362a7c3b58aa2976325dc5024ae995d227425d6c66b23d9290e5218aec95d326cc3b889cc94872ba43b88a6e9313297454d8771153d0bee57e8af30ede29ca075c6990186118c230841708b203ac1a483550de21bccae78e6b15fa2bcc3a9876f1cd22b2c5398a5b03b2102a075c0eb0d32118c22893ff0186105c4c482a71f7e0bec5218b9f86022452521caf7127229cca598d3a85f7105c0758989054e3efc231845127fe3e3416c8b550d32106c0158459286a19540618adb05f629cc5218af30ede2bf438b89ff26c236c2521d4b30daa28dc55f871d1b310bee17d969f1392083c51b498985b22d5434c846308a24ffc20c865d0cbe26c438e898913e2293c1cb839d14e65a7c51b498985b2114420b8fbf29c237fc54b40eb81d6192e20b91d281d7105c16c8b550d32118c22893ff018603ac8c78ddd1bb24634325865f0cb20a348148a331dd2262448e80b30602443c1fd8a7a9313105c16c8ddd1bb2463414680c3205228cc774873713124642519c03714da1e6c054464b88c611449ff8417083600ac22c872b286a46440b2864b2052118c22893ff082e463434c846108b200bc04987990f3e1e6c96092ed10964b24a7e97312bee0adc0c090a7232a52c4346464b882e5482075c0eb0d32192a4c4c0c308c2114400e8025050e28cc49c860900fa13f44c44a33850e0074012830115b12626281854e92732bdc579877114e5192e046864b016e2452400c609152d192e01282872eb103ae34c80c301d6192a37ec91d03c62b4a325c64b053600f437e873715ed1bf620b92632f82496a325c17908c2114449c4581882e479a075c41708b2114416c8b550836118c01594350e560a6c01e80eb012a1e7c97691e729ee5cc48f4955121710ec657e876f15e503ae2308417005e054407594f1248a056c86b40eb88c2105c017815102ca0564a7890e28187105c8f780eb0186192c2c083b122b91606325803f0b021a6437e45818c9600fc2c0846308a219742d188010c96262401f96a701212626014864a8dfb030c8fd96a70dfa5f048a940eb882e47bc325883d01d51f160c7948081d703ac7d791d10f8a160407580c3053202fc47547c58f8a47ea470c4d129591f160758faf082e1f148f746fdad4e1bf23e2c8e123c2057c04187c5240923868f080eb01863e144708159213e0594b7e915491c303ac0618f850106481420b91430f8b11f49ce46fda3a2160406191e1081a2f1a343c031003a009401796888be70184a2c4581a3f603ac2c0828d0be6118422c802f08fa1a1c6e684991eb22124030989b258220ec7fb93d529fa57b47b9818109a252ba343c58108fa03ac14685f323c2105c7e9815f0f71192e0758fae8be703ac06184171f0a450cbfb90148b0303ac7f4841724ce030c8a983b1876200a48e843b1a3c203ac06182d907ee103405d88f8875b4d7ca8740eb81d64812178d8a106ee)))) (q (q (ReplayFast.packedGroup 6 0x2ccc5f08b9285fb0f4c492833100560bf447c4803866200ac20b891f23d6030c39a83d3100618444d94803882e460ca59820f144d0f4e198882b14d6080c37e8535124a00ac0618417130629ec364891f23d61cd431f89dd142e29dc533854914be200c11189b312460f4a401ca6b040600c400e8a27046e5a842fd880314de221c50dc5930b71285e19885b3123d283e42d84b093071bf44928331130120ae37e8925066220ac4c0c54b14cd20ae198860901851bf6198802b0dfa20ac3a68a7a923f0cc453946fd8dfa20ae20b80c30056492a37ec02b0e9a26044928331018624e450787e90dfa260c20b8bc68fd3030c580876f160e105c198893913f20e9442f897705ba09ec8e143a593f2080c0618b010ede2c1c379836d0dd20cc449c803515a6106c018801d0832274411a823105c21b8c55f8a890bde1c1c52b8a4306360f2c1d2824304c61f943f48385268620ac48f838708022ec40c1867f17ca2682507c0c316021dbc583802b082e0cc449c8ad308a200744e289f9139225dc16e8b850142078c2c785731342470c18589d113fa443c0de89890a02254a4fec41b082e082c1068a3b15c21b8c2ee49c98056114420b801d0cfe2e1405082f90d35046e176811a938b030c198893900562474474c09911d1266e5698939138a266c0f1891c938b0ffc1fd89832381266e20b91351772260e182891c9303255c4bc46d78836105c36b497995ee25b63078a9e92c713fc54f49618c222bda36bc6d70bb9255e015874c924b24944be897311af140c017801d11ad2496492833112ca00ac06187710e9a2602492c33112ca030c2308417005e266c4e2897d0ede25cc4c189790a8e1bcc9628717006a25b40a48957157e4ad436f896312c20e5486b905d17d6061449288df03d244d24e2c973066225944cd801d005e151c28180e29337030c23084510aaa26042ab877109ea25f219ecaf315fa1dac57b4331867a0cc401580c3082e1d349258af6867b0cf40bc899a92ff1bcc2308031004a1164017857d021229441ae827312fd266e1988915067a0cc401580c308c2105c00e802f03aa079c9ef80e326b225e4527899b027a439486b873515ee130c3a642d585aa23aa46bc4f501c51ace00e802f01c207ac565433d881a0cc401584510836105c00e89c513e227f450b833d01420c1c4e488d706ea102c1a883e30d662bf42f68bad15cd235e4f8841711ae28dc105916493fb0cc420682f5122927162068331173d235e13d971a8d67118c22c855387be60b21afc451003a027c18080a486630cc41af96130aa50d7e198802b081a105c181835e8aa7114400e895b01410cc601586b3070217dc198830312625e7c2a9869a86631acc307802b082e0cc419e89e086bf0c341af46b38d660cc40158417067a23ac0f689e88663114400e83308d670c0c015869b0d661d342c689c503aa079c07b88d7055a0c0c015869b083227f41a983df09be154c2fc850e93fb2f042318031003a116420482cd293634fa4e2c30300561acc3a6801d2ee20ac2359c303051a00ac06184510d660b3c07b930705611ace20b91eb08a2007401281ed08be079404f967b123a19ee39a92431f7e475c3598f148c9b15cc4ed45b7803a00bc07084f701d10d7e475833d9f420ce69c191d285ab2c648f542cf959e2b5c3b58ad281d7265c4b98a49067a2512015c5b706be00ac349833901d6030c20b82cf06ea1024bcf83e30752286a167c0eb06722f042db802b0d2600d420b82cf0c0a193416a83a914111936231846108320d541f183dd0e5226c2167c2cf04a60bac015869301d6271420b82d10752283c4fe820f231a463c8ca9897205116de0158339059e094c328864d0cf65a7c5778b9086bf00ac1678253082e00c4301835f0ca219ec49a8aef22c90d7e01586f1006a0d7c3818abe86bf0ce4075838108c611844989847081100ae2318451005619642e485cd067203ac2db8acb081a4cbc0f5835e8b6f0ce4075837f06ea0d7e565801d005e242c070402b86720b3c12980eb08a2105c00e802b0cf627c42068bbb066302940f080a080570ce40758463082e1164015838112625e7c34683a9142d00ae075833917820b3c12986550c72106c22c8619005617b4a8783df2f3e2ad41af8a3715b6083c36885b711161e34198402b859e094c32a954f067203ac2318451083600740158459005e0f8c38b8ab508120d041bf9435272a039a5c9c98f020a298a5c8c41722c919ee018801d280116ce3078a5c8aff106c33d92ae867316cc53985b301d61a4c168857e84d704f486b426584d60ce41324aefaa8a082c1068a30938b105c07591c28c1329744c38609127126a64c388011271261e30286031311192e569876d15ad185e5e28ad28b67030c07584171792474a175c031003a173411b42cf8c72030c20b84590c960b3c17586f10daa261c2d984f509c613e44e28abf17261c5c5178145137e105c22c86110bfe1a7430b924923b61d4c57e45b38b66261e01894b30b9a261c49a86511391261e65189868b6716cc3088615152d185e1ca8a448b67007401789bf0763140c07342eb859e192c175841b076216ccac392b107da185cabf855b15e60db456592c50ada266c55b80f90d4a13cc55545b387620b3c17586390186106c4d48693255e16cc4e686131535) (q (ReplayFast.packedGroup 6 0xac08d815111ad00ae08d8151066209ac061823714f600ac20b91eb0e66118422885810aae0cc411b826b0186299c2798988869713dc49d426b81860cc411b893902360544228801d0c2e0b5417e834b014a027c18292b50c2e105c13581d7178d0d2e08d8151018608dc30b82d505fa4ad408d8151018608dc30b82d505fa0cc449c8417003a00941358be50d2e2f1c0e981d72cf6274a135c41706961dc4529826b13390d2e20b8a5704d6268217ec461005e0534326814885ab2c0c3b8876f160d08de16a834b00560bf408d833101861d34017815108c2053400e82371482299c2a380e314ce0544228841706f24c0c0f490b9082e474c0aa911e86f3105c1bc838d164a3df40aa8f64871b07a447c4379882e435c7df813d02a6263c0e99134846f0c8436f8bbf005e0544230814d08a2105c00e876f07a629642a3839901c60de486b826b265e08dc4d1434b8236054400e802f01d2130c08d8151003a00bc07486dd066200ac06187430b6e1c5c196c3d314cd09ae1cc826a85ab046c0a8801d005e2b3c4ab854701d2030c08d833114ee2b3c2a3802b05fa054400e802f05aa038a17ec6df07190b561bc86df159e05442308451082e00bc0a68a5307324cbc86b813d133a08de0e98bc7226a55840a98fbe8363007401780e882370cc406189250dfa046c17e82d5065a08dc2a58acf01860cc449286fd02360bf416a832d046e152c1e987170a9a080c29a836d15962a9c36281b11582248c37f4237840600c400e89390c2e15241a58987046d0d2e49c86070bf6290c1a5888b10f21e3445d839514722ef458043958ee2563451d434b86961dc45578ae10b261b142dc434b95be2c043648a1a865b0e94061811b05aa00ac49286fd065a185c198893905fa105c018801d072a1b8c11a84b1123a105c061892502360b54198802b0dfa0cb449c861705fa0e941ca801d00621b8c11a84b106950e96015841701860b5449286fd02360cb48f582fd0452088c3f4877115be18fc4fa43958056105c06182d50662249437e811b065a24e48f582fd0406106c20c8ae906d20e5411685ef074a290c3b8872d04862c0c4fa8a8905c2294c13187e5070a4aea1cac939006200741ca82348963078c1828bc6872b185c20b858d178e0c143d242d585fa1bf4492802b0186105c018801d004a0b541ca91eb0cc60a34301823701ae12c4561817d133e19ec4bc44b1872a12c427f811b0186249401882fd05aa007433188ed12f21db455144b1872a0ec63078a8a872b1bf449285dd05aa0bf419880c3006200741ca89a9046d0e5637e846108a2171417fc4ff152d0b5617e86fd124a00ac23080250c221aec17f8ca309865efc13d81792eda0b5217fc61102361aec30582fd04061bf429a892512f228dc5658adb0da22ef42a484e9100a2aac55b885b093e12c216ac417017e0b5217ec2fd29660bf408d86fd124a0cc401580c308a2105c00e82ff0ee21dbc196893913362c1c4fc89c912ee0b745c291c301420c2c4e889fd22c90cb619680c285ff0bf408d86fd124a00ac06182ff065b152c36f933507a50bfe061802b082e47ac580873523a50bf608d86fd124a0cc401580c3082e0ec419682fd127247ac1ca8b01147218fc39a89f52306083c17f8ae8872b0cb41d885a305fa249437e80c30236185c2a486e7066224e4015841b08321dc43b78a3b160e2a2452b8395082e460c107821313a20bfc4fc42fd8dfa24942a58acb02360cb449286fd0a960bf41d842ff85fe0ad40bd8bc685fb00d406183d30de61c5c55f86bf2b0e28bc5678a0d05fa26fc10782df161d0bf6ac38a0d006a1bcc38b8abf0d7e00ac2fd8ac5048a17ec56283610dfe22e445d934126920894142866505fa27a21e9cad70ede2b3a196c6fd124a0cb42a583d30d7618444df46bb924a1bf42eec54b15950f4e19686d5124a1bf42a583b1023600ac1e986bb0e890f4e36a86f1082e2afc38e8a2f041e460c1ca8a48865b0ec408d80c307a628ec1b086d112c227441078af70bee2bb412185930b72222c3c687ed065a0fe413143d38762046c37e892507a61774061802b082e47ac39a83b10c7e249436b89d711d223c236bc417041e460a2eec6c90a6a28dc56584e9041e152455b8bbd1556127c507880487a70ec4364811b0dfa14d449283d3146e2b2c2748549156e2aac24f84b110ba1e34ac4850312950f4e1d886c90236030c37e8535124a00ac20b91eb0e5a18444d589bf0632152427489b913761bbc24f84b110aa2174456878d0b4e2ef21d8c11b0dfa2494198802b0186007401785dd07a6200c36b8ac10a920ec2401c93915d2181c570877115bd177620d84170a965f4c56043d382361bf429a89250056030c1e98ae114621dc43668adb15be2b042a484e915522acc24f890d096223a442e8aef0f1a2ef21e9c11b06d22494198802b0186105cc5e86d7127247ac1e98b01160628e439a986b12ee22d44fa88e912310f4e061802b02361b5c4928771147627149c889f882370cc401580c30836105c1e9811b0bba1b6c304411b8dfa24941988a6b0236260453d42fd85fe1a6a08dc02b082e247c8f583d30dfa249419880c30d921cd4396863f13ba200c53b86e90ed629fc533854914be0bf44d9811b06e2281412091831ca6169c1078a2701ae24ec37f88b91176) (ReplayFast.packedGroup 6 0x5a434b89d482d3035c1628a6702d2066c06b81d314fd03ae0cd80d701d629fc53381bf03a7162c4ed41bf81ae03ac53381bf03ae23e20dfc0d701d60b145338169836e059c0f188f882cf035c4c78a410e1e299c4b28ba9071204f440c881d0f9a059c29d8a5f06960f5418d819b01ae29fc0618939037e2f8a075c0c3058a06dc0cd846100620074012802f05da054417f82cf15965a241f180f703aa05a44f48997029225141dd81d314920c6c38783d5183a03ac40c855b17c65e34ac2867f158a091450642ff85da05440db8461005e07640f681eb0292238c49088db05fe074c47a42ff81e20f8c48a831b0e1e0e9c1ea83890e3e20642ad8be32f1a561433f8911048a23ba176c2ed03ca07b446f42ed80620074012802f12e60784b4442d587ba2ad2162c0d714ee0b5456741d387c60e420cdc0d701861d3c0cd82cf067a074c3b58a77058a0b560f68918858b030c3b5840d061a246211ec37507ba102a0e9c0c303361d3c16780d7003a00bc53d823d05aa14040e981e501c5074e061819b0e9e0cf416780d714f6074c162890a83a7030c0cd874f01ae29ec0e98375059e0b5411e846108a211642ab858f09ce5a342c242d58186066c3a78bb4847b066c06b8a7b01861d3c19e823d058b0c3448e423d8e9e030c0cd833d006a035c53d81d30dca0b141678375047a103a162c46308c20d541ee8b14847b07b448e41d383362c0406b8a7b01861d3c19e8a3b06ce074c2fd8aed0c0e2b84b8688b92682341c4cc8a1e83a7074c557819b1476035c53d80c30e9e0cf4167823d09e627445708b0106ce0b3c30e970d0afe22fc50f89f705de27e43c5891c847b066c061874f05aa0cf20e9c19b1476030c3a7833d059e074c11e82c505ab18145da42c593a22c041b386c70dfe22ec9a48ae10c3a083c28086d312a508f6061819b0e9e0cf43098bb483a7066c061874f067a17e454f419b83360bfc565419b8c1e2a7c301803503361d3c0e98ac109ea08f428184f5048f007401780e683a7183c0e981df951613d454141d3806a066c1c0874f09562a2c2fb8611152626dc11e8a2b03a613a454341d3841e0d8c1218a8b03be1fb40e98263127e0b6422f423d8de2118c230801d005e140c36c8abf0e520f74ac580e283bf225c683898b1411074e1b2878d0f7e5aa419d89e1036e256a0cdc74f01ae030c19884ff14b9035e06183f301ae1d3c3b6833112c60b5206bc0d7160e030c0cd83f316020db40e98ae10d86077cbb5823683bf035c58380c30336185c1f98b0106da074c570898909ce2af436186e917ca53944d08a57079e0c6c07c9373018624e40ef861315d108de49c86650cfe19dc5d88a43048a08920e9c0c307e6066c0e9898883bf24e41218241148615fc5d841d38336030c1f986051271066e06b819b12c62b2a0d7d341114d066e4b680d78336035c11b81af0336035c27a81d305fe13fc2bf8aa309d261ac38387230a0618444db8a83151e24fc5438a4515260da412186cb01e61bbc24f831b0796581a0e9c0c307e626a20e7c5f10c061a2a0ddcbfd152506be0cd80d7046e066c06b81bb0c22066c06b81bb035e180c27f85f7151e1b2431f89b714122a4c16e836904820834ab441bb85fe035a0d7c19b01ae13fc4b4819b01ae13fc0d789e1039e23f20d7c19b01ae13fc0f188fc81b32a4c2fd89b681af030c3b8897d01ae294c4ff82d481af036406183f30ee21c3c1cd81af144206ec1b080d7147106ee06181d30c2e0fcc16a81bb1272077c11e89f505da0b4211ec0c305aa0fcc49c885f15d20b8448c82f92381077e0e9861703be0c6c4ce83cf07e624e420d8bb11232073c4fa82dd070e206440d88170fe620a42008247047a09142f68a42848f1f740c582c483a7185c0ef899d079e0b541f989390cca19dc33f8a431762091448c81cf13ea0b741c398c3058d073e1828099017506be18d83f301861dc430b82d5037603644ce83cf12720dac07881af0fba06fe0df86770cfe290c1228bb0837f08f40618939083617b4521824504862ec457483ed048d06ee061893908361bb43778a43157219dc2f6856d06a21d9a0d7c0c30ee203644ce839b079e206498f40d981860b5430b83f312720fbc4f685732b0a19fc5218bb1048a0fbc2b980c30ee21934529839b063627b433f92a9020a56149558ab9039e03640d780c30ee22ab436582450636253c1b580f30f661d24b0885350b1d036606c80df129e2eac51c80f30c9d066e061877107e60074017815107660e5449c861705aa0bf40cd894f01c64ad41b581bf14a60c6c1e581bb133a0fbc4f684e10ae6561433f8ab914864aac1c641bb81e2307433e88188337054406183950c2e0b5417e83f312720ecc3b881d3133a06ec1cc83cf01ba139451c838515720c641b096a314a61bbc07c87ff26921c8c4ed93430f9e20a4c35855b0336100415c8bb0873306ec1d98aad256a14ec52983cb0e410e561ca85030a0a2a2a1cac1510186106c00e8419005e517c07184f509f2138c3258acb128a245c5588a890bee0dac0df89bf0dde03cc5248ac50486044c18d83cb26790e365d880f310110e161d98151003a00bc51c80e106c25a8c3ff8385183a26740e9c3ef03a662ea1bcc3ef256d0cc63258a6684d716cc539411b89fa03a2015c02b023608de1d88aca8237))) (q (ReplayFast.packedGroup 6 0x1b5435e871d148a06ec32889e105c20e5c8e041bb804a2a7c37880350836106436a86bd0e3a291418d87070c062a3c34d86650bee06ea0f5c1eb0061036606c861115350366018830b004a2a7c19d8a8f01b2027c52e40d98d86009454f80c304a60364018830b006a0db43b786ff154622e445d9587177e4d049a48a090dbe09145158225050a19944f086510d350cee01880350db6030c5df8aa30ede29740f5c30d013f07b4206403192120e140f588ff122a00d401886dd177e027c2bc80c283d723f404f890909fe139c28081eb06d60db44a741eb806207ac19d86db12190cee04f891501860cec3b7860515bd0cee48a803500622efc3028ae283d7245401a80310676246419e81eb177d0cf6061809f0ede248219dc9190d9e027c48a80c3121200c437f88bb11824d243a489b5050a5aac1fd83ab067625bc47689e286772454018833d067614d49cc892e86430c8436f86bc86c31bc4a2d43038e2e4e9a176c297225107ae36f88f0813f23e4181837906ea1024181803106f20dd4496892103d623fc06e836705da237c228801d013e118420c845906a60f849a789e703e2238c26f854706c2240a1bcc36705da0074017889286cf1034181c90903d623fc176803108c611442a385b72d3e4ffc3a642ed80620bb448496990d322452176c2ed08190bde36e8bbe85db054417642cfa63622220f5c379006207ac16789150cca00c438b86f30836106401a86770d7a244436d86d50dbe243448c867511e107ae490891503d6181447e41eb9212243447e81eb11de0bdc68385f912210bde0f588ef070a24641bc890d112e4d043f688b905de0bf447588db0606117a0f5c38512320de4362825305ee0f7c4c881eb11e20d9c46d86d326ca5f621c2c4ff11f90de647389150c2623f20f5c1eb25a90d9e47388f1041e24321b0c56100e50d7e8e382bf2081035e06b802514f5066e012819b160d0d2e10189fc8427149410941dd96f2077219ec6c52c210cc61b4870a865f1bcc586431988ee5b0a184c4412acd0bfe01f842485fb0dcc4ba42e9839a5c4a169c04b2e850b3e1f182d2804b1cac01242c5888e53ea135c31f096502a601b80a884a30a24bce424784c2582a11bc6252c7d084e35c845c83bb02cc46441d38886291a0e8c03d2fd906fe245851c82d31054a86416782c65cea075d47f26f900c648e802582d200c4012819b037e059c0b480eb00620094206899505b20c0c18682f71232239c47788eb0c0a1b04587820d121906fe206830d124105a60cd8afd006200941f1840b02d200c4012837f06ea252c51b958d11764d2432983b713e257cc48a416981d62bca0b3ca9700620094b0988fc820b2bbc4e089ab04262692075c0eb004a00c40cd8f3315f903ae018838101d6183c0cd8aa281d700c401287ea81bf09041218a128063035c075803101be00740178a5d09f2039a075c0d714ee030c012819b14fe037c51386cd06ce299c07589db14820e8408289888237064c849410589ce163c531853509e6297c197961110b62012075c0d7018629dc53380df144e0d9c3668319033629fc2ad856d0ae6298c4c780f901d629041d0898902362224082411b81ae29dc1b3878510c104162798a5e81d703e406b8a770dd2030c49c819b14fe106c20c872315125394c3586650cee2ec452183d9048a1f7c19f935310ce08944448a6b0dc2297a06fc19b01ae29fc379841b08320c840758a770d82299c06f896502362afc544870714822ea40828a6302d2156c2b9898f02ce0e2407c81b9103224ec43184f71112297a0b4c0d7033629fc01280eb14ee1b0453380df05fa05a40d6898e82d3106420d819b01ae29fc08d8a89004a03ac53b86c114ce037c4b2846108a206040b381b9127613dc2ab858e820b106420d819b01ae29fc08d8a8901d629dc3608a6701be259408284eb131e059c0dc893a8237035c01280eb14ee1b040618a6701be25940cd8a7f08c2114435686e506f2297c2ab898f0a762624273858f14c6156cb0240df81ae29dc061819b14fe037c52f898909ce298c08d86ad0dc60de4535898f01f2140449d837312ea1a9445c855b268208dc3b0411b94ee26242738a630dd224e419086f30836106455f8a890e0e290418d86090c2617e45358ae91486164c1b88be1128103ae06b826a804b035c075802504d500c62828a5c804b03ac01281e5005e13d400e89ce804b066c01283e315ad009601280eb07021022012c0eb0702066c015846108b20b642018b4b02362bf4012835f03ba073454b84ed03a100960cd811b15fa00ac16c8b4b080603ac1c086f1037e1d8c3b3824704e64ccc0b48031004a0ba40e98250848f118422c81a32d5906fe075811b048e046c0b4c1bf02d1091e231845905d21a2c0e9c5fd152d06fe075803104f620049da416988c6114408d865f00560b645a5840301d60e040cd846108b252cc0df816903ba073412384e303a315f44bf978c82d3046c07594b30d65046e01582d91696100c07583810de200c400e8025005e180c18182f7061208d449a811b02d207342fb825106ba042427180e6837f27ec51e83b7313d05a600e802f28a5046e075860300620c0c1848935061a07440ee80eb003a00bc08d81f081d703ac0b481bf058a066c17f8686837f0c340f68aca82d303ac06180d71272) (q (ReplayFast.packedGroup 6 0x13441919129223e36d415384770d325c1cacc96e90b4612ac381924e87430f8cabf438d87420ec41c683710d2e44842e9827b2e22551a1c6c38d2242016c23e8415225657dcaa38849109a1bb496087951eee020c01b97e3063a567480a43b1871a0e841b882d9224236ac6d68f75202628cc14683b1222e55249b543b1871a3dd48908dad1b560dc416c9013006e0ebe02d847d168a57da1c6c38d07410eae02d92c11076577c50896da822f551c12296652c420dbc08b43a7854655921d0d12107420dc21d2c0f9074a06621d0c2d90742447a1d2c7d110c613521d0c47d117a212441d959b109a1e54aa3803b2dba59941b780f30486250a1ccc47d2e0e566445e95472cca164c367884d04861e543f3836f2db90d9e23b82a727fe09ecb9285cd0c660d9a1cbd565099a05f4a8993b2872b06fc42043878a12183c2854379ae0e5d9cacc4371a2420dc41bc838687230a7c4a64387870e3de4899803726425f021c3d129117a212c3cd93131eed0de6890838722420de41c6d6c122110de61bc911a87134c9cb83437986f211f445e88491076566c02d884d0f2a01b407992c12cca0984aa3911f2e0e044c3da93411832229a1b8d41322420dc41c3c0392cca097488d438580760d8a1b8c37106f300ec88f4371a23e448431c836286cf4d84119436388fa22f4b3297072b32551c424884d0d9e164c41d87950b6a566cb6e888b01e60dbcbd042cf88fa22f4b8395992a8e212442686cf0b26090c41d87950b6a4ab4b9596dd110a03cc167434daa6a58321a5c165271d0d0602c848300721fc219ec4c727d10cde26e8144865b05acb57431d863a0c7c3bd430d832612340ad9480860f05f4ab280890a5203ea081c4ab2cb103ee00e80cb0096531c0a4934f036632bc07d810328be0cdc07043018c4219e430e42fb819605c48b498af05ef06040c78c8922d90bd60308489279e000ca4142efaa825e5a0b9c01d02e614a406594f1269e29f497e8475009653142aa857103ae32bc4b881b285d711cc73742e991b24592145d52b2bed099eb5793df0a6630a2127c7f5058d079e1bb82292e2d077e5e096f6836300749b398990ec9066e1b588572651041614e8c2e81ef057c150809281b30ea496440d788fa5694a9b407582c21f12015c6f7171d00760158075003a035a061c47d117a54b421c40a588fa5ba424b409f80765882018c849117900be8e5949d242100960308880803b009403a8ad3003a13cc06c401d8062007404f802f1595007600e807500620c1c17a8301020a00940618b00803b029400e8f32805f029403a803101ee0c34012896d004a01d4231845101b22c0430986050cc21a6c33f80c2803b00c40f0802f003a079c07141058062118c228830d0602197a061c9d1155e287c4fc834b0d8a093a052c19b00eb036403a81050362029401882eb018506ee7658f371dba62d475e40a5814a030e0828aca814b036430780a5020a01d40188451003a030c19695f3061a06ea0d8cacb0c1e0bba052c1050362114400e80a503be194456541df83be1d320f5c34906aa10220efc01d005e5e920d8c10500ea036401880c30362079c282832c8363041456580d906c6041403a81b103e600c418680b88363030c01881d51596183c1964105805e041406c8501003a13cc071410580ea030c06c854b0062078c27f810508c21164273858f0b0a0ba417d874d088a1a6405e410581b2140400e802f09e6039a06fc445016d01d60ef81b100ea1bcc38b81eb01b200c42308451006a184c302860f2b0e2afc17b81050d7e037c3a689ff0aa20bac145826685d70c34480428b937e2ebc5008a53049e2762133c9e9145e26fc9b48ace81bf561c0d886f30e2e07ac06c86130c0a0414b8d85f900ea00c400e874d13fe152c68480df061a00a41d78f8a81bf5c6c01888dd017202ec4d289d713d6276403481ed01be2ebc13341b180ea077c018830505161bcc38b81eb006a0bdc0d8428bac2a00c20efc0d9088a077c0188075017a2b2c2c6874c83bf1bcc38b81eb01b2007401782d916962b2c17b81de80eb1bcc38b81eb01b201d416c869916960bdc565801d005e077e28080e680eb03640ef861300ea0d9c2808aca80eb03640ef861308c61144306865d051a00c403a863909560bdc47d8341069a201c6b182a90515077e06c8371088a036427d863905ee201c73886f30e2e07ac175833d1696106c20c86dd151200c469481df09f250ac12e81051ac626bc4d5892b139a02641b28ba10aed0dc606c846108b20d9c277850115961a4c4948a230af9077e31c8b3103bd0d9e01786f30e2e07ac00e80e686c7111406c433d900e378a19dd38923ad0c8615f830b807e518a17cc06105325162177c32d0185099e1b1826685c302642ab4285827218820f5c41b08320c820efc6db177d036606c8a8a8377029405d40d9952e03644db81bb15360dc401880c3004a2a7c19d8a8f0d861bfc45f89f703be07ac328869b0c3a19dc551876f0f1629720f5ca9b136e2a3c4f082ef141215fc30e41df80620be41828a09264a27820ddc9b7006200d420d84190de2140c30184e903be009449f8a8f150e1b3c54f836f01e61bbc24f86d5177e1af455187070e3a291418d83d703d629740dd82f9060a28244f082412e8a4aea0ddc025153e1bc401a841b0832) (ReplayFast.packedGroup 6 0x433c0798087072a52da176cfb71f264b6c75341d3802a074a142c62f09225e0ca87868b0eb61d7c2f489b10d7a1c0c142422ba242118cbef822b071a118c22c84f905da0c8c024869708860a1cc06987d296a256434b8443050e01249fe84c7025e4cb4227802100c6019451680e702a2024c3cc92c1202a4b2415b868d1eb60acc18740cf809261f422182870d2e2bd4b2c861b0c42113c26284b90bd617a4a6a87050d7a033c1ae94770eba1a321c6c4632fbe0e3427c910903a244aa1b8c62500c2021423e84152bee122cac18cad109621241618169258220ec28b94fd074a10da115c22b202e13e41b88ed508c652d489982ed0176160488583b1807a0a7cbfa422b85da118c1b8822b01761604769422b876213e417680bb0456118c23e837108a2160e024843f294e131cbab812f08d260a4227845527de018c03286070bea039cae781db194d11462d98ed087630bb405d822b08c60dc41919413294e5d5c76e8dc5089e1154234982900c6181c09c85f503b508ae88d84f9045644ac23183710b6e0744220863905da02ec2dc96f10502174c2c184fd2eb508ae23183710456114476a422b89f20bb405d846306e208ac7698c1b296a407c5bb8253305108ae1d88ede803b007411540cf803a033a31fc01d1af5187600e8d4e81ff007407f4101803a040230bc01d0e49183600e947c8ad700742b54609803a34e22fdc01d0e3117be00e957c8bdb0074a6245dd803a4b322e2c01d25bd11ae00e846a843b007410e4033803a00ca2dcc8d91836444c44d91188b6f11f42d997df1da116ce01e8d5c871b0e3423145818886174c140857f2de2596406e95f88aff110c963457988824dc22bbc28d1b9915ce41882fe8a9b11cc9ff454b8502152605d98288a8f008c9a2453b84f20a9434c85cd2a960c4413692ca88c7118c88f451da89e00c2231c463005213e61768f7689d718bc23e88bd2e0e21242d19419289d118e176847d1eee446c88f803f18362532230c28708864c1403f445d84f22fe2176c37108c20bb446c8ed285db118423182ed06e2448423a88a51da6538489484eb223d0bb6890846109f2117480a8639223a0bb488d44f988c211d423184592bf60544b31909308ba405427c913305da477227cc01d011234e428e446188c2138422c44eb89f64422230c46308b233cc230448baeca57da230d1212236118480a9125223a122c27c909288c3448488d845d08b24054275846088c7118c057845888c7118c88d45058d52299424d4463a242118c22e90150a0a4474176c47501120bb4290c8bd2f122122176d093003a0bb403088bd10962124894891b2582508c893957d0c465e1228ec8bd1092269c8934505803a022469c8061117a212496098af01864b240c085df224e0adca1186930d12424c4ff974089f711f4bc544ef82320ae49aa822488c7446c23180bd09de13ec89290152252120c23884991096246c88e82ed0e7660ec32444fba24a4054890911d09f30bb424184991096212448d92c1107653f496495ad2bda060415c86ed223e44a46d7873b213619240b880cb046e3224269912689df118c05e845d296a13ae00e847728fa13ac890801d08ee51f4317869317da2124960944f29fa116c0c0955c89d7406c80e960d109620c40b8946b2026010421184ab09cf04bc16944e188e24ff2259c9a71091118e231911a89631cdc98695d688c7118c89291212126122e28d911d2252057439d930d1179118e22e9121202a1186849911d08be449c00e862f011211dc248846b0a5a14ac6da83230d2626c4a27878f049644b4469874f0e560fe43ba445f832662ba0a1c7c7028511768a3901522564484c4a911a88b30dc47694451a96a44ca1d8d4b522b50e361b88ed3296a44a21b8d121071a0ec401c847d07220dc47bb440f893a1cccb3295471096094c2ef891b27565b921b8c371071a0ec4a6b840e882f1cd4b4588bc881f4054207911e86e30dc41c684172241106e01c805b082a106a20bc4172029106e424831d083321241dd883b0dda5b6a20bc665224a1274042803900b61054424831d1b660eea207d74725d1102e37a8dd287db16bcb83437187620e3401c83712242016c23e841507da102cafb98092c8a5994aa3884b1092213436485a704ae097c376883b0f2a566c03680f3202a0214ac18169063a0b0c252975c88170b646e38dc9068240821f6c03900b611f420a912b0c4a57dcb32954710962124426825704be083410286ed12364b0441d87950c82566c03680f3202a0214ac194fd02d2004c18e82c3094a04fc2ae870d076e14821eac83b0f2a566c036843f273d0ec689483b107da0dc41c6912100d202dc80a83d5051a60d47bb43d58b961a641ea43ed87620dc47bb83d78052447a1eac0392cca2cfc1068b8687a755e4a7394d2879f0a9cab243b7810a00e423e841510962124960883b259253f4b6d959b2cca0b0433382c301f2097c22694cf076d0f2e042847d082a212c424884d10624b0441d879525925b6c162866710150eee042803900b611f420a884b10922134960883b0f2a4b24a7e96db2b3601bc12283d901f2097c3ee88130fa2225c2f28599089a56bc28d8198876344841b8838d00720ec21d9c2a72a910ec61d983b0876f1f7428d987e8767507489443b1917a11f4424883b2b36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e54424883b109620c423e84150646016c01d8255014a590cacd806f084a1bc438184ab09a2094c10682070b4626f421c80c109fe279400945f581b217d4a708f930d3252d47e580411ea20184143847d088a127421cc84b109220c441d8425107210e22fac0d90bea3e9a2c0c4910bf616022fac5f5283a479a2fac2a705b21a6431d85f52c1a481a2fac22b10924b043208061291e17d2320c84d0f2a3aec817908300b600ecb74806f2e5252cc2c7820f041a323231dc2d90ab622f42fac6390bea151478045f59dda16de01d83988a8b00ec23e884b10922134418883b0f2a590c212959b2dba16c473144f989560b4a0c3c5e930ad060e1fb987481b3060c06c822b030e13e4a5a8fa089f31114a5a854509f2413c8e0806102c616dc91085d5910216e62ea94dd09a212ac08598328b6f11dc30690c923a24f540c28595a922059a2c0c4912b9e4b8c23544f98a8a11dca5a84f923a60fdc14781630d26103499845758956537227cd0292306058c5cd91930c1a62d48534187830e13e4a098ea12d7e3e3225cc11d1f9503660c184b901b252d4afb91ec8a8b52d48f340d9a96a21248e192c1296a0364c4b903c81b3036483844b9830611f40c38497097213e6a098fb089df504c75044b9909a1e5413f92d91d5a625c74a427fa8263e320c3c8bd283a470c8b2884d0f2a4b6477d41838456060c13f8693030e02ec2228b7288433d14030989b289e12447ca41878d2618bc3328477030e010421088bd109621244388831258220ec21284230b4612ac12584b900c2626c67a92c92b5a5e3caf644b98e5602241de84b90a82144c28d846b092253dc80544b982c62d72210d043117a0184c4d804108fa212c4248831258220ec21284232cd657b42d894b6830f1a4c31784b9117a21240c3902500c2626ca27849122f9061e0c388bd109220ec23e8001086e134442987db109620c443884450d2601a4317812f0842409cc4d8c79289d10861fb81632cbe072407884ef084212ac257850d297e52cc2068cd289df168c20f85450495061e45e884b106219942128423030e408a25cc62f205e0184c4d91ad07cf124428e427f830609fc05f86650d260e3402083e7117a212c424884d106220ec3ca84250846168c2d884ad09723a746a5805b014a5b6c03787050bbe094c1078bfd23a2186c39784ff169e5a745c144b9917a21343ca92db1d350f9e0208ea72d7a3eda1c6ce991f260bb601d825484ff09fc1158477011218bc34982ed2382472445e8163109621c441884250846168c255824b0e560ef4a7b85410a26146c235849121a10bb6349862f0cca0bb41c688bd1096213443888310f2a109421192db0b46061c255824b0e560ef41f385410a363ac21f3c16302ae3b121c6c38d11790ef616989c326750e36426879525b63c02176c66522d622f44258831084a108c0c38eb304ab22f4425838d1091060e0c1804122c245c4c4b9022830708ac12a82ed097222f44258831084a108c0c1812f077a12ac424883b08fa111405d982927162dcc02b86112f9e10da1dec8bd109620c421184ab084a16a409782d3077a40e445e884b1062108c424883b258211f420a8085316a0184c4d966b259256b4af6831d1b3a199c1f392d2877b625c45e88530fb621443fd884b104201a4222903b02c60a3c1fb965f2c9659fc0e4825304b6083c078932d077a045402b831b0f6a15d4061418383063ef40c38f5684831caca7b4183895622f423e812f05a6060c86a985d20b5060e255812f05a612b445e88530fb621443fd884b0306061e45e884910764b04030989b19ea4b24ad684ef2bd9060e715882108fa10548338d97201e058c1fb965f2c9659fc22881870306096c12095fd1026165225cc25524163e9c11595f7025e212c42488312582108c25582d308c7116486793d520a91166c4b904285db11f420a82bd117a212c4188425084612ac25784ad05da118c45e884b08fa3e2422c812f316a0b4c8514463917a212c23e98971e8a116620a812f05a6360c6c28fff0c561142176c8711f3237c46f9812f05a6462c85881630a36114431d8540857b46c48bd9897205d095612a827f80760104771425584560bb445e884b1062108c212845908c612b425785a9117a214c3ed88510ff6212c4108ef709723be46908d1d02c60fdcb25967f2cbe57f40e4825b04aa0af4078873104fd12e66988d2f1e3a058c1fb964b2cfe597c0e4825b04aa2ccc07887b50229118e11588bd109620c42118425109a1e54b329547314e4b6c085810d1f3a08ac45e8849107611f4376884d0f2a4b6c2d484ad095e12ac425883110e20b4c8e0816308c612e46db91d08973212441d959b109610546fb90b525a618b422844638dda39445fe82c50e62150222cc2ed117a212c4188423095a12bc255842510a61f6c424847d082a0e347728ef31d32345c68d862b08a23b0477382d302c60fdcb374451810e548a1c6c831084612b425784ab084a168c41d863908fa105402d83992cca551cc53959b04a6096416785df0dda042c26883790ab614541c680a50c3613fc563831d074b18ac226438d8b1e0e1a176c8bd109a1e54176916b1e0222f4426879508fa566425596dd071a042c169438d88fa5c1c2d488bd109a1e54424883b2b321b3c20a92db2b365b747248e472476) (ReplayFast.packedGroup 6 0x15cab2828d05ce094cbac8f06835f010445e884b106210942d88423109220ec42887fb08fa030c21b85352aca58441468855035e0b9a06cc05b01b20beca0e91c281b314d4270803908fa629c45e884b10a221244268545106221b441d87952e52590cacd92d90b6258448e091d10e920fec3a988bb01b1138601c805b08fa030c45e884b109221342a2883110761e54b9496432b3601bc2d8976889831d0426042fd8b0e148c23a8089149a11ac109c21328ad0beeb009880824b151445e40cf8a6a535c06794e12052029475940cf84561e240b988bd10a61f6c8b0916d21424e948b140a580b611f401d88bd0186212c42488311076590c21284370d9e2162027c22b0cf20bf4052804f05f615b47c384f90be2138419180cf1f521a1c7cf40cf8cfe1a5c23e8d491d36033c09282b72c3e4b222f8c0612f523d7a27cc4f91f3916e6399820d2f9915b6052804f05f60bf42b68fad2bee212c48d86771f3d15b6052804f1f0d0496024987d087e17142148124804b16e4012412589221a2ca4d85eb0be21d7c092850d0ada144233cc0a5009e3d1a27cc47d257a3e7a270c4fb1f410bf6052804f1f4d0bee052804f1f55036617e8776809f036427086790456013c06c86a305f61a9427c86b923a51ace35984532cf11ae623e86ad853a1cec24b884b10e2246c9eb46a580c25ea403488bd315e626c4258849030221c441d95ed0d4a1ab4057828722c658a408c8865088a27dc1328b2a8d5b557c8be46a585ee428a17dc22b08fa4af417d84f923a50bee03097a905f64282351c6a30d5a1a92359c171019653c458d46ad89f640f2352c2f720491a8e811844908fa4af48e946798cf2138406c46798456013c82386a30cf119eec5a8cf5030219ea351d1eb09f311f424b8849258259ac964883b00c2626c04284150c760104061971f2bda16a418e86ed048a222496988650a324d4c27c953e8cfb0184c57989b316a0604952955f220919e603098af313662d42bac1810cf9118682c82f7815e33ca027c0d90456410c90482f722d60c8c2388af50b46013c8e480af08c1013e03080890526626c70d92072a0e013c90542f7a4120bdc8b54417a3ce536490542f789f6479a06cc22b01b2105c33c82f71dc63c1477d85752bee212c48d86771df115d611583231df2058c0308f071a46022421f804f2c5a15d47814687af8a536cb2342f7aa76550c33f90a102e2032c17b467f917a212496092c910765b6c12286ed08fa566c4268795109621c4a9d818b031a0184c4d8085082a00e4ae59471063a097c0dc94a28cfb42bcaaf91b48cf74394aaf926e8cf303643314677853a5dd233ac73b150910d637686ef0869198ea82903c8cc354148f5465faa0a488a20bc22b082e45ac780864f0ca722f4030989b0072021423e841510922134960883b063a1e54964966b2c9e5b6cacd95cb0dda091412f8813112e21a426a86a3094a121c2f2464f893a018442492c1291e4f54a7e92a1311e43ea277c9ad057e1fda20bc0d92a0a41b21c6c4172365036623e822b09de22f4425884910624b0441d80d9010a0184c4d98b519ea4b24b3595ad2bda06040c682450dda193432792e90376557c79d40d9845613bc06c838d117a212c41892e9208d0e3645e884d0f2a212441d884b10620b641c686651dc6194602d803b314e5b6c037932308490e3645e884b10620e32316c83f2bd913be8b588bd109620c4974920881b311f406c88bd109621244268831258220ec3ca84ef0c5a0214030989b316a33d4964966b2b5a57b40c0818d048a1bb4326864f9dde557c760464d882a00ecc539643063a526408c462d906211f420a90251d6640cc6c28d8300b600ecc5396432db601bc212810b095612b412c823705a611447ff44ef917a212441d92c1109620c423e84150c76010497485a9084613bc042806131364b24b3595ad2bda0c7444486ed048a4b4c432851926a6113427cc62d0bc913be75e96bf20b10e3620a90351d6640cc245803b314e590c7ff82bd821613e206cc2bd0cca0364776917b119e40ba15ec2bd01b30364030989b117a212c2a2883125d23cda06cd08508924152052c0d9014a0e34277464b803254622fac4452ea60a12277d4b529c23e8213fc44504fd0e3645e847d0d320a1c2228255008209fe76b843884ab53847c340a581b217d412a80a509de1a6402d88bd1092213441d87952db609fc2ef803900de094cc1f8fa0814b08ac2fa88bd1092036434c8255071a18ec325862f014a3a54030989b289e124475440a580820292325c22b117a212c4188041084618ec2d4884910764b0423e84150c96343c6898ead1d2a0214030989b259259acad695ed25a6199c28c844c8c9722f4020863b014b21343ca869908fa016c052864100de13fc10780b729662d3a320c84d0f2a016c01d9447087118ee45e80412e090956153822b0d32507412a8efb08ee11f420a805b117a212c424884d258220ec3ca96db2b361bb431d8039314e01bc087810d04ae40f40428cf53136593c18e81b9102633bc434851709a918ee81498b51a16429a12ac47708fa105445e884b109220c4960883b04aa18ec02084250846168c2d4865d0c461144320808500c2626cb3595ad2bda0c7422686ed0a324b4a320cd0b1d6118ee75998b51a163b0212ac8bd109a)) (q (ReplayFast.packedGroup 6 0x22a433688530fb621343ca88491076212c4188871082a5d3c1628eb102e25584229955d03023ae40b19629057a070a162c05b2c86578c255810b05a6360480282c50ce906ee23e81bb257a19d48278eb71b160b120ddd05d009a3ae4bbf9004824b013c092835b009e04947d5804f024a08ac2e681bb06f20f7c1408fad08420a9434c83668843625c7ce43df80c2173410180b70842625cc4d8463054a1a6413d954b062201441ef822f05ad118e74e82cf1f6110860308fd11d5a626c16743798b9a080c7a682ed1d2a0a042a482a51b7106ee7f78f51312e3edc152869904f606ec1b3d69b04da5c0a0ddc27b1a4a1a6415280b72a960c441ef92f0824b5b040dd8421045604941b3847d082a22f442492c11076411c0428061316a33d4c4d92c92b5a44040c0866729a255720ddc379084208ac092836703760bdc8239897315e62d4c4790d283773af4c5781812abe06ea1b3c67d2119049698083670b9a02bc231946b08fa105445e884b024a1384c4b817121691386a3581712001118e2e6946b08fa105445e884b024a10e60b890c488434824115836724164c04057946b117a2124960817108c50de62ad8203045601a402d8379059e0d9c33d906e86f301a411583670c9e42121b3d30106ce02f21adc5d91f550c6601d847d2cca090c1bc430590962124426883110761e54328427fafbe013a106c73b1a3e19d20d5c47708e249a2092c87128d60544228851b0c461504395831881bf0d6c1aa81ab14b5013e115804f005e037c1068125117a212c424883110764ba47a28061313662bcaf68f950302134429184910b0e15f2092c1250082199429a847d117a17c42708e951eaa1a4c2228f591e960fec17e828704fd0bf605d8544824b3e5c3178693117a108442440df805e013c06f8125041b53d47d04125824a53647c3412589f63e6206fc02f1f56013c01785a105fa00bc027822b00c2626c29a80df1ff23e5c7f98125312e18ec2c38eab1f7611141438b7118fa33c41068305193d037e030989b1f52037c29a8125008211f474d86530d320a1c24e8061088a10e2329c0bb0b0e11145b840df9f32625c2c38f890d322dfc06f8cf08b4355347d044cfaa9a3ec2260d54d1fa10bf60178f4684273d54aa68f4c842311cc2608212805f013c108802e85e3133c505421185fa08ac10882f10f12535c1158061313647a2277c6f10c2217fc0ed8138875f130c222812f019238ec92984df2966143217ec22b04220bc417e432789364bec9d242f189f60bc4030989b22da148c24882fb8b0e035a178c4fb20450846108866504560bc41d7832705f50ebe3c480610456626c19385f123690c9e3c4956502fa4bf402584c319c202f409780c924a662b426f84450a190bc63c484c328f206b4ab2817d25fa01a405e82a7060a47741788677030a05545e742f180d202f4153806105e2626c8da421184220bf6a6b903c8423084417887892aca05f497e804b098611d419182fd088a04bca4580c905c238ec929802d09be5c54286855718161bc4381860b0bfe168494e42fd817a338475e42f18cca14d427042cf80760b3cb324211a5fa05f4ab28211017a40cc222812f0c5e1a4c17082f11c7508461539032819f625c312847d2bee2144454866d29b200ecb6f83ae805f00bc02780cf29ae08ac33f82fd04220c9c9ea421185fa1a1c3298efb042202bcb3190b8842314d48e1862500c2021420a8293057e26b42778757124e59a43d387ad0422169c2d682070dd6246c0b487fb00265dcc38896f9063e1cf2343d4d722c919fe17e84c328f21a1c312847d0cfe126a343c08729ea401a33fc84b123605a42898a0a8cf3021c800456da9ea4892067c02f009e14d423e822b019e0214030989b0ada1894afb884b1092246c0b492c110764f54b3595ed094a1354430880f0e1a191414695648adb13ec030989b0f1246da067c47d082a033c31295f729b22124261878928f240c4b938ffe819f45c402085af2e521e24845402f809e0c8c01780cf0ad919dea6b90e48adb11d404484c3009605f43c484930c7e47ac71494a0819f033c115916f0ada19dc05792fc8cef14d4092804100c2626c79d8587315e22f40c2884b0cee3b2a2b6c22b019e15b48b78041312e0184c4d923d0b0e62bc45e81851096434c33bc8312e5d049603081248adb17c48dd402f805e013a2a2c40d16c100be0678545005e15b4a7097328adb535c17e83a9064e4b2217ed4d723d900be115856d00c20c8cc4d802f0c76168ca7082a70d3260c432d874105fa3c0a017c22b0ada19dcc4b8061313611f4c578b95030a12ac01790b502ea509233bc56d0be30184c4d8041315e22f4061818b1096212441892c11076108c21292c92bda16a4122888926aa17922b6c3cf00c2626c2b6989722fa3b942c38445081a06bc671456d9de646048db91bf088a161cbb04125b13604922a2c3cf00d213e605e92fc85f73c8c46c91ea85c305f4a4440cf819e411a0d7c18323a20fec8e040d98eda2e32067c0cf079e0364a0e903c81b308ac3c480d9081a06bc8258041117a212c41884230956214c3ed885110da40e41ff82fb088a11d46718b61208a40ec3a9828f0eea339464a872b13be0b8217dc3ff08ea3c0c77c8753274a1dd4761872b2e9106be8e7909107fe22f442887fb035e) (q (ReplayFast.packedGroup 6 0x724134950504fe32a4058809d051a0c1490581b71c5641241ad841911790d6e6549170860b6024182889b30e10c16c048625060a53641c69162860b492c9364283882e45aa13fc2692a0a09fc14191ce822f00ec02d9583022e62ba141d049119e47b213fd5f7109a1e54425883100b602340928177036e012c20a827f09160dc414190032d8a413a141c415091657dc4268795109620c448d862500b6012c84d905d15aa032c802427f88fa57dc424883b2b3621343ca884b106209fc82a906d0076108c21296dd2cca1b3cbe4427fabee212496093e3019e487a134c1c92a0a09a40468125036e09fc1418ca9208e45bc9048e271c460bb61db95f6850748e49118e4f1c9a41641e595f684ff57dc424884d25821e544d692d9070a41ba134d213039318e40e4423180960234092817719c207247838ef7312e3ad20e4d41d00960234092817719c251ac0db81c90462470c0468125009605dc670946b28f6458402d803b00de04ac01d805b08fa105445e97072b32213410384ab27a6038c060877f010e02148014231841a4594688903c841b00eca3d92d906c507260468125009605dc670946b239e51ec96c917082633fe405fcfbb312e3d52052c04f024a04c474d804f024a04c42e680bf040608ac261840d035e2d8c5b286cf0a6a072410680a5099d08365b08b690c1e17e43098b6b16ce2ca42f082612bfe16d20e4c535014a1302098c3a709f10496106822b0392013c0928131117a08c434b82d91e8e212496094fd03024b2423e966b2f8a20ecc2e83232bda56b437785df056e1a24379828125ee011c03484450c36187c2e8870504fe4c5c03e96d50a061d7c1f18c7d19c635ac134427f8de600849d6875f07d25ffc7b642319e8e02ec42492c108fa59acbe2883b050257b4222807f16e22cac28184f716ea63245b742219ede08847f9420d84560834027812502625f7c030847d2f5208c474b88bd315e626c42481811d525ad441d84910a5e238421b423180c2021423e88bd2a76626c42588490302062c0c68831258220ec964959b2db6091426886ef0c9a3d947e682218a5e12442c289ff2d69083623e84970456013c09281310392083413f884d0f2a212441d884b10621994101847d1d2a3d3432892bd1e9508360e4804f024a04c4101847d04563a547aa82ed0c5e1a4c7a68e1d28361cac255828302c63d2a0e4c04f024a3e9c098c47d045608340e496c1041a1a5c1518379045604c411082bd2ac208c40b8873b00c25ea431c847d21723b0c45e86412dd21d3427f8d00857b1154227851c84631a5c77c91d3117a00ecb7488492fde3ccc1d5420d86f208ac098822100c25ea410696c92f8a53f40c091cb2abe42d2106c0612f5211f495e849b10924b0441d92c929fa0adc0c095ad0bbe083485b422188fa08ac15e8305039302bc4528455089e54540a882790546013434b835b062a573c1f982212796042cb0781c88443008c031822104610c16b6082030cca0b6481e8eb5060a22f215ec37904560af4098437984560de482143df888a527a1bcc061313611f424c88492582481c9ea94fd311e42fa0c4c66523ce47244678f00826308ac09881892c9a018423e849719ea62d44248181258220ec96495ad056e177c10690c286b70a041518697015e0c42106d55d2e7a116c23289ff0d2106ee296863708d50626b26864e82635b04115832302621994101964d20de06ec75e91dd08c20a0445e88530fb6212441d884b10e236546c98d8f08fa10540b18aff07ee06040e4810b01e21114bdf864b00ae018c03280c3086e083480684510a3614fc0c485990a821cc4969420d82e25cf40968c1307ba0d720ddc8bd109a1e54424883b109620c402d86510076590cb6d842500de05a62579778826359348424125809e08ac1918125037604c47a38fa71f5a57dc425887102d201542e98443086212acb148f9e82d357dc42492c1259221444368e9b2a8e19ac7cf98011f5d04c67a38fa7026257dc42492c108fa59ac3128851115219b4042884b02d2146441d891b10e2214c20a806131363e8406195ed0bc23e7cb14820d25a6107ca9442f39eca033c74b413180c25ea40428d711aee35d47e88f71117a62bc061989b109621240c0818b031a3fd402880cb10e220c4960883b2d6a14bc96495ed048a13443268fc51d5a58a433a82810956146425492d3088a04bc09885912f6256fc1c586bc858b08345af9628837708acb6081bb010a0184bd482c52bee212c42481692582144ca7e818105e6557485c42f3abee212496094fd03024b2415b8085109605a42898061312e5ea406782f306b50d9e399877485e70a04026955d05e642d21add55d1d850b160dd82c5117a212496092c9056e62bc0c0806131365ea41ad8281009a0d9c1bc82f3854602bca8a831105e6181422e4379a1aa557c91f436788fa4af48ef435b80c20d6c79290e72a76626c0c0955f24e10d6e0308085117a030cc57989b1096212437681810316063441892c110764b24af682450c9a3b34aaf8f3c858b06ec9058085117a212c42481692582144c9ea94fd0302557485f41bb88fa105482190492e9e06ec15e82a3174a400215ed03908fa4af481d41bb8c4a11f4afb8851115219b44268795109220ec425883110e21054ba781bb207a189423e95f710a2) (ReplayFast.packedGroup 6 0x1ec116c475039100be10d802f010f01a4116402f843603a4017807b009629c4869865f010e012c03d80e9005e29c482c805b08fa105401d8789247a064caf59747267232443d39643084a0dbcbd286cf047e54ba10dc07b25fa09fc05780e9207201ec97e827f015e03a410d822b00c2626c03d8789239509fe10d822d80f605f497e8475011a02f4ab0804e843701ec02593a314e23bdc074c07b2ea201ecab2828d02fa023407488bd1096246c10d804f045a280c26693b3072e168c324872b1b7508b603d821b045611f41d3827f217240ec193878923d1086e10d80e9117a212c48d96bf074e09fc03d9565051a08b41c4903c845b40a49d985a30c921cacbee40e984fe00bc03d956502fa11d40258089100e0a0c8f58a03099a4ecc26583970b8e08b40748501019a4f04714861c85070a0c40383a7043609fc017807b2aca0a3497e906f1b2a4ecc2d182f100d20b64819838d04ba1e4c3f0800506525eca1d3c21b00b601a413f82d900f64bf423e80bd117a560c42492c1107653f4acd818109a2538c1c490b9075257ac9d491e8871304ac1cb42f1872e07a4566427f80f614d413f92fd05b201a405e81b7057b00ec02d847d117a5994acc97071092213413086cf10761e54acd97c72bc509fe03d817d08ea022413f93a3043614a418380cb14fa185ca7885710aa9086e03d827f274608ac23e821b2076400419387892089086e03d847527460c8c115802f01120184c4b989b043622f4425884912364b049ea8d9b218a43042f784910376148c31182f08437086c8614283811a013a13fc07b25fa0b640be8475017a09fc29480cb28ca29f213fc07b25fa0b6405e8eb51d860184c4b8f07117a2124960883b29fa508caf681811e0613449d4402f80f605f4a35817308ea02340e4802e83b7182491041c9a21a538c4c99798835705b4a28418985260a3c8ee407b811a04940d5985308ee368c0c491eb011a04940d5985308ee115422780ad024e062440381c902ee012c23e83891b2a076c8448497109220ec03d967b0042015c031806501c610dc25584d1172a0af49e3903280f73654403807a83b7614c23b8d9508aa113c056812700d2201c025847d2c1a212441d94f91766111403d82810c22015c585903316ea10dc0798951172901ee0568bb3088a015c03d80c30bbe076a0d5c08d024a06240d581c90d2e54f422a844f02ee51a428e9046835706240e48665011a04940bb81b7050606ac1d3959f04fe0fa40bb959f1e090e9e14181c9011a04940bb81ab083e18bc34983a7083200c4960944f29fa116c248818127923c0c22f8ec28833023409281c9031210621d3cf01011a049420f81c90d2659340d588bd009605dcb58812b074d10c69b080e4883f06ac141818903920234092827f1e0a10660db866507d30fa445e44178d7a026c0dd43e9810a106c1c2427f831248220d5c2830392023409281b7035609fcb2683e91df61994aeb8085083645921f4d41d04ff062433041ab85060624046812503560fa420b94a704fd105e0e48189082e1e44b2681ab294e487c96c9190882f012c349862f258220ec96495ad056e479c2ef85cb08663874344871727290fa60c481ab294e49a21d3c84b1062590cb7484ab31590e3682c8ebd25b240ca1bcc1bb0e8d0626046812503124e5c1bc808d024a05dc0c480ad30a607240258455089e0e26093847d09322124960883b289e53f496495ad2cf6060415b85df0042018c03281ef0d223d6c070437986f20234092838903110af6229844f05790e260569039089262148114379811a04940c48da320790af63af81a50b0906260e4808d024a062434b8ca9016252a41bc82bd2a790de68218eb5207a0de481190452b264ba20c4c2830312012c046812502ee5414ad081c907123bdc8e181c90cca023409281b7071a02146fd8df72396583420d8116871b02341bc812487130184025958305720e2477d847d0932212441d95ad0dda57b496094fd01f2212c4188085082a34741c68f0308be32b42698ec3046e04acbaa93d2871b3474438855b2aa23b0c784851b08a21ccc313862925a614f21c4c1b70cca09a4b5f847d0932212496094fd0302212c438806102ee012c8b28e0925ee0e248f49423217204ac06593d32792517c25d97fc8713554485c91ef0a361ccc2a0815d23a50a0e141903886f306dc2ad955485070a0c75a4363acc25faa141c08d024a06dc0e486650cc609a623e8499109220ecacd9547109a1e5401d96dd2cca03cc1308388831354140e48189208508c6b5d960c837712440dd41c9811a049413482830392614c23b921283930a0c13481c904623cfa141c269039202340928177050651a41add3971e090a0e04681250506614c23b826906b6625c8e6435bb0a611dc823428384d207241188f11312e3af213fc1ab30a63c82134c27f011a049413481c9302909fe1349049239e0234092817704d2072423e849910a221243fd92c129fa06047838127015a257c0f7828d07e60b9c12994f884d302340928177009654141348ca901620274146827f094e189499b86450e76458c2d791d284ff09a4046812519525414141426984d20234092827f060b06dc1b8427fa07257dc425891b2eee40ea134c2692bee212496089ad239109a622c90548393023409281770096)))) (q (q (ReplayFast.packedGroup 6 0x11f401b8d5c839f001408ec02f1e8d021e0178f86800b021c00288d9039e0ba4403832f023a38dc91092230c121c048e8822b01da5edc0918138823b0cbc46c802f023a02ec8f5842b0761115614897f48763464c30485871209047619788d9005e11f48f5862f0d260ec4a338799023a47a21d8cbbb2326182415589ee865f0184197989b04550cbe46c802f23d61a4c46c8bbb0b1a0aac65242e9810e001446c91c3065e073c002808711b2619c31c802f08fa0ba405d85b32326161c15a8b3a85d3073c002808705d2519c3cc8389a58253f40c094e2865f073c002808711b211142ad832f1bf238dc8ba957b0f324b04a7e97c5030261b4115852902de4c54b9f9661026a16347bd8984865f11f42d982e8839f0014043802f11b23e8208ec49100c24b0441d92d729fa0adc0c0868b27ba4ea2043c005010e0474a7a8f0b22ea38d4719866506810476a7a83671df5021e002804f005e02e4c304005810e001408e91e7296a073c91c83b122f5073ea5a920922d611f42d94087839e001408e832f071245d49108491007a38dc6fc806108fa1154911862f0d26021c3cc92c110764b5ca7e82b703021a2c2ef843d09a217d2043d84f2aae021c864445588fa115a1c4d4b508fa11548bf89470711115623e845508af251cabd4455805e11f48e887330936212c424887125824ff42c1973129fa114c05d90a303024f7a197c1cf000a047419791c2886705946db432f865e0e9ea5a91cc87130f348e0432f805e0ec4263858301764744b738733214609460ad8388839f0474002832f039e10ac8b241cf874e201c02494b5005e11f40e782b725921e9c3cd94671bde46d4c3e93fd2eae160c22b85bf04a202ea0e7c02f039e02ec2c141cf839e10ae1488429807a5fd20e7c807009252d46f791b530fa162c0e743a7888611f414c821b074d073e9fe97570612113c0e743a79aba00f48b9432f800a0474197960d10961e6ca339164865f156c0308443065e08ac0b085d4865f0e9ca5a80612c1a212c424879b2582519ca11832f215d0e9e221806108fa0a646ae849b043600f442492c1284642cc197c4c72dcd0016002827f805e3e72002c02f000a3e9a128c4910886012403081350b1654041d384530eb6034c2bd81810346069412884d10d3e53f438287a90a2220fc21497e10879001608e800504fd0cae2be850f0e060cba13fc02f1f4252d47d5421b8936212c6c48add0207168c0814119805e3eba002c11d005e013c23e8499109621c4428886d10924b04a7e883b2bda3e1c14980f92b5a1bb43f0891b00c2560c15d82b90436354c09a84451fa62b746c493eb0322046424f85a70c522184002886884370a4c23e849910924b04a7e883b2bda03e4ad6884b10e20184ac182b9009e06dc332802f082a110c13f821b0a36114431385e5112a219c4448add181e14f47fb81510e56162c263896a84ff110c23e849910924b04a7e883b2bda03e4ad686ed10a221b442587e110e20184ac182bb0572013c0428665005e08c426986270c5217944478897000a35e409a8190800b0a4c43f8813065616b412d800483231ccc2688d190ac212ac3b986f90a1904760c8827f023a3c2c20fd4131e21106623785cb1c3a5134215411d84fe0474aeb884b0f36519c771411d84fe06440178eab005e3a8434980b9023909fe13f80370322199423e841906ce48e490f9549051a253220cc47d06ce125cc26803700c2021423e841510962124426841b0f364b0418e87951ba215621cbd84d006e0184042847d082a22f4aa3894d1092213420d86ed25820c74c074367806e11f496888bd129a212416d95c084ff064401780b904fe3fb434984b884ff013c0db80850cca00bc45e841b1f2e3e34349811c832311f41b38151032209fc20c83971dc910661b3819104fe054423e83e985321ee21d3d4070b7509fe01780b91d3a3a641498ea70c720ad474f873b154106460a888c5010a1994017804f036e09fc027816b03210d9e1b38efb08fa0e9cc339802874f00bc7c696bf1f610d9e1b3802f08fa0fa41d38f0f1dca0a7cabd97570f4247442d18aa4874f11f414c85b31dda5d5c1d38ef487d33a9c74c8e9d05265d5c75783a78b4636221cbc03d284d0e460178e9a86cf11f41b381b7024a556cc1a80371aba0a7c8bd436788fa0e5c1b380371aba0e448bd8dd11b9e428c1c693e486cf0214332802f032209fe1b38f8883230184332802f08fa105445e96bf2b06551c425885110923d747c98d411a7a0aec15c845110da4b0431386292bd653f42f28191112e4d4c40988d104fe3e6a1cbc0cb294e114c0a48181315d0e363cd80a886cf0d9c7db43898a2a4c34b06436788361272193c013040a081cb224227815a4be422093cd044e4aca178c0ad055a4be2141c4b32c1909fe1fe875906cd086ea7e92c92b5a57b41ec824501f2066444887d080f702b4980402f80f65d4401740e994fa032c294817d25fa11d4a324087aaa208aa017c21b010e01ec13f802f01d22d540258a710b1a470c6fe8acc805f03a4025807b14e240e413f802f00f6086c0748b55009629c406782f12e8e0a0cb218d9f21aa12ac97b97b30b1a563c19a929c85e300bc10d807b019e09fc0748b55009629c423a97b30b1a443426183351c9648fcac792f725390a0eb6495ea84ff) (q (ReplayFast.packedGroup 6 0x2124960883b259253f4acd86670aba54fa105c02b023908267ac8f510b72226a07bc02f1f510376002802b009e021e01793971d3500ae002802900560374c26808722ca53d48b540dd810e00ac8b280dd01ee082422b802f296a01248d782f5215e5d5c263812f0196039c8ee971706ea46f43a6873707f64e6c1598c9a8413021c015916501ee118422b40f7ac5603dc8b1420582c2009206ec8d91dc5009603081b70ab60092015c08701ba082c00282d916aa08ac10498110056094423e800505b2096cc1a828d040a08c49f294130965096e01b8061010610543cc879b10760c74b1d86ed015108c66f6940923690826115800505b22d54118802b006e0944104828d2fe909468b58371072d08c6a7a8231272e115a118d3971dda014c263812b27a63bd4760873304a1082e0439022841300dc04182052c1a08c4c53884b0c46042c3cd93f927764f940a88a1d215d08166f59409235d00ae01b802a81bb4594043c00501ba0814043847d06b60824217829f04b6082c24c425b851a0b641a7825b24110d6e06e8005010e00f423e8389051a0a7c1ad822b294a0a7c78094b524110d6e16c834f272e0d6c6919408871310a4102420b80c200f4041847d082a212420d883b063a5cb41db420581ba082c02d803d010611f420a88bd129a59944628849109a08140a887950ef601b4060810b1459096e70d940884170014043820b208600f423e94a484175fcc1154087810e10bc14f822b04160824a90954d11b23c12105d4f52079021e043954d01bb54842174087800a021c217803d05b22d5414f846d01ba00ac78240dd81660a1c0248443165601fc216820b01ba2d3207ad2c101e9073e34b82d916aa0a1c024980d18d1021e01e802f08fa2e144a6402b80b6163423e93b3097e10fc2e785bf00564a749e1815127761e641ea879c800b00bc0028087039e013c7c48f490712096c7db440f8f6e044a12dc02f08fa22f45ca825b109212ac74e883b088a04d4af696e709a23d84284845f0b163ee21c4c02f07123d221e9c62f0bde02d41e94389917a0e2442443fd8b1a612a12dc02f008211f40db8d4d1a9622f431d8b952cca2144424884d0b5216c4256825f04ae21b441d87952b365b7407981130f6a1efc8e888ad2686230c3a8872f0dfe1dca0e7c087000a073c6e88dcf04b618e481283fd22f64decc45822b21465d1cb20913909565b9c77243fd8df647040ac85212145096e0e78005010e45fc81297c32fed073e0438005039e6164bfb41cfa072021e12d81cf010d096e0e7825b005e001420784492f563a6a16ec6a9056e5a0c3a7950e84b7001431d825b051a11641fe88bd109220ec960885110da11f402095990b6216a420781cf005e10547a3808500c24b24a7e95ad2bda0c7415c82dd0dda127c2f2888f112a21fc433845d1fde3ff439796030ee9117634984ea84b7001445e884910764b0442887fb008218ec2d4840f039e00bc20a825b039e047222cc005117a212441d92c108fa0104acc84ab0c7616a42078449039e013c0178f55259253f4ad695ed0572179407c96e7112a3dbc433845f11110ff6002863b0b46103c0e7802f07fa0a3422c847328163eb222cc02f11b90ff600288bd109220ec96088510ff6010431d85a9081e073c017841508b2096e0428061259253f4ad695ed063a0ae415d86ed0bca03e444b881304b60b9c1fe8fae88b3001420781cf0c76168c01784491eaa11ccb678f56881f073c1d8d8970239073e002847d007e2534148829522c500160e7800504fd0746ad7971c800b11740e7800503a2460422c923b07623c4c01e94132482474434d829f081d0ec68c0923b007a11f41d894a504550ec691d9181007a11f426396e70762435222cc1cf000a15b40e8c45d039e118c23781d122f63b94c268459045507460e7846308ba001401e847d03a208aca5284b883a3074401e9413094d12e6017847d16262532253c43f2472129c91e858b0d3633c2237c1cf22c211740e794b503a24732231d4f508bb073c8e143a787524b5a0e7c1cf074e0a44217c47d007a25321d3c3a722c9107eb7e847303910e9e0e7800522e20e9c20f8457296a625c819441f86ce504c81943a7a9ea0e9c14c902f0833226c81b43a7853211f415f8ad109350cbe0178fa0839f00140178f4700c2527400bc02f1f59001600b80052079005ea7a81cf000a0cbc22e9055074e005c115984d083d005e403843f0832118c31786932c9211bc2e58e1d098a10bc00b801b030e160482b4463a04a00f4017847d11ba253220cc43f0a2a118c01e84a70c5e1a4caa48419051a530443b44a780a6131c095960d27a6212cc2d90d288c7504c8bf445d800a073c22e847d065e35a4230d4b52065117600281cf065e11f4231845d1ad211f4230822b02c2129a230c46108fa126ca13884b02b61e6c048828d2a9246d4259d551215d117600281cf065e118c23e851508ba08acc268161094e0a44ad984ab2c923c12253c461284d118e81794411d751176231845d28cd118e23e84612c1a509c425815b0f3602441469549312642ba230c03708af504c778432f865e11f422b902488bb1e6cb8e445988fa3b9401b8053098e04ac9e990a30763056ca13432f865e410c21f829908fa086c825432f865e0ba401e8f011b223c22197cee305d3) (ReplayFast.packedGroup 6 0x53f4a11818114fa3d7a075c02f1e8e021c02d80bf002e01dc16c8665005e11f420a80852ade21c4075844d1f4e351c6a186270c52583408c885110923464399886d258220ecac1954729fa57b412281970ac20b1c3b98be10fdd03aeaeb8849258220eca7e855d2bd9021e03b80870455034621f81ce817f034405f803b000a080c03b82d9073102fe03b822b005e02fc9cb8eaa817f005c002807701ee047403b82d916aa005c1158005005e03ac6b78eab1fda02cc0918ffb315e22f40c0884b109221c441d95ed09a25b640938221276e07bc28d80be82470014023811d00ee08ac01798af08be06047b793e7026a4f4c0b5826709e62612075c11d00ee005c1158005005e18bc34a80eb02460f9c75440eb854a1a5431780eb0d561ad4ae787472e11048e08e801700ee1a54317822b005e62bc22f960d03023a5c424944f08b64f7a068c02f000a03440e48077002e001407bc62f0a99034608e80f701da01dc00b8005005e11f4a39862f0d2a0a947e580d11f9a1244a27953681a300bc6ac862f00c20214002847d082a55bc28a960d10924b041d5944f29fa508c227845b2e1250640c08f6519de1c5c0688151029103de03b801704560014017812328e6356407b41239f9e08e475540f7a8e603ac750407784fe005c332811d01ee233c1158077023a22f4424883b2bda13440178e9b09860ff207bc0f7065d045e06684bd02f22a6207bc12300ed030e3ad878e817f05442a0873723b901de106802f023a01dc0028203017e352c6a681171f6102fe017820d00ee005c33282691f4101de0178fa7023a02fc00b800525ee0184115802f1a8a3a6c45e8135088a560c425885110920adc438886d258220eca7e95ed2b5a3ebc0c084d10bbe06447d484910b160cac03b40bf823a018400b8005005e030c7dd8e9d0b9a1a4c1408445017e186a061c47d0932212441d95ad0bbe57b426892c129fa060496482b710a221b400b802f1f3e3ebcb41874f0ac201dc7d440bf8bbe030a00bc02f1f5a005c11580bf01ee050423e86252bee2144454866d109a1e54424884b10620b64002802f2e4216349cb8391037e033c7d041bf907611f4acd84d12a8e178c2f08005040600bc20a8d331e9a00ecb2196dd2e0e599425586cf093e042c1b780f3070e098c3f2931b115a4d0c44487070eaa0f240df876315f1050601780052e423f3c16c8203272e16dc75540f7802e02fc0768625045600bc9cb820d2bee03dc4258849109a20c43ca8213028208c47a880cf1f9508c6115802f082a0dc424595511e85084e002802f082a08c4bdc8f4d1e865b74b21810b09566012106d7df000905060178f5306e23faa07bc02f1d4e0dc474a40bf802e08ac0a080bf024603dc002820b8502011c09a84450c965e9207bc02f01ee082c7a480cf1f61082e017853501ee016ca4e82bd1e990726b908fce828300bc05f83b11f6e0c147a440bf805e02fa07bc02f01ee3a52091d721000903b60178faa802f005c00286390456080c076814102460b642db832e824708ac0a0805b005e03b431c8123005e3d341068f48828300140a08391033302cc29d4141805e108408e4123a93a3e7207cc02f01ef625c74e40ed8bb2001206ec5cd0029006600c95ee80ef12442c284650d2101be23984c330c60722027d467238500ae0a094fc800b00bc002802b1f0d001606e802b009e001407b80f9033201dc03780ed0d3206dc2c58123041200c20ccc0f7000a00ac02780dd01f201dc239803900de04641e9801681db082c01782d916aa3d6469b80ed1ead01be2ad819900b618ec01c947b00de081cb6e85b1010a11f420a95f7172a5b7caa3884b10921bb4009883b079603bca5b959a833301dc0cc820b8ab606dc01795551ea1066623e85230b122e542558ae480ef156c0db802f00ee13ecaaa8fec80ef066401c805b036e00bc20a85350b12082c04284fb1ff21a5cabc82092c8610943c886cf2dba01dc037420b805e13ec7aa4199805e21aa091c02f08fa35c46ba820b1fdd03b6bdb8609024609cc07640f98332094407c420b87761252104c4913149066607c80f701ba02142ad803900b611f420a947b00da01bc12f8257117a551c42588490dda4b0441d831d259253f4acd82c30cce03c422684a52a3d03e607b80050056013c01780f91e9a162c21f8f570d2e33c207cc0dd005600bc07c819928263d320ccc02f00723d54afb96651096246c10440f981ee00ac01782131e9a1894afb843f1096246c66340f78056037410580f901ee021401c805b08fa1054ba3842503324b0441d831d259253f4b1d959b117a065c0ca86ed048a1574425884d089a1e54333806f044a097ca0b41999092583203bc25f040e55bc03b801281f3082c04280dd0056013c0db802f08fa03e40cc8feb04b6106c24b425b805e35b46b582ec833303740028231033103e607c820b04a30374002819985b2021401c805b082a551c45e86ed10920c741a0413f887e144207cc02b009e001401780f91f521994249802f08e61a64332954d0b1a3f4c3a98ac91a061d84b0e852708d503e6105808501ba00e402d802b009e06dc017847d082a09447f98d6b1ada232cafb95832cce212c42482c30582097c960883b29fa566c07c833f0fa6066409f832684a3082c06e8231810a11f420a9547117a))) (q (ReplayFast.packedGroup 6 0x836bc1858b092211140978275010e17a42ff85110a1e132426e86bd027214b40f7c1a51161076e00b97bf22d1074e00b91c6839f005c8f241838c1a162c0d08182837f005c8fe41b1802e42f20cfc01723fd06761ff81c483231d1c9ca86af0b75060e248869308a6034c458857d2d5a1d6c26c81391362186c31085eb2f01053e0a7814d033a072c0cf813929f1050e00b8fa48283005c77f4131b09e555c849412580c2005ca4793d521e9048e03080172582513ca4784911fc503b6a3598512601033e0c28142817f0a448b440a98ad606c2052c08b019600ca043d8770d1501568eb81af2f2644c2018c28f22d100be0bc812b00aa11b42669253157616341b093c10c7e176a00bc20d2c5600c4017847d0932005c536803700b6020c002820308fa1054424884d258220ec18e8795086a5672018d03d005e00c404380cf0151021e018802f002e20f41749038806300bc00b80310a6a361c05f402f824a021c00b802900c200bc05280a9802e00fc002820308fa22f4acc970f10921b3c960883b259253f4ad683d9048a4ab41128d5d049d0296a4e8ef6810f005c014802f1d6e005c0178dcd052a3be2018c03101da02948f38087002e00a400282031c92391cbfb80a9167215ca043c367002d00c600b80ed014a04c40b2803108fa556c11580610246395c729960d2c5e2124525884c806311f400b803700c2020c20a8955006220ec18e84351672021a052c0a501da00bc77d80170df605940178ef881db03b48f38183002e03b40a08130830703b4092c02f1df503b60768029002d03b6017801708fa03b4092921f248a3c8414a9802824b03b400b81250283059482e4125824a04c64628016824b03b401780171e163c5414a962b012503b600b847d007e060c0768d5d026103b607680171b0e02fc00b8005040624f41c240ed8306005c0178f0102ca3be205fc05b002e00fc0418005040611f420a84992b325c3caa388490d9e1bb418c859310760b3c1ca961a814b3c04017c0052fbe00bc05f8017014a00bc41e800501da00bc00b80a5107a11f431c849b10961e6c19c80928233110c2e9859e81db0584076402f800a5f7c0178005050204640528017024a054499097f7022e406490f41258232005c01786fb238500be0028119002e04940178c09026304c482a402f824a001408c80a5008e005c017854b024e413c8e082a102b223ecc039002826305948264125800a5f7c08c80173166413a08cc0a50c720014023802f0502046409381250886174c57d807c824b00140938281088a192c02397a502610466002802f0a9503b60af815302a204bc07592452dfa435a075c441098e28b407689c70452192a052c20d0149035e2e981d2817f4e5c11540a5802e02940c880a5000a005c06b8c09017e488c0df905881af0014bef80d6817f029405f9897208d02960028141023200148e080eb277a470c00b847d007e060c0ac815f04565fec052411981d602fc00293bd2bee212496089ad207a005c6e68295207503ae07580d7817e005c08c8125002e361c06b91c102ca472206bc017007e020c002820308fa105424c894d2b325c3c425829501ae12bc29c84ad1c060e9208cc01708fa060c08c91c2824b04948f34183b166005a05fc20d017e005c0c18191805247aa0c1c00502830a9413c8dbc823b130c3cb411782ca470205fc20d017d03b6263812f01c903ae2bc8004817f03ac8f580eb01da001440384730b9a064408e92251c6e1a4c31792f70cb21cfc3a086bd00c2001402380bf022e08aa08ec191023a47b207cc07f30d203e208ec00500c2005c017811d028206dcc4d815f030602ec20691db11ee18220c8c005002e11f40c841c9881a2da20c8d0710502173423986930c5e4bdca05954f0cb20a3439f874120ba1af43dc8159200e12f417540eb802e03ac0c881bfabce5fda0c8d04701d703b400b800508fa03ac8e785cd08e6502c146895481d7005c0c880eb1b99064600b80050b9a11cc2bb940a8283082c11540ed81da470c098c0ed23ce005c08e812582ca474a091c16502b6621c8ed411d802e11f408cd1d3052a1ee207cc4f109fa12a2076c017000a0a0402397bf004650f2075c29523bd035e14a91d8817f1c04c4d81da814b5b9c85a4087ae8e0bfa00bc005010e5c84075811d010e005c01780d7014a57dc42492c129fa4f540c08a7d05e5029605280d7065e047403080bf010e005c0db8323000a080c017989b059e34547558ea908e608449ff40a5805e035c075811d00c203e405280cf293a3ec2052c02f01ae02fc00b81b7014a04c206bc0ed01d601a406b800504f2111416c8017023a0184c4d8085017e021c29a8005040611f420a95f71196560c42492c110764f54b3595ed2b5a129433584d510ca21844fb880f04ca1c5463f94e518e903de5cb86bc81db001404380d7281e03b206bc017036e00bc06b40eb805e02fc7d640d7835e111417e40bf817e0474017801700c2626c7d440bf89220474043852305f5021e00b81b7024901de37586ef0f0d005e08e822b00ee16340758017005e3ea4248852301ad01de08e80eb010e02fc03b82d916aa001400b822b005e3e9c6a48fa90922162c7d7849d0e66035caaa884b08a6144c296852b1f4221c4c4485da81d703ac043805b005e047445e88492582) (q (ReplayFast.packedGroup 6 0x50442d1827f20ee0eccbbd925a84ff060c01283b3207e478c8fa8e0b1c1e0836110820c84eb27fcb49838e84e7012c23b96b130a20282134c65d270e4952132d2f913e605b405e4263809605c4b58425b837a066a0c1c183030d094639b816707f60604b5c83c2849f00940678efc81eb0fe453440758906016401b8075092e58bc42480f52ccd092e0129166848b170c233424182ba269a118c34d2b9908a602c80748443064ca9d420d882600e402c80852c1a54ec425884d032a065c41887952c861094ae584ad04be095c1039532839323647eb41af8fae1f543e192c12b6d048e241818f0ac9033e0c38025207e18e44038183019e11dc044862f09221824235852b025e048a067c221004a033c115818329c21a4c114840d23ea53840d791d5041a05440e4420d841a05d460a42298442009406791f523aa08ac114816323e508a60c784832c1e2bfa110c025030653848e2420d831e2bfc3ea89a72175060e0129167004a060c81f41c9808a0eba0c1c025030610a47d141bf91b247ca0a1c1431f4506c68b391d5051e47120c1d16703063e8a067d845019d067e8e89231212a48ca0c8c165284d033e20f80cf030f00948f840cf804a459c01294b5272e47cc7d181872fce57843cd884b0f4221b43fd8693019e414482f907f092a11ec16e40cfafce5784215879f25da18e44038e3f2382474484a873724565cc406790ca830f41a48c6842b2435060e14d91d482870a448e2414188fe120c83c4125909621c4530411b82ba22aa079d2ef29ed033e2228182804b03cc06780250766005c09291e5004a033ca708d0b019e11dc01282a71962022434a94110db60b645aa862f0b7a16042d194e102361e9c41895750281049606784772a7a009208dd4fd00f2005c092914c819f050ca098025002e00a48f24097891201840674025804a59340c3405b88e64432018c15d1ed1009600b91c72826005c8b491e5012e06fc00b862f030e11dc01885c5004a016c19d91d7011212442358513002e3bfc96d92050f261cdcb42405b88ee18bc044849108d61a4cae781bb2f06012c09581772b8a26c41259395086100c604b9413030e009434981bf00b6342c04b81bf004a061c00b91d70d2618bc19d91ff002e00c48b491e5002e3bfc12e92db0fc61e4c2d188710482092a02dd413002e012c0bb811b2082016c0cf411b8256032c10880e1068e0d14382837700ce02942ce94d50c31016e00b91d7036205748b489a70f22046c8f24025812e064400b805b1f6a475c0df847730a644c40b18df9088a04bc829802524665e0c0914191812e1a4c3178187011211dcc29819102e21834a8b868f01f614cc29895d11362092c9ca83bc8323005c04b8187025e0644bc18e13024702243178477092211ac34995cf037611144d88123049615a41bc93950e0614320c8c0172082061c04b847730a6005c19d91ff002e475c23b98531736448a0c3c05b0285048e349862f037626c40c88658812f025c079c0172081025e00b91c7012e07240798d0b304a05d42948473002e1634ac785550e7e53c40168a070caa061c70b84b681e70724aa68693012e016c00b862f1aca3e447528d631f9203cc96d8f7f02461e420e4d6fd012d03ce239858d02de50bcb67409780b603cc04b954d002e47fc00b91e500c2005c0d894230f521e548b4801702374b6c77f40f388e6005c31785ef01123e9204bc017083e025c8eb828f2222469485581551735025e20f801701e6453487a8185012d03ce20f801700f2025e0d68055081a2c7c62280bb012e02641d74079831e046a02dc05b01e607241058078839f116c5f4868c81e7005c07980bf00b601e40e484450b1a04d46c6869308e6023470981cf23ae0aaca058d550b7a1724a17873f096e1af4288860b01f2078490283f9192d073e23994212d9d072607980170d26448c04680bb002e475c1fb81c881e7016c03c801701e6236490e40f3802e016c03c80f32262073c1059178839f005c02d807920a6018424480f32262475c14d83cd11f61e64255883b086e13441fe40f388e618bc38085ef246603cc8bc85cd2816414c14685f281e718bc23987010bde48cc829806128b20a6c8eb405b802e471c00b805b041a088202dc0171dfe08840e7805b002e18e433291d7052a5784a1498bf11f61e643ce82590d9e20ec3ca92ad2dba10ecb1d80f3090a52da110c1cf037e005caa691e482d35b84a61946f02d24fea0e7c0171dfe08843329413039e005c31c904123ae059414a94cd29865b84bbe93fa8443504c00b91e5002e0836a158efe83b755448664079802e471c03c81bf002e076c031820d04270a548eb420d8d26005c10982210f324b0496482b71c26102c3cc92c125920adc2228693050a0832110c09302ca475a106c0170f3e4bb41064213888a04bca5a801720d640b4af085cd050215bc3d0908123ae0ca441183f90e6e08160b283c683b7076c03cc1bf28ce1e7c9768799258200f4101820500f10846065816b28a5081622286930c5e005c8208e171c26018496494fd056e06041028063050a083690291ff0866475a102ce131c2e4104022975904ea08348ff830d217a4f7c052845b29aa021a03cd4670f324b042228045025e023405d807900c606fc34980172082385c70991232592081415b828523fd) (ReplayFast.packedGroup 6 0x57843cc80a9014e41fc06a928c81534a0487689a720ed029e84a91f480fb3f0482f924d23b6436401f830c803f033c013808705021734b2680a90daa1114182801f00fa195c1bc407d8152033c31c80250632009c36a87470e3a1c6c04385cd0d260a04aa780472c9a111418287050c36195c00f85fb08f61a14ade844505e602ec09a807d0c9656fc02b814f07e2478c0c081cb03ae03347d195e1014e1e6483f928d030603564d390f0814f57843cc92c1014e41dc84a9078819b0c54612401f8502007cbac40a9819e009c04382810b9a1a4c3178659089e114c126950f0d3a09fc15b87bd07ca17f406a87292aa6033c2e6862f0d26196422780272c9a021c05d8025019e593431c83190b9a1a4c140954f008e4bdc3178703026a1af403e864b00ae0a1425d80e302a2478c8fd82f301523e8caf0879923e60ce40fa40a99f82417c8ed92bf21b1021e31c80250632009c06785cd05020a9400a826d0d26553c023983101ea5b52013c0cf25ee17343498639004a0c6431780cd0922573c04384730c12196401380f6810f033401280cf2c9a073405c849101fe0874118875b0d26088c16193950c720c6431795cf0ebe08ec13782f3010e180459f8657016a1374054850684631a4c34e85ff058d03fe0668491019e59340e680b9004a1a4c31780ff0ebe1d6c11182f304620b0c05a87472fe2195c0548b7e846349fc7ef907f2fee4982111c75b0d2618bc24895cf019e4bdc31c802506321c0c3e540ff819e59340e680b9004a1a4c07f82c7043b49fc7ef907f24c25a9cbfb40ff819a1244349950f0c5e0934067964d039a02e42e6827f0f7a035432c86d512260de206ac49108a6034c274824e819b033cb2681cd0172009497b85cd0d2618e418c862f01aa03fc239940b0cb21d0439f91fb058e55fc11186f306a60d4435e8067016a033410e4223819e1734317869308e6196431c80250632553c30c80b50d0250fa10fc355059a102a07fc0ff004a033cb2681cd0566035405c869304620b1c4ed871726c22d420fad09524f103fe01280cf2c9a073406a80b90d260b0c11840d5819e59340e6802525ee17343498639063218bc37880d504de17fc043844f08b6196436a80ff0e7e1af425b81f509d251120fac0b916fd03fe06785cd0c5e1a4c012964d039a02e41a080d504de17fc043844f0cb2088c30a830305661a24a16983c81ab033c012964d039a02e41a0828d25ee1734349863906321c0c382827501fe07d406a91491fbe41fc9308f2b251a0164a2c40d5819e4bdc31c802506321bc4381873f0d7a12dc94e85cd0d2602d4a1f80d50de24f04274925681ab035425484ed09e2136c30d95f10bd6019c00e41f5819e593405c931881ff02e43a382310e3a02d416482b30de202e4028812b16a20b3c05c80ff09fe2dca07fc21f03ee07d406a80ff036a00741a8806684eb033c012964d039a02e42e686930c5e196423982b30c5e1a4c2e68659089e09d2167c16b053509d6382827505b906d607f81b485673f0472e8e5b23ae0bb482f4275859e0acc1a982748683033cb268693004a0bcc59f42c98b1e2dfa118d27f1cfe39f49438fdf20fe3cac03a928c839b0094067964d0c5e4ffc239833f054a1a4c13d830f046217341648683066e162c06981a1039a0cbc6124337819e09ec15285cd306203d4b928883004a593431793ff08e60cfca2186932ada461c141c32f05050b2601280cf2c9a18bc9ff8473067e0a94349827b061e0b242e6983101ea553ca2182312ada3494b92863906321c141ae888306064d848c3832f0506162c19b432f862a0594197433fa4b600a47eb4283a3c600a41414339a582577c81f432f82ba3d9a06ac0d500310cae0b29404864f16346734319900e39c218acfc121b2056c9264305808e167c00a89cb01750bfe115914485fb0dec09395be85073f647ea8f4f05063d9a08bcfb3022e48a217dcfc702ca496a179d1d5238a0a547d142eda49a476c03a8f168203040426f42eb83c207b42aa40f78e821cfc07b42e98aa609fa127c24f0ebe161216ecb6916b60e6c5c542cf93fe09fa06ccb6901b22e2a163cb6917121dbc5c642c397162e243b88b6884eb09d4391838b057b0934999419f833e3ed2159c9ff2d264c3a0cfc19f243907de0f898a903ed0aae296976e8537032ca1d814c850b093cae797ff071609d213fc24d059a1a32134c03123ad093e1f783eb0d19060e12781831fe1093e0b2815921fd07360e581cd062900c6c0e80311fc108c605b8314830f340c67f876f19cd060e0ae8f72824b1a5416583ac81eb1a54165950f07c60c3a067c187004a459c06780251dfa04940c1802504620f3c0448609028247d4127825d01ea097401c8c91032642ea127d0cb04424142118c025024a08c40c1424b940e4c52118c0890c120f3c8fa823104ba00e4b3380f5a0be03d483f4231a0a20164c4d80e9045503d614780f4824b049412541b18e4e0e3a092c24f004a47cc0c18125046211dc3178089092211ac289860d007200940d891d504d25adc86591d102ba12c2134d05120fe097407a423188ee18bc044849108d606ec34a82a704d10496012827f23e61a4c0c180250c5e08c42e58e1d2c461cac25591f5024a5832118c025207e47d41188e3d1c72083490d427f804a00e40c18477054e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b04a7992e128c2000402f8f87032a060405a86730dda1d4c6c397f5052a049c06a8769065a429206ac1b71a062e345e181ed033633b205ac01722ed021e05c8b7f171a1d9c3b4978d12525a545f283c9316e2d6c5b482dd16922c8c597808706360da420082c1032a3744208407788fe00640398077014f416c6b48f5680ef00647d6804108aa01d600b922e80e7005c8cf404f803218e440380152cb6126c425879b22ca00940278fa0804b377c0124071851a2f4ca194025804a0b645aa801500df163403740278e6e0caa012d397004a3e9401491e5004b005c16c8b55002a0064012802700523a8c7d48fa70a2a01dc7a38d430419009e2098027090200a47a28e991f2a3e4c6a08d3d010a00ec0e895991bae5c1a01cc0171df9009e0148f98804b005c16c8b55002a0064b2d80270936212c428884910e221b49608843004a00e47df8fcb1d423d346ab8fcd1aa61cdc28a80590ea65acc53087730eea577c2b18197032a22bc1b682c1292d00e624d884b0f3600f4a908090804f49c4924926b1e4a3f448ca873702ca00e44664025a306464c8c884331f19005600a817728d5006e00d8bef191e0e7c649401b80360ed41d18cce803730441ce8c04802b0054140801b02f2406400a401b802a009c00d86d50e8e1adc00c85cd05025efc22280652dad006e1408024802b005405c801b02f21634bd9812b066607da00dc015004e006c00c82d1017201d405c8019125201c45bf82c703ca0764b8c8b172d5e01cc5c68b5b16461d4c09e90fd1ee101c632b80190daa1d1c05a84930bf5006e00a801905a202e401380750bb21734ab6801b2e324cfc053801701a9006e02880b9003217642e6956d12521cac16386d50e8e1adc38e933f00e2185407a8017003501c6163822f16fe13fcb6b401b81720bcc59b4015854a173413d8d252a9e0054c05801b02f20144038925280370a942e6847304f655b4aa593b5003605e492984bd03d2154200ac5d9004e0a942e68d25003203cc13d80152886553cbf8840508061d1c9da807103fa0b5c1ae831103c20754a18810909c60d5c30c40f3804e0a9413d85cd2ada00640cc830f285a4cfc39580f301eb475c0188fa501ea47f4b91940481eb00dc01f8f1e81e7005c141833e81b350142239426814f029c0f281d903da052c1348b16814f2dfc0ea81e1029609a46124027803e00642e680a708e61964b0e86310c661194b1997250552009c14080cd019e036417594f881b30fe419340cf83a64712013c0cf03d612dc01340cf81720362053c5d92c660064b9282a9051a029c00f80cd105a0b4406780f324060d7c5a440f385a2005c24d8b8b01e62d22067c82d05a207b40f080cf24060d7c65e40cf802e126c6128d011096033c17d4075a3a2481403a8b49057e412a053d63305520a34b928019014e007e00f91fa814f033441682d1014e0fe407a920306be32ea07ac3f905a2005c24d8cbb19d603ce42583a9019f1cdc3cd95e11fad03368eb801723a9029e8e0819f002e48a490d8fb3212a48aa03ace2b1ffa4a9c84892a31d2601d47a04087965e2da416f8b48804f153c0f28556803f005c9024019804e18bc067801908e64ffc00f840d04161a4c067862f003211cc9ff801f081a593405c858d16fd0066349862f0032124400f8553019e593407a85cd08120df41ba837f2bf2103456180b90b162dfa00cc0cf0d26006414080cd004b11149e24019803e03e41d080cf2c9a03d434980b900322664344860116e500660678693019a1734012964d01ea007c07c82f30e56021c20680f3015218e418c862f05d2116c00c83e10406029a00cc6b117821034b8c82f3156a04a42048019068e03dc26f80ff0a15025e0ab8096839f11940e7421d852e0efa101c16b04cd0466140811881d704bc07540d78502035a0fac6370555050623e8140800b080c00241d786c216ea0e6c0851aa1072e18f877c83471b0c12341838c7225ea0a7c6ed046d04961b28bd482430214423408b8116185a066c01f01ea033c34985cd01f21034b2680250e560bcc043971901520fcc317838112625e7c0e786890bfa048409a94f90ade192c48081ed065205347d180cd2bc21e843cd882310960f1c24d8030824302e45b940f981ea007c06785cd2c9a1a4c31c8025063218bcb198659089e114c17485532b9e03e207fc4ab23c623ec7d140f993fe2ad4499840d178257e400c80f701f2011cb6a40f981722d6415940f783ca053406a40f5803e033c2e68693054a5c94692827b306255b4bf881252a9e01441178de525e21d1c07a81a30e2e628a07ac0cf054a1734c18801f2e4a3494092833725e103ce1ac821e803f007c013c5d9019d007e0678027003e173434982812ebe033c97b8639004a0c642e686930502553c31784730cb21d0439f86bd253a503cb26820b088a02ec07c40d58152029c8f140a9828249e42469074814f0bcc7d195e112aa1e6493c907521d609a44d34087a4b63f1c921925d05f603cc049407d8502011cadf93ad024202ec963401f819e1734349802705025d7c06785cd0c5e1a4c31c80250632009c00f83030cb2114cb2680870502553c02384450e0a152c09a807d0ebe56fa03ec7050e0611144ff82f30502011c97b81350c962b0cadf814f00ae1d748f186bd0976038c0a8807d1f46) (ReplayFast.packedGroup 6 0x236407c80eb002e3ecc82884830936212c3cd81172e16024a07cd1c701d703ac00f801701f21ccc8f940f98e9a22dc7b540eb816a04d4c41801f016a006c3a691d70e6a0fe4675890101d502d600d82f1030604b405a8183025a03e40c1812d053e00f400b97f520a1060e8e3812d825a007c00d844111b206940e48f451f26120c0c1821a83930a4c00f81a50036110409681c9002e086c0dfc4831e9d069600d88d9088204b400f8299034a005c8cd902b0906086a0d2c03d1b22067e00b81be825b066c00d8441033d00c63a691dd002e2c145c5401b825a006c9d1801f015a00c400b874d05062e2c39a924c803700c400d824b0036069400d81d501f200c20eac03103aa005c82841d5807e5c2cbfa41a581ea00c200dc01b025b077c018401b8062005c0d29243026a00c400b81a5003e0fe439a801b008e2b0c01097a50e9a0bec096401b803e1cd41fc81a5248e0ad400d8cab2dfa1d320d2c031034a0a5cb8580171f81069601881a501ed006e15a821f1956325cb4f83931202006a0d2c01f002e5fdc82f803f0e6a35ca0c3c0171fad00c68e38031028b11141214031a08200c4900412d825a2e2a018c0312aa2011400f858b23ae0fe414b873503aa60ac88697dd2f66113c52a86df0e8a1c5c0a28a8d034a2ad40c38c97194613b417e41d5803e475c1fc874d04d204b40ca403180620a1494a81d5050b011409a984883ab01140188135003e3f849319277252600fcb1b80610f421e6441192c1284653f4879818120ca0cb419491d707060872018d2010062007c0e8c7330a6a06563a68b8a80fb075416a832c8063007c03e91d707f21cdc29a874d006204b644e8c3480fb04d4b7380cb02d63c6c2648445032a2b0c140812d00ca603403e81d12dd650ec27a85c1106506560229065042252cc0ca4283b0e62e2a02ece7700ba4a1213fc15d163509d68d1815b215509beaca9467231d076e0ac81da84cf554413441d3882a074a127d51b0125093691a824b802e48b2123c0172389090e0568177024e24dc4af423b8ff622a4960805c846f58943cc95c8846300ecb334229889240aa111c0171e9d087e15a95d5167d06ce9e4934f019206ca105c01720f5080e17795f683ef005c8f941edb036626a0b9c41302e64f8a0f5c41302e65e5a0f4c7a70155079600b8fc683a705cc4d641cd83a607320ecc48d03b1078690281df802e47da0ecc0370451074e487855f29e5072600b81c883a34d3c1b141cb82ca175c1a5400f82aa003a0cfc2af1941066e14982991f210666428884907a21fec454870880bb0a6431282bf091e311c59392e1121e26b4a7982e30cde090cb29805d07b6505a0cbc2d119790656144859a82e71ebc090414b807e0a64bb19636827b00ecb834129807e0a2a084c17528d605ca07fc18f2d965244b9d40f9802e3eca07bc0171f4503d600b921a81e7005c8fa40878902064203bc01723c5009600b8fdc802b00548ff8015004a01dc043875306be00648eb83f901e65a540ef8cec81e73314bc68cba81ab0f343fc86a8810f009400a91c680ef0054027c0192405005600a9045010e0064012804f002a01dc15f80d5015a0b445a440d5abee212496093e31e05021e0128015239501de00b928a802b013c31c8807002a11fc03a8087274601dc06a903b07f2126c42887fb20460a3c173825d1d6903569d1817b08fe0afc06a849b10a221243fd92c129e651840c080f307f214141728ec1051a092a079d3a31df10356b0f93e2810f01d40278639100e005403b80870ea611fc24d885110da40ecb419042810f1d4c23f8477057e005c043849b10962144424887110621fec454886d2582210c339867129e64f8c97094610dda16642258197032a000402f856301aa14142f38895112e219c0798f1930ca436a06ac47701aa5a0c856946d1dd9035677398652149021e15f875308fe021c28282bf15d6583486b884928da4b049f18f14810f46448c1960d109e5a0a03bc0252072009431c8807002a013c03a916108fe006403b849b1092210cbfc80871dee619485a408788fe126c4258831109a0104209808500b254ecb2197072cce065c0ca825f04ae081c3bf8dfb0946072a03bc47f08ee583442492c110865fe4864946d1e1601641d34075803201c600b91f8809f013c7d480250c72201c00a804f003248448e584811ad245b2027c639100e0054012801908fe01d4043804f00ee11fc6b482bf002e14147e0404f8032009431c8807002a013c03a847300e23d243a9847f0936212442197f91ec2163468189292df501c60438019004a18e44038015009e01d43a99039007a11cc03840a7802e3e3a038c0712fe901d623f9171014e01d42158fac809f18e44038015004a006402780d5090245b407a90571ad23d4a07ad1cb08563ea206ad23f236e3fd4215908a809f11fc0128087009e40e403bcd691e8d013e043804f0082009431c8807002a01dc3a9847f01aa0afc22a80170936212c428884910e220c43fd88a92582210c33993b929e64b8437685990896065c0ca805f0ac6179c44a889710ce3e9c079c017115e135c53084270d4e1cac2d188130cb60a3417140d5810e013c02080251f3a5f9cbfa40878c72201c00a9023004a18e44038015009e01dc3a9847f036e006404380b5057e126c42888491152)) (q (ReplayFast.packedGroup 6 0x575cc4d814b2205043e06c814300b2120c042803b0826049c23b82a70d320644a9d95d73136062cb10884b1092213408781b910624b043ca8cef08461094aef95cb0a2e12bc11f82c10ef6387c13541919a16424c1109126824f050c02c8127316a575cc4d91010297212c60f884c828b012cb6341278286455cb0688492582049a040c0d901de07dc03981450102052c0258d0b19c205440c898b50871064689d90930a3612c48af414ba2b662d4a9d988f220902065aa80d901de07dc0398145010209ec151803b2fca108c21284ab0b465864a218335029611dc34c954f290a51520a5c1910455020606c80ef03ee01cc0a2855b01020654685814b2141065688a98b50aea54ea0c8d8b52a76623c8614081828a005c0408d0b030742ec0a5d8b50455020600b8081316a54ec0c0955f21dd02062418dc31b8202020a2c14300e101ce6548073028a377c00b919c828b01cc6ef81b70906388c713808080e7050c0a28ca900e50516241803b07d9050e24180850076104c31295f71196566409e96df1096214429b891b11525dcc3368b3881df036401480f681030164042803b08261264b838231013e212c424825f04ae081c96080132742577c0778080827f1c1409f413b88ea02242f781bb0b0e18d425b956a826b11d4a9e412d809602c4bd74127a2525b2c90740d980ee0364088d4f503ed036612380d9007103ae39d874d1635036603b80eb0222036421f80172eae60e47ef85a3302503662408037294a044411597df0c4a005c01b80530256131cbab93d30b46549c14f91a101b242a2088d41303bd03ae03b80eb00e25f7c07c80370032005c51497f481f3541407b40eb80ee03e4a828017022203aa06cc15b01b1045e15081ca8223005c1118037022205440ad8a252011044600b907f01b31ccc06c40f9aa0a03e408b822b0222120caad8019002e3f6a08bc01701d503e6a82803501f208ac088c483002e556c7ee40f9806a120ca8280b70456556c00b86971fbe18e40e840f58e660652075d07d003241ea06ac515311902fe3128a18816b10343a68a788133321c5f98099168d021ebbb82bf11461ff49ab405d82c60172041c3dd07c25ad203ec52f2e6901760c78b992f2d006e02e9076802b006ca5a80150d36006c00a8441026a160cbab86070c06192c18481e3145901be07a921c80631cd439b92388037006c12391c70037006c03b91e5003700c400d806f274603da037c06f006300c401a80310036005c9d182f32fed011e14a93748063410401880eb240500c682080190062011c00d93a30502481401f92012c6e1e6496087a110460a6404184130562475c1fc873523e2052c03094fd0b46060411a9443046607e498a83290ef642f409d83c6806300c403dc07723c900c6018801b274603dc018806f80364e8c7d2403180364e8c00a8031002e0bcc03d806f0d3501ee01f80910f42228400b801922ce47548fb807b23f500c605f91d700fa480c018835f01aa481203ec019240a02fc01f80910f422284900916900f716bcba6406f80de006a01ac017207d006e0a2803500ee006a02ed2832c6e1e6496087a111521fec73a805d2505016e14c807b012100d602d80350036005c00c8fa3002e00fc03e82f32fe901f600b905f010e41f201ac035024e006c00a81b700d2005c05a94f92b7a184430382b5167a2c245a081110d860dcc4794035806a016e0fb801a806b006c00b8035065e475400b91f7002e016c7d14035856211140938045002a00d406596e720ca05ac264807d05025efc199830500ca231c2e0845b08ca50ec51a869a80fb05ac093804520ca032c056844508f2006c00a821100fa52cc1a18289317a14cc34d83010bd9016e39d805a816b2a748ee82991f8101f6b738827008a049c8329551002e0ad410894b300fa0d0c3b28c9920fe3f7c21591a0815b22dcaf38faa80b700fcb1a83e8803705148f28fa523fa016c90280ad0b9a0a0400c8445060a480c146835f23ae006c84a91fe815b02fc820805b003257843cc92c1016a480a02dd1fd00b648149008135088a0a0401f82990e660244a9287a10b46208c2b7832923ae0fe4102405ba3fa4814900873300b65f54a92407b8f4208ec3cc405b83360a448d34031a33240b419091a88037475c13383f9052a3e040494015803652d401882470036016c00f801500624874913801b003248dc1af905300c2122403d8fb525ae1e9c3cd959503b6475a02dc01b003e0054018801900b6005c90d922f002e45dc2c595f716fe212c056879b1f66050caf0405ba38e00c600d94b50036007c00a805b0062006c00c801701f2045c8348f4f20ee41f401f84810322417a08bc01b0032007c00a8031002e03e408b8fdd057e162c0cb4117802e03e424181172aa20afc24180172bee212456892c1052a4b840008315284d045e00b925f250a00fc0c8925081f302b41688b49207e013e15f91f88063410400d803100f63e9400d804f23ca03ae8f88213064100c6018801b003202b4168904124060afc5a440319f4a410400d801f002a554401887992582013c05ac2bf25924b848cc80572fa24bd2018c26f28ce09d200dc0b5049a006c46c801f01d602d401880eb016a005c7ed907b2506120c24a884b0f3659f48ee4031815a00c2075d201016b006c05a82270036) (q (ReplayFast.packedGroup 6 0x3e8a01cc01723f2005c01c848100e248b483d95f7040661744258849251243bc3cd92c129e64b840c080012aae557c7ed4071807201c4afb884b123621c41628471002e001c5408af50b46541c082918480e3120400b803900e24144b698f4e80e306dc01c80bb2bee2124312848100ea035400b8007023201c4146801d1fb101d6afb884b0f36120400b80752da255ecbe5917680eb005c7d98d5b1f1e0a4c44d819880e3110c2e994bb2de215fc53a84e500ae113c27b89072b7100e603880390902126c425891b002e001c05792f9051a11c457a85a3266e47da01cc0390902001c07b96d1051a035a01cc4810936212c3cd801700ea00e47c7407594525b4201cd1f72af63e8a00eca952d01001e003803880274b040e64007800e03dca82801280370ab41324007800e036400e8299006e02443cd884b0036050424d401b800e036400e8299006e02443d088a1002601d400d846d276612fc2d196e329a5006e00380d9003a0a6401b80910f324b0400b86390036364494893e320fd01d600380d9003a0a6401b80910f422284009843f00ea11b425f963130a901d60fb800701b2007401b80171b2247ea00ec0171dfa005c03a91f6802701dc003c0171dfa007400382d9006a004c05e809d25fa03bc02c8017013e08acc4d8fd8813f03bc01d9747084a016424180172b065b7c118809f09320aec16f8851109221b496093a1030203c401284910b0e068c5468fdf0e9e1dda04ec00701f6004c01a803b2e8e109402c8483002e5b7c118809f09322144424886d2582577c9d082bb01e2068c0ef822b23e61de48fd4013806a5d1cb2184ab00b2120c00e809d013e126408588492582577c9d082b70302004c050817b0b1a07ccab5958f042a4f0405185270a4a4c240e786910bee0e1c2fc80fc8147120c24c884925824844af590c48143004c003809d05b202e40264013800e00d404e823104c2096412e81b700765d1c2128017014247cc2d2809f0906126442492c1274203c402c95df109608c4130825904ba5b7cba39643010a00ec20984ad02261ed459981fb0026031caf58e1e8143027c241849910924b049d080f100b2577cb6f96430076109436781130f6a1eec59988870d4216d204ec58b000e00d4ba396430076109402c8483010a03ec16c81df08923574ac185a50462027c24c82b904c2212442992c12742060407880f7268e042c0db84ab0076104caec817701c603043c187b1081d01362c681792632130c095986100a2252407181f115e200b41f081b48067008402b94951911007600b8efd024e120407d803b000e57dc16c884b2b32246c2558033017a04f400e8475009a05d4ba480a30e560a34bb9404d824e001c16c80fb006602f409e801d08ea189401d84812b3212acafb884b123621246b38413013a0134050828d0c8a1cac80097b929a6411204ec00701f604f400b8d6704510076224803b09025664afb884d0f2a212c418891b1ace04d482184ab2eee02240258171028a032c99d809d00ae0074813413d9ace082a019c03b090256642558d67208e00ccafa85130a52104c33c88ca806704d46b3904300761204acc84ab2bee21343ca884b106221246b3816d0112012c0a280cb2aa2015cadd8033303e04f428981fd118d04d6afb884b1236359c209904309165ddc802405f857e021400b8481082657dca4e88cb2dde2144000805f11525c1cacc890f0b561694b2884a127c1049e00b8efd090203ec0038d67002e3d3c023895481f7005c77e807581f601d2087c01923f103ee00380171ace40fa077c48312aa120caeb823110920b6cc1040db809602240b89679013a114c07d4007802e001c8e24073802e459a003c03501de001c1e7805900e603bc00380d901b6626c90795650546005c08740db81de001c09a822a810301e48934073800e1e240774007806a01cc00380ef01b2049c06d8059002e0064040822b31364a22040c0170032020411598b521dd036e00c80b1195205dc01d9747084612ac00b8e791cf6467410692890b161d3406d412781b201cc077812700b2005c0a1822b313647d20a1c0170102060a093c0171952043eba392e922cd01ce00380ef01b2410c02c8017021e01cc115989b2501043e04080730456005caa190ec8103120c01d955f030258249d0810b0f4e54441694073802e006465497472506005c974919a800f07dc07780d900e602048248825000e0a9c23b803b0096377c6858ce102a2125c4258831084a168c0879000800f20940938143208e00ec209848b2bee56644258871000e402c84996472009001eafb88530fb621343ca884b106212ac4248625082605c40a282d32ac2001cadd810b08a6533c29c93c9292640720a1c4971096212442688310f2a411c09ec4130916536431290311ffe533c0038144824f04b4654828d208e536420c408181024122087c413092e04f44254081821e02046858126827b21c428d950b08a1049e34c82a708ee00ec2408413092e212c41884250b46197431184512001043e00b810f20f609ec151804b0902005c209848b027a168c13b822f201214bcaaf94c7034e06a4988410f802e41ec00b94d9205502062098ddf025a32a4aa8828d208e532c2458ffe80e707dc07780d900b201cc040810f024e4564110960d0296424a093c059316a) (ReplayFast.packedGroup 6 0x531caaf81a90f12124406b80c3071d03fe080800681b702bc27384f311a9036621194b70c5900b600c80fd000e00b403480d90216073402c80cd2d961e9c41887a90f2a0514007821901fe007a007d6cb0f4e012c01d84c302fa559414682a300e216bc007813c81b302f406c80db0101036605e92fd01b606b406c424988264f6a016c019005a001c08081cd0b1e1d340668055081a0964674410185ee046206cc58f164103260c787a729fa0362016c00725fa099c05e844502fa522c016804b025e494c26180e501924fdcab2808905c25c541248c0b09de04042864267815e0462132cd19003d098601480ce84bf124429185872b4909769cb80fc804b09340e480cd07ee06d401281e0836303343a6840d04b229e2040c1b10101096e16c80150231096639a873b0349095e9d1811884ab0ac45a1425189121054042880b0c46513a04ac0150145000e28a8535019a00141a5886f10ee1f043d180952bca000c08d81348497104c97540838096032c0418171080d02b616c80ac848f054c09340ad856202b459a4243a9fa048a061c637018508fe248808a847700dca4141038c8e040cb14409987ee026202dc1e5007e016a009c845002508d605e92fd017d08860ab816103bd06c60c28220829305c4065814903625cf2119d483028108c60c0838300f908be22887a72a7108ae2d794ff053a5e52009c48f002503c6078825a815b0b64056422982c60942105c16501990286a7597f880b7028c050820b00b60752113c18114fa01e2111c1cd0c7a01ea0aac0b300e502660db818502aa013c44680988443063c0944005800a09a202ac00500a9087e0029722843700141af4219800a0cea10bc005174d08560029098842700148c4420d800a5ce2105c0051a4d081e0028d28840b00147434203800a34b20ffc0051d1107f60028e8083f700147f341f9800a3f920fbc0051ce507ce002915083e3001474141ed800a37820f2c0051d49078e0028f7e83bf00147b441db800a3fa20ebc0051b7d07560028f3083a300148d341cf800a49ea0e6c0052401072e002929a839300148a741c7800a48da0e0c005246106fe0028e448377001472041b9800a3f820dac00525290696002929883470014949419f800a3f8a0cdc0051e5d06660028f1e832f00149324195800a49620c8c00524c5061e00292668307001489e417b800a4a5a0bcc005246505d60029130829700148a54143800a385a0a0c00521c104f600290bc8277001487b4135800a42aa094c00521e9049e00290f2824b00147634123800a43aa08ec005219904660028efe822700147084111800a47f2087c00523e1042e00291fe81fb001489140fb800a410207cc005240503de0028e1481e7001493e40ef800a49e2071c0051e51037e002919881b300147ea40d7800a49da068c005244d031e002927e817f001479640b5800a3cd2053c0051db1028e0028f0c81430014695409f800a463a04ec00523490246002917880ef00148d54075800a3baa039c005222101c60029168808700146f34035800a3f2200bc2790239001e7d28005806a001c0218005011a005c02fc0150a95005e02f8006800b005c7d18043000a17340038281055236e202fc00504f20a942e686992d3607fc00285cd000e09b400c9700809f2c74621404380be010c04880170906001400c919f245e125c42887fb24a2013cb3f405f812201cc02180170906126c42887fb0139010e0218017021e0012021c0770122005c24180710086010402f94a523e5010e03880770122005c2418043007e52948cd407180ee017c00382870252054480c405f800e0014a7080f68087001c12a8004804b1cdc05a401d830a5202002c017000a47da005c58b2b45001601a800500ee5fdc00b82a123a9001601a80070016007400a8005045607b4079400b806a00740038069004a017c0c7989b2c1a005c005800110962124429891b0fc220c496088430fb6576c123807700e60a4c021405f8142001a021c5af0c86086410b94ff08960b7c0918125038d00c68e0803123a1009600280f2803b00d4002800701ee02bc021828701e601d4115989b00ae2b62002c005003a091c00b81f7207e001c00a822b002e120c95e91d4803b001c17b8005003a11e403a805f030e005c0038d611e9e08ac16c8a15316a3d9cbc1812f01965ec42ee80710049017e03a8017000a061c7c78fc10456017c3564075a72e001a02fc47d037d001603a800500be03dc01a8323048e08ac04484750bde18d43118523092206ec2c38a4d096e04eca6985510e56054400b800723aa42ec14b83f7088a061432281d7113e042c0e0405f800a124403a83230a46001c07b8043015e598c06f80070a460a1c34b858707be0b2c18988b0800b1e240024039881a0262002c005003a009400b8fb31f8e356c6af805f1e9d0016003800501ee02bc23a88a4800b001c04f80af000a00e405380250b5e0a74a834077803a01da04fccf3000d00e60f2801d8072006400b91f701f2001c00e80150456028c04f819e8147007412340a1802a08aa00ed7df0222028411580f90072006400b8a29003900167c580051f81028600380d10073001c46c8038813f0a6400e4039807207da04ed1c523aa0afcb3f4039800e52d401c8091845601d60039397002901c600b91d5017e)))) (q (q (ReplayFast.packedGroup 6 0x208c9608025030253f406b4025819a00640da82a1011a0092041c00508da12fc7374055808e001400080cd02be023400c88d901ae06d41508093049e1e840c08823004b01f40d283830049011e0029505000d000607e8047000201540cd8037010604a4a4180ee8107000400c81cb008e001426380530066068c0b080cd2eae168c3234055800200640e58047000a23640d18161098e271c2d1864701990006023808d003200140c7800100aa085400c80cd039a123411b93f30249015626380530066015410680cc80ab063c246805503b214540ea8081822e033202ad3f3017d0006023808d000a236402a8081000208841234081800a236400c813b036a0bd40e74001800a2364034818f083a020c09980890f321f54437813103860714a7b800106d61ce40404089a582165c1214083831e049c28f803101ad015600293fd08a6131c4e38441025e011c0298019019606cc07380cd02a2079c9968057291e1e9c3cd809305420732023c0052a0a011c0cf80550371020625a888080ab078c00c81f9019a591c43880c8808f0014a6b8006806353f43d387c32906054cb4340278b2a53f2002c07b000a043a012c15f283d00160188025000a006404686650d2e005405c80272aa262ac023805503aa06d409d942b02b605a2023c1bf0376093404a81c1023a22cc1c69596804f009404680050d2e00c400a8019017200fc332804d008e01540da81e10396145401380cc80ab0184244803f0826021414c963711f61e0418587990d9e169415c883b063a10d4af695ad093e08940a7888f147e202c386887e808f001434b8025011a005405c804d036e06fc0dd8179012a070410596268063001400c80250cca1a5c02384910cca009400280190d2e011c04680bb01021d3402a840d16da02b40184081839a148c2c395a50f325c2caf04047811a02ec023858f16e2184c30785f90c0a2cb45c08b7d16f61b0c69a404780c2122401f84c3039a020c028802d00672bc408f8c38800b006403d8025011a00cc04080150172011c2c598ab2aa20014aca8799011208240e740898e9a033404680b92e16096412a4047804a02340198081002a02e400f804d008e065c07a8190808f009404680330102005405c804d003e03343a68089039606d412680472129022606682591715020601980810049020e459809100e6037c17c809c8103023405d840d00aa2da2033c12f008a161c2619823287100ce012802900f500b60468081042a5202015c489015100960128019005a00ac00381cd00ce0054019807a80cf019caa881770f1204ac5a980cd0032085c088873b028604f40ae80830e9a4bdc04497832fb6105c58d40838e9a2fc2016c0250056001c03d802d010600640e680cd0222042c09e824102ba007c43798c0810704ac5a9817700960224bd9858d098611d41169253066a4f041b092f70c39019e00c81cc8067046406792e500e100b6095804b002a006406582d32f4a12ac066802d039606d40ea85150076078439b8872805b04ac16984ab0096032cbd2802d019a012c095906506520b4c25581770196517cbd28b530222042c067814325ee007c14d8d19070621d4411821c805b044403894ff106a4bb4132810a805700640128007009605dc0588a71019a1d3401581cd04b2044413f813c8057012c058812b02ee54f42298ca905b22d54108933f269e59841a48345026e0e3c06d86b70402019c052402580f60064016802b000e07340128069017a03343c48033019a1e240b880cb2abe14bc041814d0352220c02a825916d900963c48025011604ec12681b5039e07240c2851b02ae12240d7819d03c1022e012808b0f12086404b80550361025e0668105052e0242045c0970116072204bd2f70f125e0c08c812f088a0a04045864b027606d40e781ff1d0a5ec404b86bd07061d340fa408b8f120334019c21900aa085c0d8402582e2557ca8b81a9034e022c01280a70392075c17f807309ce04e424485af008212acbac8b9d006500963c4809b049a06d40e880cd0312058c012409b823214bc0658171029a012c3c4812f28be038404180cd047e1d2ca2e82593052015460b809b1936058c4ae408baabe069c0d481712a2e124404580d9018a029c0eb80c281b307540ff80c3ab7a111404d80c2818b05c4a8b81190922022caaf81a7035214bc0658171029a1e2409795bd088a5ec404180cd0136030c3a5825903fa01540b18c16818704bc028827d265a151cadf402b805a001c07f810101b2072409d8789036a055c28d818503e207fc01d805905b22d2cbc184910826199434b81cf0186122404b93d511ca00ac0868c91045e1ea406281d10e2620fc2d88bfd2c750366080878901b2424c0a5851b05fe075c34b82d916965e0c24880c304a2043441792e900e50366087869700761e2416c8b4b2f0612442ad848901860364066814511ca53f464885a30b5e1eac12987d92a9e059c0868076828b124434b855b0f12036406680c305b22d2cbc18181030a5eec0868a910269043615192f704f61af4bf897da81b3122401d8127030a4f5447293390f4e1ea42d5810d10620362080d55f0302032c0b8804b020205140e74101aabe06040658171009604040a282fe82031a5c0b88789020203340b1873b0e9a30d20a2c059020e53f2080c6970a5e) (q (ReplayFast.packedGroup 6 0x1d3441b8147039a16bc038402182ba146c2098021084600ec0208ca902ee01d402181dc804320bc41a880b25da18942a187371bbe0782005c0b1034205b45d1800b29ca034a00dc2d9002a000400c811900b203e424793e30f5220fc04087a7106200ec2098d11084a108c25784ad00364f8c3d3891b05b203b406697770399006e0f695510c56114409a401980f6006400e84712a7a5b0401080490036037c61380d0803700c401080490c72008c04881d30a36006c09a4023984e033a010c01d283a073200ec005000d006603d80310231005e02c82bf2cd1002e0b695a7035500160058049091e001401980172f06008405f8203040e148c239858709862b94a6980e330c6029c39f8061024a006400e81988043008401b800b00920014019802308e6161c261910d284a618c0a8808f0f324b049f180d1004a05d2011c0170221008600b800b2826008401481908043002ca098059000a00cc024848f08e6161c261910d30c603f409e801d00f5005e0028017023100662638244802f002c00b8029282601ea00bc0cf006e0124247800500660afc9f183170f4e1e6cc2795591836554409e400b8032005c005824d005253d40cb401d82a6007200cc0050232012400c80050066002c312803700f6161c261852308da4ecc98594d30b460544395808f019a022c3d0401984c2005e0e68049091e0afc14c8317188e168c16c8005001602349d9805b0331002e08880050232073400580050066012401b80852aa2005c3cc813d0a36121c0874017b09e04f2005c0490c4a00dc02c848f000a00cc04680fd01ee044c0b0955919164fcc3d087990f3a04f40c0818b031a208c96087952d6a4ae41c182c1019a0064010873b07860f141fa80f1268601ac3f2820f0661001600080f9000a005c011800b091e01c4088807b007a56ac04a87a10f321e7c085882325821f043ec898d027a032c29780cd0426009a002c25d0009008e03e80fd088252ac0e680170222131c4e385a300420332005c005272e005c005811080430a844088088801703f4005800504f20234097813d0196033401087a10f321e7c41180530fb2042c2978023004f08a400f4023851a006406e8ac28043058404695952d0201eca5a80188017001400b82d9142a050c088812f0a36043c01380fd01660154b6c8223019a008c0318065276e0a949a2835d003e002c04b810a802f5bf40028017004200ac01f808301f900ae0668005002e5bf446c81950282060c9ea87a70f3601440504021800a005c46c83d7000a00a446c96fd004200ac01e8233032900ae0028155013e037cc488134804304bca3a8004802f02cc00b9860803b00fc00e4005808a0054010841d000a023405d938b00ae00ac06f80f301a232cca33402b802a0084022802b019e107400280f9008e0c840498161162100ae00a808d0176011401096fd025e00fc222938b27de015c033802b00590116046805e804301ec00a808d017611a4022812f0882131c010807f00da271a019c09d00e2042c08c80332bd61e9c3cd95e9019900ce019813c814357240ac9595032d0276019813d02160464af587a70f36014406695c9039901462ec80cd02b2565403d403382160464024848f013a0284261822700665acc02887a70f3603349f983cd02be01ca050c16f0a525324bee934f11050276088811903b2033407e81190092123c0b293f3030200dc047879925824f8c3cf92ed08664744a2487a30cca0214c49816b065a061c3b4863d049207843348699186d026e3d5887d003e1454ad44097814210ca04ad55700a61e62049cc1b0641022e450963880a7210c960848f00a5022631282a125b9020e08794830279020637686ef087a07da029c515031e0354b76951c8093000407c4047b06e26b200cc0cd039a0a84003400383e65ddc0e440018032073400080050006131c2c5812b06c2014cbeb843f027e61f428484dd098e014c09597d70b160d84bc18491087e529cbab851108a64efc30181ef0eb60af2018c01512ce09c2001c049008e00c400181a3043e0202001c083008e03340188049046e0334150808d0006049a041d7df000901f609584c700a600540598441279a271c9f7806d83ce039a02ac23900290126a7a800480630014c498000804f06140184025823a08ec051400181fa011c04680050002006401280cd042a009c29a817f009201540e6808d0a6a05fc10a80b7019a00640754055839e048c1508185102a03040978a2c8093011c0008025019a023410a8049004f001400c80270542024c3cc810f25824f5412f812680930bd409e4027827606d446c81d50476073a012c019039a00040668047004a058429a808d05425a043d0879f10461f6402480c7003207340308047011a000401380cd004a058429a82a10e765a0412787a10f3a0604411879500fa0e0ca0f83c3016a06f401b806c804f00040668047004a058429a808d0032009c0e782a12d021e843cf88230fb2031c024d41f0462059a013c005088201240348001019a011c01281610a6a023400c8055040a07c43a681e107f61cdc01381810316131c065812f00fa271c07383830652079c11e83c118f62edc40f836f2582045496483b90f6901560b082a12d021e7c9768102804b011c0008019019a015404181b5017e0a8453687a10f32) (ReplayFast.packedGroup 5 0x8d2004c2d900060054004818f044e052a004c0092dfa0062004c2d9002a156c0d682d9001a000431c869b05a200240244023a9ae01ba009c00d00020a5c07c800d2ee6004c44c40218c4a092a005c00503c600040fd800b03b5006e28f81ea80235fe48e8400baf2e0afc005400d803a003400881cc8033000c088401180060444066800101f20f3c067801127460a3c6108118802303f408483cf019a000416880f90436033c09e828f0131003603881cd003a000c606811080171eac43e87ad1152123c3a9818f0ace4ee2004c2bf1891001e9759092800700740048003000e377c0e64009819a001c005873b0032004400480490c4a000c003848f010a04b4146810b0a2a533c0068899302e01da00cc003000e02c4a54807a8023000c65480068013000c0038325082601ea003c0cd000e012424780850012058c5ab81c90c4a00440398019067a060a00cc73b045614e40064011809200240b18b57019605440258003091e0a8cab0951513e6114c05381832aba01640c081072741002600480fc801b104c4068020801301240088009027a00340088019019601243128029021601242478c8903024e843d587d90035006639d80030032046405786b280330124004813c8023001c0e6400d82e204f40038049039a0026004800d091e004400440078096000c024848f054e3384066826302a20092001c00300460332001c003019e00640038049021607340b8946b057e012c247812b04220d0c0a48181013602aa00cc007019e0124066810b00ba03f2001c019000e000c085401980060064005810a803301240678625057e123c07e80190279008e0678049004e021c07e400380560124067802d0f4e246c01180030199008e01580cf0a2a541400a8023039900ae02480cf005600b615f93e329e65184092801500f100ae0678049019a01742ad82bf00021e9c3e1813d0326057408d80c101fa012c00a8177025609cc076828d28a60b444c9804e8013146c312848f045e048400487c920c500a6b2380d510dd000e02480012eee000c02e80070395009e00a80492eee226496093e3135a038a011c07b009205cc08c401980320034008c011279d001e0e6802700e2001c07e8049003a000406681630046538416880cf04360a3c1fb80388047001c07e80cd02c601242478023000e342c00e4027803a0aa413180cd28d60544024848f000e009607e8023827a146c0c281af0037059c00f4019830a11440f44007800a001c005c01b019e162c000800b027a03342c580b100325eb2010c29d2fd100662c58049091e006429a8085080a0084255812b195205dc0968ddf01ca))) (q (ReplayFast.packedGroup 3 0x2402c800d0002130ca3c80070046071c010811c800f000407c80cd001a1894003950500f5001e0258a71098651e40048059001a104c00780068013005400484c727da0462004c009002a000c00880bf05ee0702008c015001212342ad800d0002021497e8257060e046405781c7023a01bc312851f0826113443d8010802b123400680010006001404281fb0372079431296fd11b2077c01a851f0826113443d97f903b50026001800505b2002400a81b911b2079200ac4c700064fb405f8235040e00bc074822c8013002416c800d0002000c00281fb0372079401a96fd002a077c00d81e280130b64001800904b6) (q (ReplayFast.packedGroup 1 0xc005817b25fa02f4bee80cd0e56004a005c00d000e002431280170ea6007a002c009000e0b64034855b000600140dc80b9009a002a003c01d0032) (ReplayFast.packedGroup 0 0x7d80030002042a001c01d0f120062000c005000e0b6400480690002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37246 : (runProg 6 (evenMask 217) (s37246,get4 s37246 0) p37246).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 20] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [58] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6407 := (m.poolC false [20, 29] [58] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6415 := (m.poolC false [20, 34] [58] 0 0 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6431 := (m.poolC false [20, 46] [58] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6437 := (m.poolC false [20, 53] [24] 0 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6439 := (m.poolC false [20, 53] [58] 0 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h48 h52 h56 h71 h74 h85 h94 h99 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s37246 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3564,(R (R (R Z7055 u21 21) u71 71) u85 85),(R u1 Z3 1)⟩,⟨(R Z878 u85 85),Z4376,(R (R (R Z7609 u21 21) u85 85) u104 104),(R Z878 u85 85)⟩,⟨Z1627,(R Z5120 u48 48),Z1627,Z1627⟩,⟨(R u116 Z2683 116),(R (R (R Z6406 u21 21) u85 85) u94 94),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z193,Z3757,(R (R (R Z7151 u71 71) u104 104) u128 128),Z193⟩,⟨(R u116 Z1031 116),(R Z4554 u36 36),(R Z7782 u99 99),(R u116 Z1031 116)⟩,⟨(R u37 Z1961 37),(R Z5398 u48 48),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2849,(R Z6608 u104 104),Z2849,Z2849⟩⟩,⟨⟨(R u91 Z554 91),(R Z4018 u8 8),Z7389,(R u91 Z554 91)⟩,⟨Z1241,Z4724,Z1241,Z1241⟩,⟨(R u108 Z2267 108),(R (R Z5848 u48 48) u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R (R Z3077 u44 44) u52 52),(R (R Z6812 u21 21) u85 85),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z724,Z4184,Z7510,Z724⟩,⟨(R u91 Z1427 91),(R (R Z4886 u8 8) u48 48),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2432,(R Z6105 u71 71),Z2432,Z2432⟩,⟨Z3322,Z6940,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3599,(R Z7080 u71 71),(R u65 Z25 65)⟩,⟨Z918,Z4420,Z7647,Z918⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5172 u48 48),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 Z2699 116),(R (R Z6432 u21 21) u85 85),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z296,Z3816,(R (R Z7307 u21 21) u85 85),Z296⟩,⟨Z1115,(R Z4586 u36 36),Z7834,Z1115⟩,⟨(R u57 Z2070 57),(R (R Z5469 u36 36) u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2920 57),Z6721,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z596,(R Z4048 u8 8),(R (R (R Z7414 u21 21) u85 85) u99 99),Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4777 u8 8) u48 48),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2299,(R (R Z5979 u21 21) u85 85),Z2299,Z2299⟩,⟨(R u121 Z3143 121),Z6842,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z754,Z4248,(R (R Z7538 u99 99) u128 128),Z754⟩,⟨Z1507,Z4947,Z1507,Z1507⟩,⟨Z2537,(R Z6251 u94 94),Z2537,Z2537⟩,⟨Z3378,(R (R Z6961 u21 21) u85 85),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R (R (R (R Z7099 u21 21) u71 71) u85 85) u104 104),(R u1 Z45 1)⟩,⟨(R u27 Z941 27),Z4472,Z7685,(R u27 Z941 27)⟩,⟨(R u108 Z1859 108),Z5205,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6461 u104 104),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z406,Z3863,(R (R Z7327 u21 21) u85 85),Z406⟩,⟨Z1167,(R Z4652 u48 48),Z1167,Z1167⟩,⟨(R u108 Z2155 108),Z5578,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2947 57),Z6765,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z640,Z4090,Z7448,Z640⟩,⟨(R u91 Z1378 91),(R Z4810 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2353 u38 38) u48 48),Z6047,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨Z3201,(R Z6883 u128 128),Z3201,Z3201⟩⟩,⟨⟨(R Z798 u8 8),Z4292,(R (R (R Z7567 u21 21) u85 85) u94 94),(R Z798 u8 8)⟩,⟨Z1523,Z5049,Z1523,Z1523⟩,⟨(R u116 Z2571 116),Z6337,(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3441,(R (R Z6983 u94 94) u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3718,(R (R Z7122 u71 71) u94 94),(R u1 Z101 1)⟩,⟨Z1006,Z4522,(R (R Z7740 u99 99) u128 128),Z1006⟩,⟨(R u101 Z1898 101),(R Z5296 u48 48),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2804,(R Z6512 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R u74 Z506 74),(R Z3982 u8 8),(R Z7354 u104 104),(R u74 Z506 74)⟩,⟨Z1212,Z4688,Z1212,Z1212⟩,⟨(R u108 Z2250 108),(R Z5703 u56 56),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2980 121),(R Z6792 u128 128),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z686,Z4140,(R (R Z7489 u21 21) u85 85),Z686⟩,⟨(R u27 Z1395 27),(R (R Z4849 u8 8) u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2401,(R Z6068 u99 99),Z2401,Z2401⟩,⟨(R Z3258 u128 128),Z6920,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z817,(R Z4332 u36 36),(R (R (R (R Z7587 u21 21) u85 85) u94 94) u128 128),Z817⟩,⟨(R u91 Z1585 91),Z5089,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2606,(R Z6369 u104 104),Z2606,Z2606⟩,⟨Z3489,(R Z7010 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R (R Z7059 u71 71) u99 99),(R u1 Z9 1)⟩,⟨Z890,(R Z4384 u36 36),(R (R Z7620 u21 21) u85 85),Z890⟩,⟨(R (R Z1654 u94 94) u128 128),Z5127,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2687 116),(R (R Z6412 u21 21) u85 85),(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3780,(R Z7164 u71 71),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1035 116),(R (R Z4562 u36 36) u48 48),(R Z7788 u99 99),(R u116 Z1035 116)⟩,⟨(R u37 Z1971 37),Z5431,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2854,(R Z6620 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z560,(R (R Z4024 u8 8) u48 48),(R (R Z7398 u21 21) u85 85),Z560⟩,⟨Z1245,(R Z4736 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2271 108),(R Z5859 u56 56),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3106 57),(R (R (R Z6817 u21 21) u85 85) u128 128),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z728,Z4196,(R Z7519 u94 94),Z728⟩,⟨Z1470,(R (R Z4898 u8 8) u56 56),Z1470,Z1470⟩,⟨Z2465,(R (R (R Z6118 u21 21) u71 71) u85 85),Z2465,Z2465⟩,⟨Z3335,Z6947,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7085 u71 71),(R u65 Z29 65)⟩,⟨Z924,(R Z4430 u36 36),(R Z7654 u99 99),Z924⟩,⟨Z1755,(R Z5177 u48 48),Z1755,Z1755⟩,⟨(R u37 Z2708 37),(R (R Z6440 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z323 u8 8),Z3824,(R Z7311 u99 99),(R Z323 u8 8)⟩,⟨Z1140,Z4600,Z1140,Z1140⟩,⟨Z2112,(R Z5503 u56 56),Z2112,Z2112⟩,⟨(R u57 Z2929 57),Z6726,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z603 74),Z4058,(R (R Z7420 u21 21) u85 85),(R u74 Z603 74)⟩,⟨Z1307,(R Z4788 u8 8),Z1307,Z1307⟩,⟨(R u101 Z2311 101),(R Z5998 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3155,(R (R Z6848 u99 99) u104 104),Z3155,Z3155⟩⟩,⟨⟨Z766,Z4260,(R Z7544 u104 104),Z766⟩,⟨Z1511,Z4986,Z1511,Z1511⟩,⟨Z2551,(R Z6291 u128 128),Z2551,Z2551⟩,⟨Z3385,(R (R Z6966 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3689,(R (R (R Z7105 u21 21) u71 71) u85 85),(R u65 Z65 65)⟩,⟨(R u91 Z977 91),(R Z4488 u48 48),(R Z7695 u94 94),(R u91 Z977 91)⟩,⟨(R u37 Z1880 37),(R Z5231 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6471,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3873,Z7333,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1181,(R (R Z4658 u48 48) u56 56),Z1181,Z1181⟩,⟨(R u108 (R u74 Z2159 74) 108),(R Z5588 u36 36),(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2951 57),Z6773,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z666,(R Z4106 u56 56),(R (R Z7460 u99 99) u128 128),Z666⟩,⟨(R u91 Z1382 91),(R (R Z4822 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2368,(R (R Z6052 u21 21) u85 85),Z2368,Z2368⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z6889 u71 71),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R Z4300 u56 56),(R (R Z7572 u21 21) u85 85),(R (R Z803 u8 8) u48 48)⟩,⟨Z1553,Z5061,Z1553,Z1553⟩,⟨(R u116 Z2578 116),Z6343,(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3449,(R Z6993 u104 104),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z141,Z3724,(R (R Z7128 u71 71) u99 99),Z141⟩,⟨(R Z1014 u52 52),Z4530,Z7756,(R Z1014 u52 52)⟩,⟨(R u101 Z1903 101),(R Z5308 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2821,Z6552,Z2821,Z2821⟩⟩,⟨⟨(R u74 Z510 74),(R Z3990 u8 8),(R Z7361 u128 128),(R u74 Z510 74)⟩,⟨Z1229,Z4700,Z1229,Z1229⟩,⟨(R u108 Z2255 108),(R Z5736 u48 48),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6796,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4152 u36 36),(R (R (R Z7493 u21 21) u85 85) u104 104),(R Z697 u10 10)⟩,⟨(R u27 Z1399 27),(R (R Z4855 u8 8) u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2409,Z6080,Z2409,Z2409⟩,⟨Z3263,(R Z6924 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z821,(R Z4344 u48 48),(R (R Z7592 u21 21) u85 85),Z821⟩,⟨(R u91 Z1592 91),Z5093,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u116 Z2621 116),Z6378,(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3510,(R (R Z7015 u104 104) u128 128),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3578,(R (R Z7067 u71 71) u128 128),(R u1 Z16 1)⟩,⟨Z899,Z4402,(R (R Z7625 u21 21) u85 85),Z899⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5134 u56 56),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2691 116),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3787,(R (R Z7172 u71 71) u128 128),(R (R Z270 u8 8) u38 38)⟩,⟨Z1107,(R Z4570 u36 36),(R (R Z7796 u99 99) u128 128),Z1107⟩,⟨(R u101 Z1998 101),Z5443,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,(R Z6670 u128 128),Z2858,Z2858⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),(R Z4032 u8 8),(R Z7403 u104 104),(R (R Z587 u10 10) u44 44)⟩,⟨Z1250,(R (R Z4758 u8 8) u36 36),Z1250,Z1250⟩,⟨(R u108 Z2275 108),Z5954,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z3117 57),Z6826,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z735,(R Z4214 u36 36),Z7525,Z735⟩,⟨(R Z1496 u94 94),Z4908,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2488,(R Z6158 u71 71),Z2488,Z2488⟩,⟨Z3351,(R Z6951 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R Z7090 u71 71),(R u65 Z33 65)⟩,⟨Z930,Z4448,(R Z7661 u104 104),Z930⟩,⟨Z1762,Z5184,Z1762,Z1762⟩,⟨(R u101 Z2732 101),(R (R (R Z6448 u21 21) u85 85) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z393,Z3839,Z7318,Z393⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z4624 u48 48),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R Z2138 u44 44),Z5507,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2933 121),(R Z6732 u71 71),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4066,(R Z7426 u104 104),(R u108 (R u74 Z607 74) 108)⟩,⟨(R Z1331 u10 10),(R Z4799 u8 8),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u101 Z2320 101),Z6023,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3168,(R Z6860 u104 104),Z3168,Z3168⟩⟩,⟨⟨(R Z774 u71 71),Z4270,Z7555,(R Z774 u71 71)⟩,⟨Z1515,(R Z4995 u48 48),Z1515,Z1515⟩,⟨Z2561,(R (R Z6298 u21 21) u85 85),Z2561,Z2561⟩,⟨Z3401,Z6972,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3694,(R (R Z7109 u71 71) u99 99),(R u74 (R u65 Z69 65) 74)⟩,⟨Z985,Z4502,(R (R Z7703 u94 94) u99 99),Z985⟩,⟨(R u101 Z1890 101),Z5244,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2794,Z6485,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z450 65),Z3884,Z7338,(R u65 Z450 65)⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4666 u48 48),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨Z2170,Z5595,Z2170,Z2170⟩,⟨(R u57 Z2955 57),Z6779,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z671,Z4114,(R Z7466 u104 104),Z671⟩,⟨(R u91 Z1387 91),(R (R Z4834 u8 8) u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2377,(R Z6060 u94 94),Z2377,Z2377⟩,⟨Z3215,(R Z6895 u71 71),Z3215,Z3215⟩⟩,⟨⟨Z809,Z4308,(R (R (R Z7577 u21 21) u85 85) u128 128),Z809⟩,⟨(R u27 Z1560 27),Z5070,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2582 116),Z6355,(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3463,Z6999,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z176,Z3743,(R Z7135 u71 71),Z176⟩,⟨Z1021,(R Z4538 u56 56),Z7761,Z1021⟩,⟨(R u101 Z1938 101),Z5340,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2830 u56 56),(R (R Z6570 u99 99) u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4000 u8 8),(R (R Z7369 u99 99) u128 128),(R u27 Z518 27)⟩,⟨Z1233,(R Z4710 u56 56),Z1233,Z1233⟩,⟨(R u108 Z2259 108),(R (R (R Z5770 u36 36) u48 48) u56 56),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6803,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z702 74),(R Z4162 u48 48),(R (R Z7499 u21 21) u85 85),(R u74 Z702 74)⟩,⟨(R u27 Z1403 27),(R (R (R Z4861 u8 8) u36 36) u48 48),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2417,Z6093,Z2417,Z2417⟩,⟨Z3277,Z6930,Z3277,Z3277⟩⟩,⟨⟨Z825,(R Z4356 u56 56),(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),Z825⟩,⟨Z1603,Z5100,Z1603,Z1603⟩,⟨(R u116 Z2675 116),Z6393,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3539,(R Z7026 u128 128),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,(R (R Z7071 u71 71) u94 94),(R u65 Z21 65)⟩,⟨Z908,Z4410,(R Z7633 u94 94),Z908⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5150 u36 36) u48 48),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u116 Z2695 116),(R (R Z6426 u21 21) u85 85),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z287,Z3810,(R Z7299 u104 104),Z287⟩,⟨Z1111,(R Z4578 u36 36),(R (R Z7807 u104 104) u128 128),Z1111⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5461,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u116 Z2898 116),Z6717,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),(R Z4040 u8 8),(R Z7410 u128 128),(R (R Z591 u10 10) u44 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4765 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2284 37),Z5974,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3136 121),(R Z6833 u94 94),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z747,(R Z4238 u56 56),(R (R Z7531 u99 99) u104 104),Z747⟩,⟨Z1503,Z4919,Z1503,Z1503⟩,⟨(R u57 Z2499 57),(R (R Z6242 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3372,Z6957,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R (R (R Z7095 u21 21) u71 71) u85 85),(R u1 Z38 1)⟩,⟨Z934,Z4460,Z7675,Z934⟩,⟨(R Z1788 u36 36),Z5190,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2753,(R Z6457 u99 99),Z2753,Z2753⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3858,(R (R Z7322 u21 21) u85 85),(R (R Z402 u71 71) u104 104)⟩,⟨Z1154,Z4640,Z1154,Z1154⟩,⟨(R u108 Z2145 108),Z5529,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2940 121),(R (R Z6737 u71 71) u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4078,(R Z7441 u94 94),(R u108 Z611 108)⟩,⟨(R u27 Z1364 27),(R Z4804 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2336,Z6038,Z2336,Z2336⟩,⟨Z3175,(R Z6873 u128 128),Z3175,Z3175⟩⟩,⟨⟨Z778,Z4280,(R Z7560 u128 128),Z778⟩,⟨Z1519,(R Z5036 u48 48),Z1519,Z1519⟩,⟨(R Z2565 u52 52),(R Z6307 u94 94),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3434,Z6977,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3712,(R Z7115 u71 71),(R u1 Z89 1)⟩,⟨Z995,Z4512,(R (R Z7733 u99 99) u104 104),Z995⟩,⟨(R u101 Z1894 101),(R Z5285 u48 48),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2800,(R Z6496 u94 94),Z2800,Z2800⟩⟩,⟨⟨(R u74 Z498 74),(R Z3974 u8 8),(R (R Z7344 u94 94) u99 99),(R u74 Z498 74)⟩,⟨Z1201,(R Z4678 u56 56),Z1201,Z1201⟩,⟨(R u108 Z2197 108),(R Z5669 u36 36),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2976 121),(R Z6785 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z679,Z4126,Z7481,Z679⟩,⟨(R u91 Z1391 91),(R (R Z4842 u8 8) u48 48),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2381,Z6064,Z2381,Z2381⟩,⟨Z3237,(R (R Z6900 u71 71) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z813,Z4324,(R (R (R Z7582 u21 21) u85 85) u94 94),Z813⟩,⟨(R u27 Z1570 27),Z5083,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2586,Z6361,Z2586,Z2586⟩,⟨Z3472,(R Z7004 u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z189,Z3750,(R (R Z7140 u71 71) u99 99),Z189⟩,⟨Z1027,Z4546,(R (R Z7771 u99 99) u104 104),Z1027⟩,⟨(R Z1957 u104 104),Z5361,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2838,(R Z6589 u99 99),Z2838,Z2838⟩⟩,⟨⟨(R u27 Z531 27),(R Z4008 u8 8),Z7383,(R u27 Z531 27)⟩,⟨Z1237,(R Z4717 u56 56),Z1237,Z1237⟩,⟨(R u108 Z2263 108),(R Z5833 u56 56),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨Z3052,(R (R (R Z6807 u21 21) u85 85) u94 94),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z710 74),(R Z4176 u56 56),(R Z7504 u104 104),(R u74 Z710 74)⟩,⟨(R u91 Z1423 91),(R (R Z4876 u8 8) u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2427,(R Z6097 u128 128),Z2427,Z2427⟩,⟨(R (R Z3290 u48 48) u56 56),Z6934,(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨Z830,Z4364,(R (R (R Z7603 u21 21) u85 85) u99 99),Z830⟩,⟨Z1621,Z5113,Z1621,Z1621⟩,⟨(R u116 Z2679 116),(R (R Z6402 u21 21) u85 85),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3546,Z7034,Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R Z7056 u71 71),(R u1 Z5 1)⟩,⟨Z883,Z4378,(R (R (R Z7610 u21 21) u85 85) u104 104),Z883⟩,⟨Z1640,Z5122,Z1640,Z1640⟩,⟨(R u116 Z2684 116),(R (R (R Z6407 u21 21) u85 85) u94 94),(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3763,(R Z7158 u71 71),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1032,(R Z4556 u36 36),(R Z7784 u99 99),Z1032⟩,⟨(R u37 Z1962 37),(R Z5400 u48 48),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2850,(R Z6617 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R u91 Z555 91),(R Z4020 u8 8),Z7390,(R u91 Z555 91)⟩,⟨Z1242,Z4728,Z1242,Z1242⟩,⟨(R u108 Z2268 108),(R (R Z5849 u48 48) u56 56),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6813 u21 21) u85 85),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z725,Z4188,(R Z7512 u94 94),Z725⟩,⟨Z1447,(R (R Z4887 u8 8) u48 48),Z1447,Z1447⟩,⟨Z2433,(R Z6113 u71 71),Z2433,Z2433⟩,⟨Z3327,Z6941,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3603,(R (R (R Z7082 u21 21) u71 71) u85 85),(R u65 Z26 65)⟩,⟨Z920,Z4424,Z7649,Z920⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5173 u48 48),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2700,(R (R Z6437 u21 21) u85 85),Z2700,Z2700⟩⟩,⟨⟨Z297,Z3817,Z7308,Z297⟩,⟨Z1133,(R Z4588 u36 36),(R Z7842 u128 128),Z1133⟩,⟨(R u57 Z2074 57),(R Z5481 u48 48),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2926 57),(R Z6722 u99 99),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4050,(R (R (R Z7415 u21 21) u85 85) u104 104),(R u108 Z598 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4780 u8 8) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R (R Z5980 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),Z6845,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z757,Z4252,(R Z7540 u104 104),Z757⟩,⟨Z1508,Z4967,Z1508,Z1508⟩,⟨Z2541,(R Z6252 u94 94),Z2541,Z2541⟩,⟨Z3380,(R (R (R Z6962 u21 21) u85 85) u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R (R (R Z7101 u21 21) u71 71) u85 85),(R u65 Z62 65)⟩,⟨(R u27 Z945 27),(R Z4474 u36 36),(R (R Z7688 u94 94) u99 99),(R u27 Z945 27)⟩,⟨(R u116 Z1860 116),Z5208,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6462 u104 104),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z417 1),Z3864,(R (R Z7329 u21 21) u85 85),(R u1 Z417 1)⟩,⟨Z1168,(R Z4654 u48 48),Z1168,Z1168⟩,⟨(R u108 (R u74 Z2156 74) 108),Z5579,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2948 57),(R (R Z6766 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z642,(R Z4094 u48 48),(R Z7452 u128 128),Z642⟩,⟨(R u91 Z1379 91),(R Z4811 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2354 u38 38),(R (R Z6049 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3205 u128 128),(R Z6885 u71 71),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4294,(R (R Z7568 u21 21) u85 85),(R (R Z799 u8 8) u48 48)⟩,⟨Z1524,(R Z5053 u56 56),Z1524,Z1524⟩,⟨Z2573,Z6339,Z2573,Z2573⟩,⟨Z3443,(R Z6986 u94 94),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R (R Z7123 u71 71) u94 94),(R u65 Z116 65)⟩,⟨(R Z1011 u52 52),Z4524,(R Z7742 u104 104),(R Z1011 u52 52)⟩,⟨(R u101 Z1899 101),Z5298,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2805,(R Z6527 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R u74 Z507 74),(R Z3984 u8 8),Z7356,(R u74 Z507 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4692,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2252 108),(R (R Z5710 u36 36) u48 48),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2981 121),(R (R Z6793 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z687,Z4144,(R (R (R Z7490 u21 21) u85 85) u94 94),Z687⟩,⟨(R u27 Z1396 27),(R Z4850 u8 8),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2403 u48 48),(R Z6070 u104 104),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨(R Z3259 u128 128),(R Z6921 u94 94),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z818,Z4340,(R (R (R Z7588 u21 21) u85 85) u99 99),Z818⟩,⟨(R u91 Z1586 91),Z5090,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2613,(R Z6370 u104 104),Z2613,Z2613⟩,⟨Z3495,(R Z7011 u104 104),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3574,(R Z7063 u71 71),(R u1 Z10 1)⟩,⟨Z894,(R Z4394 u48 48),(R (R Z7621 u21 21) u85 85),Z894⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5128 u36 36),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u116 Z2688 116),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3783,(R Z7165 u71 71),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1036,(R (R Z4564 u36 36) u48 48),(R Z7789 u99 99),Z1036⟩,⟨(R u37 Z1972 37),Z5432,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2855,(R (R Z6625 u104 104) u128 128),Z2855,Z2855⟩⟩,⟨⟨Z565,(R Z4026 u8 8),Z7399,Z565⟩,⟨Z1246,(R (R Z4741 u8 8) u36 36),Z1246,Z1246⟩,⟨(R u108 Z2272 108),(R Z5871 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3110 57),Z6819,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z729,Z4198,(R Z7520 u94 94),Z729⟩,⟨Z1489,(R (R Z4899 u8 8) u56 56),Z1489,Z1489⟩,⟨(R u108 Z2468 108),(R Z6121 u71 71),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3337,(R Z6948 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7086 u71 71) u99 99),(R u65 Z30 65)⟩,⟨Z926,(R Z4432 u36 36),(R Z7655 u99 99),Z926⟩,⟨Z1759,Z5178,Z1759,Z1759⟩,⟨(R u37 Z2712 37),(R (R Z6441 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z324 u8 8),Z3830,(R Z7312 u104 104),(R Z324 u8 8)⟩,⟨(R (R Z1142 u85 85) u94 94),(R Z4608 u56 56),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2117,(R Z5504 u56 56),Z2117,Z2117⟩,⟨(R u121 Z2930 121),Z6728,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z4060,(R (R Z7421 u21 21) u85 85),(R u108 (R u74 Z604 74) 108)⟩,⟨Z1322,(R (R Z4789 u8 8) u36 36),Z1322,Z1322⟩,⟨(R u101 Z2313 101),(R Z5999 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3158,(R (R Z6855 u99 99) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z771 u71 71),Z4264,(R (R Z7545 u104 104) u128 128),(R Z771 u71 71)⟩,⟨Z1512,Z4988,Z1512,Z1512⟩,⟨Z2558,Z6293,Z2558,Z2558⟩,⟨Z3386,(R (R Z6968 u21 21) u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3690,(R (R (R (R Z7106 u21 21) u71 71) u85 85) u128 128),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u91 Z979 91),Z4494,(R (R Z7696 u94 94) u128 128),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z5235,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2781,Z6476,Z2781,Z2781⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3875,(R Z7334 u99 99),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1183,(R (R Z4660 u48 48) u56 56),Z1183,Z1183⟩,⟨Z2160,(R Z5591 u48 48),Z2160,Z2160⟩,⟨(R u57 Z2952 57),Z6776,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z668,(R Z4108 u56 56),(R Z7462 u104 104),Z668⟩,⟨(R u91 Z1383 91),(R Z4827 u8 8),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2371,Z6053,Z2371,Z2371⟩,⟨(R Z3209 u94 94),(R (R Z6890 u71 71) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z805,Z4302,(R (R Z7573 u21 21) u85 85),Z805⟩,⟨(R u27 Z1554 27),(R Z5066 u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2579 116),(R (R Z6350 u21 21) u85 85),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3451,Z6995,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3735,(R (R Z7129 u71 71) u104 104),(R Z162 u8 8)⟩,⟨(R Z1015 u52 52),Z4532,Z7757,(R Z1015 u52 52)⟩,⟨(R u101 Z1904 101),Z5327,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2824,Z6564,Z2824,Z2824⟩⟩,⟨⟨(R u74 Z511 74),(R Z3992 u8 8),(R (R Z7362 u99 99) u104 104),(R u74 Z511 74)⟩,⟨Z1230,Z4702,Z1230,Z1230⟩,⟨(R u108 Z2256 108),(R Z5748 u56 56),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6798 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u74 Z698 74),Z4154,(R (R Z7495 u21 21) u85 85),(R u74 Z698 74)⟩,⟨(R u27 Z1400 27),(R Z4856 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2411,Z6081,Z2411,Z2411⟩,⟨Z3265,Z6926,Z3265,Z3265⟩⟩,⟨⟨Z822,Z4348,(R (R Z7594 u21 21) u85 85),Z822⟩,⟨(R u91 Z1596 91),(R Z5095 u48 48),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2627 116),Z6380,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3512,Z7022,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7068 u71 71),(R u1 Z18 1)⟩,⟨Z901,Z4404,(R (R Z7630 u21 21) u85 85),Z901⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5138 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2692 116),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3789,(R (R Z7294 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨Z1108,(R Z4572 u36 36),(R Z7803 u104 104),Z1108⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),(R Z5450 u56 56),(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,⟨(R u116 Z2886 116),(R Z6711 u128 128),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),(R (R Z4034 u8 8) u56 56),Z7405,(R (R Z588 u10 10) u44 44)⟩,⟨Z1252,(R Z4759 u8 8),Z1252,Z1252⟩,⟨Z2276,Z5955,Z2276,Z2276⟩,⟨(R u57 Z3123 57),Z6827,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z739,Z4222,Z7526,Z739⟩,⟨(R (R Z1498 u85 85) u94 94),Z4915,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u57 Z2490 57),(R Z6159 u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3352,Z6953,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7092 u71 71),(R u65 Z34 65)⟩,⟨Z931,Z4452,(R Z7662 u104 104),Z931⟩,⟨Z1763,Z5185,Z1763,Z1763⟩,⟨(R u101 Z2734 101),Z6453,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z396,Z3840,(R Z7319 u128 128),Z396⟩,⟨(R (R Z1146 u85 85) u94 94),Z4628,(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R (R Z2140 u10 10) u44 44),Z5508,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2934 121),(R Z6734 u71 71),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z608,Z4070,Z7431,Z608⟩,⟨(R u74 Z1347 74),(R Z4801 u8 8),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u101 Z2322 101),(R Z6029 u71 71),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,(R Z6861 u104 104),Z3172,Z3172⟩⟩,⟨⟨(R Z775 u71 71),Z4272,(R Z7556 u128 128),(R Z775 u71 71)⟩,⟨Z1516,Z4996,Z1516,Z1516⟩,⟨(R Z2562 u52 52),(R (R Z6299 u21 21) u85 85),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3403,(R Z6973 u99 99),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3696,(R (R Z7110 u71 71) u104 104),(R u74 (R u65 Z70 65) 74)⟩,⟨Z989,Z4504,(R Z7720 u94 94),Z989⟩,⟨(R u101 Z1891 101),Z5252,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2795,(R Z6493 u94 94),Z2795,Z2795⟩⟩,⟨⟨(R u74 Z488 74),Z3887,Z7340,(R u74 Z488 74)⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4668 u48 48),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2181,(R Z5598 u36 36),Z2181,Z2181⟩,⟨(R u57 Z2956 57),(R (R Z6780 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z673,Z4116,(R (R Z7467 u104 104) u128 128),Z673⟩,⟨(R u91 Z1388 91),(R Z4838 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2378,Z6061,Z2378,Z2378⟩,⟨Z3219,(R Z6896 u71 71),Z3219,Z3219⟩⟩,⟨⟨Z810,Z4312,(R (R (R Z7578 u21 21) u85 85) u94 94),Z810⟩,⟨(R u27 Z1564 27),Z5073,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u116 Z2583 116),(R Z6357 u94 94),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3465,(R Z7000 u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z185,Z3746,(R (R Z7136 u71 71) u128 128),Z185⟩,⟨(R u116 Z1022 116),(R Z4540 u56 56),(R Z7762 u128 128),(R u116 Z1022 116)⟩,⟨(R u101 Z1939 101),Z5347,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2831 u56 56),(R (R Z6571 u99 99) u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4002 u8 8),(R Z7371 u104 104),(R u27 Z522 27)⟩,⟨Z1234,(R Z4712 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2260 108),(R (R Z5772 u36 36) u48 48),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6804,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4164 u48 48),(R (R (R Z7500 u21 21) u85 85) u128 128),(R u74 Z704 74)⟩,⟨(R u27 Z1404 27),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2418,Z6094,Z2418,Z2418⟩,⟨(R (R Z3285 u48 48) u56 56),(R Z6931 u128 128),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩,⟨⟨Z826,Z4358,(R (R (R Z7599 u21 21) u85 85) u99 99),Z826⟩,⟨Z1606,Z5104,Z1606,Z1606⟩,⟨(R u116 Z2676 116),Z6395,(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3540,Z7028,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R Z7072 u71 71),(R u65 Z22 65)⟩,⟨Z909,Z4412,(R Z7643 u99 99),Z909⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5153 u36 36) u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u116 Z2696 116),(R (R Z6428 u21 21) u85 85),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z289,Z3811,Z7301,Z289⟩,⟨Z1112,(R Z4580 u36 36),(R Z7809 u104 104),Z1112⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z5462,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z6718 u21 21) u85 85),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4042 u8 8),(R (R Z7411 u21 21) u85 85),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4766 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z5975,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3137 121),(R Z6836 u94 94),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z749,(R Z4240 u56 56),(R Z7533 u99 99),Z749⟩,⟨Z1504,(R Z4930 u48 48),Z1504,Z1504⟩,⟨(R u121 Z2516 121),(R (R Z6244 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3373,(R Z6958 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R (R (R (R Z7096 u21 21) u71 71) u85 85) u94 94),(R u1 Z39 1)⟩,⟨Z935,Z4464,Z7676,Z935⟩,⟨(R Z1789 u36 36),Z5195,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2758,(R Z6458 u99 99),Z2758,Z2758⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3859,(R (R (R Z7323 u21 21) u85 85) u99 99),(R (R Z403 u71 71) u104 104)⟩,⟨Z1156,Z4642,Z1156,Z1156⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z5538 u56 56),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2941 121),(R Z6742 u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z619,Z4080,(R Z7442 u94 94),Z619⟩,⟨(R u27 Z1365 27),(R (R Z4806 u8 8) u48 48),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2348,Z6040,Z2348,Z2348⟩,⟨Z3178,Z6875,Z3178,Z3178⟩⟩,⟨⟨Z780,Z4284,Z7564,Z780⟩,⟨Z1520,(R Z5039 u48 48),Z1520,Z1520⟩,⟨(R Z2567 u52 52),(R Z6317 u104 104),(R Z2567 u52 52),(R Z2567 u52 52)⟩,⟨Z3436,Z6979,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3713,(R Z7116 u71 71),(R u1 Z92 1)⟩,⟨Z1000,(R Z4514 u36 36),(R Z7735 u99 99),Z1000⟩,⟨(R u101 Z1895 101),(R Z5292 u48 48),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2801,(R (R Z6497 u94 94) u99 99),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z499 74),(R Z3976 u8 8),(R Z7347 u94 94),(R u74 Z499 74)⟩,⟨Z1202,(R Z4680 u56 56),Z1202,Z1202⟩,⟨(R u108 Z2200 108),(R Z5688 u48 48),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2977 121),Z6787,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z680,Z4128,Z7486,Z680⟩,⟨(R u91 Z1392 91),(R (R Z4845 u8 8) u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2382,(R Z6065 u99 99),Z2382,Z2382⟩,⟨Z3251,Z6917,Z3251,Z3251⟩⟩,⟨⟨Z814,Z4326,(R (R (R Z7583 u21 21) u85 85) u94 94),Z814⟩,⟨(R u27 Z1572 27),Z5085,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2587,Z6362,Z2587,Z2587⟩,⟨Z3475,(R Z7006 u99 99),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z190,Z3752,(R (R Z7142 u71 71) u99 99),Z190⟩,⟨(R u116 Z1028 116),Z4548,(R (R Z7773 u99 99) u104 104),(R u116 Z1028 116)⟩,⟨Z1958,Z5371,Z1958,Z1958⟩,⟨Z2839,(R Z6591 u99 99),Z2839,Z2839⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4010 u8 8) u36 36),Z7385,(R u91 Z544 91)⟩,⟨Z1238,(R Z4718 u56 56),Z1238,Z1238⟩,⟨(R u108 Z2264 108),(R Z5841 u48 48),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R (R Z6808 u21 21) u85 85),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z712,Z4178,Z7506,Z712⟩,⟨(R u91 Z1424 91),(R (R Z4883 u8 8) u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2429,(R Z6098 u128 128),Z2429,Z2429⟩,⟨Z3317,(R Z6935 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R Z852 u21 21),Z4368,(R (R (R (R Z7604 u21 21) u85 85) u99 99) u128 128),(R Z852 u21 21)⟩,⟨Z1622,Z5115,Z1622,Z1622⟩,⟨(R u116 Z2680 116),(R (R Z6403 u21 21) u85 85),(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3550,(R Z7035 u128 128),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R (R Z7057 u71 71) u94 94),(R u1 Z6 1)⟩,⟨Z884,Z4380,(R (R (R (R Z7611 u21 21) u85 85) u104 104) u128 128),Z884⟩,⟨Z1649,(R Z5123 u56 56),Z1649,Z1649⟩,⟨(R u116 Z2685 116),(R (R (R Z6408 u21 21) u85 85) u94 94),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3775,(R Z7160 u71 71),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1033 116),(R Z4558 u36 36),(R Z7785 u99 99),(R u116 Z1033 116)⟩,⟨(R u37 Z1969 37),Z5403,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2851,(R Z6618 u104 104),Z2851,Z2851⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4022 u8 8) u48 48),Z7395,(R u91 Z557 91)⟩,⟨Z1243,Z4730,Z1243,Z1243⟩,⟨(R u108 Z2269 108),Z5854,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),(R (R Z6815 u21 21) u85 85),(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z726,Z4190,(R (R Z7513 u94 94) u99 99),Z726⟩,⟨(R Z1468 u21 21),(R (R Z4888 u8 8) u48 48),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨Z2434,(R Z6115 u71 71),Z2434,Z2434⟩,⟨Z3331,(R Z6945 u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7083 u71 71),(R u65 Z27 65)⟩,⟨Z921,Z4426,Z7650,Z921⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5174 u48 48) u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 Z2703 37),(R (R Z6438 u21 21) u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z298,Z3818,(R Z7309 u94 94),Z298⟩,⟨Z1134,(R Z4594 u48 48),Z7846,Z1134⟩,⟨(R u57 Z2076 57),(R (R Z5490 u48 48) u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2927 57),(R Z6723 u104 104),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4052,(R (R Z7417 u21 21) u85 85),(R u108 Z600 108)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4784 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R Z5994 u99 99),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3149 121),Z6846,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z760,Z4256,(R Z7541 u104 104),Z760⟩,⟨Z1509,Z4983,Z1509,Z1509⟩,⟨Z2547,Z6272,Z2547,Z2547⟩,⟨Z3382,(R (R (R Z6963 u21 21) u85 85) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3668,(R (R (R Z7102 u21 21) u71 71) u85 85),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z954 27),(R Z4476 u36 36),(R Z7691 u94 94),(R u27 Z954 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5211,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6463 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u1 Z424 1),Z3866,(R (R Z7330 u21 21) u85 85),(R u1 Z424 1)⟩,⟨(R Z1169 u21 21),(R Z4656 u48 48),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2157 108),(R Z5583 u56 56),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2949 57),(R Z6768 u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z647,(R Z4096 u48 48),(R (R Z7453 u99 99) u104 104),Z647⟩,⟨(R u91 Z1380 91),(R Z4814 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2355 u38 38) u48 48),(R (R Z6050 u21 21) u85 85),(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z6887 u71 71),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4296,(R (R (R Z7569 u21 21) u85 85) u99 99),(R (R Z801 u8 8) u48 48)⟩,⟨Z1525,Z5057,Z1525,Z1525⟩,⟨Z2574,Z6340,Z2574,Z2574⟩,⟨Z3445,(R Z6990 u94 94),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3721,(R (R Z7125 u71 71) u94 94),(R u65 Z117 65)⟩,⟨(R Z1012 u52 52),(R Z4526 u48 48),(R Z7745 u104 104),(R Z1012 u52 52)⟩,⟨(R u101 Z1901 101),Z5304,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2806,(R Z6538 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u74 Z508 74),(R Z3986 u8 8),Z7359,(R u74 Z508 74)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4694 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2253 108),(R Z5716 u36 36),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2982 121),Z6794,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z691,Z4148,(R (R Z7491 u21 21) u85 85),Z691⟩,⟨(R u27 Z1397 27),(R Z4853 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2404 u48 48),(R Z6072 u104 104),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨(R Z3260 u128 128),Z6922,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z819,(R Z4341 u48 48),(R (R (R Z7589 u21 21) u85 85) u104 104),Z819⟩,⟨(R u91 Z1590 91),Z5091,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2616 u52 52),(R Z6371 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3508,(R Z7013 u104 104),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,(R Z7065 u71 71),(R u1 Z11 1)⟩,⟨Z896,(R Z4396 u48 48),(R (R (R Z7622 u21 21) u85 85) u128 128),Z896⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5131 u48 48),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u116 Z2689 116),(R (R (R Z6414 u21 21) u85 85) u99 99),(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z247,Z3784,(R Z7170 u71 71),Z247⟩,⟨Z1095,(R Z4566 u36 36),(R (R Z7790 u99 99) u128 128),Z1095⟩,⟨(R u37 Z1973 37),(R Z5436 u48 48),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2856,(R (R Z6626 u104 104) u128 128),Z2856,Z2856⟩⟩,⟨⟨Z570,(R Z4028 u8 8),(R Z7400 u94 94),Z570⟩,⟨Z1247,(R Z4752 u8 8),Z1247,Z1247⟩,⟨(R u108 Z2273 108),Z5879,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3111 57),(R Z6821 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z732,Z4206,(R Z7522 u99 99),Z732⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z4900 u8 8) u56 56),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u108 Z2474 108),(R (R Z6134 u71 71) u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3339,Z6949,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R (R Z7087 u71 71) u104 104),(R u65 Z31 65)⟩,⟨Z927,(R Z4442 u48 48),(R Z7657 u99 99),Z927⟩,⟨Z1760,Z5180,Z1760,Z1760⟩,⟨(R u37 Z2714 37),(R (R Z6442 u21 21) u85 85),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z390,Z3833,Z7314,Z390⟩,⟨(R (R Z1143 u85 85) u94 94),Z4612,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2122,(R Z5505 u56 56),Z2122,Z2122⟩,⟨(R u121 Z2931 121),Z6729,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4062,(R (R (R Z7422 u21 21) u85 85) u128 128),(R u74 Z605 74)⟩,⟨Z1329,(R (R Z4792 u8 8) u48 48),Z1329,Z1329⟩,⟨(R u101 Z2316 101),(R Z6000 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3160,(R Z6857 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R Z772 u71 71),Z4266,Z7552,(R Z772 u71 71)⟩,⟨Z1513,Z4989,Z1513,Z1513⟩,⟨Z2559,Z6295,Z2559,Z2559⟩,⟨Z3388,(R (R Z6969 u21 21) u85 85),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3691,(R (R Z7107 u71 71) u94 94),(R u65 Z67 65)⟩,⟨(R u91 Z980 91),(R Z4498 u56 56),(R (R Z7699 u94 94) u99 99),(R u91 Z980 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5240 u48 48),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2790,Z6481,Z2790,Z2790⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3881,(R Z7335 u104 104),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4662 u48 48),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u74 Z2161 74),Z5592,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2953 57),Z6777,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z669,Z4110,(R Z7463 u104 104),Z669⟩,⟨(R u91 Z1384 91),(R (R Z4828 u8 8) u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2374,Z6055,Z2374,Z2374⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z6891 u71 71),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩,⟨⟨Z806,Z4304,(R (R Z7575 u21 21) u85 85),Z806⟩,⟨(R u27 Z1558 27),Z5068,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2580 116),(R (R Z6351 u21 21) u85 85),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3456,Z6996,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3741,(R Z7131 u71 71),(R (R Z163 u8 8) u36 36)⟩,⟨Z1018,Z4534,(R Z7758 u128 128),Z1018⟩,⟨(R u101 Z1936 101),Z5328,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2827 u56 56),(R Z6566 u128 128),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z512,(R Z3994 u8 8),(R Z7364 u99 99),Z512⟩,⟨Z1231,Z4704,Z1231,Z1231⟩,⟨(R u108 Z2257 108),(R Z5749 u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6800,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z699,Z4156,(R (R Z7496 u21 21) u85 85),Z699⟩,⟨(R u27 Z1401 27),(R Z4857 u8 8),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2414,Z6083,Z2414,Z2414⟩,⟨Z3268,Z6927,Z3268,Z3268⟩⟩,⟨⟨Z823,Z4352,(R (R Z7595 u21 21) u85 85),Z823⟩,⟨(R u91 Z1597 91),Z5096,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2646 u99 99),Z6384,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3515,Z7024,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R (R (R Z7069 u21 21) u71 71) u85 85),(R u65 Z19 65)⟩,⟨Z905,(R Z4406 u56 56),(R (R (R Z7631 u21 21) u85 85) u128 128),Z905⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5144 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2693 116),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3791,(R Z7296 u94 94),(R Z272 u38 38)⟩,⟨Z1109,(R (R Z4574 u36 36) u56 56),(R Z7805 u104 104),Z1109⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R Z5454 u36 36),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨Z2889,(R Z6713 u71 71),Z2889,Z2889⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),(R (R Z4036 u8 8) u56 56),Z7408,(R (R Z589 u10 10) u44 44)⟩,⟨Z1253,(R (R Z4761 u8 8) u48 48),Z1253,Z1253⟩,⟨(R u37 Z2278 37),Z5956,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3124 57),(R Z6829 u94 94),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z742,(R Z4226 u48 48),Z7529,Z742⟩,⟨Z1501,Z4916,Z1501,Z1501⟩,⟨(R u57 Z2493 57),(R Z6160 u71 71),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3353,Z6954,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3637,(R Z7093 u71 71),Z35⟩,⟨Z932,(R Z4454 u56 56),(R Z7664 u104 104),Z932⟩,⟨(R Z1786 u36 36),(R Z5188 u56 56),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u101 Z2738 101),Z6455,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z400 u71 71),Z3841,(R (R Z7320 u21 21) u85 85),(R Z400 u71 71)⟩,⟨(R Z1147 u94 94),(R Z4634 u56 56),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2141 u10 10) u44 44),Z5516,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2935 121),(R (R (R Z6735 u21 21) u71 71) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4074,(R Z7434 u94 94),(R u108 Z609 108)⟩,⟨(R u74 Z1353 74),(R Z4802 u8 8),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2329,(R Z6030 u71 71),Z2329,Z2329⟩,⟨Z3173,(R (R Z6862 u104 104) u128 128),Z3173,Z3173⟩⟩,⟨⟨(R Z776 u71 71),(R Z4274 u36 36),Z7558,(R Z776 u71 71)⟩,⟨Z1517,Z4999,Z1517,Z1517⟩,⟨(R Z2563 u52 52),(R (R Z6300 u21 21) u85 85),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3432,(R Z6974 u104 104),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3707,(R Z7112 u71 71),(R u65 Z71 65)⟩,⟨Z990,Z4506,(R Z7721 u94 94),Z990⟩,⟨(R u101 Z1892 101),Z5255,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2797,(R Z6494 u94 94),Z2797,Z2797⟩⟩,⟨⟨(R u74 Z491 74),Z3890,Z7341,(R u74 Z491 74)⟩,⟨(R Z1199 u71 71),(R Z4670 u48 48),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R Z2193 u44 44),Z5644,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2973 121),Z6781,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z674,Z4118,(R Z7478 u128 128),Z674⟩,⟨(R u91 Z1389 91),(R (R Z4839 u8 8) u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2379,Z6062,Z2379,Z2379⟩,⟨Z3225,(R Z6898 u71 71),Z3225,Z3225⟩⟩,⟨⟨Z811,Z4316,(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),Z811⟩,⟨(R u27 Z1565 27),Z5076,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2584,(R Z6358 u94 94),Z2584,Z2584⟩,⟨Z3469,(R (R Z7001 u99 99) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z186,Z3747,(R (R (R Z7137 u71 71) u99 99) u104 104),Z186⟩,⟨(R u116 Z1025 116),Z4542,(R Z7767 u128 128),(R u116 Z1025 116)⟩,⟨(R u101 Z1940 101),(R Z5353 u36 36),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2834,(R Z6577 u99 99),Z2834,Z2834⟩⟩,⟨⟨(R u27 Z524 27),(R Z4004 u8 8),(R Z7372 u104 104),(R u27 Z524 27)⟩,⟨Z1235,(R Z4714 u56 56),Z1235,Z1235⟩,⟨(R u108 Z2261 108),(R Z5796 u48 48),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6805 u128 128),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z706,Z4168,Z7502,Z706⟩,⟨(R u91 Z1421 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2420,Z6095,Z2420,Z2420⟩,⟨(R (R Z3288 u48 48) u56 56),Z6932,(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨Z828,Z4360,(R (R (R Z7600 u21 21) u85 85) u99 99),Z828⟩,⟨Z1618,(R Z5108 u48 48),Z1618,Z1618⟩,⟨(R u116 Z2677 116),(R Z6398 u128 128),(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3543,Z7029,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R Z7077 u71 71),(R u65 Z23 65)⟩,⟨Z910,Z4414,(R Z7644 u104 104),Z910⟩,⟨Z1712,(R Z5155 u36 36),Z1712,Z1712⟩,⟨(R u116 Z2697 116),(R (R Z6430 u21 21) u85 85),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z294,Z3813,Z7304,Z294⟩,⟨Z1113,(R Z4582 u36 36),(R Z7810 u104 104),Z1113⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),Z5463,(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨(R u57 Z2916 57),Z6719,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4044 u8 8),(R (R (R Z7412 u21 21) u85 85) u94 94),(R u74 Z593 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4770 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z5977 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3138 121),(R Z6837 u94 94),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z751,Z4244,(R Z7536 u99 99),Z751⟩,⟨Z1505,Z4940,Z1505,Z1505⟩,⟨(R u121 Z2523 121),Z6247,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3375,(R (R Z6959 u21 21) u85 85),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3644,(R (R (R Z7097 u21 21) u71 71) u85 85),(R u1 Z41 1)⟩,⟨Z936,Z4468,Z7679,Z936⟩,⟨Z1791,Z5196,Z1791,Z1791⟩,⟨Z2760,(R Z6459 u99 99),Z2760,Z2760⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3861,(R (R (R Z7324 u21 21) u85 85) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1157,Z4644,Z1157,Z1157⟩,⟨(R u74 Z2150 74),(R (R Z5568 u48 48) u56 56),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2945 121),(R Z6745 u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z621,(R Z4082 u36 36),(R Z7445 u104 104),Z621⟩,⟨(R u27 Z1374 27),(R Z4807 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2350 u38 38) u48 48),Z6045,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨Z3181,Z6876,Z3181,Z3181⟩⟩,⟨⟨Z783,(R Z4286 u48 48),(R Z7565 u128 128),Z783⟩,⟨Z1521,Z5042,Z1521,Z1521⟩,⟨(R u116 Z2568 116),(R Z6319 u104 104),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3437,Z6980,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3715,(R (R Z7118 u71 71) u94 94),(R u1 Z99 1)⟩,⟨Z1001,(R Z4516 u36 36),(R Z7736 u99 99),Z1001⟩,⟨(R u101 Z1896 101),(R Z5293 u48 48),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2802,(R (R Z6499 u94 94) u99 99),Z2802,Z2802⟩⟩,⟨⟨(R u74 Z501 74),(R Z3978 u8 8),(R Z7350 u94 94),(R u74 Z501 74)⟩,⟨Z1203,Z4682,Z1203,Z1203⟩,⟨(R u108 Z2203 108),(R Z5690 u48 48),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2978 121),Z6790,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z681,Z4134,(R Z7487 u128 128),Z681⟩,⟨(R u91 Z1393 91),(R Z4846 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2395,(R Z6066 u99 99),Z2395,Z2395⟩,⟨Z3252,Z6918,Z3252,Z3252⟩⟩,⟨⟨Z815,Z4328,(R (R (R Z7585 u21 21) u85 85) u94 94),Z815⟩,⟨(R u91 Z1580 91),Z5086,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2592,Z6363,Z2592,Z2592⟩,⟨Z3477,(R Z7007 u99 99),Z3477,Z3477⟩⟩⟩,⟨⟨⟨Z191,Z3754,(R (R Z7143 u71 71) u99 99),Z191⟩,⟨Z1029,Z4550,(R (R Z7774 u99 99) u104 104),Z1029⟩,⟨(R u37 Z1959 37),(R (R Z5375 u36 36) u48 48),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2840,(R (R Z6597 u99 99) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4012 u8 8) u36 36),Z7386,(R u91 Z548 91)⟩,⟨Z1239,(R Z4720 u56 56),Z1239,Z1239⟩,⟨(R u108 Z2265 108),(R Z5844 u48 48),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R Z3074 u52 52),(R (R (R Z6809 u21 21) u85 85) u99 99),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u74 Z715 74),Z4180,Z7507,(R u74 Z715 74)⟩,⟨(R u91 Z1425 91),(R (R Z4884 u8 8) u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2430,(R Z6099 u128 128),Z2430,Z2430⟩,⟨Z3319,Z6936,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z859 65),Z4372,(R (R (R Z7606 u21 21) u85 85) u104 104),(R u65 Z859 65)⟩,⟨Z1624,Z5116,Z1624,Z1624⟩,⟨(R u116 Z2681 116),(R (R Z6404 u21 21) u85 85),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3551,(R Z7036 u128 128),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3570,(R Z7058 u71 71),(R u1 Z8 1)⟩,⟨Z887,(R Z4382 u36 36),(R (R Z7618 u21 21) u85 85),Z887⟩,⟨(R Z1653 u94 94),Z5124,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2686 116),(R (R Z6410 u21 21) u85 85),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3776,(R (R Z7162 u71 71) u128 128),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1034 116),(R Z4560 u36 36),(R (R Z7786 u99 99) u128 128),(R u116 Z1034 116)⟩,⟨(R u37 Z1970 37),Z5420,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2853,(R Z6619 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4023 u8 8) u48 48),(R Z7396 u128 128),(R u91 Z558 91)⟩,⟨Z1244,Z4732,Z1244,Z1244⟩,⟨(R u108 Z2270 108),(R Z5857 u56 56),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3105,(R (R Z6816 u21 21) u85 85),Z3105,Z3105⟩⟩,⟨⟨Z727,Z4192,(R Z7516 u94 94),Z727⟩,⟨(R Z1469 u21 21),(R (R Z4890 u8 8) u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2462 108),(R (R (R Z6117 u21 21) u71 71) u85 85),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3333,(R (R Z6946 u21 21) u85 85),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,(R (R Z7084 u71 71) u94 94),(R u65 Z28 65)⟩,⟨Z922,Z4428,(R (R Z7652 u99 99) u104 104),Z922⟩,⟨(R Z1737 u38 38),(R Z5175 u48 48),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2706 37),(R (R Z6439 u21 21) u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3823,Z7310,(R Z322 u8 8)⟩,⟨Z1137,(R Z4596 u48 48),(R Z7848 u128 128),Z1137⟩,⟨(R u57 Z2083 57),(R Z5493 u48 48),(R u57 Z2083 57),(R u57 Z2083 57)⟩,⟨(R u57 Z2928 57),Z6725,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u74 Z602 74),Z4054,(R (R Z7418 u21 21) u85 85),(R u74 Z602 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4787 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R Z5997 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3150 121),(R Z6847 u128 128),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z763,Z4258,(R Z7543 u104 104),Z763⟩,⟨Z1510,Z4985,Z1510,Z1510⟩,⟨Z2548,(R Z6289 u128 128),Z2548,Z2548⟩,⟨Z3384,(R (R Z6965 u21 21) u85 85),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3670,(R (R (R Z7104 u21 21) u71 71) u85 85),(R u65 Z64 65)⟩,⟨(R u91 Z967 91),(R Z4486 u48 48),(R Z7694 u94 94),(R u91 Z967 91)⟩,⟨(R u37 Z1879 37),(R Z5215 u48 48),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2778 u38 38),Z6469,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z429 u10 10),Z3868,(R (R (R Z7331 u21 21) u85 85) u128 128),(R Z429 u10 10)⟩,⟨(R Z1170 u21 21),(R (R Z4657 u48 48) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z5587,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2950 57),(R Z6771 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z665,Z4098,(R Z7459 u99 99),Z665⟩,⟨(R u91 Z1381 91),(R Z4815 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2367,(R (R Z6051 u21 21) u85 85),Z2367,Z2367⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R (R Z6888 u21 21) u71 71) u85 85),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),(R Z4298 u56 56),(R (R (R Z7570 u21 21) u85 85) u104 104),(R (R Z802 u8 8) u48 48)⟩,⟨Z1526,Z5059,Z1526,Z1526⟩,⟨Z2577,Z6341,Z2577,Z2577⟩,⟨Z3446,(R Z6992 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3722,(R (R Z7126 u71 71) u94 94),(R (R Z139 u71 71) u99 99)⟩,⟨(R Z1013 u52 52),(R Z4528 u48 48),(R (R Z7747 u104 104) u128 128),(R Z1013 u52 52)⟩,⟨(R u101 Z1902 101),Z5305,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2819,Z6548,Z2819,Z2819⟩⟩,⟨⟨(R u74 Z509 74),(R Z3988 u8 8),Z7360,(R u74 Z509 74)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4696 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2254 108),(R (R Z5734 u48 48) u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨Z2998,(R Z6795 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R Z694 u10 10),(R Z4150 u36 36),(R (R (R Z7492 u21 21) u85 85) u99 99),(R Z694 u10 10)⟩,⟨(R u27 Z1398 27),(R Z4854 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2406 u48 48),Z6078,(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨(R Z3262 u128 128),(R Z6923 u99 99),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z820,(R Z4342 u48 48),(R (R Z7591 u21 21) u85 85),Z820⟩,⟨(R u91 Z1591 91),(R Z5092 u36 36),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2618 u52 52),(R Z6372 u104 104),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3509,(R Z7014 u104 104),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3577,(R Z7066 u71 71),(R u1 Z15 1)⟩,⟨Z898,Z4400,(R (R Z7624 u21 21) u85 85),Z898⟩,⟨(R Z1657 u128 128),Z5132,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2690 116),(R (R (R Z6415 u21 21) u85 85) u99 99),(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3786,(R (R Z7171 u71 71) u128 128),(R (R Z269 u8 8) u38 38)⟩,⟨Z1106,(R Z4568 u36 36),(R (R Z7795 u99 99) u128 128),Z1106⟩,⟨(R u37 Z1974 37),(R Z5439 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2857,(R (R Z6627 u104 104) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z582,(R Z4030 u8 8),Z7401,Z582⟩,⟨Z1249,(R Z4754 u8 8),Z1249,Z1249⟩,⟨(R u108 Z2274 108),Z5953,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3112 57),Z6823,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z733,Z4212,(R Z7523 u104 104),Z733⟩,⟨(R (R Z1495 u85 85) u94 94),Z4905,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R Z2485 u104 104) u128 128),(R Z6157 u71 71),(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩,⟨Z3341,(R Z6950 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7089 u71 71),(R u65 Z32 65)⟩,⟨Z929,(R Z4444 u48 48),(R Z7658 u99 99),Z929⟩,⟨Z1761,Z5181,Z1761,Z1761⟩,⟨(R u101 Z2729 101),(R (R (R Z6446 u21 21) u85 85) u128 128),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z391,Z3835,Z7317,Z391⟩,⟨(R Z1144 u85 85),Z4616,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2134,Z5506,Z2134,Z2134⟩,⟨(R u121 Z2932 121),(R Z6730 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z4064,Z7424,(R u108 (R u74 Z606 74) 108)⟩,⟨(R Z1330 u10 10),(R (R Z4795 u8 8) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u101 Z2317 101),Z6021,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3161,(R Z6858 u104 104),Z3161,Z3161⟩⟩,⟨⟨Z773,Z4268,Z7554,Z773⟩,⟨Z1514,Z4994,Z1514,Z1514⟩,⟨Z2560,(R (R Z6297 u21 21) u85 85),Z2560,Z2560⟩,⟨Z3390,(R (R (R Z6970 u21 21) u85 85) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3692,(R Z7108 u71 71),(R u65 Z68 65)⟩,⟨(R u91 Z982 91),(R Z4500 u56 56),(R (R Z7702 u94 94) u99 99),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),Z5242,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,Z6483,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z443 65),Z3883,Z7337,(R u65 Z443 65)⟩,⟨(R Z1196 u85 85),(R Z4664 u48 48),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u74 Z2162 74),(R Z5594 u56 56),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2954 57),(R Z6778 u128 128),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z670,Z4112,(R Z7465 u104 104),Z670⟩,⟨(R u91 Z1385 91),(R (R Z4831 u8 8) u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2376,(R Z6058 u94 94),Z2376,Z2376⟩,⟨Z3211,(R (R Z6892 u71 71) u99 99),Z3211,Z3211⟩⟩,⟨⟨Z807,Z4306,(R (R Z7576 u21 21) u85 85),Z807⟩,⟨(R u27 Z1559 27),(R Z5069 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2581 116),Z6353,(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3460,Z6998,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3742,(R Z7134 u71 71),(R (R Z164 u8 8) u36 36)⟩,⟨(R u116 Z1019 116),Z4536,Z7760,(R u116 Z1019 116)⟩,⟨(R u101 Z1937 101),(R Z5333 u48 48),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2829 u56 56),(R (R Z6569 u99 99) u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u27 Z515 27),(R Z3996 u8 8),(R Z7367 u99 99),(R u27 Z515 27)⟩,⟨Z1232,Z4708,Z1232,Z1232⟩,⟨(R u108 Z2258 108),(R (R Z5754 u36 36) u48 48),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6801,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z701,Z4160,(R (R Z7498 u21 21) u85 85),Z701⟩,⟨(R u27 Z1402 27),(R (R Z4859 u8 8) u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2416,Z6092,Z2416,Z2416⟩,⟨Z3271,Z6929,Z3271,Z3271⟩⟩,⟨⟨Z824,(R Z4354 u56 56),(R (R (R Z7596 u21 21) u85 85) u128 128),Z824⟩,⟨(R u91 Z1598 91),(R Z5098 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2674 116),Z6392,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3538,Z7025,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,(R Z7070 u71 71),(R u65 Z20 65)⟩,⟨Z906,(R Z4408 u56 56),(R (R (R Z7632 u21 21) u85 85) u128 128),Z906⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5146,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2694 116),(R (R (R Z6420 u21 21) u85 85) u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z285,Z3792,Z7297,Z285⟩,⟨Z1110,(R (R Z4576 u36 36) u56 56),(R Z7806 u104 104),Z1110⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R Z5460 u56 56),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨(R u116 Z2892 116),Z6715,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4038 u8 8),Z7409,(R Z590 u44 44)⟩,⟨Z1254,(R (R Z4764 u8 8) u56 56),Z1254,Z1254⟩,⟨(R u37 Z2281 37),Z5973,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3132 121),(R (R Z6830 u94 94) u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z744,(R Z4228 u48 48),(R Z7530 u128 128),Z744⟩,⟨Z1502,Z4918,Z1502,Z1502⟩,⟨(R u57 Z2497 57),(R Z6163 u71 71),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3359,Z6956,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R (R Z7094 u71 71) u128 128),(R u1 Z36 1)⟩,⟨Z933,(R Z4456 u56 56),(R Z7665 u104 104),Z933⟩,⟨(R Z1787 u36 36),(R Z5189 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u101 Z2740 101),Z6456,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3854,(R (R (R Z7321 u21 21) u85 85) u94 94),(R (R Z401 u71 71) u104 104)⟩,⟨Z1148,(R Z4636 u56 56),Z1148,Z1148⟩,⟨(R u108 Z2144 108),Z5526,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2939 121),(R Z6736 u71 71),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4076,(R Z7438 u94 94),(R u108 Z610 108)⟩,⟨(R Z1355 u94 94),(R (R Z4803 u8 8) u36 36),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2335,(R Z6032 u71 71),Z2335,Z2335⟩,⟨Z3174,Z6871,Z3174,Z3174⟩⟩,⟨⟨Z777,(R Z4276 u36 36),Z7559,Z777⟩,⟨Z1518,Z5010,Z1518,Z1518⟩,⟨(R Z2564 u52 52),(R Z6305 u94 94),(R Z2564 u52 52),(R Z2564 u52 52)⟩,⟨Z3433,Z6976,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R Z7113 u71 71),Z88⟩,⟨Z992,Z4508,(R Z7724 u94 94),Z992⟩,⟨(R u101 Z1893 101),Z5256,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2799,(R Z6495 u94 94),Z2799,Z2799⟩⟩,⟨⟨(R u74 Z497 74),Z3891,(R Z7343 u94 94),(R u74 Z497 74)⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4672 u48 48),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R Z2194 u44 44),Z5650,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2974 121),(R Z6782 u94 94),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z675,Z4124,Z7480,Z675⟩,⟨(R u91 Z1390 91),(R Z4840 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2380,Z6063,Z2380,Z2380⟩,⟨Z3234,(R Z6899 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z812,Z4320,(R (R (R (R Z7580 u21 21) u85 85) u94 94) u104 104),Z812⟩,⟨(R u27 Z1566 27),(R Z5081 u48 48),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2585,(R Z6359 u94 94),Z2585,Z2585⟩,⟨Z3470,(R Z7003 u99 99),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z188,Z3749,(R (R Z7139 u71 71) u99 99),Z188⟩,⟨Z1026,Z4544,(R (R Z7770 u99 99) u104 104),Z1026⟩,⟨(R u101 Z1941 101),Z5360,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2837,(R Z6579 u99 99),Z2837,Z2837⟩⟩,⟨⟨(R u27 Z529 27),(R Z4006 u8 8),(R Z7374 u104 104),(R u27 Z529 27)⟩,⟨Z1236,(R Z4716 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2262 108),Z5829,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z6806 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4172,(R Z7503 u99 99),(R u74 Z708 74)⟩,⟨(R u91 Z1422 91),(R (R Z4869 u8 8) u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2425,Z6096,Z2425,Z2425⟩,⟨(R (R Z3289 u48 48) u56 56),(R (R Z6933 u21 21) u85 85),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩,⟨⟨Z829,Z4362,(R (R (R Z7602 u21 21) u85 85) u99 99),Z829⟩,⟨Z1620,Z5110,Z1620,Z1620⟩,⟨(R u116 Z2678 116),(R (R Z6401 u21 21) u85 85),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3545,(R Z7030 u128 128),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3598,(R Z7079 u71 71),(R u65 Z24 65)⟩,⟨Z914,Z4416,Z7646,Z914⟩,⟨Z1732,(R Z5165 u48 48),Z1732,Z1732⟩,⟨(R u116 Z2698 116),(R (R Z6431 u21 21) u85 85),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z295,Z3814,(R Z7306 u128 128),Z295⟩,⟨Z1114,(R Z4584 u36 36),(R (R Z7817 u104 104) u128 128),Z1114⟩,⟨(R u57 Z2067 57),(R (R Z5466 u36 36) u48 48),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2917 57),(R Z6720 u94 94),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),(R Z4046 u8 8),(R (R Z7413 u21 21) u85 85),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4773 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R (R Z5978 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3142 121),(R Z6840 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z753,Z4246,(R Z7537 u99 99),Z753⟩,⟨Z1506,(R Z4945 u48 48),Z1506,Z1506⟩,⟨(R u121 Z2529 121),Z6248,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3376,(R (R (R Z6960 u21 21) u85 85) u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R (R (R (R Z7098 u21 21) u71 71) u85 85) u99 99),(R u1 Z42 1)⟩,⟨(R u27 Z938 27),Z4470,Z7680,(R u27 Z938 27)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5203,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2771,(R Z6460 u99 99),Z2771,Z2771⟩⟩,⟨⟨(R Z405 u104 104),Z3862,(R (R Z7326 u21 21) u85 85),(R Z405 u104 104)⟩,⟨Z1158,(R Z4650 u48 48),Z1158,Z1158⟩,⟨(R u108 Z2154 108),Z5572,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2946,(R (R Z6747 u71 71) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z631,(R Z4084 u36 36),Z7447,Z631⟩,⟨(R u27 Z1377 27),(R (R Z4809 u8 8) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2351 u38 38) u48 48),Z6046,(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨Z3192,Z6881,Z3192,Z3192⟩⟩,⟨⟨Z789,(R Z4288 u48 48),(R Z7566 u128 128),Z789⟩,⟨Z1522,Z5048,Z1522,Z1522⟩,⟨(R u116 Z2570 116),(R Z6320 u104 104),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3439,(R Z6982 u94 94),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3716,(R (R (R Z7119 u71 71) u94 94) u99 99),(R u1 Z100 1)⟩,⟨Z1003,Z4520,(R Z7739 u99 99),Z1003⟩,⟨(R u101 Z1897 101),(R Z5295 u48 48),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2803,(R Z6510 u94 94),Z2803,Z2803⟩⟩,⟨⟨(R u74 Z504 74),(R Z3980 u8 8),(R Z7351 u94 94),(R u74 Z504 74)⟩,⟨Z1206,Z4684,Z1206,Z1206⟩,⟨(R Z2222 u99 99),Z5695,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2979 121),Z6791,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z685,Z4136,(R Z7488 u128 128),Z685⟩,⟨Z1394,(R Z4847 u8 8),Z1394,Z1394⟩,⟨Z2398,(R Z6067 u99 99),Z2398,Z2398⟩,⟨Z3257,(R (R Z6919 u21 21) u85 85),Z3257,Z3257⟩⟩,⟨⟨Z816,(R Z4330 u36 36),(R (R (R Z7586 u21 21) u85 85) u94 94),Z816⟩,⟨(R u91 Z1584 91),Z5088,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,(R Z6366 u99 99),Z2594,Z2594⟩,⟨Z3479,(R (R Z7008 u99 99) u128 128),Z3479,Z3479⟩⟩⟩,⟨⟨⟨Z192,Z3756,(R (R (R Z7144 u71 71) u99 99) u128 128),Z192⟩,⟨(R u116 Z1030 116),Z4552,(R (R (R Z7775 u99 99) u104 104) u128 128),(R u116 Z1030 116)⟩,⟨(R u37 Z1960 37),(R Z5381 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2841,(R (R Z6599 u99 99) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z550 91),(R Z4016 u8 8),(R Z7387 u128 128),(R u91 Z550 91)⟩,⟨Z1240,Z4722,Z1240,Z1240⟩,⟨(R u108 Z2266 108),(R (R Z5847 u48 48) u56 56),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R (R Z6810 u21 21) u85 85) u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z721 u94 94),Z4182,Z7509,(R Z721 u94 94)⟩,⟨(R u91 Z1426 91),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2431,(R Z6100 u128 128),Z2431,Z2431⟩,⟨Z3321,(R Z6938 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z866 65),Z4374,(R (R (R Z7607 u21 21) u85 85) u104 104),(R u65 Z866 65)⟩,⟨Z1626,Z5119,Z1626,Z1626⟩,⟨(R u116 Z2682 116),(R (R (R Z6405 u21 21) u85 85) u94 94),(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3563,(R Z7054 u71 71),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37246 ok37246)
