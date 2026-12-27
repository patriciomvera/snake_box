import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s24971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277185) (lf 57349) (lf 57349)) (node (lf 103915460010125) (lf 8412490002516081475612) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211661586583) (lf 8560280116893024223240) (lf 118211661586583) (lf 118211661586583)) (lf 2056403)) (node (node (lf 1269899) (lf 878297596391964716) (lf 1269899) (lf 1269899)) (node (lf 16711688377) (lf 131954818400286) (lf 16711688377) (lf 16711688377)) (node (lf 105784551419033653416149022) (lf 127554355527716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 139105067180221)) (node (node (lf 87421711769747) (lf 123158725681248) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564735) (lf 1026930677746794540) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 140752253354076) (lf 1892455) (lf 1892455)) (lf 141303956250817)) (node (node (lf 125905692598437) (lf 6862945483724127797272) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925327) (lf 1080989267780206656) (lf 1925327) (lf 1925327)) (lf 1639378441399517228) (lf 3440961))) (node (node (node (lf 1204359) (lf 1035935126880305176) (lf 1204359) (lf 1204359)) (node (lf 104465350049934) (lf 7084387479601361141788) (lf 104465350049934) (lf 104465350049934)) (node (lf 8120967193) (lf 103363488743436) (lf 8120967193) (lf 8120967193)) (lf 16980549861)) (node (node (lf 13892837519) (lf 878304193596047406) (lf 13892837519) (lf 13892837519)) (node (lf 1548349) (lf 8264979106917989695528) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194654) (lf 2097280) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445872510601273245884)) (node (node (lf 6241361933) (lf 1008923977362178134) (lf 6241361933) (lf 6241361933)) (node (lf 17114325179) (lf 9372062976718496792620) (lf 17114325179) (lf 17114325179)) (node (lf 1071984270166769830) (lf 9445723872015111913552) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3326217)) (node (node (lf 11342766243) (lf 7896017195049270280216) (lf 11342766243) (lf 11342766243)) (node (lf 7449862223) (lf 1144037464077221984) (lf 7449862223) (lf 7449862223)) (lf 1957999) (lf 3277149))) (node (node (node (lf 9463472261) (lf 1026927927893983260) (lf 9463472261) (lf 9463472261)) (node (lf 134702591025317) (lf 1117002669220626460) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 9445777877827245113356) (lf 1810525) (lf 1810525)) (lf 140754200461496)) (node (node (lf 3556974611) (lf 1026927929504596020) (lf 3556974611) (lf 3556974611)) (node (lf 68723839311901) (lf 8486511172588747358248) (lf 68723839311901) (lf 68723839311901)) (node (lf 141302345490653) (lf 103365099356196) (lf 141302345490653) (lf 141302345490653)) (lf 1153061708313116862)) (node (node (lf 105014032031887) (lf 1144037463741677664) (lf 105014032031887) (lf 105014032031887)) (node (lf 1630403) (lf 8486340042399976734772) (lf 1630403) (lf 1630403)) (lf 136905372803301) (lf 3195163)) (node (node (lf 89464347826474012186542088) (lf 131954818351128) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 22549241934) (lf 8412724221582542372950) (lf 22549241934) (lf 22549241934)) (lf 140203773485231) (lf 3195245))) (node (node (node (lf 13355901063) (lf 878296496611885096) (lf 13355901063) (lf 13355901063)) (node (lf 104465954029718) (lf 9298185919634883772444) (lf 104465954029718) (lf 104465954029718)) (node (lf 139103053717661) (lf 8781587005880947834894) (lf 139103053717661) (lf 139103053717661)) (lf 9372081034554964132026)) (node (node (lf 14429708439) (lf 954870336271843392) (lf 14429708439) (lf 14429708439)) (node (lf 106115557138605) (lf 7084360466799689891884) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134604257418583777378) (lf 114362497499206) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 14167680481138641207360)) (node (node (lf 1351717) (lf 1135043458626453624) (lf 1351717) (lf 1351717)) (node (lf 128107132035271) (lf 1144024268998164538) (lf 128107132035271) (lf 128107132035271)) (lf 1925227) (lf 3260721)) (node (node (lf 368677) (lf 6346436651858344083484) (lf 368677) (lf 368677)) (node (lf 14430134419) (lf 76974940848136) (lf 14430134419) (lf 14430134419)) (lf 141303419347177) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 878294296514854936) (lf 155655) (lf 155655)) (node (lf 103365704188044) (lf 7084333436405832597532) (lf 103365704188044) (lf 103365704188044)) (node (lf 118211594469526) (lf 90169349013516) (lf 118211594469526) (lf 118211594469526)) (lf 8389599349)) (node (node (lf 1206988891270258692) (lf 878307491996762156) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 9150449853405299277976) (lf 9150611968144450551838) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202833862875) (lf 120958896275516) (lf 140202833862875) (lf 140202833862875)) (lf 141304224719037)) (node (node (lf 8043492070650799079562) (lf 16107765955) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523358271) (lf 1144024268058640428) (lf 8523358271) (lf 8523358271)) (node (lf 13208364209916567371814) (lf 129757942218856) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 9482770506747171700928)) (node (node (lf 125906229502117) (lf 900814493674995736) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925339) (lf 9298276011418640646208) (lf 1925339) (lf 1925339)) (lf 139104127639781) (lf 3227975))) (node (node (node (lf 1335435) (lf 1135014318682636312) (lf 1335435) (lf 1335435)) (node (lf 1071961176664227982) (lf 1080966175619760156) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241869851) (lf 120955675049996) (lf 6241869851) (lf 6241869851)) (lf 16443547829)) (node (node (lf 14026924169) (lf 1008913530592428078) (lf 14026924169) (lf 14026924169)) (node (lf 68723839311931) (lf 9298023796645367906344) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 140750776959046) (lf 1843297) (lf 1843297)) (lf 14093889002893577273406)) (node (node (lf 121506572230797) (lf 1117010368419266646) (lf 121506572230797) (lf 121506572230797)) (node (lf 1581121) (lf 1008916279371497518) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 9445732885811436437596) (lf 57731273498665) (lf 57731273498665)) (lf 3260685)) (node (node (lf 15503515811) (lf 8264979098121896673304) (lf 15503515811) (lf 15503515811)) (node (lf 14966989007) (lf 1144039663100477540) (lf 14966989007) (lf 14966989007)) (lf 13503584176538449985582) (lf 3318163))) (node (node (node (lf 1105927) (lf 1116999920441557020) (lf 1105927) (lf 1105927)) (node (lf 134153036562613) (lf 9298113862040845713436) (lf 134153036562613) (lf 134153036562613)) (node (lf 68725718556701) (lf 114358739402766) (lf 68725718556701) (lf 68725718556701)) (lf 8523849851)) (node (node (lf 5704687645) (lf 1135014320561684532) (lf 5704687645) (lf 5704687645)) (node (lf 68723570745373) (lf 9371954888128416448552) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709958095056) (lf 122056797306916) (lf 123709958095056) (lf 123709958095056)) (lf 70927023841377)) (node (node (lf 855771350710796430) (lf 1135032463510175844) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736550504854511682) (lf 8265006135112823734324) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 136904835899561) (lf 3309861)) (node (node (lf 128105521160357) (lf 8265096191712208519192) (lf 128105521160357) (lf 128105521160357)) (node (lf 14027448521) (lf 1117024664016584800) (lf 14027448521) (lf 14027448521)) (lf 9372026984762366017742) (lf 3162479))) (node (node (node (lf 1188963496369373188) (lf 878307491728326696) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8120639541) (lf 9298275991627431346204) (lf 8120639541) (lf 8120639541)) (node (lf 1135028616763703452) (lf 120956614574106) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 70926889492541)) (node (node (lf 101165338640520) (lf 1026927930309902400) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472877) (lf 7084387488397454164012) (lf 139101174472877) (lf 139101174472877)) (node (lf 130307766132963) (lf 129755660517446) (lf 130307766132963) (lf 130307766132963)) (lf 141304359002305)) (node (node (lf 55528894341157) (lf 1144052856904466556) (lf 55528894341157) (lf 55528894341157)) (node (lf 127557309112518) (lf 963880284305670208) (lf 127557309112518) (lf 127557309112518)) (lf 893035) (lf 3391797)) (node (node (lf 4094009381) (lf 900812294920142876) (lf 4094009381) (lf 4094009381)) (node (lf 761941) (lf 140746616209416) (lf 761941) (lf 761941)) (lf 1153054011731837160) (lf 3219847)))) (node (node (node (node (lf 548899) (lf 837753102903230488) (lf 548899) (lf 548899)) (node (lf 1062952877763625100) (lf 9297942725255005323292) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8120885333) (lf 114358605185036) (lf 8120885333) (lf 8120885333)) (lf 8389566549)) (node (node (lf 774704907278172292) (lf 1008900883859898412) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105016045559963) (lf 8264916056523206393896) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862815) (lf 140750105870396) (lf 140202833862815) (lf 140202833862815)) (lf 139104664527069)) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 8523341871) (lf 8486511174787770613804) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777095) (lf 8560226107782356140102) (lf 131407277777095) (lf 131407277777095)) (lf 9482761497348356702400)) (node (node (lf 8412490009117514285188) (lf 9150359763266782461976) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695823) (lf 131955624050772) (lf 1695823) (lf 1695823)) (lf 132507057823917) (lf 3195211))) (node (node (node (lf 1597603) (lf 878297595318222876) (lf 1597603) (lf 1597603)) (node (lf 4362444841) (lf 7822284264148849655836) (lf 4362444841) (lf 4362444841)) (node (lf 16846135515) (lf 8117459182130410602508) (lf 16846135515) (lf 16846135515)) (lf 8658034793)) (node (node (lf 13959807116) (lf 1135014320159031342) (lf 13959807116) (lf 13959807116)) (node (lf 33539064438813) (lf 1026930677478359080) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338129) (lf 129756331606096) (lf 6510338129) (lf 6510338129)) (lf 141304358887615)) (node (node (lf 120956816408716) (lf 131956428857440) (lf 120956816408716) (lf 120956816408716)) (node (lf 11806492703664705601592) (lf 8486511175887282241582) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 136904835916005) (lf 3211535)) (node (node (lf 8486285992611741450374) (lf 9297996766251510611992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16040714439) (lf 136355549610104) (lf 16040714439) (lf 16040714439)) (lf 132507192090799) (lf 3539301))) (node (node (node (lf 2617368583) (lf 878307491057238046) (lf 2617368583) (lf 2617368583)) (node (lf 516135) (lf 8486511165991677591580) (lf 516135) (lf 516135)) (node (lf 12839492374438441811996) (lf 120955809267726) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16980599019)) (node (node (lf 2080579607) (lf 963877535123947578) (lf 2080579607) (lf 2080579607)) (node (lf 106115557187757) (lf 1135039058768003112) (lf 106115557187757) (lf 106115557187757)) (node (lf 6913040483) (lf 120958896275516) (lf 6913040483) (lf 6913040483)) (lf 70927023611969)) (node (node (lf 999903581552427150) (lf 1135033563021803622) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 118210990497927) (lf 1008916279774150708) (lf 118210990497927) (lf 118210990497927)) (lf 132506789159081) (lf 3522857)) (node (node (lf 1044928033423917192) (lf 8412724187497681911832) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16174948553) (lf 9372063005305799114848) (lf 16174948553) (lf 16174948553)) (lf 9372026984762097385646) (lf 3342703))) (node (node (node (lf 11342520455) (lf 1008898684836642856) (lf 11342520455) (lf 11342520455)) (node (lf 8120639529) (lf 9150341752166807830558) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034719) (lf 103364428267546) (lf 53332690034719) (lf 53332690034719)) (lf 114852675792889672658419772)) (node (node (lf 101165338640520) (lf 1116998270033264704) (lf 101165338640520) (lf 101165338640520)) (node (lf 139100905971869) (lf 900825490133614636) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132901) (lf 122059750096976) (lf 130307766132901) (lf 130307766132901)) (lf 141304358904033)) (node (node (lf 95119098552483) (lf 7895909108658213191704) (lf 95119098552483) (lf 95119098552483)) (node (lf 1044949476249747592) (lf 1135017070146060352) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16846266603) (lf 3424567)) (node (node (lf 7315234829) (lf 1080956280014962716) (lf 7315234829) (lf 7315234829)) (node (lf 16376307922) (lf 120955406614536) (lf 16376307922) (lf 16376307922)) (lf 1153054011597586640) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 954870333587488792) (lf 1204357) (lf 1204357)) (node (lf 7449468943) (lf 8264952078723155656732) (lf 7449468943) (lf 7449468943)) (node (lf 8120885273) (lf 129751768203276) (lf 8120885273) (lf 8120885273)) (lf 16980582645)) (node (node (lf 1216014783430770703) (lf 131954482970668) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 137451705696443) (lf 6862999535715749363752) (lf 137451705696443) (lf 137451705696443)) (node (lf 140202699579551) (lf 1818718) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345131228)) (node (node (lf 33537051025421) (lf 131955624009812) (lf 33537051025421) (lf 33537051025421)) (node (lf 12953575583) (lf 9371954890327439704108) (lf 12953575583) (lf 12953575583)) (node (lf 131407143297191) (lf 8560289158177139441734) (lf 131407143297191) (lf 131407143297191)) (lf 3383707)) (node (node (lf 1368103) (lf 1080959578281459736) (lf 1368103) (lf 1368103)) (node (lf 5436465167) (lf 1144031966519083094) (lf 5436465167) (lf 5436465167)) (lf 1080994218402152620) (lf 3293521))) (node (node (node (lf 73733) (lf 954870333855924252) (lf 73733) (lf 73733)) (node (lf 167130062749736) (lf 9150449837458353291292) (lf 167130062749736) (lf 167130062749736)) (node (lf 14967070875) (lf 8560226075896518934540) (lf 14967070875) (lf 14967070875)) (lf 136905641238713)) (node (node (lf 10403111059) (lf 109964250480692) (lf 10403111059) (lf 10403111059)) (node (lf 35738221977629) (lf 1135017068535447592) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657838173) (lf 127558113624156) (lf 8657838173) (lf 8657838173)) (lf 140203773386943)) (node (node (lf 1302559) (lf 1117015865977405536) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 9371954891426951331886) (lf 140750441922744) (lf 140750441922744)) (lf 132506789404873) (lf 3195157)) (node (node (lf 2751766537) (lf 954873082366558232) (lf 2751766537) (lf 2751766537)) (node (lf 16040714383) (lf 1144052857240010876) (lf 16040714383) (lf 16040714383)) (lf 140203907735727) (lf 3457383))) (node (node (node (lf 13355786375) (lf 1008913529518686238) (lf 13355786375) (lf 13355786375)) (node (lf 1515671) (lf 9371954881531346681884) (lf 1515671) (lf 1515671)) (node (lf 139103053766813) (lf 140747018862606) (lf 139103053766813) (lf 139103053766813)) (lf 17114816731)) (node (node (lf 10268893319) (lf 131954483085370) (lf 10268893319) (lf 10268893319)) (node (lf 103916399665309) (lf 6862972516317008347180) (lf 103916399665309) (lf 103916399665309)) (node (lf 15772442787) (lf 140750105870396) (lf 15772442787) (lf 15772442787)) (lf 70926620958785)) (node (node (lf 11208532131) (lf 138554572365948) (lf 11208532131) (lf 11208532131)) (node (lf 7896134315035445444742) (lf 8265006138411358617658) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8855486620552901755048) (lf 3326251)) (node (node (lf 1342130966160048162) (lf 7895918118056491204636) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430150867) (lf 1117024664419237990) (lf 14430150867) (lf 14430150867)) (lf 132507192107217) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 131954482937896) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416622745) (lf 9150395795362336374814) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451415) (lf 8560181047596826542106) (lf 69825364451415) (lf 69825364451415)) (lf 141304224768237)) (node (node (lf 50031738724379) (lf 1144019867797536832) (lf 50031738724379) (lf 50031738724379)) (node (lf 9298023808194401697948) (lf 9298023798844391161900) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1062977070778040484) (lf 122060555403356) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141304224751841)) (node (node (lf 125905692565667) (lf 6641539518842936737816) (lf 125905692565667) (lf 125905692565667)) (node (lf 876635) (lf 1080987068756918336) (lf 876635) (lf 876635)) (lf 1941613) (lf 3277117)) (node (node (lf 4094009357) (lf 6862963500321660567580) (lf 4094009357) (lf 4094009357)) (node (lf 6376054855) (lf 8117459179931387346952) (lf 6376054855) (lf 6376054855)) (lf 2056437) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 702645114081869848) (lf 155653) (lf 155653)) (node (lf 130304812884133) (lf 9150359765465805717532) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976533143) (lf 9445723832432693313544) (lf 122609976533143) (lf 122609976533143)) (lf 1859795)) (node (node (lf 147336437276676) (lf 878300894926897196) (lf 147336437276676) (lf 147336437276676)) (node (lf 12416524441) (lf 1144024267119116318) (lf 12416524441) (lf 12416524441)) (node (lf 105785658228184424664121374) (lf 1540156) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139105067049149)) (node (node (lf 102815008792731) (lf 125357748936804) (lf 102815008792731) (lf 102815008792731)) (node (lf 4362592315) (lf 1035937877001551916) (lf 4362592315) (lf 4362592315)) (node (lf 61029942616135) (lf 127558247841886) (lf 61029942616135) (lf 61029942616135)) (lf 141303956119745)) (node (node (lf 125906229469349) (lf 8264898033328603856920) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695883) (lf 1117024661869101120) (lf 1695883) (lf 1695883)) (lf 1639378441399468076) (lf 3522881))) (node (node (node (lf 1335431) (lf 131951596429336) (lf 1335431) (lf 1335431)) (node (lf 130854635823270) (lf 900822190524940316) (lf 130854635823270) (lf 130854635823270)) (node (lf 1549291054145634328) (lf 7305757406889440149516) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 16980549845)) (node (node (lf 7600842271574514024582) (lf 878307492130979886) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 35738222026805) (lf 8265006128515753967656) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161129118) (lf 114362497499206) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 2089087)) (node (node (lf 6241624093) (lf 1026938375871692886) (lf 6241624093) (lf 6241624093)) (node (lf 12819226783) (lf 9372080991117006307372) (lf 12819226783) (lf 12819226783)) (node (lf 1071983720075411622) (lf 9445732879214366670928) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3178765)) (node (node (lf 11745435815) (lf 1080962876816392216) (lf 11745435815) (lf 11745435815)) (node (lf 6375989263) (lf 1035953272043389028) (lf 6375989263) (lf 6375989263)) (lf 69826438291503) (lf 3342685))) (node (node (node (lf 11074084997) (lf 1035935127148740636) (lf 11074084997) (lf 11074084997)) (node (lf 134702859460773) (lf 1135017067730141212) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057749) (lf 84671925010446) (lf 68725987057749) (lf 68725987057749)) (lf 136905574121656)) (node (node (lf 3557007385) (lf 1035935128759353396) (lf 3557007385) (lf 3557007385)) (node (lf 33538661785629) (lf 1080987067146305576) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345490641) (lf 108862657576996) (lf 141302345490641) (lf 141302345490641)) (lf 1148555359906676926)) (node (node (lf 122606218076303) (lf 1035953271707844708) (lf 122606218076303) (lf 122606218076303)) (node (lf 1728707) (lf 9150422829054728552500) (lf 1728707) (lf 1728707)) (lf 132506789388489) (lf 3440927)) (node (node (lf 92919941079177) (lf 1117002668952191000) (lf 92919941079177) (lf 92919941079177)) (node (lf 184724396580942) (lf 9150593984532266614870) (lf 184724396580942) (lf 184724396580942)) (lf 140203773452495) (lf 3260781))) (node (node (node (lf 13356032135) (lf 878297596123529256) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 1080990364875931676) (lf 1515577) (lf 1515577)) (node (lf 1135030266232520916) (lf 103364428267546) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2072701)) (node (node (lf 14429642887) (lf 963877535526600768) (lf 14429642887) (lf 14429642887)) (node (lf 106115557138589) (lf 8264952087519248678956) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134568226422340206628) (lf 120959567364166) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 141304359002361)) (node (node (lf 29140078370853) (lf 1144050654123114616) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912455614601) (lf 8265105217603160948794) (lf 114912455614601) (lf 114912455614601)) (lf 7449976939) (lf 3309873)) (node (node (lf 499757) (lf 6420223628153316507676) (lf 499757) (lf 499757)) (node (lf 14698569875) (lf 1114120) (lf 14698569875) (lf 14698569875)) (lf 132507057856721) (lf 3473785)))) (node (node (node (node (lf 286727) (lf 878296495538143256) (lf 286727) (lf 286727)) (node (lf 129754989961380) (lf 8264925057125391384604) (lf 129754989961380) (lf 129754989961380)) (node (lf 122060220711062) (lf 103363488743436) (lf 122060220711062) (lf 122060220711062)) (lf 8121131109)) (node (node (lf 10537246853) (lf 109962706640940) (lf 10537246853) (lf 10537246853)) (node (lf 1531963) (lf 9150620975343705309214) (lf 1531963) (lf 1531963)) (node (lf 140202833862871) (lf 122058407919676) (lf 140202833862871) (lf 140202833862871)) (lf 141304224653533)) (node (node (lf 8043618172539944263818) (lf 136352865214584) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4228341791) (lf 8265096202707324796972) (lf 4228341791) (lf 4228341791)) (node (lf 13208337187768711561254) (lf 130857453863016) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 9482770506747171569856)) (node (node (lf 125906229436549) (lf 7822194189957278826520) (lf 125906229436549) (lf 125906229436549)) (node (lf 1794187) (lf 9372062987713613070400) (lf 1794187) (lf 1794187)) (lf 130307900350637) (lf 3260743))) (node (node (node (lf 1597579) (lf 1144021517937393688) (lf 1597579) (lf 1597579)) (node (lf 3154485289) (lf 9150422815860589019164) (lf 3154485289) (lf 3154485289)) (node (lf 6376087579) (lf 127552744914956) (lf 6376087579) (lf 6376087579)) (lf 16443416757)) (node (node (lf 14026907785) (lf 1035935128356700206) (lf 14026907785) (lf 14026907785)) (node (lf 33539064504365) (lf 9371810772940340330536) (lf 33539064504365) (lf 33539064504365)) (node (lf 6510338141) (lf 120960238452816) (lf 6510338141) (lf 6510338141)) (lf 141304358985967)) (node (node (lf 121508719730843) (lf 1144031966183538774) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362592317) (lf 131954818531374) (lf 4362592317) (lf 4362592317)) (node (lf 66527500754985) (lf 9445777921807710224476) (lf 66527500754985) (lf 66527500754985)) (lf 3293453)) (node (node (lf 11745419399) (lf 8486340027006813945880) (lf 11745419399) (lf 11745419399)) (node (lf 16040730831) (lf 131956832010342) (lf 16040730831) (lf 16040730831)) (lf 13503584176538181550126) (lf 3375461))) (node (node (node (lf 1006706695) (lf 1135014318951071772) (lf 1006706695) (lf 1006706695)) (node (lf 134152768102564) (lf 8265105201110486532124) (lf 134152768102564) (lf 134152768102564)) (node (lf 12839366271999406669852) (lf 140747018862606) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8389615675)) (node (node (lf 10182981046451145162756) (lf 1144021519816441908) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 95509714830349899919687724) (lf 1080989266169593896) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1153045214564942032) (lf 129753378816036) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023841345)) (node (node (lf 999886538786652302) (lf 1144039662764933220) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12027664488512300269574) (lf 9298023803242437673012) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 128108474212521) (lf 3326245)) (node (node (lf 128104447385737) (lf 9150539907251877609496) (lf 128104447385737) (lf 128104447385737)) (node (lf 16174948559) (lf 1135039062526099552) (lf 16174948559) (lf 16174948559)) (lf 9372026984762366017710) (lf 3211631))) (node (node (node (lf 1188972292462395396) (lf 109964250382376) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 4362543145) (lf 9372062967922403770396) (lf 4362543145) (lf 4362543145)) (node (lf 1135030266232471708) (lf 127553684439066) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 70926889361469)) (node (node (lf 10268885128) (lf 1035935129564659776) (lf 10268885128) (lf 10268885128)) (node (lf 139101174472861) (lf 8264979109117012951084) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108474425509) (lf 130855172161606) (lf 128108474425509) (lf 128108474425509)) (lf 141304358969585)) (node (node (lf 88253503491431971867082756) (lf 5829873772398985314328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114362699792520) (lf 1008916280579457088) (lf 114362699792520) (lf 114362699792520)) (lf 909419) (lf 3424565)) (node (node (lf 3020201997) (lf 8264898035527627112476) (lf 3020201997) (lf 3020201997)) (node (lf 134155184283858) (lf 103363220307976) (lf 134155184283858) (lf 134155184283858)) (lf 1085498367919587536) (lf 3375485)))) (node (node (node (node (lf 9518817198302440767492) (lf 878304192119652376) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1433647) (lf 6862999529118679597084) (lf 1433647) (lf 1433647)) (node (lf 5839167513) (lf 120955675049996) (lf 5839167513) (lf 5839167513)) (lf 8389566517)) (node (node (lf 1171471) (lf 1008913530458210348) (lf 1171471) (lf 1171471)) (node (lf 138001528627387) (lf 1080958479843557416) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202699612375) (lf 1622086) (lf 140202699612375) (lf 140202699612375)) (lf 139104664527037)) (node (node (lf 1946378253) (lf 1008922877850550356) (lf 1946378253) (lf 1946378253)) (node (lf 8523341855) (lf 1080987067414741036) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777063) (lf 9445669823322025230406) (lf 131407277777063) (lf 131407277777063)) (lf 3227907)) (node (node (lf 8412526037914533249156) (lf 9371720692151699734552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436465223) (lf 1144030867007455316) (lf 5436465223) (lf 5436465223)) (lf 139104396091565) (lf 3178833))) (node (node (node (lf 7158066364012550996100) (lf 878300893853155356) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1369129474180087848) (lf 7896071240443822080028) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 14832853147) (lf 8560181039900245147660) (lf 14832853147) (lf 14832853147)) (lf 13872528070710125199416)) (node (node (lf 13959807112) (lf 1144021519413788718) (lf 13959807112) (lf 13959807112)) (node (lf 68723570860077) (lf 1035937876733116456) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657838175) (lf 130855843250256) (lf 8657838175) (lf 8657838175)) (lf 141304358756543)) (node (node (lf 120958896808090) (lf 131956428505155) (lf 120958896808090) (lf 120958896808090)) (node (lf 106115624304824) (lf 1080987067548958766) (lf 106115624304824) (lf 106115624304824)) (lf 128108608659657) (lf 3244303)) (node (node (lf 1384489) (lf 900825488791437336) (lf 1384489) (lf 1384489)) (node (lf 13893165199) (lf 138554572865660) (lf 13893165199) (lf 13893165199)) (lf 140203907735783) (lf 3359079))) (node (node (node (lf 4764852231) (lf 109964250300446) (lf 4764852231) (lf 4764852231)) (node (lf 1396149973103722518) (lf 1080987066340999196) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 139103322218715) (lf 122055320911886) (lf 139103322218715) (lf 139103322218715)) (lf 16980599003)) (node (node (lf 5838725143) (lf 1008908580441292858) (lf 5838725143) (lf 5838725143)) (node (lf 106115557187741) (lf 9298275998224501112872) (lf 106115557187741) (lf 106115557187741)) (node (lf 15504023779) (lf 127555966140476) (lf 15504023779) (lf 15504023779)) (lf 70926889590881)) (node (node (lf 1335331) (lf 1144040762276560998) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1135017069340753972) (lf 127008023109831) (lf 127008023109831)) (lf 136904835670185) (lf 3162411)) (node (node (lf 1044936279962468488) (lf 8486511163792654336024) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16175079633) (lf 9372081019704308629600) (lf 16175079633) (lf 16175079633)) (lf 9372022478413690945710) (lf 3482023))) (node (node (node (lf 11342651529) (lf 1008913530189774888) (lf 11342651529) (lf 11342651529)) (node (lf 8120639513) (lf 8264916051025648255006) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701911) (lf 114359544709146) (lf 69825498701911) (lf 69825498701911)) (lf 114852675792889672658288700)) (node (node (lf 12349284488) (lf 1116999922857476160) (lf 12349284488) (lf 12349284488)) (node (lf 139100905906333) (lf 8265006130714777223212) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705812644005) (lf 127557308317776) (lf 134705812644005) (lf 134705812644005)) (lf 141304358904001)) (node (node (lf 99517145063587) (lf 8264843990133075312664) (lf 99517145063587) (lf 99517145063587)) (node (lf 127557309112456) (lf 1144024269400817728) (lf 127557309112456) (lf 127557309112456)) (lf 16040943843) (lf 3473719)) (node (node (lf 4094009381) (lf 9150341751067296202780) (lf 4094009381) (lf 4094009381)) (node (lf 134155184283858) (lf 122054918258696) (lf 134155184283858) (lf 134155184283858)) (lf 958563) (lf 3359103)))) (node (node (node (node (lf 1335429) (lf 963877532842246168) (lf 1335429) (lf 1335429)) (node (lf 7449468943) (lf 1080962877084827676) (lf 7449468943) (lf 7449468943)) (node (lf 8120967253) (lf 130851279847436) (lf 8120967253) (lf 8120967253)) (lf 16712114405)) (node (node (lf 10671480967) (lf 1116999921515298860) (lf 10671480967) (lf 10671480967)) (node (lf 1126004373065261210) (lf 8264952085320225423400) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 140202699514015) (lf 1900648) (lf 140202699514015) (lf 140202699514015)) (lf 9445872513900345131196)) (node (node (lf 51129237069837) (lf 1117009268907638868) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114341567) (lf 1117024660526923820) (lf 17114341567) (lf 17114341567)) (node (lf 1071984270166999238) (lf 9445732873716808532038) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3178761)) (node (node (lf 3154452519) (lf 6862999526919656341528) (lf 3154452519) (lf 3154452519)) (node (lf 6375989319) (lf 131956429357152) (lf 6375989319) (lf 6375989319)) (lf 1135039063399415980) (lf 3342673))) (node (node (node (lf 2483101701) (lf 963856091493089308) (lf 2483101701) (lf 2483101701)) (node (lf 1482805) (lf 9298023790048298139676) (lf 1482805) (lf 1482805)) (node (lf 14698569883) (lf 9445669791436188024844) (lf 14698569883) (lf 14698569883)) (lf 141303956185273)) (node (node (lf 14161207443) (lf 954870335466537012) (lf 14161207443) (lf 14161207443)) (node (lf 68723839311925) (lf 1144024267790204968) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010313297) (lf 130856782774366) (lf 70925010313297) (lf 70925010313297)) (lf 1153061709118554334)) (node (node (lf 52228882915343) (lf 1135030260728823904) (lf 52228882915343) (lf 52228882915343)) (node (lf 140750441906360) (lf 7084387492795500675124) (lf 140750441906360) (lf 140750441906360)) (lf 132506789404841) (lf 3227925)) (node (node (lf 7046766629) (lf 963880281621315608) (lf 7046766629) (lf 7046766629)) (node (lf 1712209) (lf 8265105231896812109908) (lf 1712209) (lf 1712209)) (lf 132507191861423) (lf 3539303))) (node (node (node (lf 10134610055) (lf 1026927928028200990) (lf 10134610055) (lf 10134610055)) (node (lf 1564839) (lf 8486529180390187106332) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 8560181040999756775438) (lf 139103322218709) (lf 139103322218709)) (lf 17114816699)) (node (node (lf 14429659287) (lf 1116999922454822970) (lf 14429659287) (lf 14429659287)) (node (lf 139100906021045) (lf 8264925065921484406828) (lf 139100906021045) (lf 139100906021045)) (node (lf 8634112179769926238370) (lf 8560181066288524214332) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 14167680482238421467232)) (node (node (lf 15235063971) (lf 138554572824700) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 9298023806540972556346) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9150634525732254580904) (lf 3178801)) (node (node (lf 1342130966965370924) (lf 8264852999531353325596) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698586323) (lf 1135043461646352504) (lf 14698586323) (lf 14698586323)) (lf 141303419363561) (lf 3375481))) (node (node (node (lf 7379454317793297612932) (lf 1116999921246863400) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16711622837) (lf 900822190659158046) (lf 16711622837) (lf 16711622837)) (node (lf 69825364451359) (lf 9445624763136495632410) (lf 69825364451359) (lf 69825364451359)) (lf 141304224768221)) (node (node (lf 10404368998033204142098) (lf 1144021520621748288) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 9298023808194401632412) (lf 9371810775139363586092) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099005867797004452) (lf 127558113624156) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 141304224751809)) (node (node (lf 125906229436579) (lf 7895918115857467949080) (lf 125906229436579) (lf 125906229436579)) (node (lf 1486246157188972610) (lf 9150593972437638709312) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 68726792478821) (lf 3350935)) (node (node (lf 7315365933) (lf 7084324429206577840156) (lf 7315365933) (lf 7315365933)) (node (lf 52232641470535) (lf 8560181037701221892104) (lf 52232641470535) (lf 52232641470535)) (lf 2007267) (lf 3473791))))) (node (node (node (node (node (lf 286725) (lf 702645109250031640) (lf 286725) (lf 286725)) (node (lf 130303739076749) (lf 9297933718055750565916) (lf 130303739076749) (lf 130303739076749)) (node (lf 122060220809414) (lf 84671790792716) (lf 122060220809414) (lf 122060220809414)) (lf 137455329886418)) (node (node (lf 147337511018500) (lf 878304193461829676) (lf 147337511018500) (lf 147337511018500)) (node (lf 16711622825) (lf 8412724190796216795166) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424395685918) (lf 108864268189756) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304224719085)) (node (node (lf 120409073901723) (lf 126457260564582) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592303) (lf 131954818514988) (lf 4362592303) (lf 4362592303)) (node (lf 61029808365639) (lf 130856782774366) (lf 61029808365639) (lf 61029808365639)) (lf 141303419248833)) (node (node (lf 125905424130181) (lf 6420241640352802766872) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794243) (lf 1135039060378615872) (lf 1794243) (lf 1794243)) (lf 139104396091627) (lf 3547567))) (node (node (node (lf 1597575) (lf 131954482806808) (lf 1597575) (lf 1597575)) (node (lf 130853629116558) (lf 8264979100320919928860) (lf 130853629116558) (lf 130853629116558)) (node (lf 1794139) (lf 108861046964236) (lf 1794139) (lf 1794139)) (lf 16980549813)) (node (node (lf 9597722761) (lf 109964250431534) (lf 9597722761) (lf 9597722761)) (node (lf 35738222026797) (lf 1080969474959999016) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918370892693662) (lf 127556637229126) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70927023726687)) (node (node (lf 51131384569869) (lf 1035945575126450262) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325167) (lf 6862999539014284247086) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 9445777915210640457808) (lf 1908841) (lf 1908841)) (lf 3195149)) (node (node (lf 15503532199) (lf 900822190256504856) (lf 15503532199) (lf 15503532199)) (node (lf 7449731087) (lf 131956697792612) (lf 7449731087) (lf 7449731087)) (lf 13503584176538450182222) (lf 3162463))) (node (node (node (lf 11074117765) (lf 131954482839580) (lf 11074117765) (lf 11074117765)) (node (lf 103366442524836) (lf 1144024266984898588) (lf 103366442524836) (lf 103366442524836)) (node (lf 53332555767837) (lf 103363622961166) (lf 53332555767837) (lf 53332555767837)) (lf 140754200363192)) (node (node (lf 5704491033) (lf 131954483036212) (lf 5704491033) (lf 5704491033)) (node (lf 68723570810925) (lf 9150593959243499175976) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345474257) (lf 114360215797796) (lf 141302345474257) (lf 141302345474257)) (lf 2105473)) (node (node (lf 122606218043535) (lf 131956697751652) (lf 122606218043535) (lf 122606218043535)) (node (lf 1859779) (lf 9297996781644673400884) (lf 1859779) (lf 1859779)) (lf 132506789388457) (lf 3195173)) (node (node (lf 128104447402149) (lf 1144024266716463128) (lf 128104447402149) (lf 128104447402149)) (node (lf 184724396580942) (lf 9150612004428334268512) (lf 184724396580942) (lf 184724396580942)) (lf 140203773452463) (lf 3309933))) (node (node (node (lf 1122313) (lf 878300894658461736) (lf 1122313) (lf 1122313)) (node (lf 4362543157) (lf 9150620974244193681436) (lf 4362543157) (lf 4362543157)) (node (lf 1008927827197329564) (lf 1261594) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 70926889607277)) (node (node (lf 7895918115861830975622) (lf 1008911878976176192) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 139101174472885) (lf 9150395803058917769260) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604255219359170596) (lf 122059079008326) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 141304359002353)) (node (node (lf 55528357437477) (lf 1144050657881211000) (lf 55528357437477) (lf 55528357437477)) (node (lf 128106595147913) (lf 9298167921729048674362) (lf 128106595147913) (lf 128106595147913)) (lf 7315742819) (lf 3326257)) (node (node (lf 368653) (lf 6862945485923151052828) (lf 368653) (lf 368653)) (node (lf 8043744303020015894674) (lf 114358336749576) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141303419347153) (lf 3539321)))) (node (node (node (node (lf 548871) (lf 878297595049787416) (lf 548871) (lf 548871)) (node (lf 129753983254668) (lf 1080959578549895196) (lf 129753983254668) (lf 129753983254668)) (node (lf 999917328870719638) (lf 1146892) (lf 999917328870719638) (lf 999917328870719638)) (lf 8121131061)) (node (node (lf 11610988677) (lf 109964250415148) (lf 11610988677) (lf 11610988677)) (node (lf 4094124059) (lf 6641602578033813061672) (lf 4094124059) (lf 4094124059)) (node (lf 123710025162911) (lf 127555966140476) (lf 123710025162911) (lf 123710025162911)) (lf 141304224653501)) (node (node (lf 8043618171440365453450) (lf 138551888470140) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8523341883) (lf 9150539918246993887276) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777123) (lf 140753058660456) (lf 131407277777123) (lf 131407277777123)) (lf 9482770506746634698944)) (node (node (lf 6641602578041397330052) (lf 8264916047727113371672) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925259) (lf 9372081002112122585152) (lf 1925259) (lf 1925259)) (lf 139104127639725) (lf 3342663))) (node (node (node (lf 1335443) (lf 878294296783290396) (lf 1335443) (lf 1335443)) (node (lf 4362461229) (lf 9297996768450533867548) (lf 4362461229) (lf 4362461229)) (node (lf 14967087323) (lf 130851279847436) (lf 14967087323) (lf 14967087323)) (lf 9298276040562678857908)) (node (node (lf 9530605704) (lf 131954482987054) (lf 9530605704) (lf 9530605704)) (node (lf 33539064504349) (lf 954873083440300072) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051153) (lf 122059750096976) (lf 53332690051153) (lf 53332690051153)) (lf 141304358985951)) (node (node (lf 121508719730829) (lf 1026943873429831776) (lf 121508719730829) (lf 121508719730829)) (node (lf 4362575929) (lf 1117002670428586030) (lf 4362575929) (lf 4362575929)) (lf 66527500738601) (lf 3326221)) (node (node (lf 15503581351) (lf 1080966175351324696) (lf 15503581351) (lf 15503581351)) (node (lf 14027448463) (lf 1117019164847833190) (lf 14027448463) (lf 14027448463)) (lf 132507192090855) (lf 3391845))) (node (node (node (lf 4764803079) (lf 1144021518205829148) (lf 4764803079) (lf 4764803079)) (node (lf 134153036538020) (lf 9371909845535072895004) (lf 134153036538020) (lf 134153036538020)) (node (lf 12839492374438441861148) (lf 103363622961166) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8523833403)) (node (node (lf 10182981059645553131524) (lf 878307492936286266) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 95509714830349899919622172) (lf 1080990365681238056) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 140752589668560) (lf 130852890460196) (lf 140752589668560) (lf 140752589668560)) (lf 70927023808609)) (node (node (lf 999903581552459926) (lf 131956831969382) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12027736546106338197510) (lf 9371810779537410097204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 136905372803273) (lf 3375401)) (node (node (lf 828755251310133384) (lf 8265105198911463276568) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 132506252353737) (lf 1144046261780856928) (lf 132506252353737) (lf 132506252353737)) (lf 8855513644349823500462) (lf 3285391))) (node (node (node (lf 9740061028098481635332) (lf 954870334661230632) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4362543129) (lf 9372080982320913285148) (lf 4362543129) (lf 4362543129)) (node (lf 1826911) (lf 140747824168986) (lf 1826911) (lf 1826911)) (lf 68726792364093)) (node (node (lf 12349284502) (lf 131954281373760) (lf 12349284502) (lf 12349284502)) (node (lf 103915996946589) (lf 9150422824656682041388) (lf 103915996946589) (lf 103915996946589)) (node (lf 130307497681061) (lf 140750776959046) (lf 130307497681061) (lf 130307497681061)) (lf 141304358969569)) (node (node (lf 88255274378863047984037892) (lf 6862891440528599253016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1044949476249747592) (lf 131954818678848) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 16040960235) (lf 3473717)) (node (node (lf 7315234853) (lf 8412471988117571960860) (lf 7315234853) (lf 7315234853)) (node (lf 14765695186) (lf 7305757404690416893960) (lf 14765695186) (lf 14765695186)) (lf 1153054011731837136) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 878307490654584856) (lf 1106053) (lf 1106053)) (node (lf 385039) (lf 7084360458003596869660) (lf 385039) (lf 385039)) (node (lf 8120967255) (lf 122055186694156) (lf 8120967255) (lf 8120967255)) (lf 7852564533)) (node (node (lf 1216014782356905990) (lf 1026927928967725100) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 138001394393243) (lf 9150359772062875484200) (lf 138001394393243) (lf 138001394393243)) (node (lf 122610245099679) (lf 1704016) (lf 122610245099679) (lf 122610245099679)) (lf 139104664395965)) (node (node (lf 4093878299) (lf 1026937276360065108) (lf 4093878299) (lf 4093878299)) (node (lf 12953575611) (lf 9150593961442522431532) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 8560280150977884684358) (lf 128108608413863) (lf 128108608413863)) (lf 3318163)) (node (node (lf 8412526040113556504708) (lf 6862972505321892069400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 6376005711) (lf 1008923977697722454) (lf 6376005711) (lf 6376005711)) (lf 139104127590573) (lf 3211601))) (node (node (node (lf 1089541) (lf 878304192388087836) (lf 1089541) (lf 1089541)) (node (lf 167128854790184) (lf 8265006121918684200988) (lf 167128854790184) (lf 167128854790184)) (node (lf 14967070931) (lf 8117504218126684389388) (lf 14967070931) (lf 14967070931)) (lf 141303956283625)) (node (node (lf 13959790728) (lf 878304193998700596) (lf 13959790728) (lf 13959790728)) (node (lf 68723570860061) (lf 131954818482216) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329681) (lf 140751448047696) (lf 70925010329681) (lf 70925010329681)) (lf 140204578824415)) (node (node (lf 990895282651873420) (lf 131956429316192) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1153027620231151800) (lf 9150593962542034059310) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 128108608659625) (lf 3293455)) (node (node (lf 2751782921) (lf 7822284261949826400280) (lf 2751782921) (lf 2751782921)) (node (lf 16040845519) (lf 139654084493438) (lf 16040845519) (lf 16040845519)) (lf 132507192058031) (lf 3408231))) (node (node (node (lf 4764917767) (lf 954870333990141982) (lf 4764917767) (lf 4764917767)) (node (lf 1564857) (lf 9150593952646429409308) (lf 1564857) (lf 1564857)) (node (lf 123709890977949) (lf 127552879132686) (lf 123709890977949) (lf 123709890977949)) (lf 16980598971)) (node (node (lf 10268893331) (lf 1008913531397734458) (lf 10268893331) (lf 10268893331)) (node (lf 139101174472891) (lf 9372062974519473537064) (lf 139101174472891) (lf 139101174472891)) (node (lf 15772475619) (lf 129754989428796) (lf 15772475619) (lf 15772475619)) (lf 70926889590849)) (node (node (lf 303139) (lf 136355549110392) (lf 303139) (lf 303139)) (node (lf 127008023044231) (lf 1144024268595511348) (lf 127008023044231) (lf 127008023044231)) (lf 9150666052579048063176) (lf 3195179)) (node (node (lf 1044936279962452104) (lf 9150593950447406153752) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1080987069898670280) (lf 1080990369707769956) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 132507192107241) (lf 3359091))) (node (node (node (lf 13490135177) (lf 1026927928699289640) (lf 13490135177) (lf 13490135177)) (node (lf 12953526453) (lf 6862999530218191224862) (lf 12953526453) (lf 12953526453)) (node (lf 53332690001951) (lf 120956614574106) (lf 53332690001951) (lf 53332690001951)) (lf 114852565098911132447113276)) (node (node (lf 1269787) (lf 1135012668542779456) (lf 1269787) (lf 1269787)) (node (lf 7084401006900703232156) (lf 1080969475228434476) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 134706081079461) (lf 130855843250256) (lf 134706081079461) (lf 134706081079461)) (lf 141304358772929)) (node (node (lf 125905424130211) (lf 9150287705672744402968) (lf 125905424130211) (lf 125905424130211)) (node (lf 745551) (lf 8412724209487914467392) (lf 745551) (lf 745551)) (lf 16846282987) (lf 3522871)) (node (node (lf 3020201997) (lf 9297915703657241051164) (lf 3020201997) (lf 3020201997)) (node (lf 16376365269) (lf 127552476479496) (lf 16376365269) (lf 16376365269)) (lf 1007715) (lf 3383707)))) (node (node (node (node (lf 1597573) (lf 1008913529116033048) (lf 1597573) (lf 1597573)) (node (lf 131403384938639) (lf 9150395794262824747036) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510256153) (lf 140746884644876) (lf 6510256153) (lf 6510256153)) (lf 16712114389)) (node (node (lf 11745222791) (lf 1135014320024813612) (lf 11745222791) (lf 11745222791)) (node (lf 137451571470490) (lf 1080962877890134056) (lf 137451571470490) (lf 137451571470490)) (node (lf 9371954918371161194702) (lf 1933420) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445872513900345000124)) (node (node (lf 51131384569883) (lf 1135023667417153620) (lf 51131384569883) (lf 51131384569883)) (node (lf 12819325103) (lf 1144046258291195948) (lf 12819325103) (lf 12819325103)) (node (lf 1071984270166999206) (lf 9445777909713082318918) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3211529)) (node (node (lf 6912548903) (lf 7084360455804573614104) (lf 6912548903) (lf 6912548903)) (node (lf 7449731143) (lf 1117015866312949856) (lf 7449731143) (lf 7449731143)) (lf 1135037413930598572) (lf 3211609))) (node (node (node (lf 106501) (lf 963877533110681628) (lf 106501) (lf 106501)) (node (lf 11363716799950966136868) (lf 1026930676673052700) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16846119067) (lf 8191345237617185357836) (lf 16846119067) (lf 16846119067)) (lf 140754200461544)) (node (node (lf 14161240211) (lf 963877534721294388) (lf 14161240211) (lf 14161240211)) (node (lf 35738221912093) (lf 1080980470076440616) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838161) (lf 140752387571806) (lf 8657838161) (lf 8657838161)) (lf 1153061709118554302)) (node (node (lf 10551960982613777399830) (lf 1135030264486920288) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1597507) (lf 900822192135553076) (lf 1597507) (lf 1597507)) (lf 136904835915977) (lf 3326229)) (node (node (lf 57727112224777) (lf 1008916277895102488) (lf 57727112224777) (lf 57727112224777)) (node (lf 184724396580942) (lf 9150548947436481200212) (lf 184724396580942) (lf 184724396580942)) (lf 140203773485287) (lf 3309929))) (node (node (node (lf 11208351879) (lf 1116999920575774750) (lf 11208351879) (lf 11208351879)) (node (lf 1564823) (lf 1080989265364287516) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 9445624756539425865742) (lf 123709890928797) (lf 123709890928797)) (lf 16846250171)) (node (node (lf 10671546515) (lf 1144021520219095098) (lf 10671546515) (lf 10671546515)) (node (lf 103916399599773) (lf 1080959579623637036) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876069) (lf 8560280145480326545468) (lf 1876069) (lf 1876069)) (lf 14167680482238421467200)) (node (node (lf 15235080355) (lf 139654084452478) (lf 15235080355) (lf 15235080355)) (node (lf 8486466154191170060422) (lf 9371810782835944980538) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 9150666052579047833768) (lf 3211569)) (node (node (lf 1342130966965354530) (lf 9150296715071022415900) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14295916691) (lf 1144050660901109880) (lf 14295916691) (lf 14295916691)) (lf 132507192074449) (lf 3408249))) (node (node (node (lf 1155211) (lf 1135014319756378152) (lf 1155211) (lf 1155211)) (node (lf 12953526441) (lf 963880282023968798) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 1343524) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768189)) (node (node (lf 10404369013426366930962) (lf 116561655914580) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 9298010295745849426076) (lf 954873083708735532) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008066820260004) (lf 129757136912476) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 141304224686273)) (node (node (lf 99517413531813) (lf 8412426949922274918424) (lf 99517413531813) (lf 99517413531813)) (node (lf 1695939) (lf 9298167925027583557696) (lf 1695939) (lf 1695939)) (lf 68726792429613) (lf 3375425)) (node (node (lf 7315234829) (lf 900814493943431196) (lf 7315234829) (lf 7315234829)) (node (lf 52232641372183) (lf 8117504215927661133832) (lf 52232641372183) (lf 52232641372183)) (lf 2007251) (lf 3539327))))) (node (node (node (node (node (lf 548869) (lf 878287699444989976) (lf 548869) (lf 548869)) (node (lf 130304812884109) (lf 6862972507520915324956) (lf 130304812884109) (lf 130304812884109)) (node (lf 122060220809366) (lf 84671790792716) (lf 122060220809366) (lf 122060220809366)) (lf 2007157)) (node (node (lf 147337511141389) (lf 864785695783780396) (lf 147337511141389) (lf 147337511141389)) (node (lf 16711622809) (lf 8486511167091189219358) (lf 16711622809) (lf 16711622809)) (node (lf 123710025195735) (lf 114361826410556) (lf 123710025195735) (lf 123710025195735)) (lf 141304224719069)) (node (node (lf 6862900449933387776138) (lf 16107765899) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4362592287) (lf 1117002670294368300) (lf 4362592287) (lf 4362592287)) (node (lf 61029808136231) (lf 140752387571806) (lf 61029808136231) (lf 61029808136231)) (lf 9482770506747171700960)) (node (node (lf 99517413499013) (lf 7084324427007554584600) (lf 99517413499013) (lf 99517413499013)) (node (lf 1925315) (lf 1144046259633373248) (lf 1925315) (lf 1925315)) (lf 132507057873069) (lf 3162439))) (node (node (node (lf 1204363) (lf 1116999920173121560) (lf 1204363) (lf 1204363)) (node (lf 130854635823246) (lf 8486340029205837201436) (lf 130854635823246) (lf 130854635823246)) (node (lf 6376104027) (lf 114358605185036) (lf 6376104027) (lf 6376104027)) (lf 16443547861)) (node (node (lf 14026924173) (lf 963877534318641198) (lf 14026924173) (lf 14026924173)) (node (lf 35738222026781) (lf 9150449844055423057960) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371950412022486253726) (lf 130855172161606) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 14093889002893577404478)) (node (node (lf 103914386186381) (lf 131955758227542) (lf 103914386186381) (lf 103914386186381)) (node (lf 17114325151) (lf 8265006131814288850990) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 8560289170271767347292) (lf 66527500755045) (lf 66527500755045)) (lf 3244301)) (node (node (lf 11745419427) (lf 7896044216647034552344) (lf 11745419427) (lf 11745419427)) (node (lf 14027448519) (lf 1117018065336205412) (lf 14027448519) (lf 14027448519)) (lf 13503516619794991923246) (lf 3277151))) (node (node (node (lf 90169349832837) (lf 1116978478823964700) (lf 90169349832837) (lf 90169349832837)) (node (lf 1098981675520925860) (lf 8265096193911231774748) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 68725987057693) (lf 1163278) (lf 68725987057693) (lf 68725987057693)) (lf 2056315)) (node (node (lf 5704687641) (lf 1116999922052169780) (lf 5704687641) (lf 5704687641)) (node (lf 68723570810909) (lf 9298167911833444024360) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564942032) (lf 120957285662756) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023841401)) (node (node (lf 122608365592719) (lf 1117018065000661092) (lf 122608365592719) (lf 122608365592719)) (node (lf 1630279) (lf 7822284277342989189172) (lf 1630279) (lf 1630279)) (lf 136904835899593) (lf 3227941)) (node (node (lf 101716168319113) (lf 7896161310237346398232) (lf 101716168319113) (lf 101716168319113)) (node (lf 22549364817) (lf 9150621011627589025888) (lf 22549364817) (lf 22549364817)) (lf 140203773255855) (lf 3342701))) (node (node (node (lf 9740061028098481635332) (lf 878304193193394216) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 3825639465) (lf 1117024659453181980) (lf 3825639465) (lf 3825639465)) (node (lf 1135030266232520860) (lf 114359544709146) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889492573)) (node (node (lf 204809) (lf 1008913531800387648) (lf 204809) (lf 204809)) (node (lf 106115557073053) (lf 9297969755648862617644) (lf 106115557073053) (lf 106115557073053)) (node (lf 13134604257418583777316) (lf 127556637229126) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 141304359002337)) (node (node (lf 55528894308389) (lf 1144052853146370172) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035209) (lf 954873085050912832) (lf 128107132035209) (lf 128107132035209)) (lf 8255283307) (lf 3375413)) (node (node (lf 892973) (lf 7084306414808068325404) (lf 892973) (lf 892973)) (node (lf 1744981) (lf 120955406614536) (lf 1744981) (lf 1744981)) (lf 141303419314385) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 878300893584719896) (lf 286739) (lf 286739)) (node (lf 129754989961356) (lf 9150368772665060474908) (lf 129754989961356) (lf 129754989961356)) (node (lf 6510272597) (lf 108861046964236) (lf 6510272597) (lf 6510272597)) (lf 8389566565)) (node (node (lf 11611119757) (lf 954870334929666092) (lf 11611119757) (lf 11611119757)) (node (lf 11585104751533025091610) (lf 7822194198753371848744) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 140202833862863) (lf 129754989428796) (lf 140202833862863) (lf 140202833862863)) (lf 141304224522429)) (node (node (lf 8043618172539877081226) (lf 139651400097918) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228243487) (lf 8412724198492798189612) (lf 4228243487) (lf 4228243487)) (node (lf 128108608643271) (lf 8117504250012521594950) (lf 128108608643271) (lf 128108608643271)) (lf 9482770504547611443392)) (node (node (lf 8412526040113757855906) (lf 1080958478769815576) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1053962173398139018) (lf 1008922878186094676) (lf 1053962173398139018) (lf 1053962173398139018)) (lf 139104396091621) (lf 3162443))) (node (node (node (lf 1597587) (lf 878296495806578716) (lf 1597587) (lf 1597587)) (node (lf 4362461225) (lf 900825489059872796) (lf 4362461225) (lf 4362461225)) (node (lf 14832853203) (lf 140746884644876) (lf 14832853203) (lf 14832853203)) (lf 2039929)) (node (node (lf 114358739894408) (lf 1116999921649516590) (lf 114358739894408) (lf 114358739894408)) (node (lf 68723570860085) (lf 1008916278968844328) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329693) (lf 127557308317776) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887647)) (node (node (lf 103364630364300) (lf 1035951072684589152) (lf 103364630364300) (lf 103364630364300)) (node (lf 8657575997) (lf 1144024268192858158) (lf 8657575997) (lf 8657575997)) (lf 1621353597059760168) (lf 3162383)) (node (node (lf 15503515783) (lf 9150422813661565763608) (lf 15503515783) (lf 15503515783)) (node (lf 14966972615) (lf 1144040762612105318) (lf 14966972615) (lf 14966972615)) (lf 140203907735787) (lf 3457381))) (node (node (node (lf 1543626759) (lf 878300893987373086) (lf 1543626759) (lf 1543626759)) (node (lf 466983) (lf 8412724189696705167388) (lf 466983) (lf 466983)) (node (lf 12839492372788973043740) (lf 114358739402766) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 17114833147)) (node (node (lf 1237015) (lf 954870335869190202) (lf 1237015) (lf 1237015)) (node (lf 106115557187765) (lf 1117024660258488360) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589652176) (lf 108864268189756) (lf 140752589652176) (lf 140752589652176)) (lf 70927023808577)) (node (node (lf 999903581552459918) (lf 1117019164512288870) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127008023060679) (lf 954873084245606452) (lf 127008023060679) (lf 127008023060679)) (lf 136905372803241) (lf 3457321)) (node (node (lf 1044936279962468516) (lf 9150548914451132366872) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15101206729) (lf 9298276029010826690656) (lf 15101206729) (lf 15101206729)) (lf 9372026984762365821102) (lf 3309935))) (node (node (node (lf 1188972293469052932) (lf 963877533915988008) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 8120705081) (lf 8264898036627138740254) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701915) (lf 90170288537626) (lf 69825498701915) (lf 69825498701915)) (lf 114852675792889672658419804)) (node (node (lf 101165338640520) (lf 131954483134528) (lf 101165338640520) (lf 101165338640520)) (node (lf 139100905971885) (lf 9297996777246626889772) (lf 139100905971885) (lf 139100905971885)) (node (lf 134706081112293) (lf 120960238452816) (lf 134706081112293) (lf 134706081112293)) (lf 141304358969537)) (node (node (lf 88255274414891845003001860) (lf 7084252369413516525592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127556839325832) (lf 1117002671636545600) (lf 127556839325832) (lf 127556839325832)) (lf 15906726115) (lf 3359031)) (node (node (lf 4094009357) (lf 8486258964412544385052) (lf 4094009357) (lf 4094009357)) (node (lf 134155184283858) (lf 114358336749576) (lf 134155184283858) (lf 134155184283858)) (lf 1153054011731804368) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 109964250251288) (lf 1138821) (lf 1138821)) (node (lf 909359) (lf 900818891990007836) (lf 909359) (lf 909359)) (node (lf 6510272537) (lf 127552744914956) (lf 6510272537) (lf 6510272537)) (lf 7852433461)) (node (node (lf 1216014783430647814) (lf 1035935128222482476) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 104466222637210) (lf 8264925063722461151272) (lf 104466222637210) (lf 104466222637210)) (node (lf 140202699612319) (lf 1802332) (lf 140202699612319) (lf 140202699612319)) (lf 139104127525053)) (node (node (lf 6241361947) (lf 1035944475614822484) (lf 6241361947) (lf 6241361947)) (node (lf 12953575599) (lf 9298167914032467279916) (lf 12953575599) (lf 12953575599)) (node (lf 131407143526599) (lf 9445723866517553774662) (lf 131407143526599) (lf 131407143526599)) (lf 3547567)) (node (node (lf 8412526040113757855876) (lf 900815593186639896) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449747535) (lf 1117010368754810966) (lf 7449747535) (lf 7449747535)) (lf 1135039063399416036) (lf 3244369))) (node (node (node (lf 872488965) (lf 878307490923020316) (lf 872488965) (lf 872488965)) (node (lf 167130062766124) (lf 1080969474154692636) (lf 167130062766124) (lf 167130062766124)) (node (lf 16846151899) (lf 8191291194421656813580) (lf 16846151899) (lf 16846151899)) (lf 141303956283577)) (node (node (lf 221203) (lf 878307492533633076) (lf 221203) (lf 221203)) (node (lf 35738221977645) (lf 1117002670025932840) (lf 35738221977645) (lf 35738221977645)) (node (lf 6510321745) (lf 122060555403356) (lf 6510321745) (lf 6510321745)) (lf 140204578824383)) (node (node (lf 120958896808076) (lf 1117015862219309152) (lf 120958896808076) (lf 120958896808076)) (node (lf 140750441922748) (lf 9298167915131978907694) (lf 140750441922748) (lf 140750441922748)) (lf 136905372803303) (lf 3326223)) (node (node (lf 3825541157) (lf 1080969473886257176) (lf 3825541157) (lf 3825541157)) (node (lf 14966972559) (lf 1144050658216755320) (lf 14966972559) (lf 14966972559)) (lf 140203907735759) (lf 3424615))) (node (node (node (lf 9597689991) (lf 963877533244899358) (lf 9597689991) (lf 9597689991)) (node (lf 1515687) (lf 9298167905236374257692) (lf 1515687) (lf 1515687)) (node (lf 139103053766869) (lf 130851414065166) (lf 139103053766869) (lf 139103053766869)) (lf 17114816747)) (node (node (lf 10671562903) (lf 1035935129162006586) (lf 10671562903) (lf 10671562903)) (node (lf 103916399665325) (lf 9372080988917983051816) (lf 103916399665325) (lf 103916399665325)) (node (lf 15504007331) (lf 130854501072956) (lf 15504007331) (lf 15504007331)) (lf 70926889394241)) (node (node (lf 319523) (lf 136355549569144) (lf 319523) (lf 319523)) (node (lf 8486466157489772093634) (lf 9298167918430513791028) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 9150666052579048063144) (lf 3309867)) (node (node (lf 1342104577880981538) (lf 6862900449926877265948) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6107603027) (lf 1117024664285020260) (lf 6107603027) (lf 6107603027)) (lf 141303419363565) (lf 3391859))) (node (node (node (lf 13490266249) (lf 1035935127954047016) (lf 13490266249) (lf 13490266249)) (node (lf 12416622761) (lf 8264952079822667284510) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701855) (lf 122056126218266) (lf 69825498701855) (lf 69825498701855)) (lf 114852675792886373586534460)) (node (node (lf 32437673631771) (lf 1135014321366990912) (lf 32437673631771) (lf 32437673631771)) (node (lf 9298023808194401697964) (lf 9150449846254446313516) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611234) (lf 140751448047696) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141304224751857)) (node (node (lf 99517413499043) (lf 6198817661073102192664) (lf 99517413499043) (lf 99517413499043)) (node (lf 876623) (lf 8486511185782886891584) (lf 876623) (lf 876623)) (lf 1126030764565946594) (lf 3359035)) (node (node (lf 7315234853) (lf 6641602571436743295004) (lf 7315234853) (lf 7315234853)) (node (lf 1761367) (lf 130851011411976) (lf 1761367) (lf 1761367)) (lf 1666398940121808978) (lf 3408255)))) (node (node (node (node (lf 1138823) (lf 1026927927625547800) (lf 1138823) (lf 1138823)) (node (lf 131404458745999) (lf 9297969746852769595420) (lf 131404458745999) (lf 131404458745999)) (node (lf 8120868889) (lf 90169349013516) (lf 8120868889) (lf 8120868889)) (lf 16712114357)) (node (node (lf 11745353871) (lf 1144021519279570988) (lf 11745353871) (lf 11745353871)) (node (lf 137451705688218) (lf 7084387486198430908456) (lf 137451705688218) (lf 137451705688218)) (node (lf 8265145767599913156766) (lf 1949806) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872513899808129212)) (node (node (lf 4093878285) (lf 1144030866671910996) (lf 4093878285) (lf 4093878285)) (node (lf 12819325087) (lf 9298276000423524368428) (lf 12819325087) (lf 12819325087)) (node (lf 1044962122311188646) (lf 8191345275000580702288) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3227913)) (node (node (lf 6912598055) (lf 900818891721572376) (lf 6912598055) (lf 6912598055)) (node (lf 5302181903) (lf 1135030264822464608) (lf 5302181903) (lf 5302181903)) (lf 1135039063399366828) (lf 3195229))) (node (node (node (lf 2483134469) (lf 1008913529384468508) (lf 2483134469) (lf 2483134469)) (node (lf 103916265447589) (lf 131954818383900) (lf 103916265447589) (lf 103916265447589)) (node (lf 9224371956933029675162) (lf 9445723834631716569100) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153058410180968632)) (node (node (lf 115459056910483) (lf 1008913530995081268) (lf 115459056910483) (lf 115459056910483)) (node (lf 68723839311917) (lf 8265105207707556298792) (lf 68723839311917) (lf 68723839311917)) (node (lf 123710025212113) (lf 140753058660456) (lf 123710025212113) (lf 123710025212113)) (lf 1153061709118423230)) (node (node (lf 87421577519247) (lf 1144037459983581280) (lf 87421577519247) (lf 87421577519247)) (node (lf 581699) (lf 8264979113515059462196) (lf 581699) (lf 581699)) (lf 128108608430249) (lf 3162395)) (node (node (lf 7046766601) (lf 1035937875659374616) (lf 7046766601) (lf 7046766601)) (node (lf 184724396580942) (lf 9150593983432754987092) (lf 184724396580942) (lf 184724396580942)) (lf 131407411994799) (lf 3178861))) (node (node (node (lf 13355835527) (lf 1144021518340046878) (lf 13355835527) (lf 13355835527)) (node (lf 1368215) (lf 9150611967044938924060) (lf 1368215) (lf 1368215)) (node (lf 139103322218653) (lf 8191291195521168441358) (lf 139103322218653) (lf 139103322218653)) (lf 16846119099)) (node (node (lf 14429642899) (lf 109964250579008) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021037) (lf 6862999537914772619308) (lf 139100906021037) (lf 139100906021037)) (node (lf 59930430971941) (lf 8781695117560772362300) (lf 59930430971941) (lf 59930430971941)) (lf 14167680482238421270592)) (node (node (lf 124255955353763) (lf 1135043454868357240) (lf 124255955353763) (lf 124255955353763)) (node (lf 8486466157489704943750) (lf 1135017069743407162) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9150666052578913616040) (lf 3244337)) (node (node (lf 1417261) (lf 9371657643955939688476) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 1144052859924365436) (lf 14698602707) (lf 14698602707)) (lf 141303419363537) (lf 3424633))) (node (node (node (lf 1171595) (lf 1144021519011135528) (lf 1171595) (lf 1171595)) (node (lf 12953526425) (lf 1008916278297755678) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664186958) (lf 114360215797796) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139105067180253)) (node (node (lf 10404369013426501148690) (lf 117661167542358) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 9298023808193998979228) (lf 1008916279237279788) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008067021611172) (lf 130856648556636) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 141303956250849)) (node (node (lf 95119098552453) (lf 6346436649659320827928) (lf 95119098552453) (lf 95119098552453)) (node (lf 1794255) (lf 9371954901322555981888) (lf 1794255) (lf 1794255)) (lf 1639370194860933164) (lf 3408193)) (node (node (lf 59926403915789) (lf 8264916049926136627228) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609976631495) (lf 9445669789237164769288) (lf 122609976631495) (lf 122609976631495)) (lf 2056419) (lf 3211649))))))
set_option maxRecDepth 524288 in
private def p24971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa43e6875d0ffe1de436e814318ce045470846dd885a01f405284a317ca1a8c36e862f085a128c11c8237036606fc1098caf014600941c789910b7a2e142ab86211c4d36ee1c98dba9c230a341664dbb86ee32c465a8c110f8b07ec33485810f8a1ea4395811f010d317e64983931962324c1cf839318be31241cd8393195a0ddc0fd85810f7e1f9c39f839d07260e446598e030272050c63381151c2131861c9839b1959317e3318c93073a0e7c1cd8393072238ac62f8c61085a36ea715cc930cc60e741cd8393195a0e447158cb29c830fa42254e3f804a0e3a71ec79f0f2938ee3e087e90f2938ae70181451c551ce63f487389a6734cc13f8e3984ba0cca71bc12f08d538d62ee83d48e771f6439d4e338346088a718c1bf1c5f039c037c03900dd38b62f383d49c5710b426086af08c636e424e4e298aea15cc3024e0780fe381a6ddce030d5e118c6dd849c9c4f10b47018d9d094538960df806a9c4700bc1c74e218d72128a70fc6af0b9d387632a82989c370d1430248f191e21d4a70cc27f0665385e257844c9c2b0fa42274e138ef61cb2708c3751b85383e3ae82369c1b1d4c3f3875a8f3f1fa43cf4e0b877602d2704c42d0945381e0518e0580ae02d2701c42d0d5e13042514e0189760f1a6ffc6230d3537f625e83c69bf700dc0424df9878e08e46fbc7630f3137d631c86049be712f468b4df1806e01aa344c4b7192d19f633e86890c0937be0dd8d729bdb27142108bb69bd702146a085809ae306fc55a4d29896e32da691c037037e35c23b1c7a90ec534863cd87a3077e0dd422544b38966347e68f84b1096e34a268fc4b31a4212ac69144b3896612f425c8d1e804f009c00c809083430d0469d826106b60d740d08383075e00cc1f084069bd306740bf4d8d8f521f12252c28301e11286252837f094134fe1c08389093d26462db85af071d259e06f840692bf0c846c648f984f2092247ac95f12ce23d436388f892cf1b3c36a896692b325644aa493782aa34fa397c72f11e31f9c38d414f91e2053c4c889369bcf021439287e90e3a01a26f2c3bf1bc71cb43bd879a9bc30c7c14b4ddf8e4e01ac38fc7d90e3d3776140854d0c89376e11081ad0b9137561c583830946375424e4dd98fd21f026d5c07d00fe36aa6ebc2871aad3756040807f063203840a44dd38a9e37226e8c31b0de60ce26e7c0d701d93736040807f0feb096412a81488fe71fd43f94dcb80fa01fc05848f1829e23c26e4c2850c7d371e215813b01f5371612e83389b8702dc07d4dc18c3a272a6dfc0fb1a8e1c8a6dec5531af936ee0708db987b210223b5c7e10ed51dde3fa87769b6f15146ca453b8a7636d60d2851e9b6713a43024da1850a36224eac5490c7d04f618580f704e6034409e493f850a18642a7863e92630c942e648ed9262255436c88ec8ee309f418d83348e8724fc4ea413d827a094c3b88742927f368449f4db18c9e1aea6d7c07f00fa02b26d6c11718c936ae1e980b09b530b9413a8da78c4a09224acc9590daa23b23a7c7d30e9d369612b8220927f23e436c893e8fbf1f843ef4da38c421a726d0c6cd0d9e23926cfc5b904493676327869a9b371d3c3e987e29b3308242ca81929b2f09d4124493b8ed21f720a7c14f12761b54472414f8da61b6447a414b829609740a74d958c42163c27b8d938bfe1a623c1c6250d391c5e38b87828f731f4c3dc4d918c36363c12b863e8fab187c13d863e8e331c643ea85f69b1f134c28f47698fde1da26c6c65b0d7d1dbe38c876f04a51ece3fa87b29b1706b42da85209b13186431f49638cb618124afc95f12c61b2c4784d398cb634e24c8c6d712bd089e32786bc844b089412d82269317264420d898a836305640d849cb87b20fc2350c43302111a7e35085f90d3d13fe32a829c89f3186c4e5433b8352135c28e40f389f217ec27f40eb81e6096407543378676095419b4aa795562a8c3668aa69b0f2e0c5ed86cb17b9361631384f69b071bd43dec31b0d7d1c5638a87bc9b03096c19a4d7f850219123b8c7e10ee10d6e1a0835a9afb0a1432249d592c624dc36888f087eb16bc1c783df09261964203825d0d7d0fb61f685fd07e9273e2fc860107d5075614180db01e107460e8825703a9272e1428642939327244e589cf081e27526bdc2870c89273614386429393271c4e684111391271e20a841b138d35e630d863c9aef038424c83271aeb101c30086be9ae700fc0fa8d71810a08d46b7c7250fd21d726b6c7e70ea535ae3948d698f9a1e826b3c03b037a01aa3abc7150ead35962b6838e8e931ea43a44d63886a18126b0c5d91abf15b42cc47558fd21d526aec219012d350e6a187549ab710e41c74d3f807e34fc0424d598ad6085c0ec4d578c3219026aac27f06711e1e3f387869aa715a42bf4d5184a61d9c3fa876e9a9f1d4c3f387229a9b014c04b4d3d864e193c69e4d4b812e0ddc0ec4d498fce1cba6a3c7e70e7d35163a08d438fd21cc26a0c7c50f521caa69fc16d0e4e1d1e3ec87468c23110c30886729a7b124437386be9a7706941304d3986420a7a69bc3210cb60a6a69ac3b9014534b60ba8185006501e614180db081234b407783af00b201e41ad4d3384fe03c25ecc1ad0a452b3e5ec8529159d34c60d2851c9a5f023c1084d2d81b6101a0bfc4d10a1105c60b8817f0065) (q (ReplayFast.packedGroup 6 0x1db2785c42d1de13c261c485989e0f10cc2324f058d161c42781ce131a413c0638f8e149d33167c2cc86511d313bfe12a8e1c8f37180c2bb40cb816e039c06547378e6e1e6a77ec7130f253bee0f6856909be15fc0b6874b8e961f1a77cc79307793bde390879a926f07ac49b4ef58d16118a0b6c15502d93bce3c487969de30edc24f4eef8f320f02776c57f1a82021204cc235013235243ad4eeb8982119a774c00b1dad3b9e21c81509dcb15b42e74edd8c523b72771c00b00d53b863ba87e49dbf014c1cf80949dbb06241234edb8ad20dea76cc21901313b5e2b481e703b13b562b481d89d47043475181089abb0e946ae4ed384d218ca768c25f04453b3676680ca9d9f119c23286230ca21812766c00900d10c8632d83210d793b2e2198151063e0432764c7ad0ce13b1e070840a9d8b158c2bf4ec387421c4a760c31d05313afe0a2814704c13af61f084089d770e3c086865d05313ae621684629d6f1c743928e469d6b05ec0194eb384aa0532758c56b03b13abe02d805d04c138460a08e109d5b008c0c94eab9a86026274fc3411d3d3aa603182609d4f0c7c14c4ea58ada356e0408d5a9d470c7c70e47ed87621fb2060c21502aa352a009c15503c205ac06080129d43081402280909d3f15b46dd41f583ea0212746c61f1d193a761d1813b01313a6e2b88e998ade1812227c59b071e198c212844e9d2f18a41264e95831a064427a82489d270fe41a54e4b8ad605547254e918f9e18142b8838e9be301fc1dc85d50ada13c46f84e8f8c06101a721c56d076217547214e7d874639f2746c27b0c813a2e01681909cff39fc0cb4e8984f609226f8c4eb1d0531866fd8c611be13a1e2c4838e9d0b10ec3024e838b2e3126348867f0f9e31243024e81863a38726e1c1131b8539fe6308dfa9cfb04ec04a4e4f9a92393a73dc6850c0939e634585968fcf1cac39187571a921f9a73bc00b012d39d601f81550112353c6ac4e739a9a1cc4392808680db06e4073806c9caf395c04b4e718d861c32737c723011139b63918d491a9939ae190865b0d8536ce2778db29cd3134c28e4d4d842a3532733c6e30d3939961c085989cc7084c11a4e618e3e38ba72fc3d9080d393e1d28e4e9cbb15b42ea85989ca718ac47c40e5880603923d3c4271ca51e2e7098082890312043d3878a9cb70f7405f40fb816e045c07d4e598cbe0a6a72bcd4303b139560aa81d886af14441ab4e538956112a6adc3b51ab5394633385809c9f012c6ae4e4d87121722275c15b09d5392e10d81d89c9305640194e47806e020a722c3f90fd1390e28885cc8fb310ac3ec4e21809602524e3c1fd138d380e1d8835889d713ac28684da9bbb0ecc02f80a29b7f01d41ac49c7807a0212400c65b06420a623f7c2191a991fb6288835a8fd3014c1a547e7812e002c0ec43f58b6e0fd203cc3d900f11f6601e8dbe8fa70e4c1e047a187721e823e6c3b51c411f2631583f0869310844e3433f867e0d221a6c33f06991e162938bb086970cfc1a5477b876a380a3a8c7850ea11d663bd87588e971dec3a5473d8ef61cf239bc77b0e6d0dee3f4837a8e8b1fa43a247af8fa61eba1bbc7ef06ed1eb63f787ec8f4b1fbc3d647918f9a2002009c7d900251e263ec87888e271f9c389478f8fce1f223b9c7e70f490dee3c8837a8e271e3c1bd42538ee6094a009c713002535361cf8d4c9b231c046ee496787c2259a4eac28513a914c62988d908ee31bcc3b846a181021a82085c0810215041e0408106821b0204086410f8102043a1afc34106bd0d5e1a083569a6b01fc69a40a380fe028a084c08102110f961a183e4812301f4048435d86820d721acc34106b1136e1a284da927f1bdc49f44f98a9213e23d3c7cd0f4d36fe08980b71b7e02226ddc3b1071d1f3e2188dba8f531ea43e74e2b8d4a16a2713c5630b51385601c8e148e431dec390472d8e5a1dec3cd83c09c2b039c0344197809a37c20c7c1c904c1006e0cb801b031d384609f82609b7710bc3024d6f9c521722633cc110232319a3bac2530f0a1dd23a0c7e90e81336613e83328abb157c2ae84d30a45318e6058c890236318a658c1bf00dd318638e87258fd21c9262fc18103a131261a1838e980b33443338cd897cb239c47d86cd11e52b4e21684649467196435f47e18cda16023ebcad3158e1b3456b47c184aa088a3dbcd6f046d1e86358821f0b9d0a6e18f829a8f3b1e74092811d18091e76609811918d11de643088890ecb08bc44047538812128239fc20f11111b7e1a184088dbb095c11145f78fc21eda211c77b0ec90a2e64983930516321a1bbc7d70bed0a2e6498393051632c2166c02303210a2e0fd828b19260e4c1bb8cab0cda16043e187cd0f42324c1c9828b1956048c6498393051632ac1ba8e1485171b7463084cd18c2324c36e828b18bd0b2e20c8a32851712a41cf839307220ddc1ba8cb1196a31240fd8669065e16043df87c10f861f9c3f487cd0e7e1d4c3ce87ff0ef21b7c351828b059a0b2c21181390286319c07f800f03b9108e21684a707ee03240618422851710b403e828b051a319c0a18be498c3324c36e839b072613046564c5f98c213046dd46dd99260e7c1c98c5f0dba31225f2c12902151b761cd8393195a0e4c65881fb1b760cdc1ce839307220ddc65a8cb30cd20cbc2c087c10f86) (ReplayFast.packedGroup 6 0x17227cdc3931f35409e219812b08d140962788190a04717ec30d90218a46156280fc2870c8140761d38358a0370ebc1c74ee98f2635243ca8755042a3ba47d547f98ff23d0280cc453071d38d61c78e1b8686386a690c3ab1c691cf6102859c80d73484390873d1d99001e003800d00d53bee01d8efaa02f187431e4efb837a3bea1cdc04d0735405677b8e2e9e0700e40738ecc9cb312dc7a9812107d23c0a082c1051cb13c9e0dc81e1009600ec060806a8e3b08541cc83c11e4e1e5400587551dad030638d8d490e3a1d540604d4b842a352a780c04b1e023572809c3d908093a4e16f8e808ba30ebc1da851a8b9717441c085ca9277402c49d8bc29c930d040318e4887370e6c749501181b603b22e3c5c10b8e0e3a631c64b0ce51e763ce8c62a01f182c2968ddb84e218ca1c1c38d070601fc6ed8224a01b153c6be500b8c1a08f2804c275200f189412350058df60a046ab4c1983da3062801c6190c79400619286c09fff1b2c7fec6490d513fee18e829e9ff30c742e74ff78052005c0edce8d1afa064a07ecd6d1a8e076c0eb8379001e03f2755c6730f5a1f72725c3a51d56392a7ddc3a51f751cde39b8e9c9d6f00dc0258eb700d53fd631589ca9fe70d843f64ff18c3e09ec3214fef84f6187c1234fed801a025a739c1e51ce53fae1a083431f053fa630e89cc9fcf06940e74fe585ce0cda3e9c7d3010d3f8e6fb82369fc3010c11f81c703193f7e25484a299ab078c66a4fdd846a09ac11b4fdb825a3f127ecc12901213f5e0aa8d5883eb00fc0fa4fd580ca02d27e9c6950c093f2e21683a91f953f46393871f1c613f3e21a849c9f9b08fc0e4818c9f9712fc2514f019e021cca710c3a31c413f160228fc49f93085411a4fc7870e174a7e2c20101213f0e77b83c68b4b057c019448380be1e6424187a906f216927ddcfbb012d38f671e844c9f830e1c0194b8f896e0fa45c74fbf8c3e23e27dec6d116dd0b3600a82cc9f771cd43d485a88677008c19d835a8fa3169c3acc7590fa13ee61d383631f6f01641ad4fb589a6146a7d9c39900960f0477b806a9f6309dc1224faf80be1fb27d6c1c302b206327d5c215012d16ae27a84ed0c09120e1d987990f261ea43b9848308fe04e41fb80a306be084c28085aa878b12b41e24fa9872e0e546824fa786e60e9c1b7477586161dd27d2c19d0a1713442854fa38772017c28b835a9f430e5c1e14e23810210f414a8e22812b0e7c04a4f9f89ea13b43e74f9d83ca02127b0c4f1040a39723f4c1910036056c1218604812b1e1c6a480530fd202541fb8f609f3701341a64f998cae2e9a7cbc3d91f2b038420347a389e2167a3c5c44d0f161e8a7c9c4c30bca0f527c8c68d0b3d3e3e21684c11de93aa60308ea89f1b00f404187d39bc61f4a783c1291e0d129603984a49f170e8435285a49f1303ac1a44f8780ea03aa7baca25146a0a8c50c4b0b962a107c5854de5811e083a5a3ca31083e28e24cecf75133a03145a34dbb9bca020a5a3c0c3168d26764ce896e936b0d046dd499d933a03244da4f8580be0ecc1ac435787620d5a7c1c0db08113e060c9820a9c47388c0864f7f80ca03aa7bec0151d59379e01b8de69de73bcc1e04f7b821a3a9c0844f79805a064a7bbc39f0fd13dd64b78a15018e28c2710c13b1c413dce22d86230d3131e624883270d81316e096809095df101c1a44ae9857a0b0c1588b3a95bf2b7c57089f7054627ea570cadf054e0ab45704a7b82760a3453d4adf93f22b7c15c8ae895cf316c57c8ae705462bba62dcc5b15d20abc5704c5b85520aec56f40d998b604ec63c40d581b203540194f718bae3c927b7c4e90f9d3db60298f269ddf037c0194ed38c56092a5cbc6870c4e11aa4e1cb971da626f420a89c29da7106420b8b9c972f2e544dd8421172d2d7e16382ad16bd371e25883c5872a0f126a2c5d70b2d2f0e3068ed294c714ac53147eb8eee1faa5dfc04b00d52ef6030835a977708dc14587631ddd02de05b81151d3a27266a28dc6869327241a48bbb082e104c5df4bbb977a10745e14349883e0d2420c8bba9ed72ad45d2852d17613da61d585df07a935ae1f48d6a9ecf158c1cb87129ecb04e41fb84849dfb3bf41e14f6383fa16027b0c139093d35ae0908f531ad6112a7afc79507813d76214844c9eb7109c1ca837a9eb30c8c1114f57896e0efa709ce130fa103ee21480fa8f4f0fa43d34f558ad207727a9c03d0242020a7a8c015004210cc094810d0d420244233831f05be38727a7c57904193d360ce852903813d2e0c681910a821f527a4c6c10d7609542fc86409e8f06b428e4f4584be147a085c4390215069e01981a704c119463288653071d3d0e04f81509e830c443534f3f8a4e05fa79ec0150046065279dc36500b21fb2776c03f09be3bb279cc64d051d3cde32486a69e6b325c799c66719393cc637283250b72089a797c6cb1e5b0c241984f2b8b661b025d6c30706612e9e4c886bc97470bc447c4ab78c4a23e2559cba3156e2acc2938ab097472e9c296852b17452e9e5d68529174d3ca63cb83c09e4f0e641e08737012d3c962b6859a9e47193c35f4f218bc60f5270bc4271c2d3c7e2168f1d876a0e3a78dc03f03fe021278cc39707813c5e77987d29e2b0c9c3614f1389760ef2788c3811a7e127419386bc9e1f15b42cb4f0d8e9e))) (q (ReplayFast.packedGroup 6 0x44de19286bc81b3036468c4d938c42364c27e513587d230a2899cd8722662f7e3678bdea2671b1c5c24bdf8daa2f7a898c6c916f544be36386cd16f91e9e13e90a28f1b3d4c09087a68e4301341cd878d0e423852896c5bf035a43fa6b5c427096235aa3abc1fd042a1d5a895c1370215406e1a0901aa253081c62d406b87d201aa893cd491ab9449612b90fea2471d8c11b4e4f9c9e1c8a890c61d0c85447e0a184a2a23b081c88dc68d1ee13da62618f689eaf0e5c7ab5119806e022281ec1271f893dde02b903c89af06a426b851e89030e8c1fc84811eed445e38085410c7d1c0e140861b0e06190283dc6d520f53c3611e8f0d038142062a08d7895c313448404adf87a2166a510cadf15c2288450982a51429288615b82ab1441396e50c82ab05862892080c56f09b503be12f80ee81bb03740808e5a997332e460b4ead80863ab403d448f891e12241c751158d163dc208dc11b0105444e1f080df017d3e6e30e86409e2f3c5c7cd511180be0ecc1ad4e3f80fe0ee471f8d349ab300146ac510f87e2118a886c56d1e3d442e6ac82172213383411a5107877602c2882c6c30e0d38167028d34a207231415188d89a87350c8374f6d842a3db26ddc03d1b7528ee51d82af144142d610380909d33023c09b45a59d321a442cf451580be0ecc1a0807f216a0d6c4b385150b4944062778e90a0cb06f4037433b80be0ecc1a0807f06e642d419d9064801b00347b3479b8c021e6a72fce5f08d143fe26a851ca1fb18a430250fb864e3772120c24109e6006a7b7c4ef1edd43e60a180a29bcf01340738de69de310e40a18ef0a1ef1a2c8264ef79c2a3bdc78c50f58d16167a86ed0dd08d5415e82b80a2a1e710e40a18108849b189412647a78f4e1ca23e8c56b0fa23ac20f8c1ed03e2307a52eca5d13e2059c50d50f19106059c44a50ef82ce24ea0f5c1ef03d6330271dce3b1d8943b60f6816c8f4f35a43d350eb88b21672874c5710d79439e1f88aeea1cb1a5c85950e3891a101a6a7cd4f1d613f4e34790b28d071a0c7e950e1946a295c3658a588aef17ec2bb50dfa1a6321a86ec433025d436e5d88bab0a562ad286cc43909393b9e773810ca03b01641b1901ca1af3a9c35050d5817a0fc20d5c1a703560982816c4cb15fd3e9e7d3902d06dd434e64884b519152b4e25f8ad2a1a31a5c2ce50cf8636173a866c2871b9d432e08680bd0c0943266ab86410c3a11a2863c361074e38b2862c12b0d4106c602e81b0a1871be47464d75887e0e3a2d3c5a70f522ef63cc8f18877b12d41de43578a220d5c5de85c9126235d2860c7d5032542fe754840306bd42f608f8c86a1773a340c950b98eaa076276ac60107e139de3638b6e8fcf0d3c1a440858fce0212722ce85021d1d5e042872b0e461d5c6a48e771da91e2639987891c8939be70e88010e1903f6146811901fa39ba077c25701dd42de2628f68a16b017c1ac49bd93820f4c4de50b3886604ac2334e2d898a38b275cc4bf1d7142c6089904b1cdd416621c9058a15f38446ee50ad868a056c01950ab8a5a2972854c62109f9169e1cb85a6a0970e8482550a78b7217142ab45a78ac6169a852c409094d3be61cb8ef89beb09840c78df50aad1e3e3c785a8839f068c0e750a3862e0cd2850c3170445427e1978cb4a13b0fe447f509b86361b0284cc65d0539425e1af851106e53b8e28c835e95630dcc558416b9dc605aa84ac15b09b518ee31d8556a12715a40f38580a12312dc1e34eeb885a3baa847c51106bd42360fd866d2117158c2c050898d6a1982843c21703c608da842d00f21071ee43f1508186ee1ed46f4507f85da064a83ec4291ecd3b4612e8ed08f83095c3e0507b857624ea6cdcd9b038109160be827705da091283cc3c11bef37dc11a507784b6053283ac36900f541ce0e381c304c12a5e118822d152d41c606b8260a0df15a40f68e54a0db03840a6506b863a088a830c56b20c141a6016818c828f051c833c21f1bb91f860fd87e0a0cb259c0194d5383ce354a7efc0210252026c3504fa1843e051c69a418f838a063a289c5630f2a1f2c7d085a90d463f7a0d8c5130361418e100903aa0c3085c2d3505f86320cca34ac6950f9d417602b805f06dd31a6089812118d13ad60c58eb49d170064745505b821a02f474d5059828634d482bc021021d41561c4859aa0a7048408f8c8897cf2fa425d8be6a0a30e4c653504f895a12ec65e4cb9824232e2758c1551d6141362cb838908c5412e21587129d87109c2b58ec2a0931cb404250478c4e0fc2742c43d1d09410e3929042a08b0e242ce4de39bc63e72821c795078941061b9835aa07f0074018818ca07b0edc051503b847e006a81cc3810b3940de2fc85ff09f53bb609882f485ff0384130410385ee040c17f4e4b8d1a3c8a3c7c78f0f2538ae1d08e2a818307840604ae98436392a570cae915c107fe0ff8eec9e270e5c7894e7583ca39d249dc26912753fde6bc8ff69c8b0e7c7224f4386463d0a072c06101c9402e134900a9f5b010c7d64fff86123ffa7d2c5291f493e4e1d48f929e730c3479c4de98a5237a281ac3b7028e0c94051500985ca4022819c6f91bad3b4e13c8ed2974718945d1503181b636e2275c57309d5275630d89d4a05f092400d502d86820e3a815c433136912163528484a05318a427b49319262) (q (ReplayFast.packedGroup 6 0x43d2273c1fd042a1d5c2b480050002395a271c4e30be6139a4fbc2af13ed2c7e58f8b208e6f1cdc1e251cd9c361f3c6b251cba38e35925e9c38517a531ae0d18c6a877b0e541de51c997922f2c36a8b789ae707f48244bd3a38e165a5e8c2151ae52dfe2f183a706c20f52591cbd117a61b545bf4b1f963e2be43638af6963f1b3c3658b1e96432c8c57d86d51641471e217838b06fe44028e2c43b0b551c4e13a827d032503e607c8712a38746dc1038bfca3833a8c27f51bfa36e080c5fe4113822631928dec62307d546ee80f807aa37319e43428e1aa31308147f78801231223ca8dbc6810d26386a72ace5504691f460f087d09bff19446ff51b584b609540e94f95892a3e528d9c56d0bb245728d8c4bb19113e8e1b98fa2a35f0f7c249843e9c430ea41c74d9f813e367a60cc1e5183127264e48e208453068c11481d2a35b0ffc1af51ab875210d41c751a987be16aa535d1a914d61b4452a51a98d9e1b6452c5147a28e3a821aac07d00820d52114c2550451018e031851906b51f4610b87d0a21344247eb40d581aa03b28d3c4b5023e36ea3f0c5690fc1469607389c09ab307946ac8f9ca3470dcc7c251a18d0218128cfc56d0992133c70fc3b50bae387a6a8c3071aa2184a8cec3250c9e3c8c113869d221a1a6a8cdc6e31e454666140863ea1d30c6c5195071a21a43a42474c6b864641c2309c613057608f213dc27b18d5465e30e901e9d13187c7444eef8c3e09ec12540e381c63bba8cacd7b139a18643865193a2ae36c42cd5191874e0d8c1ea518f88ba0faa8c6c45b07d5410602f83b320812ef65de908aa3170f4c5d04aa7954e1f5c36586d50dae2f428c4c6c711f5461e3048ba50d8e1d443f28dda966b1b1c3648b34a30b01dc0e951838b261b1c47b512789a21ed43d284e49b1b014c8934bbd9b1a2ef2706ce0d0465082e0b0820a82d70b1c0b54e558eba1d5472a4c61837e31826a1c2151a8635328c0c499064e038435f8601081945fe18780d10edd45f625d8c94a2f7124c5195175868a0e1c27d84fd0bc245d28b4c34308ce0fca1c6c18b02f618a475a838d22d245da8bcd1731ba217a42f883ab0ba545de3308e1a95a32af42248ad0a2eb166c27e5173862e0ce2377c31b0dde0ce28b7d16d181931a6634916ea2e319646b1516f980e045c6144ffd80863ff28b6c121192d3f061d7836c871b0e347e0516987160e140194c199832302281cc04118b53ff60e1916898070e342ce4bfd870e1672567cc03097a2ff252dd039208a128a189c47706263ff24f7c07522d927b64f68acf14bd27b652d89ed0a4e27ba52dc52b0a5a296a7e3c37d1f8d45b61e880b4974b09c40cd81c0947b1b4c3648a6a93d327a451e4a4f94aa293c29689ea8f0b1e145d24d29896234a20adc15b0c0907be6418c97023a319207ec1ef01f945ae18c814c94db1b345364ee380c60ec477140e980ea03a28b4c159032131ae30f902f1fdd319e66881211841305e6338c868233305c63581191919459e278855e980b459c6028c8ea2cf19ac3348cfca2cb31ac60b8c8d051a07bc4fc4ee79c921472531ca6714c627c25d5c4a113b2322a565cacb02911e163c28baa949b29344ab4bd78d8e2b224f4c9e90a5a2902567ca650a5227ca4fac9f50a5a29a2565cee7020d2936296887894972b2c5678bd693bf1124223891293b327644ef8a4b08fa29624efc47708ea29324ecc9db13b211cc4ef4ec9869e1022186c64b061a3cdc3fb81e71d913d660d18f58a2c716e41114d3f8712129c69f85c1064a130c35e51618aea0e3a71dce3b1e31457e4988f22a2bb18f46bc86190b2d3ba61cc8ee90785456e0be82c8a2b309e412551578cae1aea8aac5d907a9359603f83b91ac9454e14090c8a2a318345e1914f9d921f720b5c03b0eba1d7c3a2871f02d530060dd81b91801137e26f8cfa96fb33041468c6e96af2d5c1518b7ca29b180c2ff843e9aeb0a043214bd5851a319226cc5f90bfe13f20afc03102be180c2ff84d91ae92b361a0914c95972f54565852715992f56296852b17a945361d3838ea1db137c63e435592ce00cc1aa80e3081503c603280f08e9743b43a58d529c6b19fc2c286911c693d9e2e785c9035a147a77ccf671df141ee32b9138a00f12fc766c3a907a934d631189ca8fd7087c69a43dd87ba0f6c08646718e3e1cec766428f8c9619c43f5828e98db14b40b3907a859309dc80342c5851a31b2161c31902a10ace3718db085630ac415582c5058628b2158c2b114260b245a242b185660ac450f4b3b858a0acc59d512f875a0f526c3c2a5057e0adc5a24bdfa25e361c5ef8b86a26706e40df8c80a25f1a8c89941c58d9e44ba0d8c1c5036140ae040902a9faf07847eb410189da040288bc281222d09060e482409e87035c7a14ebd81be3af25ddc57917753aee0408eba83433aa40d044838742120a766c0391d993b3e1c48ecea297195c1c74b33966640045e651498b661272720c4b71c81451e088806a9e531e3c78c404d809a0e4c70a871f1e51451639287952121352e00080051a9501b601d806ca20313a4880410182b6145c080406b807212dc073806aa28708142cc51419262088289fc5111d3e44f62e4893114653d8e2b18f62a2770d846904ed9874a3b6205cc06101720d6407086a0a0ff41fc0c851398b72) (ReplayFast.packedGroup 6 0xa0e5d0830f16e62e8436c8283157625ac1188b08850710540a4c149173101e65db8ba100f2075620d8b92829301cc0ea4079976e2dcc5d08421138a1b640a4841517322f0c1f7860d04de01e43b4877f060101e6292890f047a05840dd8abb05063f9c03c430196e60fbc36c826f175a0cc45418301060a2cbc04f8da50e5905265db8b73174210844e283ef0db209bc3f28717175a0cc45418301060a2cbc06b890f013e3d0c0a48bb5044a16c46ad4971811e08321f7c2b9057629145dc841b17261054230862307dd25b61438b7304d62ee430981671752186c4e686410a821c324b5c41b201e2e4c5d481891da5216e177915a9023182c31947bd82fa3ec2187c4211389033e06780d7061e1dba1f7c3ef07b22e623bac70117691cb62108415138a40445cc46df87a617b22d7c27505c20cca249c22f16c23a4c597430f861e2a0a244c61b222d0f2e216846685871cb4043419b9d520d7a0a8d14b174d04f675780a281430324062880e80d30544050831b0de629e417391cf033601f41038201027a17b42dc85af00d212a416189b51c7e0f2c6278c9d19c2350c66243cb993a0d367748c468587122487440698de629e40cd82070636473c17380a102a20804046813d0be217b42db85af0b7216cc2d0807d06720a0413e826304b2355415082c30a860f2c249838521d210e478f846d0eea02cc0518ddd00922044034834d096e1b7a1a6c6df097232d2034ccab0072039c034885b0e361c7c3c38797078e37cc4bb8393069a25b43de485b92e225d2408c6df159e12dc25c8bfe8eeb149403286df0eea20444bb885b15111dd6210841512e225dc4bd46df8dbe25ac4be8775157e260c20c8ac492fb2f144e88419178125ae542896b14dd25de07b8c6492db25ac4bb485b94e225ac54547bd951210844be46df978e27744e944938b6e0c6c3798339050209646aa849f13221ef41a185f921cd0f2e2d7917b132226d436f42c38de617b42d785b900fa0c6c19c827d1aaa0b0c8bd89911c7e009403d80b285871bcc18d8339050235544e1413d80fa0c6c3798339050209646aa83d107a60f2c4b6813d0d7a180432c86570586127a09ec31b0de6355419c825904fa0a0403e83d107a625b409e8493138504f62ee85af0b6611b41e983d1132203cc4ed8ab31902210409e884f10ca203c52888c6827b04f443d8809084221ca09ec19d02ce216c40f813d128d2106416883302ce21024b6c6f321d21ef484d86010cae26d420689c283370c6c379833904fa05446aa819b07a225b44c090e90f7a426c32b85b9132238fc012801d00f602b24c0c31b0de635540a8833904b209f4140819b07a225b44c0849307a6270a4c0c981070e3e624c0c3d30796127c7108343058525b600f801700f636ba161cacd0811066e18d86f30672095c0a880b50162066c84d82231eed066e2dc8e0482a329e417382d10de60c6c19c82591b9a05440cd8acb058600bc24b8990833705442dc831b0de60ce46e682591aaa29e417482e705a2066c35f84970922126482c899108ce234441e8807082e20fa468cdad192d204653289f314be278c50e861502ce3c3224dc1131819066e2db85af0d6a388c0a6415186361bcc19c82811aaa29e417482e721361af463c849b092e12642fc916906910286408819b06361bcc19c82591aaa29e417382d111a2195c4b68151029a0284711496d86361bcc0cd88111aaa29e416884910d6a126c46a84211025234635f849109322344469c9a9082a269a468c41908422d8a408ca7906361bcc19c8281239e0b445a18d55135e0b9c515449b8cae196418d86f30672373484d849b071d066e53c82e705a20c6c37991cf033620444688a2b168523461408dd090231bcc53c82d1063635540cd89af1b2226920cdc31b0de6355446986bd0b6644e435f8a7905d20b9c16882a1239e0ce4131827d1022066c87a8dab13421064468419b92da2a6453a8b45164a2d0459f80d10c12066c187852b0da63b84319496d818628b451389d7144a279450389e30a561b4c8bf87db178520462d985a11336204c4b689b1102226544d58981033614ac4d089a9150e1b4c2fa8bc3210614224d0c5af091d234e53c82d106361bcc8e788d304d209cc4cd48d394f20b4418d86f311a60f4c6d589a11026133c26690710d6a17b24d0c419099e133424586b511a241c42f648d38cae196432385ff14f20ba417382d105420c6c37991cf11a60ce412b827d134229dc5438b31144d2a1e2108a871355234e469842110212cc63238a7905d20b9c16882a106361bcc8e78a77150e10844b64a87884226044cd89b10a56183436984471d5618ca53bca7905ce0b4418d86f3239e29da53cc6f3066d29de59f8a25018626a2515c0c3145525c64b8841512e5278e0ce819f13c529460ce813c93bb2a1c5608b3123a229424edce21129e24bc21088208bd317b42f483d10ab526862d98f2b2036148a4bcce1b09e61c4a3bac19d1bd21eec3ba80d101a626846f487b50f4a134429481670c2a13924b5cde90f6a1da44b5897914f2108453b496b8c2a059c11e82ad13b62774210896aa3a3066c09e51cf84ea0b8419a50f589161ef282fc3cd1caf150c1b44cfd8fea417a0d6c5c9035a173a590c4d70a3e0d1401947578ada17542e444df99fa137c66345f38bc2)))) (q (q (ReplayFast.packedGroup 6 0x13c42c483a71302146c4c5412199de0484678498ba2ba436a4c0c3ab0f1706b46c785c88e9b01140218e0a87ab260417a8119008a007401a801709e2162433183d50e9a1e2c61c8983a3560ea432885aa8f1733cc25483a9071e32e4212878a8e9b04642788cfa87ab0bd408c8043008a00d4278866319e62fd41ea8d27074e1c8468a43a7802e00542c48acd074e1d321eac4a91856340c090c42702421e2a17ac119008a13c42c782f5130630ac679912f07aa0e9c1d58cfb1a1631546738f531b1a1c8a4c1c2f51303046402284f11856396467d497b856616242c785d112f525f623a8477173125ee1da85c892db12bc3c543918df6466217ac119031613c42c485950c42163c1f682f50c86457480282590d1a19e42d5839112da321c4bd83e919dd25ee57e8b4f056e2d9a4b6c01d002e00641ea91ab06fe0e9c20583e48723163c2ca85890086062c159811905ea4014278915d232a1a341c883ed171d0e465f88cd101ce26244cf82b713650bd608c83ed0316061402284f10b1e436c1c882f517220fa461485d119f212c41ca8b51019236ea2e8c01d002e13b427885890ba20e3c3288775886a16aa3a6c61f06b10d4e21b85aa85eb0fb467783e9172104662c781850e9a0bd41a990db09da188427887cf002e162400e838f0ba225b408c439187aa0e9c1d58fb48233163c0c2874d05ea0d4c86d81190086005c27684f10b1218843e78391136a260a1c8c9810a3d0d4e1c8874d008601142c78353200e02ba1a9c01d002e13b42c486210eea25f44bd82f502321d3402184f106a60ec44c1ce69130303bc4e1497d92f60e441598043008a13b427885890b1e147c7da81ad075602ba4bdc4f112f6010c6818bf50e42339a4bdc11907221d3433f8043008a0054278835b06ba0ec41bf85ab07b211940888c2b18aa2fd46858e4f1c8d1dfe10a8c5682331a2c27885890b1e45742c784f109da0614345874d003a005c2c4901902321dfc22d84530cfe436c00c84ed09e225b41f285aa92db0d4c7a2840a8eff17446bc90da8233117c3a68697008a13c42c7811900321dfa4b5c45308be3a8a08cc119147d1dfe22f84530d2e3a8a1c8c74d003a005c2c4858f072244bc1d6901887231a2c2788d790e9a1a5c0c2858f0efe0ee41db83b31f6a436c1c8477f803a005c27685890c421dd63e7838e872313c40228c2b1a1a0e446818cf3234e334a3a6c6210b1213c400b804309da1f3c7d346b396362c743668b128a3b0f24057448f875a0ecc1b642f58d1613c42c4858f22b90ace159864f0316010c0c28045003a005c27684f10b121654310858f0b56123c28e86b308761d3487487cf12be1a7417a804502611da6021804509e230ac3968be08e9b1a3434586e9026a34dc5108c828d670e3c4da83ab06d91476327804500321acc6d88f150d8639ac346868b0dd2391428e81350f3a28842e1ca6319a5123e8b891ab1f820e3a159c48f0c9e062c0c284ed09e216242ca86210b1e0acc2d5448f8c9e13b42c48621091e1ae4357874c891f162400e80170c9e010c0c28045002a13b427886210b1e170c35990db091e089c81a85ab235602ba359c6e31b12095411345c3803a005c2e89171071d123e35986e90d161a342c4801d002e123c278858f19a639bc0c580450b2a04dc51042b38c9e011400c81610b860acc6d88f150d8639ac362868d0d161ba4722851d026a1e7486d896c8b87010c022801d002e1da43ba877f0d8a1a3434586e90dc625ac2e1838f087604d44bac79d147d25ae0b090db12d6171c21d81351a6e1e744b6ca41144224ec50b496b8b9a0ee4057477f8c9e00543a683270fd602ba3bac01d002e0eac8aa838f0dce28cc3b5c25b0a3e24c23b4c017002a0ec41ac83df1d3d1d36791801d002e1af48b88f1c8e5b163c0df81850b2a2a4c02286b183ca303230fc6532351147612d86b10a39124e32786190dc61a6a1f7c27d1ba10c3e17286fd04ea428a183d05318ce048c60943058c3613da15ec98b083a1084586428791621b54457426788720edc88f41498c4e272a068c0d1060e1dba067c61f0c362d545d482bd050e05245b983051576099c0b3830f1af62ed429b8baf033a45cc59780ed01d6033c032874d1e990c3e0a4877516e50c1618282bc82930af430d8ba90c3e2d5430c8bb904ca0524309816715760c1618780ea82930af40a48d7b060a2aec2a78bb4860b1d9c3d9830515060af40a48d7b0c322ee430f8b5504ca186c5d485fd02ce2ed429b8baf1f4a06741a38d511f06034c5cc430f80e60af2182d0cd0579052615e82870292373c54141498d8a18645dc861f16aa0aec1328329057a18745c98307060a2e8419887810ed625b4207814915750c1637f8bb48603038487142bd8c3e2d544e2861d018e2e4a141c5691ca909161e985f083ab027c110407996e601e45aa8301057a2c240ea82a105062ee416082a9148a2d8447c82450bf22aec1178ec1165d0a0e5d1885b148a2aec153849283ab0af4584807916aa0c045db8ba105060bbc72981d485070af45848bb700f22d5414187dd0f5a2dcc5d086d917721c2c3048c9105ae0bb45b08a45088e318a15ec301176e01e45aa82830fca1c5c5b98ba10db209bc15e8279175a0cc4541830504622cbc6358aba857b0afc15e8bb917462912180cded1741) (q (ReplayFast.packedGroup 6 0x21f4363887e922f14941a28341122e147c12b864494a321f4365887e922f14943ea8443045200c400e88c3122e164c2c78da10c3246dc0c8889710ee0e440b18a7111d5245e29282291942254448b89530d9635fc4754917845225442218525070e245c475848900d2167248bcca106860d0436b892f1af6405c410891708262494516c48b080928ae1c3834506fa0d043b544438a4a08a41a28341129a147c12b8a2b08851e9e5168956845308a4292838722ba1e9a44ac52910f11e9e114844392ae18c4650438d8c9e386a114c229071a14942218bfd1b4229041e88a628ee323cc29388e8888722541c682290a02149465085930406110c317852714ea29044a483cd0daa17bc3b888e888870e34114852514a2110c5318a408c27099430947718f4e1dc47e34a51912a080c2c9838d045232842ec8a51065e29dc8068a4094ef29dc806896094ef0f34650900d127223cc364877112c929d6293892d0da6252244ac525071a0744114844300ee29021f7c3ef04fa45cc2e94443a01a0e361148525006200741a0838d0b262254294852b128e240c3ea901703260da42948915120625241c283cd125a118c0dd8443198d2256292834110d60f441b4438d84521494018801d17fa06441c6889510ea149c43d87d51b1246dc432828102d221a4538c2b71981225629285290a56251c6c48281046223a21c6c8950a522182114c59104521494522858f19420d141a08a710bde0e3427d86290c4e29d42958a1d118e246c1b68075018e209a53acca10c6221ea538c3d107a6287443e887b0da621ca50ec52b12150e362c88501045214945228a270b1e32841c68fc7143a297c1158a64943b40fc13a8dd092f7110c41f438d8452164481f8525148a163c65085b912f609d485182cf071925ee52f852b12c228744b2438d80560094017838c8453163c65089d504521764538852514c625ea538c5251942140c531c34100ee0db20f5c1eb184207cc60f497b9216243436a83ef11bd140e485890d0d8e243a114c9d50b1e16442928ca10bde298c11481e50a0508a62928ca10156029c0e8897b04522994537c2170efd299614388a294c7227444d888d0da60f344494a5f93fe21f2281c341184a140c6164a518682333c2818cd6948b0d14018801d1e96186c27d4a419206149c4854a3b92ae2534516c52b10f128ae1c38d890c7e186c2cb49f393e62542513c89b112e14ac4304a1d8d9623ca4ffc8690daa21ea4f9c94f0daa23aa4f1c8df12161b5448649dd90f2059c46249dba2fa325a4ebc9d30a8e46ea4e9c95b12ae1b5447749d1926a256c3698956939b193c4d9c95d0d9e255a4d8c8bf0da2232a4d5c95d0d96256a4d4c5471211269e2f180b4873f0e7c27349a584fa45ca4d0c90b133f105447f499b902e1084485448188561202159c385056526561c2837d1fd6129a4c5c40510ad260e0d28522855b023c46688370a3a0ab48ad88b693030e140178837058e470447b497b870e0e14018801d066e3f1410082e305a60bac81f819504fa0ce418d91b50cc213cc70d42a5854a222415588b6854b0a94151888292db42146f4474d91fe3fac40b472d882e105441347299226246c329c3430682108420a88191f06244230fc62109ed12ae1fc84ab124117462e889290826209a2e8c411083e206a28ec837119a0ad447b4187876e01fc21b916082ef05dc0c38032891f09646e2444f94760a8c15d8a2c87ab02042198e9e879310a408b8e40874f189c44742b3805e042416e810e83170fb41f24121820a3dea08cc9d51e95041605e85aa806b194c01a86fb0b12048400b801d074e0f241c7861f079e19e42d583db1f0e0d2201ac5950b1204640908035002e00741d383c9071e194c346818b008a174409a84ff14423082037ce5b13fd00d62788043024201bc247874d0e5a194c346811905660614022801d006a005c27685890b2a163c1838137016a020c1e787291ad2113c1f381050df6298c1ea834f1f11041608c80450ca61a3409b80170b1200742788043024201bc247838f0e5a0acc0c580150b2a163c28e8ee5014604145108beb19ae1da60f282171a4514760908045008602d41e7865302321a3409b8307002e162400e84f100de123c1c786790566062c2ca809f1d82288430f8baa80df1da43a6872d0ca61a3409081190316010c0c28045003a00d400b85890b2a163c28e896d024a020c39387290e3e35a422781bf03f201bc0638a8c92db319c62681bf1d6d1da60218be28e9b046464b472d89e2326a329c04509e2194c6158653023201142788cb9024213c432981190e9a010c00e80170b12198c67d8d0d1ea61cb4394848f1ad20e3c3288e170b5610d4681474d8ca6010c2788bf48e5b13c401a866318aa020c3948e4f1ad2342c70b897b1a05194e1d381210792007400b8589071e17441d380170b1200741c784250ca61da43a68119008600d433181130e5a2fc44b68bf28ca701143298c2e8e9b007400b85891305194e1d3801d002e16244c181191a0e1e3468045d18ca647121eac9810a350e9e090804309e20dca090c58f008a061408c83d502420e9c27885890ba2262a090c58f0232011409083a78d1a0bd609b8307147d04863a6804502420e9c61341218e9a0bd42548119006a198c09083a78b1e06141ea82b309da) (ReplayFast.packedGroup 6 0x94c185c1e3061d094e018801d204908ce15681eb1112073c22141eb846607ac10440d386161ebc069825283d70ab44d388f703d608cc07c81cf0af232841c38161031223a42cb84e30f621d442f788a3152623cc3698ba511ce01941e980b495270e1c4d381eb0312165c3ea8537152517be0e781610af20ab40f5818911d2138c3d587b3070e269c2cb88f701f2328454688eb1bd216845498cd30faa17bc33588f310ce33ec3699001097e239a549c2ad03d6062447480f9039e05842bc84e311d61ec43a889a7070e165c0d983410bc63a34479855b04e23d34032836a951b0d141a085b517b1269e15689a683d708cc07c81b3006200746cc80f9036632841c38031003a2a340c981eb0b2245744e94a8d841208ce15688ef055a03e46508233151a22da119c59111d2164c102816704663302546c2ad0b2623dc2c888e90c1e081407c81cf19420d047f7918911e6219c46686d30c96239c546832709221dfc8c08f2b0b42175447188eb15c2339c1fd8d02951b23341c2802f10a2043c047851d106e2a2e07b8c7093c743c40b181651181275e46f89170a8e274a4d5c547121926a64d489178a8615044f142ad922e0ca407c81b319420d1400e8343004a08bc19782310452320c15689ab09e213bc63e896303722f8c4eb84ef09e2007401285430b2201ec8ac82f693570e1c2cb91c3237e17546068c7d1516327a156c32f190626ac15685d51302327c2a091c3237e303463e8a8b9a9e07d24d4c9a913a52a2636b86d912c129c653889610db224f2543c5b907a617ba4d9c32f19a50ab636782ad113d245e8db880999060cbc650427b882224820f5c031003a13c40c940f984f603e430c8387068a0d0c015837d1aae3a346eb82851012312443283eb122d03e607c827b03d632841a189b31e620c9479189570db224d4245892708221b0448c49b3994208a407c89b3150e2a2443d855112152a26367887f0aa2243a543c3870b320ab44ab49b381f209ec650858f136609ec11483430c9e36ca07cc0f9045221a44778a518aa2237a4d3c59311dd1b06311918c84f703e41148ca10d8209ea4c0c9650d96258213dc0f90452328452f88790a9a21aa0f5c0f904523284012837d03d621a4431827b10fa294436b887910e6175463c88a084f707ac43c8ca1045203e40f58869130200c400e85930b1e3d2c8db886104f60c3c15b88649303218c434802506fa297c43d86d90d9e21cc43f88791a7a1754450c0a314dd219e47988fb230623ba156c6d50d9e25a42c9895c83d703e41148ca103d6219c8db82ad14c9219e0f591b710cd21b6193822690cf03e41148ca1004a0df443682ad14de028c3bf886712c21b64367893d18f225a2433cca114e21b543658c7912c91dfe65088f711e61b1c36988fb18f2239a0f5c0f9045232840f586c1855a0b264e9855113c50ab61c3854f0a92165a119c8f7011e14744c09189116d07ae650822901f20d14012837d068207ac4008e1d063e028c641832f11de228c47d85d50a761dfc2d188ea83d708cc1648ca1045203e40f582ad19060a9419788cc855b32841568c828a8b0a146ab42ad865e0ab2187c1e1198107ae1c2802506fa00bc10481eb0d821514444889b05921b643678893113e200469e8885021e028c1528b7d189a2f4461042338452072427880f9194200c400e8233061e08146d38194861f0c3c4778335865e320a187c1cb134d08ce27883870b2e15442a789e281f308a46508387070a0d0c187827d0cea03e419a831b062a19846d985970aa2153c28140f984520c3c33a854503be0ca41c2833d005e0d0410182e705a204344338cc318de26944368ccd042e15ac1ce8233114220c407c875a90db0e1c1be85d50b9a14d42cb486784520c3c33a854505a2081c0ef827d06520e1c1c28343004a0df419c917306360c6433080a31b66165c2ea8867185a2f4462b48679fae085c7064545870e166c2a28bfc905b078444c46c1870e153c2a48598861f0c3c33ad1b7066d0c3e1148ca110fa21e42ea830f10f61b1c369887f10e60c6c360848b10de374413f841910110c3e114887910fa073c2bc83870a6e150414088770b3a21d4268860f09c21ebc3f88675061e0cd233ac28105420b9c168882d10ce192c33a84491f3621b2542c0c7102929e643c827d11dd29d636988e694e31b5436b8938922f031c436444383c6334a187c877004a0df418b831b0632218c43f8fc70146168c3bf42299936073e1a283410a4a08a4221891714e2164c1878a75039e14b44828db510d50c3e1a28341129e226c28d8db50b6a21ec11588ae839f110c538858f0b2608a42928387068a00c400e802b06fa0d0453a852d039e193c62491b70f0606541878a778b66146a187c87700ee07420e7c58f0b26328453c86cf0d9a29dc5428877125e073c1e68fc70bdd073e13e8031003a0c3c0ca81ce950b0d141a0851f236e095c6c04a79868a0d044a98db510fd29de1a2834111d636d44344a758b1e32841a283411286146c28f85b3236e095c12d894b066a1b3c4744a71868214941a282290886245c5388a750a3617642d98ca106d2140a53acca10682253c4a8852d0da6250c482905f125d29c648b8443045214946508a71129e27cc4a888770d8e09f46e8895294e30d141a0851b068a0d046da85b310f6))) (q (q (ReplayFast.packedGroup 6 0x24fc43289e318f908f617882f30062007430c81f1032a0a841328615193a079c44c8885127e21844f18cc7047a15a43b385810eee1f0c79c8d691eb907c61a284f709fa152481f41638c32034c34c864f04461a7c17888cb05e6227c018862f1942007436d895d0ffe327449f879f1e9621fc0f88163024e31bc7ae8cc68477186406986990d3e0bcc3278ca10da2227c4ae893f046221fa111c06901a6328441b844309b2212411186d70da2212c42686190c9e1a62111c4d91092088c7468832844720fc26c884908860d0c11d8537100e17a4425861907e6088a2f4c23b09b221242218069106e034c65083450686198c3658c05109a0be44b1861d044514de26c88490886034c6508031003a35ec819901f1096186c4228c9d0a9e199c0c98841198d13662218069106e328436c883f0a062112221c069106e32841c28345068600bc22184d910921b64367883f109a34f432781090d06386c69b8625106a20cc1518c8289b301a441b844301a632841a2834309b220fc368884d09c31a0c24944d980d220dc2219033100e116c41c838506860d0486482590812104c41e444399420e141a1884b08d21b5442482e98c3a0fc2114c317219d088e063883880d301a419b82231fca0b84114833904fe211441280c3118908a61c3802506fa08a2111c069070e00941be8223067208a618b831b0632173c2704223866e01a4114832901a600c400e8fcd05d229e444c8223045622b2174c01d05d6024460c867484470cdc00e822900623f3412a825700d2034c1748c5b0446029c11042e998322262111cca100d20a0426789d080d308a46508031003a110c29b833700d2024462d82eb05d2095c12a827d1f9a136411185dd0b72133c2f744d989b2140e1e984ce89b3034c6508345068217bc28189db0bba148c35e84d90bd1140e4498873045622a2174c48f19420e141a1837d0682374419c85ef06320f4c85284ca80d3123c19b84430452034c650838506860df41a08fe505d201a42f783d30bda140c19c8319214a1332281c2e900d20b44170838706fa095c12a827f0dba174c29c85028dbb088404f86dd0dde1b1c46488290186212a377c02f070a043442488db12ee217236ec02f070a043446e884d12ee217a29bc44319420e1401783370a6e3f9416882e9021a126c42588490d8e01a442645378a6e45cc13e8a8d01a608a42218337194200c400e81eb1f9a226c33a889d0da61b1c449889f0b7244e42f683cd09b2156a33ac34506861bba29bc0d30452110c19b8345068600941be853701460c6419c867503d6226c36e889d0ddf0bac341916f105d1b7665086d30d8e224c44f83d30922133233ac387070a00c400e82d105d201a43308979041914de069822908860cdc650853705d202c403483d30bdd14de0f5888114de17740584443850245cc11485370a9a00941be86ef06723f1c18c80a308850ab6248895e84a70d141a08a7684530cdc0698387068a00941be834104520b9c17582531b6a09f419c917322f219d2129c0d304a632741568315913225142be895a85fb29344a24253868a00c400e80f309ee090c0c642298452326c012837d04a60bf418a833922e619d618c8a2b09c322844564315868a0d0412b827d0a3e28ea17ec22901a63274156c5f107a2079c44642538faa0a046c482fd062a0ce2114c0d319420ba41298845048a08a2129c0d305d20b84129824512b6231415680c310490ab66508d7b1aaa255c18d86c712b9094e017838505a20434174846711a108a6422883f109601a4364884c83d7079c64e41cf8c460fc2069c1cf01a6326a07cc2570671034e0f585d501f2089407c8253045207ac2ea80d3194229bc45888af0d8e1b4c45988a90636426c24588a7067209fc20c880c81f3138412981eb0bc6034c07c81b3003a009415682d1062a0b4c5fe80910a860ce413f807b01690ab60f585d501a60ab4271c3170dba45ca156c02f070a13840698253070e07ac2ea822909c6328407c8675055a1674173810d040e178c0d981cf004a0df40518c79016a019424d884110962124418918710990ab61c38385068600941be82ad0672095c6d982230cc231e405146758bc617540d9801d004a17bc18d8dd104ae09fc111806917fa19d42a189db00f6316c05a4675915208ac44945ef8bde19d44a086c7127919d636686d312d117be4b089650d9224e2271c4e104a6034c170827517fa0ab419c44e1866e034a221ca6f11490ab61c3838506860c6c18a86611b65094e0f585e30baa034c15680f9036632841c2802b06fa164c2c782532012278c6628ccd236e38d46608cc71e261e643b190868453034c33a81eb01a612242f18ca1070e0e14017859d066e3f941688207021a454c26789db18d220fa0f5c38703d6165c27782288467085c4564229870e166c069837d1c360cdc17382071c46126c42241eb8cea034e15688ef01f20ab411988f304e232840f588670452073c2bc85930b22175447b88e90efe1b4c304885111ce110c5469139200223ac32d848b033a134446688e301a61382221c02506fa2284451423384520ab4119830f8a9a237a119c2ad11dd07ae0f582ad01f206cc65088890456228c4778233236e2ff447b8a4511e61b4c36388e7150e23ea119d1b713522ff20f5c2ad01f206cc0f588890466) (ReplayFast.packedGroup 6 0x42ec106c3450c36150427b41db83b605940b1822301a63284106845f0926137a106c23d025a01a40698ca1068a00c400e8e8d041a064a11ed00d0dbd076e0ed8ca10446110c096806901a60d14018801d20fe083630d89a909ed076e096822307ae1b7a096c1db1dde076c0b28163044601a40698ca1025a1b5436781ed13a629c411e8969113a14dc36e41ed9942117c178820c825b076c0b281630446034c650812d03da117c106c6251b3a08ea096c12d05da306444d41ed9942034c64e89610cd2088c660897103da226a0edc22301a6076c1068545193a13644b0857d12e2226a26cc20d03b613742a2822302c632840b28a7108ba18b4034834506861b54367896912c60cd426c82f68ab724d436c89568a8b32840b28163068a0d0c270c683066908ee11d89410d9e24e211dc6d90da22592106c16502c6088c0698ca1041a117c30c823b0886124c2708dd310e61b4443f44e18a8a21e226fc95d0da224d2221c163061f0d141a1868284770834111816308be076c0b280d3194218641a283430d06386c24986551362059c66082a311aa1b4446e420d83b608ec464890d041a36f443e420d82c6059c1068c810a9a256a106c3850a4a405c4ad820d08c508ee0ed816519421b5c11d844309be0c3c45f44df81a632740ed857d044608344b8888c88872314187c16718f908ee3a8816519421b5c8068873041a21aa0edc16502c6088c0698ca103b60d1422f823b21520c1649686d9128d08ee1a28343088624b436884e11295076e0b28ca103b6252436a86d7128a251c4968903041b0d042a683cd06d1076e65080d301e601a44d4416580d2034c650834502ca076c27e80f30c42275a0edc163044601a4474876703b623dc22f846111ce23841068869127e08ea106c06911d2076c47b8163068a0d0c34180690446058c0ed88f708c2238422f88e70476059403481db11ee088c0b1845f11ce083445b81671982034c30c869b0caa233469782a4841b01a40698ca10c4a3fbc34d88f30c9e1b3447d41db81a63274034857d111205940b1822301a6076c0b2822301a634ba0edc12d041905961118031003a0594182830f03b60bc41798194861f088c0188165003a0c1483f82a100d223a40698c9d061e22dc30a84df11e60f5e3bb8d7c861f0bc417688f70afa2222182c06902ca23a40b081630446034c650833d06820c1447b860f03b6327433486650afa15ec6678889061e23cc36988e708ba238426f817d10d214b466983d711d614e446f43d78a0213442ad84e5079a1eac643871907260f5c77e44df91d205841a28031003a0d0445b8193201614ec3b688eb0f5e149c26884e4861f0c140ed816502c60e14018801d061e118c30e8e8d1ba6064a187c06902ca058c111845d11c20c3c3ea8d7b150a22da187c031003a1ffc85d41db80d2059465089d303b63a343b241db806200740ed430582ca058c111806908be118447388e111de01a4018801d060a106c4798da121810c16034830f0477106c479416582c6088c03480d319420d140b2823b08be188434d88e709ee193c47d86cd11de1504479423b80d2034c65089d711ee3274334834519a613dc30d863111e505960b1822300d2034c6508385068a0594179876713ae36142f88463079a237a0b2c06901a607ac4444163844601a40698031003a058c0b288f70d3e0bc4179823b031a06546db88ee847701a40b288f701a61a7c179888905e222dc6c9823b11d1059603480d319420c140b280f311d23ccc26f41659942034c18286ef180a01a43e1844311d21ffc434816702ca1ec23ffc55311bd1f0e65080d3060a1bbc602866300d2274c52880691942034c3318c9d13fe1f0c4eb88e88f8715f40b387b191120bb445b43059942034c602866300d200c400e830513a61ec452889d720fd1ec665080d30cc601a44e988f30da6239c46f83cd0be10c1665080d3180a0d143b38777060a32840698767180a00c400e900d20fd1dde018801d0a82153c83f476780d223ba3b2cca1006200744eb88df0aa6064a0b1c0d319423cd40b147518dbe21e2377cccb0cce331a36fcdbd121117be1a183411459140e069824482c7088c0698ca1006200740b185ef0d3e0bc417986df0a0606543108db7139a1a62281c0d30d3e0bcc65086ef11361b64449850311311bbe0f081f08dbf17bc11180d30d3e0bcc01882f102c6328400e818d1b261b7c1188031003a0634432823b10e91b7e44d88610d9e227c44c8f310ec917be0b185ee8db732844b086cf12d201a44e9889d0cea1b6c36ec22d050d1b6e19285b91c6519d644e823110f917be650806913a62a24281893c8bd318a427e453781a616e436f44d981a625c211ec2ed0669058e1118163047a14dc26c82ed1fdd136629b84d91192034c221894910fa059c66385e9232e0fa448e45e9868617a430e83ea8bd320a4063891c88870d14221453781a60d1429b861b135613da29bc031003a3a340c984d99b7a243211ec1630062007411e84d9032a06443ea854f12b51366018801d13aa3a340c6423d81a60d14777823d0887186c27e423d82c6252444e80d3119208ee0b481f183ce332a0b1c22301a60d0c34f86190d32195417882f3047607c40b1823d118224b4819881f07e6031c48a423d85e20bcc018801d0c3207c40ca823d118a)) (q (ReplayFast.packedGroup 6 0x2074143882686af105c40d83571031105e2218357082e244a221c921083a24421bbc7010de60fec2218377124210844944443903a209c20a881a87f70e141a1837d0682101420480e109450f361a1834101c210321c8c06506dd0dde20c841712710d5e209840f10390c4e5208904861f168c7a0430592c220444a442ef868a181c307860909fa251a16dc47512550b261c48f10855b0c948b142878836194a125c2bf167509163648312843b0eac8aa41b1843a06c2111c619072108361ef8f9480c70ec403141ed87762eea009c7470025076e1d88356839f00f4858418184b242fa0b4c38920b5059603a836a82c71064412412d879e02d207cc9e310ea21940b48860818b04ec63240918122203c41980c5117502460488839018e201a07bc18101e5030e42480c3104d034e12d80f881430d141a089050a7621aa048c0a11176030c40c4069825a044407b816502c602440ed806907da07b2034cca1012201a409681630d96088a034c12d01ee058c03488b70186032440a919711c102460b1816501ee04b4088806901a632841c28345006200741a1802f0c32073c1228e1b0d06195408681150122092c49f820d1f01092e26f88ee848b073c1a283430d06073c22d80f72066058c09680691942044411dc335133904560898c21022a301a0e7c0f70c3204b408880d3070e0df434f86991c4623420b2c16501ee18641c6416581ee04b408880d3070a05948cb8469039e04b40b1822381ee05948cb88c9019224720b2c163025a0594096811101ee076c06981cf839e32720edc38506860ba423441cf9942199c64b41659052030c46441639d1a03de03480d31942092c07b81db048a274a07bc163005e04b40888385050e0434125806901a632841a2834111e605944e988f70a3a327412986090cca199c36989f311ce03dc428877f064e460424885a10b72238c35f8a650bf2067c27b88e90ee213440bf8ce71a061ed41fd837682cb01a44798163071a18941e6416384963284034823b02c6140c4774163994204b4143824b0886058c36788dd054e0594187863119a505960e78ca1005e04b40888385050e04341778c6882c732842218069047600bc0968111070a0a1c086801d055a058c1118343237a05920b1c16302590ab609680d302c61a7a143c12d00d2034c650828704760ab4221865505923dcc0e78164855b32840348287047604b406988f311f61b1c47b865505923dcc18288b6847708ec5f2428780d232841a2834312c60a1c1568a7111e629d447b42ad825a04440698385003a188c232869f05be02448b74287825a04441568d38849704b408880691942076c12588f311ee1b1c36988fb11ce0ab469c812d022201a41258ca103b623dc47986d311ce1b1c47d82ad01a6274c64e86670cd20e1407b88510efe12442ee84cb08d204b4088806903b6092c47b8ca111e61b1c47d80d3193a19a433386d311ce0ab407b8851064e124435f85f906860fc207bc8cd02220e141a180f718e231d416d82f88497328419a8ca103b6110c096811114e20ab426c8d3900d2274c06983d30bda16e417c8fc509c217e4143822f14be09dc12544e1825a044403482f9055a0e1470d862b08d2234226cc12d022232840ed8a7108860ab469c84d903b604b4088806905f2202226cc12d022232840ed8a7108860f5c156c385005e043415681088887260436a86cf12d10f5e0888385068631a416dc7c908d1076e096811101a632841c2802f03b60f3431282c9021a0e341eb86cf04760bbc63482db08b620ac20f891e85df044400e809105de0cd21ebc625071a04b4088806901a6328400e88fb0d9a239c1eb809105de1a7c47c845b102a107c47043d7805e04b4088838501a60b24086849a879b01a40e788b7079a0fb4470841f082220547f588e2879b3284034812d079a23ec36688e708b60c121e6c64f1c36188c182c0c911c1073e65083430d9e073c096811101a60e1400e802f060a1a7c8b7809105be04344684305825a04441c28465061e04441c2802f03da34f40848d37060a0f3445a80c9119d0f361538a8a860b213c064885483db247c06488ca83b704b40348ca111e6076c0f6816388b6246c0b18ca1025a01a447981db08b6246c16d80c5104d0b6e312834506861a0c47c42c98c4a195416d869a83db0d0c8de80d30d3e04b40888387003a0df40f68e2302ca088e177809118d107b648d80d3025a1a64312816283b708ec3278e1b0c4618940b2c91b02c70324463412d80d232841a2834302c6059409681db03da088c2708031003a274c16489170325088e0698ca103b601a4111834509ee18844e98165048b0914538422383da076c096816502c6088c0348ca1068a00c400e8341032606546da83cd0daa0c144f989490a4e326a182c6d9068a0d046da845f05e60c14497852713650f360f6812d006200740ca8165044632841e682f306690f361a28341025a00740f68031032636d40ed894f128e1344463861502c2059403480d31942274c53889610c2617c43b683cd0f5e2904272423d868a40a20f6c23d01a632840ed822302c605940f68c9d025a060c0be86db0daa251c2be889a847b034c65081db00d2088c0b1816503da04b452f823d031219d436a8231113508f6018801d20fe0cd20edc12d01a600c400e823d03b6) (ReplayFast.packedGroup 6 0x3764762908b09a2183c27287af0fe201a43628387070a0d0c70d86470cc219cc37883f10ddd0ff6034838706fa174c3558e1a8697028436083cd06260e1c1c28031003a00bc10980550322064c83f820104860b5c086834b022616e48bb411381420f441a08ceb185a33d40898f8c8697158c0e7839706963c620e7c0a107a201a41c38385067a309c6398e1b039e19843568cf086970e1c1c287990f52389c351917680ab02841e880690d8a0d046408cc3198a176c1c98ccd0782141428387950f321e4c6ec87630f521e1c762908b046e3f74713860f0c920c2427287ab0fe61dbc354805507fa0d2a237c19103e111a60fb81fb198107c60fb81f0882301a41a283430cfa33021e6c501014211a429586c10a6d0e76034838723721672189c1df014201a41c381eb062605140f543138a7e166a136c069068a0d0c33e426b81421b042a1823c848b0e1c2cd8145a37201a2068c0771f4d02864848069028a02843808244814324241a2834104da14ec0688525062602842c7861e814309b448481b301a214941a283410a760c4c4858145121e028403486c5121a192413587050c3a237a188c0690c52060c8ba426d84da0344292890900d21b141a0886b12162874296890512062a341298fb5114a243c2d085d70622187c486864908223cda136c90900d21c0413682458dfe09121bdc22f11e5051648480690dd61bc413540d18682324c64d80d1028a32641e6909c828b034409c890900d2179c64a85e1193a176c64f834119260cf40a284a909820f1c64b879320fa35246328edf0286311a0a2c0d102722424034834119260e141a1837d06f61e4c6a48edf188e0514204849d12021bac4d0437b8682324c48480690bb6327c1ce85e707823252068c90900d2178464e85db193e158c1a08c93073a179c64a8385004a0df43b88c470146084c2388dd906f6034425186a31e5103461a08c93073a242403486c5070a0df425486ff0de21c1426083c7094e265464b879307ee237c8468787067e214c485881704de2eb428380d10ef90dee19e890900d2179c2ed8c9f192a178464e85630ee2311c1a08c93073a11c41bd837d004a028c109846f08f61e3c1e3447186fa009448480690bb6327c2f38c950bc232742b18771188e028c109834119260e741c287950a260f0c254847088f732641a1834108f211ec4c5447199320df4012890900d2176c64f85e7192a178464e85630ee2311c05182130682324c1ce833d08e20f1c42c87950f320dec3d4847b1c4d11c664c837d004a242403485db193e179c64a85e1193a158c3b88c470146084c1a1834108de11c436e82da88e30d046498c9f073a0cf435185a906f61f2a237cc99070a00bc237842b08e2217c6328e6b021d1dc61a08c93073a0e1419e837d00a608646ae8fbb0e623524351837b0f260f0c254846f094632623a8c75111dd0a9674c82a48edb151445643f380d20d0c31183f30cf6386a0b1c16312ad1d9e03b855306dd1d963568e1a8ea308bc456474d928a22544a646c187a21b02173c2e71bc91d1e1738e9882cb0f3c0b24665a07e03cc332472980ea0dba38cc1a30b991116377891d1096111449e46ef93be25ec41c46df84b238e236eced108191b6e1a2834108d236d417e427b86860d0413d8729050e24e42078f831251187e1a2861e854f23ac15388d68cab195415b452b8a5614b4294894e89ef188427b46c18aa2298a27bc34509ed1a7e1a0836906d601dc2ab42b78c32386a152c2a5119a0adc45a42f385e637920b2c34102c91a6e4ee89448d330e141be86ad093908f6079823d207d049e09390b48d071c141bb467584ae096c199466581f232022adc55b0e1e328223bc9651296232c877887e85b711dc4a082db10bd11de23b885908e6215a23bc47708fa248232dc38506fa0fec24e4613868a0d0c3094611870a1842329c8bb083e203a316c60904de453c31946118c4e45a22a7c2ed1bc90ace32d88011ff6367c159426d8dd601a2135c26b1201091646f8901121e0914135c90b133624041a0841b11fa40c44cf42458da2328437b890d048a0a8415d8e89117109163688ca10dee243412287fd0e2e1fdc3d686490c2223f4797826b04da21ac40b854f1fd109167ff824508da11cc42983cd11fd1876208830f0c3a2292208c0690d8a18241a283430fee1eb420888fd0c4e0fac6c284410af219ba30ec3090c9201a4362834306823ffc353846d0b4210147ac88ff08fa214a30ac3430c4e463a208c411083e1d3227bc58f0a8613da20ec34506821072309c6250c090ade15b88848c0f193c30c8e668be33a4c46c455b8ab623ba13dc2870e523fac20d827a8bdb182c29386328bd30d0c360457d8c460d0c23083f28af7231c0b3894689bf0d141a084df0a3515164ae85a3129914ae4a3852b128514e61a283410a72146c2ef83688a8324bc20a89248a7f0d042f085e506d114de43d852710e913660c484d88a3b0e1c2cb8edd0b35140e1c3834506860df4711860489c3256c46282bb11dd137e1c3801d005600941be802f068206b459085c8888701a43628345068223144ab893b0a4a36d422144d9868a17a2248c345068643f2147c303051d11d60b1892688d3255c221c94d0a4e251220ec1a50a7e147a20bc25904be074a143c729050e107c20e8938850f))))) (q (q (q (ReplayFast.packedGroup 6 0xe1c1a28341033e015444d889d073a166c56f83110c12150c314886106da13ec0ce82711bb601940b08d9a80ab067c0f680a100d201541e885d70bc216446858cf3070e3c640c4879519021c943aa873d1ab230aa0c4cf190f2a1d547eb405581de0e1c0f6859703123a5c077838703da165c24886470c52067c00e82a105c20bb485a850307ae07b402a80690d8a212441b862d109507b603491b90381073e1a0836f014104b601b8ddf223103be07781110626028403483410382067c0e783d10d821784096836d011e01d48dc8883073a40fc4059175018e0e9a0e7c1c1033e03bc02a8069070e0e141a181cf0b2e166c07a87110e8e411c23140f58c2a02840b280f50ca6231a07ac08f00d21b140f6891b123a18345e187dd0f5a082c74c874702620a8416e88e101ea0a3c467420b80d21b142208f8f0cee19bc15d86470c9223846c1891e83db02840b2806906860d0430b80c7105207b47c784050ba107b60508165011e01a43628e990e8e04c415082dd102a03d41478812839f03bc2be81c100d21a343458313014204dc0478883111e031c7c3880a8383015464e40ef80aa03bc64e819f879a0c4c28080a1033e1b042c88a26833f0f3429280a1048a1e9c0ccc07718bd03be0778055193a05ae03483430bc205ac04883f102ff0e1c31186270b2d05ae7c380a081df02841a0872900aa342403491b901420e1c07b83d101de165a07bc34106d20282061c0c3118d0156050834100aa03dc1e88e56825b0d046798ce71f1a30aa07bc0550af20c4c05083451132136446280f709fa189c48c80c71f0e209207bc57900aa255c189889909b203dc3d38879033a05ac46280690d8a2f0c3f1874f0fb61fcc3d9826909ba0584279893b0382019409686630b061f1c211817f11de1d4415185f082ff140403486c506521ba411b895d0a8a0c3c2fa8508825b23140508069068a0d0c4ad82af058e23644228963011e04b4383416b918a01a43628bc30fc61d3c43c8269068a187c0798d8502c2246449d81c1018e0a8427080651a66209207bc0a10a9603da089c38508c61d1a077c0a1079e1844143405582fe0f3405080690d8a066418a8957128a182c268805509ca1e943ee900f178618cc43c88c504c609cc03b817d039a03bc412405582fe06644ad831500aa0f342bc8501070a0584108808f02d6155c66981130cda119c67d416b833205fc18a80550af20584108808f108a256c1898501014201a41c281b300ee044c388893508ce0ca42238cd117e205ac11c419981420f441a0836b014201d40cc80690bb60f4402a8313033e07b410581cf068215e405083d10466325416887931a92311c3f78c9284670d0405083d10516029439f82c1192a0b0c606420b80aa320a0f6c68300d1067e0cc80690bb6327a0ccc3cd193505fe02a83cd0a0201a41c3837d0332067c6698cd70bb6172435786e7071a322c0bf89350d0e321c2568cd0833f05fc0cc866300aa0f342bc83130a02028403486c50682082c11986c10dca1bf40cf828b03da0f04196832b0f2a1e646ec87630b02160c11a85671bd21ecc3dc87db0ff617b435389648467140434f80a0841701a41c3837d19e633d42ed85c90d561ba44008613220623ba0ccc663062602840cc83d1039f2ef464a419980aa0f342bc83130a0201a43628957128a2264268860b033221e4089900f0fc61ebc27281610d3640240dbc625071a156a0ccc60b00d21b1442d88c517861f8c3d7820b09c903460508387070a00ac068417f81420f3c1f9827a80ab09b41e68501014201a43628055039e1b0411982e7033e06dc18283cd01421b040b08579062601a4362826f05de1f6c3d987f305ae21d443e886302fe066412882ad1e6e21fa16bc19d1bd214242b2857f0f7e35b483741b78a020f3402a81cf05ce08cc05086c105420c4c03486c5128e21ec479889b1bd206dc2bd87bb05ae1c5c46d83030661067e1e6819f06f621ea0cfc0690d8a067c182c8e912da21a20cfc19f00d21b14117826f10ea17b4841817e85cf08cc0508501079a01540e786c106260b9c10987790b4202841e8816106823d3c53780a506d50bbe03486c5060a0bbc31942e78a020f3402a81cf05ce02841e88c9485cf168418982d107fa1e52119c0a10a020f3402a81cf0d820f4418980690de608cc2ed834b0652110c67a82d10f2a1e6439287631e3608dc11c81b905cd110e19485a3046e1d741fec7551d610d2e15080690d8a227c170847685cf30b45fb80a514dd0b461a08f1920a20f02119c0690de60ca405083d10af20e1c1be834119ce17ac67985d30726084c7f183c0839f326c18a80a100d208cc16881ce84670c541198557014201dc2bc8385005e0d2c173810d0226119c46888448227044c050434b814201a438882f9079e023c05a4233814201a417081cf8e22044e1e7869e80ab0a841e6850101420e1c1be8055022632042ab8077088609dc0e681a30b9a08cc666411380aa0c5415083cd06261404089855702fa110a089c315040202841a08ce71856044c0d980771cfe2fd2089c201070a00c400e802f032641fc16b810d07ae211202ac3cd062601a40898c8100aa176c10b8ccc822700c405086c10a020d2c15083cd06260e1400e802f0322064c83f820104860b5c08683fd0226158c0e78f190f2a) (q (ReplayFast.packedGroup 6 0x1e8a077c393007a03ba0cfc04d1819058e78c879502771c943aa8d5881ff00742ea8d65238e058a007c215051a10ac09d8e9d0e621d043aa800f01fd06761978af2819b1e543cf83c8809b01340ce8c9280131e543c987391a9203340048d5c833b3db4623400f801e075a0cccedb1ebd062632f829c82ff109c256844c809b01340528be282d70f8c2d540fb803a15b46b285d5077201f488680fb238e14342cb8e7922be1d5a0b3c6af0f15059675f813c82c708247844145865e08e208ec32f1549044e01b8c0c81df03bc606404d809a324a07dc01d0ada0ee403f91cb1d0503e609c814301f6319207bc4cb155d03d62fe843e81df079482440e9842e06e40f0910881a3069429a8d8e81870f7c1f08e9f1dcd02865b78b6b082a2da2048c7df0bee17b41278f3e80d3381c0584055803a06a40d7803280631b8c113402f803a28cc8a586be80573dac6c790da804b2c4458785291521007601280a100d20e1c1a18341005e007437f83cf06d2151c2cb803108da1014015809119d100ae0188069004a007437f83870dda0df40508341079e0da429e85c909520cf401583f919d633844ae84791df100c60348025003a02841a083cf06d218d41a1803107d6130464c4031805601a4012801d0dfe02840b2882508262462015c069004a007437f83870dda0df40508341079e0da429e85c90c6a00bc1c283430056102412f8e1b0cc241ac3b68c9e8057009400e80690dfe249a00ec031004a0284034802b0a9a18d402a801d124e24d41a1840f0f92246202ac06906860d04202876507f500ae0188025014201a41a2834306820da41e8802b080a0fec20486af04b2146c3218c9b0c361d32015c02500560d0c17483568063009405083410ecd007601280a100d200c400e83410a8e18d40c98e1b0d3201546618cc901230fe4493405580d2009431a80a10a8e0d0c04883f100a9024645e892302ce21ba02ac9dd125a103c48a402f804a028402a853d00d21be437183fb0cb6195437b86fb070a0d141a1802f056e19f41f9867b06ae02443b68f4305b6043c67c8c77191604744228fbf0549024603480250dee0e1c371837d0142015429e85c90df20fec32d834119fe33ac2558d0480ab01a401286f90dc60fec01583f306ad00ae0508387070a00ac03a8fa6804b02841c383410186024402a8025079e03442cb853306d1034602a80c300d20d141a085d70bc2146a012c0550122009406180690e221c2c2f0825280ab024401280c3014201a402a853f0e21015606180a100d214fc02a80a102ca20844a78025012201a438485ef08322492048c1450185009603480252372030a012c0c3014201a41c380d10de6166c2cb80ef01ea03dc0128199147500960688387018601a4379859701de03d42cd86f501420d1400e802b004a00bc1a0851b16421aac12f82571c3605fc08980e9012103de0688387018601a4379859701de03d42cd86f5070a0d141a080f70a361aac70d817f08c633ec089844481ef015403480d10de6253207ac0c30af2015405080690d8a0d141a1852509de14cc4b1894f12a2230c46b864b055e4542068c0c30af201a41c380d10a4a17842cd85970e0e03bc07a816a81df09d41c3859b05c21472068c0f7014201a41e883cf0e0d030e0508069018614e402a80ef12a2030c05083d100d20e141a080f90e0a24bc068884308ce111c6718cef1e2e2fc403a837681a301a438280d1112e028404789ef06ed03e602a894f01de254430480c301a2225c05086c110ee0f4403486c511d608bc45580f90de20acc2dc892f11ae17ac154864b0a4a150c6ed89430fba31b43d688c30ce6111c2a7884281f301544758951129e0284360887704e201a4362834112a61c2c18480f905820cc43c0905f0fbe403c4a140f98142225c1e883411086023c64a8c930fa63032077c0c300aa034444b894f01421b0443b827100d21b1427b86e50dfa250c4a9900f0fca1c5c07782f3108503be47580690d8a3cb4153822f1d2622aa068c0a10d823274018801d03be09ac23740c380aa0284061841d1299030e061805501a20284299894c8187030c018801d032203bc18a882d199503be061801d006206440348345068603bc665867d191e07a444c40ef81860074018819100d20d141a180ef0c4a402433e8247036e09e42f481f11016223c20f889a81df030c00e8031032203e420882a108d22262068c0c300d20d141a080d1047a0bf407781630cca0c5428d84df0d56184a0b1c0551299030e050834501860f3c0b1836700ea06246c282868313030c0b180a9014202ac1b3807706820bf40778ce718560e7c62a4163818601540b1894f01420f3c4978343068215042108f831041058e06180a1079e00c400e841d039e14cc0c4819317c631f40dc89dd10e9030e050834106d632540ef83410186023c0ce8c2507263bcc64a80c3011e0d040ef80a1033a30941c9807500aa058a0cec111014201d404387230e4a1e1c3ca819f00aa0e4c19f872d077d030e0ce80a100ea01a41a183410122030c1f883ed0c463bac2028474833b067464a41b780d206dc388419d81420d040ce836a833f0d04649419d8682324c1c980a100ea01540c484a9077e1e4c3c3816382c60cfa0c4c3430f9209ea077c6db1a1101560e081ed01de0c4c05080690d8a) (ReplayFast.packedGroup 6 0x3fe414c402d805a02645f1415da2662ad208ec447154500b604c802d016503261b98e02811b051c1d885190b6a0592016c099023601f474f802d00be0bcc046811d023600b403e8e9f00be0bcc04685d701320744064411da08216d46ee84952345023604c811b00fa3a7c016805f05e615b4046818702ba05fc0f7815e811b01f474f805f05e60e1408e808d1e110bce1d885110eae0d7c32c91ae82ff16646d1905482bf074419f415d823601f474f83b1013215b435782f30a2e019c34285970c361c1c24391a2823b017c03e8e9f076215b41c2815f06d500b604c802d0baa07442eb811b00fa3a7c21c80c989960cdc899847710122a8a016c11b00fa3a7c21d843d013205fc0168db303a2032408e86210c4e44cc0ae82b99e4e31420aec37315721124556411d8192046c03e8e9f005a3a14269807d1d3e10e41d8856d08760dec12f84071dc5032604c811b00fa3a7c21e843b005a36cc0e8817f01921884313913315a2325a064c11b013201f474f843d087600b46d98fa31d0900b608d817f076215b403e8e9f087202642cb802d02ba3a1434286230c4a44fc0e89133157a032454e402d8ada046c2cb811100fa3a7c21c83b1013200b4342862508f2132c19b81d1023a06f45528ac3153a0ae486f411d866e06e42378d2b023a3372237d04f191a2a6c15c8aa282ff0ec42b6811b00fa3a7c21d843d08720264237859920aa36cc31086631d0a3e8c0bf446f823601f404c847508de317c19fc08f067d11d623a811b076215b403e8e9f087202642cb815d1d0a1a14312913f03a2023c52e447793b632820aec3b10a2e136c0ae837a88eb046c03e8e9f08720ec404c856d011e11d42ca802d0d0a189423b84799c86144410f8a330ead11de0e88a5c805b0ec421e869d1d0a1e8428b84db1c3a1734016809f020d11d608d807d011e15b404c859708de317c19f417f8ada10ec7428db309a6173410984750732012c04b87310e661e7c38f8d671a0605fc67d447598a20b046294471864e3c8a237c4ef09d211a67428e9e888f2b1c3658ac8888b0dcc55a444389320d7a220cdf7078d07d61fb847e83e712ec036411b813202d207bc37101ed026664a8c7d01320294606803f03e6026403f81f5047a319464b9145023507d660681f50e4a1e54208cdc7193107ce04c83f5009a3cec0f981431c0a084c64d8def181907ce64b8c0d1932410c0fa4099992a311c21080b100fa010479d841107aa44a411e839918fa326c6418c99037607cc0628215013110462108f3b19360e642088c65019a325a208c245192e31f464c81bb078a1e643b1841088470104093442186260134651415f8bae15b44da83b1070a165c33c815f087e0f7c771441f8c36190a20ec7631cc51056104859e8827363c2e5441183c23f22207d03706561afc3c543fd840640ea1fdc1f10f050fe6340843e87eb10cc12343f3848e3e7c15b43eb8d561c1a1ebc1771b6639721cec60107ba02f486b40138076004a029c053073903fe6f880fe879b091c218828f079313b427a91cc84db39b47ce40c18a7a0d22009c1b91f560304009873280cf05dc13640138026019a1d3c4af18750e763c48e7c8727080c19b413f827e05047fe8e1120e640ea1c7c5b9092e3dda1c2d03707090e3658f8231171244c45c5438785c60c5c7d6822082bf10fc0af83e300650e168a6843f0bfa13ea1bec6e71e450b1e1638faa86f745042e64377865628ca1b5c59701eb07c407a869c868f175c03e8205068e2bcc1da84ca86af175c2c8902c86ab427c643434b8326135c525434795f22bc46ca81f10f0601dc00d434580ee2bc21a1c03306830f8c05f433fa26627c219ec6af0986128a198c3b900fe16e4017832700d10cb612381870ee90cae12d8d8f12610c562b68ea10bae3dc433c911d0b3216ac21d813286270c1464a431184063972187c3b9227a091a0d5c1ab02790c265358a34860b0d1c02643038406434217ec24701610bce2b685d70b910bbe2eb84ce85c3080c170428f8bae0a3a176c0191ef10ab62b882ac80ab015459042e987be1012173c7950e4a271a170c5d71f210b6e21881ae85af19e438442d18ada387a013c12908664394233858d004e3a8a163c735042a448a161d0d51d450b0621384ad1c7a0f1215bc56d21d6091a066c0cd0781056e2b68177076a16740d782f10d2610d40ad819482cf0ed40b342b38bae0cda0bbc3b502ed0ab621b81ae854f0edc87c42a584562c9a0bbc4370aea06ba07fc56d0baa091c07f8f6f02ed0a3e2b68e7885170eec059428780fa0a0e21683b7035d01b67e1806c84f7024c88342798442172a13ac4a305fe1272139c2171dad09c61da81f104d909be4d2833906323812136c3b51ac606ba0bbc6970b2d01360268c92803b00740bb4187803a061a135c01d1d0d054600e815084d300746ff4263803a4062129c01d1c4106ae00e81aa81c700740714251803a467206ac01d01a9093e00e8354848f00746b24245803a3a9211ec01d221908ce00e9100844f007475a4211803a3a42105c01d0b8d07c600e865083db007478f41a7803a069a0f4c01d1d75075e00e8d5a839f00744c841c1803a0fd20dbc01d1a5906be00e838e82e300740b84033803a00ca0d4c6af0991067e0fb828281df125c017404d809a03bc0cf41a58406))) (q (ReplayFast.packedGroup 6 0x37e2b68d44818f175c0168101037901be09b806e811b2bac57182a315e501be2b680c700de164c01680ef016a010c0e38da7032a00a44da807707623edc2eb80df01ea023405840df80de0ec401680ef016a071c03b8fb70b6a070c85780b080df03bc06381d51b4202d4058805900ee380c1d88fb7005a071c6d381c30ada01fc1df8d3b05fe0cdc1838e1d0806037c22284b31e4605c403782be83e728dc51482a31435075607780c7005a040405a807712ea06f61d881bc81df031c1d8802d01de175c2c9801b0f0607c400b8029032103be06381d52006075401680c7016a010c02c807b07da0ec42b680ef0f06193c2e4834f099e0d22077c02d016a010c06380ef03aa0ec42b682ed032600a40ac89b501ea0cdc0588289077e3afc072826083ab00b405a80590086031c077879d03aa3a241798685020219e430284ff016201fc8b2856d003a0f8c4da41d5805a02d41d8856d018e1a1408086790c0a010c07784ff0f3a064c0148159136a019c1ef81d50c0e088c37c86430b9e0954110809f175627647ba8d29195907561f684c9069103be08083b1010206f41fd8081076215b41768ea31c9207c40af8107070a03bc0ea85ce837b15b434286791d0a057c8654173878e321a063c137018d048e5b5822d1651031e78785d7016a00b40638e89024605cc19b81bc82e7016402187bd02e601dc6018e03222600ca0dec79d0bae0164016804300f60fb40de824b056a0b2c0f981f9226907ce0f98a3085970cbc4fd42b5889a34345008a030a5a2782125c79d19220ad412585b513da334a125c2ef141208ac4f341bd87da1e742eb856d03be0ad40de832f168e25ba0dec79d1a1a27b42da834f08ea0b2c12581bd031226d2165c96f059628e20dec2a9037911d64fa8a60837b27941178a0682473c3c2eb8337018e3a2478785d7076202d409187bd00ee3edc2da85b3037a2c7c23b8b711cee11d223bc22d08ea1b3c59642ef845a283c36a8a10837b06f46484123818e3a2478785d7016a01640168043076201ec09182ef08ee0c1c03485b9089511de23b83070895048e1d88c911a1a048c4f685b3069e133c52790d909650ad66438c91097a125c1e342af89222d7c59e82b516a5031e01680b51e1e175c1d88337060e02c406382af038e01dc7db85b50b66023403484cb1bc2113c6438c9123624382157c3070bae0cdc016801b03be091c2678189089e321c64891b121c20e3c15740c7860e175c12284cf07da12cc06343bf87620e1483342af94ae286451282af077d12be51b89f1045e2832255c8011ff20a5a1dfcc8719160e541df84978f2a1c940438c20851b15b4264919f0d5e027c1464495988234ac72c8d248897112c87044919486288c1578a16889f113c5098a1f0552285223fcb37166a2ce223dc7d717ae2b1223bc05908ed11e64f58a5714aa29645279187141511de1d885b31aee0d7a23acb2f045a2dca237c3b107fe10d41af85b3094d11360f18c90889728f45368a68889310dc8444447876216cc8bd835e888b03942634443876216cc221442582821faa162c4cf066e12cc15f8309058a289220ccb23038a2f3c3658b7a857f0afc64342d785ae39ec38442bb85762d5c5b242bb88320aec1578b5888332cfc1548b4887af06b411085ce877b1c443558e7a874f0e0c2e7437b882e0dec0e94385864e0c8c2e7437b9a761c621b5cc35074e30da158c2b1140a27dc4fc433f979a2f243678b7885e727c48558a66857f322c64884b506110ae62b6802900cd031e5238973018e2862146c3b10b920d3c253424b908e20ec20c880284670dcc1ac41bd837a048e08f8123187d07ce15f8a4882db05b4573824b16960aac5ad41ef985e341c6b58d00837b290c4fe82bf145d05b61948d8715cd046e17f8ea91c05026610a809780960e8c5df872f012d00b664a804d023601f4016823d07623a7c217809905e608cc1474099813231f2007c1e3001d026604c8be3023600b40f7856d040e434426e911d00fa08f464d8c99037a00ec0f0816d0e921e641de8ca083df046c03e8e9f0ada00b481581890132074411e81ef03e606f40f0833705722f541468ca08573324486983351bf10a3619a8a9e83e707bc08d807d1d3e15b4016902b031202640e881b9066e32346328cbf051a0cbc54f41ef813207442eb8c9b037a11120b7c6930b3900b60168c7c822f197c14c402d805a0132064c6930c0900b604c80b30132046c01681ef0192081c08b856d00fa0ed40d7843502ee44748208be70a02145c3028693208a13741e387990e2a2fd40dd852e819300b40f7811b040e032408bc56d00fa0ed40d7843507ad032606482b9023600b4103911d03de032404c8c0119f615b403e83b5035e10d40bb90410a02145c3028693208a137429787150f320f1c4ed8d00819300ec08d856d00fa07bc1da81af084a0914016911d040e03240f981bd1f66316462184bb00da380408b800b0f2a1e5c3cf87450e3e112c22690650cc6031c82284dd02dd07ce62a8d0d009607ca064c099023600b40f7856d00fa0ed40d7843502ee081c02f90410a2e1814349859b0b6a377424a80c883df02645f1804d192e046c016911d00fa3a7c1798099099607ba179c3b10ada1754288913c83df447482781d12266081c0f08a90805b00b4026415f9002) (q (ReplayFast.packedGroup 6 0x5c43f486810e7a411403485b90242198424a82d9052a31a452740ed805a01bc101807b05c2046206fc56d0d020a4c22440c782fe07941b540bb9616263203dc07b005a15b4196816f018626d203dc02d002e01bc101911b076215b405d807b038e05d44d2833906360c642e990670162070c0e38059049e46141ac407b805a01bc101911b09ea02ec8cc801700860ec42b680c704ba095418d83170ba601641f680ed00f60d3c06a40c59932031462340c7805a01bc1018017223613d405d91990996123c19c8fe104fe00a474f80c70b560f7c1ed8348818f18044e78aee817700b40378203002e02ec0c1817501be03bc6e580c681df1a0414982f681bf00b40ba83b10ada037c340858f1c960e9c06340df805a080c0ba818305ee372c0e040c380fa02c205dc02d00de080c88d84cb096602ec2c78184817700b40378203002e446c08084f501de35e405d825d03aa12cc26580590342030c08282f681870ec4016806f0406446c74f80171e4a037c12e8d79008604042b6831d0526174c2d580c307b6035626580ed069102ee016810109ea03bc0ea8203076201642b680d50d02163c72585ab035a173c13080bb053e05ec1c182271dd905ee2b680a507ad0356016810109ea010c07781d50406446c25984cb00b206340d0817b020a038c1f680d50691075602c804304060ec412a8fe1047e00a4144818d1d3e1a0421f83df1b7d070674f865f018d068644888e5046221c20c6c203031a0bdc014829f0cbe3a7a0cac4030176062a0c2cb79162608c456141718b3e007e34991a0802f00b4037817105c2133c00b802d00de080c080856d02e216642ce86930d0218141d883ff086a127c4da849d003e110a0b8c017005a0cb4059416f886a0d4a098c27d07f9046e09882fa82331f546be801a802f00b403782032236131c08c8017005a01bc101911b054215b42d080b500fa3a8402280b31d3e0b4c175848f21d21cf47928171091205d408d8d1f03822fbc65781bf0fae1b243698ad48237046c0308ac915422a445628ac70c120c3208dc47b00c3326c0df8be2802f00b403782032236131c08c802d00de080c2b680170b3a1a04030856d136a091c03e80ae802f01bc08c8017023605bc3408185087d05be08c801702360e2c016806f040602cc02f81950c020f8c113816f05ed0656037802d0406046400b811b0166017c1c583b1087e197c17b8227222608ca0b7c16b053d046e016806f0406446c2b689b500fa046a08cc02d00de080c080856d01023a7c21d843d1d0a16ac0b74017805a01bc101911b0ada04642ce86930d0206a400b8e9f00c310fc1ef83731c06005479e8061059a08fc8da81a0802f005c0148743032246d47914119805a01bc101911b02321a042c781d50b563a7c0c2c3df234602ca08cc02d00de080c88d8f2502323a7c27a80b3032a075c090818502ea105c0b841d78faa18fc17b82550cbe0a7a0eacff711d9046600b80290232053a0e0d04f096a32da0deca5314ce1b6451b41a98faa372400d417f897612d40f28c3c82d70c7c8334121963e1064553838d046207143698b8c811b2f345e586cb16f101be016806f1d4202341228132811b01bc016808d1d4201f474f820502020ec42b6831502660cdc26580ef087a13d40bf873d00ea01dc7db84b30b6a0482091c5b902450236016808d09ea01bc750810102d506562dc90fb146505ae0778132811b01bc03e8e9f005a081475083b10ada1cf42cc866303e2175c03a8783236a35f479e8e1d088e0232090c12315fd02362b685990bae0cdc088813303ae132c090816b03c602320b5c16b1a3e1b643668afb169a0aac5ae416b83c62bdc57682a315c904866438c8b05823222037c195056601ba063c059008600cc0b58e9e80df06542b683b104523864016806f09ea365c05a80590086040409b83370dbe0ccc05881d5038e0a040c6807b07da031c14b82b9099205346ee81210dd21f9c2e44121826e0c1c15887070b8a170a063c02d016213d408080c71d0a048414683ea820b089c1a08e9e817b02f408286ab05ad065605a802d00de06a474484f5020204dc0ca80ef0381065601680b1026e0c1c05a806f0352010c27a824904b205ec74481ef016204dc0ca80c702e106a605a802d00de13d408081bd0bae03bc09a9081035106f61838137147e02c409b830700de06f46bc81ef8ada0efc01683b109ea04040778247065a12ac51982c4837b00b4058807f026e0c1c03784f5020215b40f78595037a13fc1388a210992321c6948a5283df02d403780770ada02c41df802d026e0c1c02184f502020654321825903aa41540c6828d1cde294c0b682b91a52321a0eac04309ea04040bc80ef02e107062eb802d0f3a02c403f8247065a037c0c482c4835300b408084f501de16442eb80b10f3a01fc123832d01be06242658a21057d065638881a90e1105c603f805f0686091a08dc1ef19ed006600c906881eb46d413e837a81df020423440df80b20ec42d981c106bd01d62c983fb0035018e031811a80df00b403780ef016a01cc03a8593156e006a03ac06f01be03bc05a80751af6133c1d88fb70b6601cc09b8307066e27a42258cbe81df01bc05a807505e9037e037802d02020ec406f86850cf223e405a804300b201cc03a81931f6e380c30280290185) (ReplayFast.packedGroup 6 0x13d4034806700fe0392034c0170052163c016803500f603b408c8da102ea02c403e8ea100e201dc03981b700d2030c22f89c28233005c18980290b1e01ec0168595023604640588ea108be32a40c290df065e078c57a411b8b1e165434b8119899612cc0c240ed802e00a42c780b300f715b41dc824706ee1e2a034c4cb09662e6a014c017005a0c4c2b68029076a01a403d85d705a21abc11482130f1606b42e4873d051e0b842cf84d70a3e077c2ff829919b216bc0c9813700860dc415780da80f701a4016856d00f603b2086c0571f42041619b8131067103b61c9859c80d300a41da80170ada01a42eb86af0f16165a034c029023201fc11e8069005a043403d80170626091c1c784cf06d232a408280ec823300b42b6807b0e7a02c2086c56d0b2e01ee014802d065a00a4058802d076a15b403d40e5816215b403e806680d300b42b68069005a00a4196802d0ada039439e80ae81cb00b401483b50ada02bc03dc07d02de06ba014c56d0052175c03d859681ab3a6418382f319cd01ee01680e5008601ec01485d7002e15b427684f502f2035403f83b900ae0f341238033021a1e2a08ac25b06360c5c20940d5805a035403d410d8cb23a141f1843e81cb039403d41019ed6339a072c02d040a02d206fc2590816062a03dcf710051018607b8b048053005c1898ca9005200b403082051fb60cdc03d90df01be0cbc0f1810080f700a40168061040a15b439e8fdb09ea13b419b84cd1e4a037c07240618626005c03d8ced005215b401680b1022a165c1018337021a0cc403084a906d203b208ac24708620f22030c017005200b40588061048e10bc21885ab02090436189801719da0fd41238189199e0cbc2668b7905760cc43ea8418820b1f541b48d7d1af63ab203dc029005a15b42ce84ed00f5040657c86d315ed03960a784190f9e073a06fc56d1af21672014c061002e00b4189856d005201f475082050e7a02942658f25096632a40808489066e0e1c072847f01be11ec1158b1716321b1c58a40df80ee037a080c029005a12cc2b6873d0996005c6bc8369173e2dac36a8b9c805300b40808203066e040403080b1096600a4189801703be00b41018ced19ce132c642832f16f204141988418820b1f54082895f05750416197862f020a06cc0a287610ec61e443cc86e10cd60f1c68741058faa010c0c984d7098e04745bb852916e90406014856d0b3903de0f181e5184500a601684ed002e15b407b80290b2202c403f83b90ed600ba014c0f712be00b427a84ed00c2010c00b83130ada00a405883b900ae132c2598ca906621dac8e483391aaa071c83a40f7802e0da400b83131af2132c25980df1951030e1f080c280c3018405a802d1d4208141f980b281df344425d8d1481b7336c6118d2317d90186016856d00d2005c189836d01b633b42658061016612cc12390e901bd018601680b509960814792807d0626005c67680db06da03b42db802f236a12cc03080f681db01e406f81c51f79039687481ce81bf2e845cf86c71739036e00b802d06da13d48cc89d501b6132c2598357155e08c45b540db805a15b406d82050b35036e00b85310ada0c3c05740298faa466401482f7199d030e071840c80531f548cc816c802f00b400b8029076214443ab864f0baa15b449884f10202030c0c086af031e155c74686191efa46b430240c38baa0ec42b6851112621d5c2788e4302023c8c1be919b0dd2429c1de81c9031e10040cd4029802e17542b6802d09e2165a00bc0170052372c11e40298052005c01680c3079a445406ac2050161030e0168017020215b406183368053372c01440c99fea118a014c0c9076200b400b83d5020215b462489b5086210bc3e785ab051e1cf42ce8189099a00a40ef80d5025e045422740d5a1be05cc3ca87251842045404340c9805a005c080856d01870c0c7ed807b89ea1f3c17e406f891e46d413e8d3b07dd01a639e80b4805318ac71b401f885e0fc200bc02d02020ec42b6806f0406005c02c807b05c2007c267802902620ce418d83190452037c52d846f019100a601682e1099e0ec408080290d72037c034860507fe3f3a034c20304861a4c17b831f14b500a601682e1099e00a40e382031ffa0ec408082610806060403486930d02181421a819480d341148a4859e805300b402182031ffa0ff474581910052018c1d880590162051c75f826101ca100c6df40638406056c750401f8ada00b4037807b003e035409882e10966132c00b8065076245cc0618063063201a206acea105d61cf2061c13105c2080c0b0856d00363a2c3ea8da9059e0b8c39e90450b3e04346e88c6908f1007e037807b002e036c06a8059076201dc7db8e03003e0f7c74f82470185007e0168203020205c42da801f005a080c1d8856d0e7a02c4034813f02d6046a06ac02d00de036c03d825504ba03b4170801701de0fb406a40ef805a080c0218191005209742b6840707be26d206dc06f00f6005c06d8063805a080c1d8805920e6071c080856d00ee3edc7018063080205c42da806900fa40f439e83f91d3d036e016806f0406005c03d8ffd076201641fe826101de036c6df40ef805a005c03d806f04060fb47fe83fd04c203b417084cb069201ec016806f0406006c07682e10966132c00b8043076204042b680e10802)))) (q (q (ReplayFast.packedGroup 6 0x12d43628017099a1b1403d8bcd16660cbc8c98219040e3112057c017193d027e00b80b1009a12d464f809d878e0ecc02f86a5072a12d43c9809d09061dcc10985011bba3d941af4077842e01da04ec3b300be12d41d086a50f321e4c24187a90ee61404715835f06f207d203bc56b00ee3f5a03dcbcd21362de203bc7590b5101d615e80ba804b186401281a880e315bc291406f867e01bc36c86d117b901be19f8b870d9a2e0a034c389086210bc2d5859680cf2ec45da86c71765018e08b8297010206ba00bc017084101861bf913c80ab03ec07f403589e20c4200cd1b3003100b61d78180805709946a84029870234fa012ce8d1aae072400d4019805a00942eb805500c20c4c00b8369004a00a400c82230d1a175c0168595006a045466c802b19cd0156012801700520064374868d0bae00b42b683b90f421e2c2e484d700aa010c389833280ab005c012831300520064374856d0bae0ee43c5822306da01a46734019805a018c1898017004a175c2b683b900521a3400c80550cf2057c8a180f70d160da4582817d199e04dc18381f280ab006402a8067005a00942eb856d0626005c014868d22861a2c67380431496135c06a819080cf0c4c00b80250bae006402a836d0201018e01680250bae0064030c56d228602c202ac019002e00a4012868d0bae00b42b686e300aa010c03083b90b92135c744819280c300b400c80550086005c01480250dc6175c3428ff10c86064c12b825509ae09e202ac313002e00a401286e30df215b401685d70032450c346868b0cc602bc1dc87a1035a172477280f71c3a147c10980db1d120bb4123836d00aa099c09a879d1446285c1518a2e80ab084c072914d013e041c0888ce100aa2fe46918c3080ab0b046724019802e00a4012868d0d1600b402a807d1d420064068806100ce02cc0388063036d019e750807d0bae15b41dc85cd00c602740db406389da175c05e813280c313e400cc02d002e00942eb8029006a1654346801900c20da40154061805a01541898017005200942eb868b0ada059c75081110cc6046a00cc0170ada00942eb80290dc61e2c1bf802d0cf216ac0b385950d0a1a343458e890032037c3214055802e0da41898017005200942eb868d0b2a0182012c029005a009402a8ea105d60cda02ac02900c61a5c19b8024805700ac12b805480c7009401680b100fe019c031810d005a0c4c00b8029016201fc0338063004a0ee4111856d06da031c034806f00e9019e01680170052009405883b900fe019c03b807504fa09ba03bc3b90ada08a408240758b26006c172807480d303d47b540678b1e01ea031c56d09da13d4033405582b23a52012c02500aa01f411e802d008a01a4750824500c604ca02ac0250626005c01480550d2e08f407b83691116164c4834055804a0ed40348313002e00a4016856d016a010c058807f00ae030c7d08ca500aa038c0c38247086a070c0e3807701b205943028d8b2129038e0e181c700ae3e84061807f00860ed48398ebf02ca01dc3c284d71b6a171407185fb0bfe129c34e82031e1101561da80ed0b2601d400d8e8b048a0bc402a8c6913d903b6525834b09ae064410183fa81b3164c2fd86930a7603dc5808b070a4e2c0a063cd1117f6347461980ef078e00dc6f140c39b12368430c83fd030e1a72012c02d018601a42b69143008a0814750807d0626005c01480251b42031c34b8fd9056e116422f84ff029602cc0e7807701b2346c62e8c9114f631ea06cc11d21be078c06c40c7805a030c75081110626005c01480251b42198c26580c701da0db48da8f23096601ca076c02d018612cc01280770626005c01486631d4204442b680692286031c26582051b4204740918afe818f344c68d82c11a2d030e1898017005200946d080690ada030c34b80c700fe0ee41fa824704c633b422c80ed0b2606f40268c1681db0c4c00b80290d2e03dc03f856d0772098c07640c781860c4c00b80290d2e009408c8593018d04661898017018600a434b8025023202ba076c56d0b3200b4189801700521a5c667819d01b20cbc2db85b3110e425462440c38626005c01480251b4200b406182030b2633b406384cb01d9031e6768ccf015e0cbc03b8b6c8187132c05880c7004a0c4c00b802919da12cc06180291b42047603b807281db12cc061833e818f0c4c00b802919da00946d091b51e46131c1b680ed018e01ca08cc0f719da333c197834480e72e745b586cf00f100960168069005201cc2c9801b023201f475082f1004a0ee415b8074804b0c4c0168017005201a4039859300361f5408c80451d160b3403e80551d420bc42b680b302423f6422c845f0296073c0d785bb023a009486f8ca901b30cbc57b86cd15f5009601280d914e5047608e81e321bd04860168069005201cc2c9801b02323a84331807d05e2132c25980750b7604741a38a91045e2b6a08eca97054a2a8a08dcd111a320b0468a4119805a01a41898017005201cc2c982cd1d1615b4058807f0772091c19880b5008642b408c8c4900e9046600d87d50c4a0c0c1788ca9099612cc1848e8518d103b61b68aff160e1b6457840e59a2234646198d6b1a29030e7918327064a3812039c07300d2005c01683131abe080c6768ccf19ce0cbc5c08b830a5a2a92039d003005101a62b6802d09da) (q (ReplayFast.packedGroup 6 0x61dd8001015e002a000c163000a00040068c468003002c1dd8017193e024c1dd800f016212dc002839907861e4c6a48d5d00a2013c0008ed90f321d8c3ca879f0432002c0038ea10222010c0b080cd07d2002463284510056049c0868236801f024c1dd80b10016001c1028ea100fa0eec002804d0126005c64b8219207204a46418c65016e32641d782ad044a2f5414e80fe800f001c00783bb0732002c00b8c9f192e32641e280e50f25003e005827b000a01048948007009a00b41b2805907320eec00b8c9f18fa3264641830b002214040078ae906ba319409c896702521a82016c0330776002c00b8005193e325c64c802d0432108c39b8c6480670014020800b225200b61dd800b002e327c63e8c9b193212c40dd821906161102003c399009a001c1d7800500b20d941ad850100230eec0058017193e1f4463e40078776002c00b8c9f18fa001c64d400b993a002c38e8c4702c6327c01e89c71cb235cc3918725192e0dd41ca8d470f2a32641e38dfd09523284357877b04ce04e46e18c64801b0294606400b981a1c7400280a5188d001e0dd80fa800b2f8c705804d051600cc01681bf0076079c64180070f2a1e643cb8dd90eaa1d8c38f909304720aa47aa80050015001e003800d002201f41dd83c1072a32640f690410b5a0dcc07591a48077001c01681bf001a00cc1dd8fdb03a215e407990ed1561001e01681bf001a00cc64b81e70ad242443ca87990f2e1d043b1871f046a03e4003400b80163892016c00d19350046026828b002204040228161077600cc2bc800d0bd60dcc19d9111050e13540368d311ae1004614583bb006615e400685eb06e63e1488885010022011419d8c9f0b4e084c6ee848d0d122e6a008c1d102b9003670583bb006615e4006802d002200ec0358fdb006632646508c831b8e19a43ca8dd9212501ae63e80d1193100ee0198579001a00b42d081070f2a376400683bb006615e40088c971942199c849402d801a3ea40808161193e1494182806b00650036705828b001a0134292803b02c201b402f807d085a0ebc0d78511028e13ac0d8817701b200b413083ff1c5213cc1208df50b62377404783011d9d01b61828033193e0e5c035c06d1e3100ee019804d001a10b41d7803b193e079c02f80d907fe3ebc03e81af0ae6144463e81b9033e084c6ee830109323b3c2e580eb011e1544073897e807703a463e400d8516013402f800d0a221fb40a380d9005a00ec0d8818f04c201ac64b803303ce144484887951bb215a43f08d531ca2137464885db0c7501ae27583ff0402418c120854300d500ee0068c7d037200ec01981f7009a017c06c83ff0fda051c28885a1075e067c3a582131bba0a9c18084990ba6172c2ba85510a9a0a7c3448ac5154237e45608ac90c9a1b3c04887f8801b0134292800d193e325c1cb81610a4a0c140198f5700db1e543cc8dd90eaa1ea408a400d80be00cc64f810903ee06e464b8f57001a1e6420e82a6801b3d5c3c980330d1201b463284290019042666382170066079c1cb8305212238ec83c85a70f2a06d40848dd90c1e424a08acd532126183c139906102ae0426893850a820f0eec083801109660f1a083ccff078a3412019c0330099041621c81ae81ff078c56c40fb82aa0784885403380662f8a07cc21301f23772019c28b00663272035c6050d6a03ea019c033077602ba019c1050066382a003cc9b000e3262019c06b0ad6085c1cb805f0766011403e84110f2a1e643aa87a920c214041af89670066054c0ec81e301fe3f6c64140ffa28e325a035c3970776041c2b58217072e3a84088820500be0ecc022807d02121e543cc87550f524184280835f00d63f6c07f803302a60764086c1e3190501ae0358c9682133d5c1e384f1076601f415682050776005c02f80450952325c14385f30ade0b2420183ff01fe084472482411d7e098481a8e08820f3c643cc87a920c214048204105993a0eec00b810198fa03a464f40ff9fb2444a07dc3b507fe14446b740f7934626dc15189ac81eb16f41af40ef84be41da076c967080e10ec08440e59a92086c7f68ec281bf197406f40638532197403140df8cbe06ba008c6c50bb6004206dc20f00e9031e0f38cd480ef1a9403b409d865e0272061c1f90f6e021a042c219074a15ac0f2813b010a1cc406f40bb81aa4412008cc9d01b6326407280c7016632540088ca101763f6c0268be318fa06e477d80e9033e326c64f821301d902ee3478fdb072a42cc25483c30f2e1c7c5f180c318f9004664a8c990176320c0fd8c6508562f542b483951b8e1e540cc87550022077205dcc95018e039406d8c9901662f8c02681e70ad203bc64f82171b8e3bdc05d879481df10cc1d981291fbe10940f48967212e3e12076c3b900be14446ee835f0b960c9c83640e5818e029464a8c9909620d32071c12908663c1c0718466818f325464c84b1018e3032071c6870585036e06d8c9c81bf00046ae40db992e32642138c95095a0e541e28795099224cc76d40d98762423a06ac71106361c1a003c1bf000e3d6a068cdc703724052063c39505ce0f0a05ac1bf0169030e0dc8e2e817b15544c1855e8177002c85c40b5846a39843af409d842e079409d8e0e80f7326464a84b5009a02bc04e807a813f455c35d8659035d01ee05786a5013e) (ReplayFast.packedGroup 6 0x39c4c4401580fa050c1db80a3004243cc00280a7014a04dc03e83b720b2050c051802121e6091416e801503d601f40028ef107a60f3c582401580fa050c1db843920b20a4409e80050146008487982dd016615cc053805d004600546ee82450142099c1e783d30b96147c7e68c191609028603f807d02860edc051805b1bba10242fe8db908724164148813d004243cc16e8005014e008c00a80a90142091424581cf01f23f3460c80eb17c6039c4c740f98c7a07ac07c40a580fe01f421c8143076e12fc7e581ed1de21f34105857320b2029405840f981d601d207ac07f00fa017c21c82a707a6094c83d826681e71a5c2f181a4806b01f425f83b7085a04bc02180b7006903b6054807c80ff01fc03e402f97be256401740e588ca1a5423540e38c0617ec1f840df845e2ad206cc5f90aed034612c825d04be054413a40cd81be0a7a062c3d1231502d657a84e315b902ce03f83ad035d01c62b68070812b01fc04a912d054d02c656983d91d9d02be08f8c1c807f019401f4003801a2f8c05480028117022c36b86d115ad00a61d6807f071200a402884a6807b00f410b80fc815b0eb403f8e3508c502ae897807c814b04ac03140a1875a10e40a1833c81330eb403f809e812f0ea40024093876e0ab2048c005011f029c03e4077990201dc66f408b95561b24554408780d63c3a036c59f00da2bd2040c07f0505000e0018c4a80fb000c6234077874201da027c1fd009d014e02981ae804f009c02c406d8d160cda029c2c9093a014621b8657035d013e0438d411ec5012e33a90a0808301fc0d5403b87ce3c0a01cc1b91fae23c40cb40358dca1272001c03b0006327a009c1bb126d000e00283ab006a01f4009856d00d606bc01c8be30006326c7b0804080072f8c10a81bf1e4e31f41028ea122860244088816f18ca32644e48003012d01067938c7c802700d402080810026325c0028c9b01560fa4025801307da03ac0738e1513721c6c1b08d491a9a324a020c1eb042a00e45f181bf046a1d743ad875f0eaa352438f8d4b177d00fe0738be88073001405580358026024c6068c970072326c01a8f3b015900d664980cd04da39cc01f812518fa00d46414039981a079401c8be30096318201ccc0d002600e40208c9322de39ca020c00500d614941b1901d232201047c984870032328406c8e9e8083004c64b878d193100e66068013192e08540028c9d019a139c1b1901d1f720e8c64c80390bbe0f4c2da8ca109722ca201cc0b30756241c0288ecc802700ec64f80130142001425f8039227610b41da804b1c2a013c38d403980a601f4009823d0142001403280930082039c0458c9c8027014c01c80a100ca004c04780eb00da326a009c0a1000a00e464d85dd19320e8c025806500a603ac073872119260d8485b8ca11046004c0f58c7d058e3f6c19a40818102001201cc0a1193200e40df809881432f8c0528052810302ac5f140538076327c0498053015901660408433035d014e04980af18ca00141d580b100a6028402c8f3b09520342029c0b100d602bc002809300a608f405a801919360364650405380d63194049814b193203140298c9306c62a0206cc63112a902c6057800518ca02c402c8f3b019a30540298c0e81a332640628481192502c60578005181a034421684bf193a07ac64d80cd007a0d8c7dc80b1232215a40ff8deb1ed216cc4da8c7d0cc632846ea8ff711e9034604981e518ca326406287d8815f10cc00283ab010206bc2b68c0d015e12fc05880cc815f001421983ab010206bc2b68c0d012602bc066cc9d073e324a057c433075602040d7856d181a02bc1b18fb9025616b410781e51609030600b83ab00d615b4071840f04063c92047c56d002e0eac03e81af00d6023a036c56d002e0eac03e81af00d610bc066806101a2101406c826308ae030403640d980fa01ac2b680d90b2d023e22c808f1e4902d600b83ab0986039400b8f9309861abc076868d0d0a15b403580ad0d5e130c1d591911ece02d4301870f0c8609643fa875281db005c1d5856d00d617242cb870d0e0e14cc140841e81cb028405640e38f160cac79140d98ada005c1d58f6f035d03461b081da817302e43c540cd802e0a3c34584c508ce11ac5cb83db07e102e635f806104b6363a05ac3ab066e1b7c67e85df0d5e130c7b484a109460f7c7648e4c81170eac25f807d03da03ac04981e7042a02d488980b7017216c42e090071f96022c1b787f501c20c8c1a881a68173023c4c240b795a634d402140b5885a12740e7820b133102ce2d685bf1655016625f805881633ee42d69190815f0d8c80e80b912ce3b2c076404183da04a405780b3097e0102057c12901d60ed421680b3097e2b4c0218f510d1e188c31e89cb1386127407a836e80b30d9c690403b80760164052c0ab00090106071804081430d9c790409587520412048c43b087a16ac784408587a226f2020c3a9008101e6236807a80c30e2403040739ac2005a036c21d002d01ae2ec801680b302146064051890e06ba027c095192501361e783d3138101162628fd2808712fc1e54041897e2b4c13483ca80773c045f1400180020d52019c001217900b60008c8680570004659401180023042007c001195900360008cb48017000463f4009814201e43688072800f085c05a4005992a))) (q (q (ReplayFast.packedGroup 6 0xa1403885588037001c0028003098a0cdc2368001079e003400c80178c8a35f43e0804a801b02a40178bdf064e0c9403e86b7020e15b408e80b9010d001e0028003098a3282001c003000a03b45bf87211925000e0008c9b0006023c0768c0d03ca001c64f811d019a01a4104400380f211b400b8001001a000c00d85f909ea02ec87b86372241006e00b801b003a35d405d401d8c0210c4887401b802e1c44386864304aa01a43618ed508c5000e0488017082a40dc05d861b0c8609541408e7080031a2c02480010d221a2c05480ab066e000c00d800b006e042408f80a310da045c238401b80060004076868b0156023c05490031b7a14f402a854700ca04942c6802519060cbc0fc806c80071a2c65040018d16114c22f80010036324400680a90166048c19b858d0006430c6ab8eff1441006e00d800108a6047422f86910d16007405480b302460cdc2b7858d0006355c801825704aa0a14031805f020e0f3c810401d80f6000622f868b097e020419b8001012200b42c681e3004600cc4fd401b8426006c229811d08be1a2c00e80a90166048c19b858d0f824324001401d8d16133200dc453023a1a2c25f8081000200b42c681e30169000e3458e6500e6027c00d845f00de113423080031efe01d200dc00b004e015c3458e6500e61a4433f801d00ba006c75380a280bb1f0402e401d813e007202ed02f034604fa02bc05d00ae3cf41668277027d006e005868b00e61664732809f004e15bc78486910146017c03b802d192200dc6d3801b1a621e1464640779b4e288202fc169014d009e3458e6500e6027c005805f00ee01bc0018c91030a44cc013846103c60512013c68b19223994013824d1441009e3458c9109fe3a0401380af095d01de005868b00e6399402f8f090cfe133422f83cf1ed601dc1268a2109fe0a647408ea301f200840514077992201dc645405f813e04ec00ec00301da1332001c06f0005002e00e800b015203b4098808f0266401c02a8337012a0e242b7805f08b6048c2c6845f0abe02f42d2810d0802259c252896b213200c419b81c91b4e288411d8c9080bf0074005813300aa401c03e833700bd025602a807d0152048402fcbdf1941002e0488017003a3f540088033005639d4005813722cd01260168091002e00fe0068011013a00aa00ec0050152015400e84c50d16023c06a8f050e0e0ccc05287c11f1e010c02f8129025d00761e78337003a0284650401d80aa025433f801d011e019402a80ed015204942c48557036600fc89b832722ae028c0118053009202c408881e5025900fe19b803e80cb180c2b784e900ca169204ac3370cfe1af401fc037194100762998095000a02a4076836101f601545ec85230ae2017412f825704b603c40318333079e3c1435e8037089a00742c6803f131d007664883cf011e02a405183890b3e1054231846701ba00fc00e80f6812b14cc2ff856f0a1a02042cb8e790d760254006850d0ade02042998e790bfe1aec2cb807b012b02a4090833700de3282032d095041101460288a7d08e629fa028c47d12fa2e52025cb2b01be2db201bc3d1079e01ba018c0470229008e0a18097087203a400a8fd5016e019404d810f1f9612fc7bf802100a2041435e80230252012c04a8461006200da04ac04b0102036475c404b897e026434585e50096025205bcfd50052025c7ea80e910023f2a04bc0110052050c7ea84bf0282025c7bf812f01ce0f2c05b80ff018e03f414d88d3135d031e21684bf0216124c040842d097e042c32b811d0d160b2201bc0c701b500962ab8025006d006e091858d0035051654a841b151d00d604084bf025e02dc01a82c8828703b4008414197aa302a032c0e92255011e0328046827f01940e9413d80ca073209dc06503a104de0e58be280af015c5f140b986fe02e2075c0eb081d00be362802e826b408c2ae40d1812e0342058c4bf016104ce0548e2c826302a4790410b812e1272028c09700a1026e074810a80bf12fc02f805b1b72026c07e40d981b21e6c1f840ed81da2f8a080c361020103360358f248133131477a868b21b901f604c807c80ff01fc06640d180fe0342059c0b300f90206040807c812701fc049807c815b02b403e405180fe0142020c04100f904a6153807c813f01fc04f405580aa01f2093c3cd00f9007603f801c824b01fc624412380fe09aa090c07f04c5047e03f8250823b091c03e411b9de201f208cd11100f9045e03f823c822b145403e410d9f0a01f2084d05d00f9041e6ee807c820b40d403e41019f5e01f207fc07f03e103f6785807c81f701fc74140f9828201f2051c0a300f9017602e807c80b7016c03e40eb877201f202bc05700f903a60a1807c8137026c03e40a9875a01f202fc05f00f9020e03f81030105014e03e807f075a12fc2168052814f096475940a580fe1b0c32b82da8143472405086d70da62e0a050cb850db22f6a04acdc10e21020e06682f6806f306c0748c08805300a40478c0c8053325c03e916d01522f8c01b80830e4e0fa40738670804701f421c80b302860edc77884a70052130c1909056802b001400a802300fe01f421c809522220f3c1058266812b01f402f8ff30129008e03f807d002a087c00280a9048a10e40a183b70166082c01482671d7a43cc087806305ba07ac1e780eb17c6) (ReplayFast.packedGroup 5 0x43408c8001000a178c001806b0016041c1068f970159002e7a38ed11d1d000e1e9800180020244606400180061b1400280a900021a5c0059007001e003404f8bdf002e0064008810d00021a5c00786c5000a401c054800d013e2f7c7468007012203cc00d8f9b0c82004c81385fd04b603bc05f80470081006e0868005015602a4000869704aa18e43e0801b01460084862807f05f2117422a83e51d3602ca00dc255000a401c05480010d2e053408180590b160072009c0130c810066008810d00021a5c00786c5000a401c054800d013e2f7c003825904be191432080f3002704f409a4011800a401c007800d015200442058ec700b63b440514011800a001c0008697001e1b1480380a9001a027c5ef809102320044079850f006100468ae91250c890036362800500021a5c02a80190019003e00290070d8a0004247800f0022047402a80c1085e101c0864011800a02ac00787030d8a401c05480010d2e027c033400f800a1b1480380010d2e165c2cf80870712455c7f2915300cd002e00186c5000a000434b83cf0016045c75c80531b82052400d80a08017000434b8005079e000c00386c50152002c04f800f01e60044009801b09de007c0f286b2803f006c00280010d2e162c7f280b3003e11aa00dc0010d2e165c2cf83891fca119a009c0010d2e151c1408f9b209900465ef808d0aa6022c0dc8c7c801f1b1400280a9079e002c04f800121ca1a5c084800f17be35e480b904c801f123c271916b0145002e36280010d2e15b408e80cd010e015400c806100d203ac05085171fca1f3c31380e4800f03b400240038006000434b8ca1193e01540438127193613740098c7c800732840028001098a03b43b48c9b01e62dfc63e803919250006002808f000a002c0018001193212fc75c80430292001a005c0030002021c0058091005a0044007802b006600f410b8c65018600fc1948f8f09821c446e0811a80170004043800b0006023c64c8023193603b43b48c9e8017000c000800b000a023c64c84bf1d72010c6e08007823604ba001c001000a006c0018bd30165000e002801b01da000c26280550016001c00085610712009410987c10c82432427781110b3e077c0488113181a327c0448e131c5500961c48005003603b4001805508da001c2548001011e0f3c0898c0d004a0794086810707ee038472f8139022202243918773193e0e8424240258006001426283370036002c1e780250a92012a012c0010b3e077c0028003003603b41c484c500aa11b40058f49000e0cdc04783cf0226303400e86412192044404487270e3e012c0d980cf032e1a94653401d84ae)) (q (ReplayFast.packedGroup 4 0x1f146f38c9b1942431c649400981221ac40038c0d0012379c6494009800a02443588007181a000464e8dfb0e4e1cec39587a90226000c0888009023214040068c9b0202431c64f8ca10ac6013c331800b07ce3ae47c58c98801b001c0488c0d0d623f446fd4009800a02443588007181a37ec393871f06c238c464d4003800e0014073800d000e3dfc00280a900120164219800103d6119c23280e301b23b3c00a839d07ba01144af82df05aa000c4c68993130e1b44650400d9efe0132004c005011e3034002808f0936001c7bf800103d6446439187270f0e1c7c39d800918ca326464e80e719620e6c2b488051936324c8258101193d002e0658c6480130014047849b000e00ec569400381ce001a000c00100d600142f2800307a60024216805301a236e40564009800a00041e980030012404c17480ac8013000400285e50bc6002c322806b0152027c1e9800700060e44004800d1386035c07840098c8a32f44e180f1091e0022006c3d300a203144be8a828017001c7bf800100d600142f280070bc6000c1c880a9013e096420582570a421f040738085138a265c4dd89bf0b4611cc65d4003800200141e8810d0232000400285e300061794054809100d6002c040842d012603d42c38585225a43fc0648035020e096c06980828017) (ReplayFast.packedGroup 1 0xa00a400180050152001c0008c9d012230343588dfb0e4e1c7c004812b00b2320c2b080e71962))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24971 : (runProg 6 (evenMask 217) (s24971,get4 s24971 0) p24971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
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
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6309 u16 16) u34 34) u80 80) u98 98)
  have u89 := (R (R (R (R Z6310 u16 16) u34 34) u80 80) u98 98)
  have u59 := (R (R (R (R Z6311 u16 16) u34 34) u80 80) u98 98)
  have u123 := (R (R (R (R Z6312 u16 16) u34 34) u80 80) u98 98)
  have u21 := (R (R (R (R (R Z7413 u16 16) u34 34) u80 80) u85 85) u98 98)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s24971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3890,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1138,Z5096,Z1138,Z1138⟩,⟨Z2211,Z6870,Z2211,Z2211⟩,(R u121 Z2940 121)⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4316,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1427 91),(R (R Z5273 u36 36) u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2404,(R (R Z7407 u16 16) u80 80),Z2404,Z2404⟩,Z3193⟩,⟨⟨Z645,(R Z4564 u36 36),Z645,Z645⟩,⟨Z1553,(R Z5467 u36 36),Z1553,Z1553⟩,⟨Z2594,(R (R Z7758 u34 34) u98 98),Z2594,Z2594⟩,Z3308⟩,⟨⟨Z922,Z4940,Z922,Z922⟩,⟨(R u101 Z1896 101),(R Z5739 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R (R Z2777 u38 38) u56 56),Z3616⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5127,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u44 Z2242 44),(R (R Z6982 u34 34) u98 98),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u72 Z335 72),Z4376,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1500,Z5356,Z1500,Z1500⟩,⟨Z2431,(R (R (R (R Z7452 u16 16) u34 34) u80 80) u98 98),Z2431,Z2431⟩,Z3210⟩,⟨⟨(R u10 Z689 10),Z4624,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1592 91),Z5507,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2645 u123 123),Z7807,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3359⟩,⟨⟨(R u91 Z964 91),Z4983,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1972 37),(R Z5773 u36 36),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2806,Z3746⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4168,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1348,(R Z5154 u36 36),Z1348,Z1348⟩,⟨Z2329,Z7033,Z2329,Z2329⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨(R u10 Z462 10),Z4448,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1516,Z5398,Z1516,Z1516⟩,⟨Z2464,(R (R Z7512 u34 34) u98 98),Z2464,Z2464⟩,(R Z3262 u123 123)⟩,⟨⟨Z764,Z4672,Z764,Z764⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5593,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2684,Z3443⟩,⟨⟨Z1013,(R (R Z5017 u36 36) u56 56),Z1013,Z1013⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5817,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,Z2847,Z3811⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4256,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5181,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2374,Z7150,Z2374,Z2374⟩,Z3155⟩,⟨⟨(R u91 Z557 91),Z4520,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1537,Z5432,Z1537,Z1537⟩,⟨(R Z2562 u34 34),(R (R Z7733 u34 34) u98 98),(R Z2562 u34 34),(R Z2562 u34 34)⟩,(R Z3290 u56 56)⟩,⟨⟨Z883,Z4724,Z883,Z883⟩,⟨Z1850,(R Z5671 u36 36),Z1850,Z1850⟩,Z2700,Z3548⟩,⟨⟨(R u24 (R u21 Z1096 21) 24),Z5073,(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u121 Z2106 121),(R (R Z6721 u34 34) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2896,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1142 u85 85) u88 88),Z5104,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R (R Z2220 u108 108) u123 123),(R (R Z6932 u16 16) u80 80),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,(R u57 Z2947 57)⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4328,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1446,Z5300,Z1446,Z1446⟩,⟨Z2411,(R (R Z7438 u16 16) u80 80),Z2411,Z2411⟩,Z3197⟩,⟨⟨Z666,(R (R Z4576 u36 36) u56 56),Z666,Z666⟩,⟨(R u27 Z1560 27),(R Z5472 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2616 u59 59),(R (R Z7763 u34 34) u98 98),(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3312⟩,⟨⟨Z927,(R Z4956 u36 36),Z927,Z927⟩,⟨(R u101 Z1901 101),Z5750,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2784,Z3645⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1199 u88 88),(R Z5134 u56 56),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u37 Z2285 37),(R (R Z6995 u34 34) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u72 Z386 72),Z4396,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1504,Z5371,Z1504,Z1504⟩,⟨Z2435,(R (R Z7460 u16 16) u80 80),Z2435,Z2435⟩,(R Z3234 u59 59)⟩,⟨⟨Z706,Z4640,Z706,Z706⟩,⟨Z1606,(R Z5544 u36 36),Z1606,Z1606⟩,⟨Z2651,Z7836,Z2651,Z2651⟩,Z3376⟩,⟨⟨(R u91 Z977 91),Z4995,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1986 101),(R Z5778 u36 36),(R u101 Z1986 101),(R u101 Z1986 101)⟩,(R Z2830 u56 56),Z3756⟩⟩,⟨⟨⟨Z88,Z4180,Z88,Z88⟩,⟨(R (R Z1356 u74 74) u89 89),Z5163,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2348,(R (R Z7074 u16 16) u80 80),Z2348,Z2348⟩,(R u57 Z3106 57)⟩,⟨⟨(R u10 Z478 10),Z4464,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1520,Z5402,Z1520,Z1520⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7526 u34 34) u98 98),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3267⟩,⟨⟨(R Z771 u80 80),Z4688,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1786 u36 36),Z5601,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2688,Z3495⟩,⟨⟨Z1030,Z5022,Z1030,Z1030⟩,⟨(R u72 Z2044 72),(R Z5847 u56 56),(R u72 Z2044 72),(R u72 Z2044 72)⟩,Z2853,Z3818⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z4272,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u27 Z1398 27),Z5190,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2380 u102 102),(R (R Z7301 u16 16) u80 80),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3173⟩,⟨⟨(R (R Z612 u74 74) u80 80),Z4532,(R (R Z612 u74 74) u80 80),(R (R Z612 u74 74) u80 80)⟩,⟨Z1541,Z5443,Z1541,Z1541⟩,⟨Z2568,(R (R Z7738 u34 34) u98 98),Z2568,Z2568⟩,Z3294⟩,⟨⟨Z901,Z4732,Z901,Z901⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z5709 u36 36),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,(R u37 (R u21 Z2710 21) 37),Z3564⟩,⟨⟨(R u21 Z1100 21),(R Z5078 u36 36),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 (R u10 Z2130 10) 44),(R (R Z6792 u16 16) u80 80),(R u44 (R u10 Z2130 10) 44),(R u44 (R u10 Z2130 10) 44)⟩,(R Z2907 u88 88),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4074,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1147 u88 88),Z5113,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2226 44),(R (R Z6938 u16 16) u80 80),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u57 Z2952 57)⟩,⟨⟨(R Z298 u102 102),Z4342,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1476,Z5320,Z1476,Z1476⟩,⟨Z2418,(R (R Z7443 u16 16) u80 80),Z2418,Z2418⟩,Z3201⟩,⟨⟨Z671,Z4592,Z671,Z671⟩,⟨(R u27 Z1571 27),Z5489,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2626,Z7772,Z2626,Z2626⟩,Z3316⟩,⟨⟨Z932,Z4963,Z932,Z932⟩,⟨Z1958,(R (R Z5757 u36 36) u56 56),Z1958,Z1958⟩,Z2792,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4136,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1212 24),Z5139,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u101 Z2310 101),Z7003,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u44 Z3069 44)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4416,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1508,(R Z5376 u36 36),Z1508,Z1508⟩,⟨(R u44 Z2440 44),(R (R Z7465 u16 16) u80 80),(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3246⟩,⟨⟨(R (R Z719 u74 74) u80 80),(R Z4658 u56 56),(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R Z1629 u16 16),Z5567,(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2675,Z3384⟩,⟨⟨Z985,Z5000,Z985,Z985⟩,⟨(R u101 Z1996 101),(R (R Z5783 u36 36) u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2836,Z3783⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4212,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u27 Z1371 27),Z5173,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2355 u38 38),(R (R Z7131 u34 34) u98 98),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u27 Z518 27),Z4484,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1528,(R Z5413 u56 56),Z1528,Z1528⟩,⟨(R u57 Z2490 57),(R (R Z7691 u34 34) u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3274⟩,⟨⟨(R Z775 u80 80),Z4704,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1800,(R Z5610 u36 36),Z1800,Z1800⟩,Z2692,Z3515⟩,⟨⟨(R Z1038 u88 88),Z5036,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u72 Z2056 72),Z5851,(R u72 Z2056 72),(R u72 Z2056 72)⟩,Z2857,Z3825⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4286,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u27 Z1403 27),Z5205,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2386,(R (R Z7343 u34 34) u98 98),Z2386,Z2386⟩,Z3180⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4542,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1545,(R Z5454 u36 36),Z1545,Z1545⟩,⟨Z2580,(R (R Z7743 u34 34) u98 98),Z2580,Z2580⟩,Z3298⟩,⟨⟨Z910,Z4913,Z910,Z910⟩,⟨(R Z1869 u108 108),(R Z5715 u36 36),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u101 Z2734 101),Z3575⟩,⟨⟨(R u21 Z1105 21),(R Z5084 u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6842 u34 34) u98 98),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R Z2911 u88 88),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4088,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1158 24),Z5120,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u44 Z2233 44),(R (R Z6943 u16 16) u80 80),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2973 121)⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4356 u56 56),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1495 u85 85) u89 89),Z5340,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2427,(R (R (R (R Z7448 u16 16) u34 34) u80 80) u98 98),Z2427,Z2427⟩,Z3205⟩,⟨⟨Z679,(R Z4608 u56 56),Z679,Z679⟩,⟨(R u91 Z1585 91),Z5493,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2639,Z7787,Z2639,Z2639⟩,Z3341⟩,⟨⟨Z936,(R Z4975 u56 56),Z936,Z936⟩,⟨(R u37 Z1962 37),(R Z5767 u36 36),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R Z2802 u102 102),Z3694⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4156,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5145,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u101 Z2317 101),Z7012,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3093⟩,⟨⟨(R u65 Z443 65),(R Z4432 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1512,(R Z5380 u36 36),Z1512,Z1512⟩,⟨(R u44 Z2447 44),(R (R Z7475 u16 16) u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3257⟩,⟨⟨Z724,Z4664,Z724,Z724⟩,⟨(R (R Z1657 u80 80) u88 88),Z5571,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2679,Z3413⟩,⟨⟨(R u24 Z1001 24),(R Z5012 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z2000 101),(R Z5788 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2841,Z3789⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4228,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1381 91),Z5177,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2365,(R (R Z7136 u34 34) u98 98),Z2365,Z2365⟩,(R u121 Z3143 121)⟩,⟨⟨(R u91 Z546 91),(R Z4500 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1532,Z5419,Z1532,Z1532⟩,⟨(R u121 Z2532 121),(R (R Z7696 u34 34) u98 98),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3283⟩,⟨⟨(R u65 Z859 65),(R Z4714 u56 56),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1813,Z5656,Z1813,Z1813⟩,Z2696,Z3525⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5065,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R Z5863 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2888,Z3854⟩⟩,⟨⟨⟨Z187,(R Z4300 u56 56),Z187,Z187⟩,⟨(R u91 Z1423 91),Z5244,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2394,Z7366,Z2394,Z2394⟩,Z3186⟩,⟨⟨Z628,Z4550,Z628,Z628⟩,⟨Z1549,Z5462,Z1549,Z1549⟩,⟨(R Z2590 u98 98),(R (R Z7754 u34 34) u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3302⟩,⟨⟨Z916,Z4924,Z916,Z916⟩,⟨(R u37 Z1885 37),(R Z5734 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2753,Z3602⟩,⟨⟨(R u24 Z1109 24),Z5090,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u44 Z2175 44),Z6850,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2931 121),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4050,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1139,Z5099,Z1139,Z1139⟩,⟨Z2214,Z6873,Z2214,Z2214⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4320,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1428 91),(R Z5276 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2406,(R (R (R (R Z7434 u16 16) u34 34) u80 80) u98 98),Z2406,Z2406⟩,Z3194⟩,⟨⟨Z647,(R Z4568 u36 36),Z647,Z647⟩,⟨(R u27 Z1554 27),(R Z5468 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2600,(R (R Z7759 u34 34) u98 98),Z2600,Z2600⟩,Z3309⟩,⟨⟨Z924,Z4945,Z924,Z924⟩,⟨(R u101 Z1897 101),(R Z5747 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R (R Z2779 u38 38) u56 56),Z3619⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4107 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1196 u85 85) u88 88),(R Z5128 u36 36),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6983,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,(R u121 Z2978 121)⟩,⟨⟨Z352,Z4380,Z352,Z352⟩,⟨Z1501,Z5366,Z1501,Z1501⟩,⟨Z2432,(R (R Z7453 u16 16) u80 80),Z2432,Z2432⟩,Z3211⟩,⟨⟨(R u10 Z690 10),Z4628,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1596 91),Z5508,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2646 u123 123),Z7811,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3372⟩,⟨⟨(R u91 Z967 91),(R Z4987 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1973 37),(R Z5774 u36 36),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2824,Z3749⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4172,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1351,(R Z5155 u36 36),Z1351,Z1351⟩,⟨Z2341,(R (R Z7058 u34 34) u98 98),Z2341,Z2341⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨(R u10 Z471 10),Z4452,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1517,(R Z5399 u56 56),Z1517,Z1517⟩,⟨Z2469,(R (R Z7522 u34 34) u98 98),Z2469,Z2469⟩,(R Z3263 u123 123)⟩,⟨⟨Z765,Z4676,Z765,Z765⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5595,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2685,Z3463⟩,⟨⟨Z1018,(R Z5018 u36 36),Z1018,Z1018⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5820,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,Z2849,Z3814⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4260,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,(R Z5183 u56 56),Z1394,Z1394⟩,⟨(R Z2376 u102 102),(R (R Z7296 u16 16) u80 80),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3158⟩,⟨⟨(R u91 Z558 91),Z4524,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1538,Z5436,Z1538,Z1538⟩,⟨(R Z2564 u34 34),(R (R Z7735 u34 34) u98 98),(R Z2564 u34 34),(R Z2564 u34 34)⟩,Z3291⟩,⟨⟨Z894,Z4726,Z894,Z894⟩,⟨Z1851,Z5680,Z1851,Z1851⟩,(R u37 Z2703 37),Z3550⟩,⟨⟨(R u24 (R u21 Z1097 21) 24),Z5074,(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u121 Z2109 121),(R (R (R (R Z6783 u16 16) u34 34) u80 80) u98 98),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2897,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4064,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z1143 u85 85) u88 88),Z5108,(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z6935 u16 16) u80 80),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u72 Z284 72),(R Z4330 u36 36),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1447,Z5304,Z1447,Z1447⟩,⟨Z2414,(R (R Z7439 u16 16) u80 80),Z2414,Z2414⟩,Z3198⟩,⟨⟨Z668,(R Z4580 u36 36),Z668,Z668⟩,⟨(R u27 Z1565 27),Z5474,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2618 u59 59),(R (R Z7764 u34 34) u98 98),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3313⟩,⟨⟨Z929,Z4957,Z929,Z929⟩,⟨(R u101 Z1902 101),Z5751,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2786,Z3647⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4120,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1202 24),Z5135,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u37 Z2291 37),(R (R Z6997 u34 34) u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u72 Z392 72),Z4404,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1505,Z5372,Z1505,Z1505⟩,⟨(R u44 Z2436 44),(R (R Z7462 u16 16) u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3239⟩,⟨⟨Z707,Z4648,Z707,Z707⟩,⟨(R u24 Z1608 24),(R (R Z5547 u36 36) u56 56),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2656,Z7839,Z2656,Z2656⟩,Z3378⟩,⟨⟨(R u91 Z979 91),Z4997,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1987 101),(R (R Z5779 u36 36) u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R Z2831 u56 56),Z3775⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4184,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5165,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R Z2351 u38 38),(R (R Z7081 u16 16) u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u10 Z481 10),Z4468,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1522,(R Z5404 u56 56),Z1522,Z1522⟩,⟨(R Z2485 u80 80),(R (R Z7528 u34 34) u98 98),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3268⟩,⟨⟨(R Z772 u80 80),Z4692,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1787 u36 36),Z5606,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2689,Z3496⟩,⟨⟨Z1031,Z5026,Z1031,Z1031⟩,⟨(R u72 Z2047 72),(R Z5848 u56 56),(R u72 Z2047 72),(R u72 Z2047 72)⟩,Z2854,Z3820⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4276 u36 36),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u27 Z1399 27),Z5191,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2381 u102 102),(R (R Z7303 u16 16) u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3174⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4536,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1542,Z5447,Z1542,Z1542⟩,⟨Z2571,(R (R Z7739 u34 34) u98 98),Z2571,Z2571⟩,Z3295⟩,⟨⟨Z904,Z4904,Z904,Z904⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z5710 u36 36),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,(R u37 (R u21 Z2716 21) 37),Z3566⟩,⟨⟨(R u21 Z1101 21),Z5081,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6829 u34 34) u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R Z2908 u88 88),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4076,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1148,Z5115,Z1148,Z1148⟩,⟨(R u44 Z2227 44),(R (R Z6940 u16 16) u80 80),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z300,Z4344,Z300,Z300⟩,⟨Z1477,(R Z5323 u56 56),Z1477,Z1477⟩,⟨Z2420,(R (R (R (R Z7444 u16 16) u34 34) u80 80) u98 98),Z2420,Z2420⟩,Z3202⟩,⟨⟨(R u10 Z676 10),Z4596,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1572 27),(R Z5490 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2627,Z7775,Z2627,Z2627⟩,Z3321⟩,⟨⟨Z933,Z4965,Z933,Z933⟩,⟨(R u37 Z1959 37),(R Z5760 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2794,Z3689⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4140,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5140,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u101 Z2311 101),Z7005,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3074 u59 59)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4420,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1509,(R Z5377 u36 36),Z1509,Z1509⟩,⟨(R u44 Z2441 44),(R (R Z7466 u16 16) u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3247⟩,⟨⟨(R (R Z720 u74 74) u80 80),(R Z4659 u56 56),(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5568 u56 56),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2676,Z3385⟩,⟨⟨Z989,(R Z5002 u36 36),Z989,Z989⟩,⟨(R u101 Z1997 101),(R (R Z5784 u36 36) u56 56),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2837,Z3784⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4216 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5174 u56 56),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2358,(R (R Z7132 u34 34) u98 98),Z2358,Z2358⟩,(R u121 Z3137 121)⟩,⟨⟨(R u27 Z531 27),Z4486,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1529,Z5415,Z1529,Z1529⟩,⟨(R u121 Z2516 121),(R (R Z7693 u34 34) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3276⟩,⟨⟨Z830,Z4708,Z830,Z830⟩,⟨Z1808,(R Z5615 u36 36),Z1808,Z1808⟩,Z2693,Z3517⟩,⟨⟨(R Z1040 u88 88),Z5037,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u72 Z2057 72),Z5852,(R u72 Z2057 72),(R u72 Z2057 72)⟩,Z2858,Z3830⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4288,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u27 Z1404 27),Z5215,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2388,(R (R Z7354 u34 34) u98 98),Z2388,Z2388⟩,Z3181⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4544,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1546,Z5457,Z1546,Z1546⟩,⟨Z2582,(R (R Z7744 u34 34) u98 98),Z2582,Z2582⟩,Z3299⟩,⟨⟨Z911,Z4914,Z911,Z911⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z5716 u36 36),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,(R u101 Z2738 101),Z3577⟩,⟨⟨(R u24 Z1106 24),Z5085,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6843 u34 34) u98 98),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u57 Z2916 57),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1164 21),(R Z5123 u56 56),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u44 Z2235 44),(R (R Z6944 u16 16) u80 80),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u72 Z331 72),Z4360,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1496 u89 89),Z5345,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2428,(R (R (R (R Z7449 u16 16) u34 34) u80 80) u98 98),Z2428,Z2428⟩,Z3206⟩,⟨⟨Z680,Z4612,Z680,Z680⟩,⟨(R u91 Z1586 91),(R Z5503 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2641 u123 123),Z7790,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3351⟩,⟨⟨(R u27 Z941 27),Z4979,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1969 37),(R (R Z5770 u36 36) u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2803 u102 102),Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4158,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨(R u101 Z2320 101),Z7015,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3096⟩,⟨⟨(R u65 Z447 65),Z4436,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1513,(R Z5381 u36 36),Z1513,Z1513⟩,⟨Z2449,(R (R Z7481 u16 16) u80 80),Z2449,Z2449⟩,(R Z3258 u123 123)⟩,⟨⟨Z739,Z4666,Z739,Z739⟩,⟨(R (R Z1658 u80 80) u88 88),Z5587,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2680,Z3415⟩,⟨⟨(R u24 Z1002 24),(R Z5013 u36 36),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2011,Z5789,Z2011,Z2011⟩,Z2842,Z3792⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4232,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1387 91),Z5178,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z7141,Z2367,Z2367⟩,(R u121 Z3144 121)⟩,⟨⟨(R u91 Z548 91),Z4504,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1533,Z5424,Z1533,Z1533⟩,⟨Z2537,Z7701,Z2537,Z2537⟩,(R Z3285 u56 56)⟩,⟨⟨(R u65 Z866 65),(R Z4716 u56 56),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1814,Z5661,Z1814,Z1814⟩,Z2697,Z3545⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5066,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2096 121),(R Z5869 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2890,Z3858⟩⟩,⟨⟨⟨Z191,Z4304,Z191,Z191⟩,⟨(R u91 Z1424 91),(R Z5248 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2398,Z7369,Z2398,Z2398⟩,Z3187⟩,⟨⟨(R Z640 u5 5),Z4552,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1550,Z5463,Z1550,Z1550⟩,⟨(R Z2591 u98 98),(R (R Z7755 u34 34) u98 98),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3303⟩,⟨⟨Z918,Z4929,Z918,Z918⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5735,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2758,Z3613⟩,⟨⟨(R u24 Z1110 24),Z5091,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2181,Z6852,Z2181,Z2181⟩,(R u121 Z2932 121),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4051,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1140,Z5100,Z1140,Z1140⟩,⟨(R (R Z2217 u108 108) u123 123),(R (R Z6917 u16 16) u80 80),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4324,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1429 91),Z5292,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2407,(R (R Z7435 u16 16) u80 80),Z2407,Z2407⟩,Z3195⟩,⟨⟨Z660,(R Z4572 u36 36),Z660,Z660⟩,⟨(R u27 Z1558 27),(R (R Z5469 u36 36) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2606,(R (R Z7761 u34 34) u98 98),Z2606,Z2606⟩,Z3310⟩,⟨⟨Z925,Z4952,Z925,Z925⟩,⟨(R u101 Z1898 101),(R Z5748 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2781,Z3620⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4108 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5131,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2276,(R (R Z6992 u34 34) u98 98),Z2276,Z2276⟩,(R u121 Z2979 121)⟩,⟨⟨(R u72 Z380 72),(R Z4384 u36 36),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1502,(R Z5369 u56 56),Z1502,Z1502⟩,⟨Z2433,(R (R Z7457 u16 16) u80 80),Z2433,Z2433⟩,Z3219⟩,⟨⟨Z691,Z4632,Z691,Z691⟩,⟨(R u91 Z1597 91),Z5509,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z7814,Z2647,Z2647⟩,Z3373⟩,⟨⟨(R u91 Z971 91),(R Z4992 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1974 37),(R (R Z5775 u36 36) u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2827 u56 56),Z3750⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4176 u56 56),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1354 u74 74) u89 89),(R Z5156 u36 36),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2342,(R (R Z7071 u16 16) u80 80),Z2342,Z2342⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨(R u10 Z472 10),(R Z4456 u56 56),(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1518,Z5400,Z1518,Z1518⟩,⟨Z2475,(R (R Z7523 u34 34) u98 98),Z2475,Z2475⟩,Z3264⟩,⟨⟨Z768,(R Z4680 u56 56),Z768,Z768⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5596,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2686,Z3489⟩,⟨⟨Z1019,(R Z5020 u36 36),Z1019,Z1019⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),Z5840,(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,Z2850,Z3816⟩⟩,⟨⟨⟨Z141,Z4264,Z141,Z141⟩,⟨(R u27 Z1395 27),Z5184,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2377 u102 102),(R (R (R (R Z7297 u16 16) u34 34) u80 80) u98 98),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3160⟩,⟨⟨Z560,Z4526,Z560,Z560⟩,⟨Z1539,Z5440,Z1539,Z1539⟩,⟨(R Z2565 u34 34),(R (R Z7736 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3292⟩,⟨⟨Z896,Z4728,Z896,Z896⟩,⟨Z1854,Z5691,Z1854,Z1854⟩,(R u37 Z2706 37),Z3551⟩,⟨⟨(R u24 (R u21 Z1098 21) 24),Z5076,(R u24 (R u21 Z1098 21) 24),(R u24 (R u21 Z1098 21) 24)⟩,⟨Z2112,(R (R Z6785 u16 16) u80 80),Z2112,Z2112⟩,Z2899,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4068,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5111 u56 56),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2222 u123 123),(R (R (R (R Z6936 u16 16) u34 34) u80 80) u98 98),(R Z2222 u123 123),(R Z2222 u123 123)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u72 Z285 72),(R Z4332 u36 36),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u21 Z1455 21),Z5314,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2415,(R (R Z7440 u16 16) u80 80),Z2415,Z2415⟩,Z3199⟩,⟨⟨Z669,(R Z4584 u36 36),Z669,Z669⟩,⟨(R u27 Z1566 27),Z5478,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2621,(R (R Z7765 u34 34) u98 98),Z2621,Z2621⟩,Z3314⟩,⟨⟨Z930,Z4959,Z930,Z930⟩,⟨(R u101 Z1903 101),Z5752,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2788,Z3651⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1203 24),Z5136,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z2304 101),(R (R Z6999 u34 34) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2998⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z4408 u56 56),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1506,(R Z5373 u36 36),Z1506,Z1506⟩,⟨Z2437,(R (R Z7463 u16 16) u80 80),Z2437,Z2437⟩,Z3240⟩,⟨⟨Z717,Z4652,Z717,Z717⟩,⟨(R u24 Z1617 24),(R Z5548 u36 36),(R u24 Z1617 24),(R u24 Z1617 24)⟩,Z2662,Z3380⟩,⟨⟨(R u91 Z980 91),(R Z4998 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1988 101),(R Z5780 u36 36),(R u101 Z1988 101),(R u101 Z1988 101)⟩,Z2833,Z3776⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4188,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5171,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R Z2353 u38 38),(R (R Z7118 u34 34) u98 98),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u10 Z484 10),Z4472,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1524,(R Z5408 u56 56),Z1524,Z1524⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7529 u34 34) u98 98),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3270⟩,⟨⟨(R Z773 u80 80),(R Z4696 u56 56),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1788 u36 36),Z5607,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2690,Z3508⟩,⟨⟨(R Z1036 u88 88),Z5029,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2054,(R Z5849 u56 56),Z2054,Z2054⟩,Z2855,Z3823⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4280,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u27 Z1400 27),Z5192,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2382,(R (R Z7306 u16 16) u80 80),Z2382,Z2382⟩,Z3178⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R Z4538 u56 56),(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1543,Z5451,Z1543,Z1543⟩,⟨Z2574,(R (R Z7740 u34 34) u98 98),Z2574,Z2574⟩,Z3296⟩,⟨⟨Z906,Z4909,Z906,Z906⟩,⟨(R Z1867 u98 98),(R (R Z5713 u36 36) u56 56),(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R u101 Z2729 101),Z3568⟩,⟨⟨(R u21 Z1102 21),Z5082,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6830,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R Z2909 u88 88),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5116,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u44 Z2229 44),(R (R Z6941 u16 16) u80 80),(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4348,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1483,Z5324,Z1483,Z1483⟩,⟨Z2421,(R (R (R (R Z7445 u16 16) u34 34) u80 80) u98 98),Z2421,Z2421⟩,Z3203⟩,⟨⟨(R u10 Z677 10),Z4600,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1580 91),Z5491,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,Z7783,Z2630,Z2630⟩,Z3326⟩,⟨⟨Z934,Z4967,Z934,Z934⟩,⟨(R u37 Z1960 37),(R Z5761 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2797,Z3690⟩⟩,⟨⟨⟨Z35,Z4144,Z35,Z35⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5141,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u101 Z2313 101),Z7010,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3089⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4424,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1510,(R (R Z5378 u36 36) u56 56),Z1510,Z1510⟩,⟨Z2443,(R (R Z7467 u16 16) u80 80),Z2443,Z2443⟩,Z3251⟩,⟨⟨(R Z722 u74 74),(R Z4660 u56 56),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R Z1654 u88 88),Z5569,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2677,Z3388⟩,⟨⟨(R u24 Z995 24),Z5003,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1998 101),(R (R Z5785 u36 36) u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2839,Z3786⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4220,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u91 Z1379 91),Z5175,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2359,(R (R Z7133 u34 34) u98 98),Z2359,Z2359⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z541 91),Z4488,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1530,Z5416,Z1530,Z1530⟩,⟨(R u121 Z2525 121),(R (R Z7694 u34 34) u98 98),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3277⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4710 u56 56),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1811,(R Z5616 u36 36),Z1811,Z1811⟩,Z2694,Z3519⟩,⟨⟨(R Z1041 u88 88),Z5039,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2058 u102 102),(R Z5853 u56 56),(R Z2058 u102 102),(R Z2058 u102 102)⟩,Z2886,Z3833⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4292,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1421 91),Z5235,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2389,(R (R Z7356 u34 34) u98 98),Z2389,Z2389⟩,Z3183⟩,⟨⟨Z618,Z4546,Z618,Z618⟩,⟨Z1547,(R Z5460 u56 56),Z1547,Z1547⟩,⟨Z2585,(R (R Z7746 u34 34) u98 98),Z2585,Z2585⟩,Z3300⟩,⟨⟨Z913,Z4918,Z913,Z913⟩,⟨(R u37 Z1879 37),Z5732,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u101 Z2740 101),Z3579⟩,⟨⟨(R u24 Z1107 24),Z5086,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z6844 u34 34) u98 98),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u57 Z2923 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,Z5124,Z1193,Z1193⟩,⟨(R u44 Z2236 44),(R (R Z6945 u16 16) u80 80),(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u72 Z332 72),Z4364,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R (R Z1498 u85 85) u89 89),(R Z5348 u56 56),(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2429,(R (R (R (R Z7450 u16 16) u34 34) u80 80) u98 98),Z2429,Z2429⟩,Z3207⟩,⟨⟨Z681,Z4616,Z681,Z681⟩,⟨(R u91 Z1590 91),(R Z5505 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2642 u123 123),Z7793,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3352⟩,⟨⟨(R u27 Z945 27),Z4980,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1970 37),(R Z5771 u36 36),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2804 u102 102),Z3726⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4160,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1329 u25 25),(R Z5151 u36 36),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u101 Z2322 101),Z7022,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨(R u65 Z450 65),Z4440,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1514,(R Z5386 u56 56),Z1514,Z1514⟩,⟨(R u44 Z2452 44),(R (R Z7482 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,(R Z3259 u123 123)⟩,⟨⟨(R Z747 u16 16),Z4668,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1659,(R Z5588 u36 36),Z1659,Z1659⟩,Z2681,Z3420⟩,⟨⟨Z1005,(R Z5014 u36 36),Z1005,Z1005⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),Z5793,(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,Z2843,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4244,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1388 91),(R Z5179 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,Z7144,Z2368,Z2368⟩,(R u121 Z3149 121)⟩,⟨⟨(R u91 Z550 91),Z4512,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1534,(R Z5427 u56 56),Z1534,Z1534⟩,⟨Z2541,Z7719,Z2541,Z2541⟩,(R Z3286 u56 56)⟩,⟨⟨(R u65 Z872 65),(R Z4720 u56 56),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1815,Z5662,Z1815,Z1815⟩,Z2698,Z3546⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5070,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2100 121),(R Z5870 u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2891,Z3859⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4308,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1425 91),(R Z5269 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,(R (R (R (R Z7401 u16 16) u34 34) u80 80) u98 98),Z2401,Z2401⟩,Z3188⟩,⟨⟨(R Z643 u5 5),(R Z4556 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1551,(R Z5464 u36 36),Z1551,Z1551⟩,⟨(R Z2592 u98 98),(R (R Z7756 u34 34) u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3305⟩,⟨⟨Z920,Z4931,Z920,Z920⟩,⟨(R u101 Z1894 101),Z5736,(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2771,Z3614⟩,⟨⟨(R u24 Z1111 24),(R Z5092 u36 36),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2188,Z6857,Z2188,Z2188⟩,(R u121 Z2933 121),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4052,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1141,Z5103,Z1141,Z1141⟩,⟨(R (R Z2219 u108 108) u123 123),(R (R Z6922 u34 34) u98 98),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z2946⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4326,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1430 91),Z5293,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2409,(R (R Z7436 u16 16) u80 80),Z2409,Z2409⟩,Z3196⟩,⟨⟨Z665,(R (R Z4574 u36 36) u56 56),Z665,Z665⟩,⟨(R u27 Z1559 27),(R Z5470 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2613,(R (R Z7762 u34 34) u98 98),Z2613,Z2613⟩,Z3311⟩,⟨⟨Z926,Z4955,Z926,Z926⟩,⟨(R u101 Z1899 101),(R Z5749 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2783,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4112,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5133,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u37 Z2278 37),(R (R Z6993 u34 34) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u72 Z383 72),Z4392,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1503,Z5370,Z1503,Z1503⟩,⟨Z2434,(R (R Z7459 u16 16) u80 80),Z2434,Z2434⟩,(R Z3233 u59 59)⟩,⟨⟨Z705,(R Z4636 u56 56),Z705,Z705⟩,⟨(R u91 Z1598 91),Z5535,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z7833,Z2649,Z2649⟩,Z3375⟩,⟨⟨(R u91 Z973 91),Z4994,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1985 101),(R Z5776 u36 36),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R Z2829 u56 56),Z3754⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),Z4178,(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨(R Z1355 u89 89),Z5158,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2345,(R (R (R (R Z7072 u16 16) u34 34) u80 80) u98 98),Z2345,Z2345⟩,Z3105⟩,⟨⟨(R u10 Z475 10),Z4460,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1519,Z5401,Z1519,Z1519⟩,⟨(R Z2482 u108 108),(R (R Z7525 u34 34) u98 98),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3265⟩,⟨⟨Z770,Z4684,Z770,Z770⟩,⟨Z1765,Z5599,Z1765,Z1765⟩,Z2687,Z3491⟩,⟨⟨Z1029,Z5021,Z1029,Z1029⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5844,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,Z2852,Z3817⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4268,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1396 27),(R Z5187 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2379 u102 102),(R (R Z7299 u16 16) u80 80),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3172⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z4528,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1540,Z5441,Z1540,Z1540⟩,⟨(R Z2567 u34 34),(R (R Z7737 u34 34) u98 98),(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3293⟩,⟨⟨Z898,Z4730,Z898,Z898⟩,⟨Z1863,(R Z5708 u36 36),Z1863,Z1863⟩,(R u37 Z2708 37),Z3563⟩,⟨⟨(R u24 (R u21 Z1099 21) 24),Z5077,(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨Z2117,(R (R Z6787 u16 16) u80 80),Z2117,Z2117⟩,Z2902,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4072,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1145 u85 85) u88 88),Z5112,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2224 44),(R (R Z6937 u16 16) u80 80),(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u72 Z287 72),Z4336,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1470 u25 25),Z5318,(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨Z2416,(R (R Z7441 u16 16) u80 80),Z2416,Z2416⟩,Z3200⟩,⟨⟨Z670,(R Z4588 u36 36),Z670,Z670⟩,⟨(R u27 Z1570 27),Z5488,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2623,Z7770,Z2623,Z2623⟩,Z3315⟩,⟨⟨Z931,(R Z4962 u56 56),Z931,Z931⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5754 u36 36),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,Z2790,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1206 24),(R Z5138 u36 36),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2307 101),(R (R Z7000 u34 34) u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3052⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4412,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1507,(R Z5375 u36 36),Z1507,Z1507⟩,⟨Z2438,(R (R Z7464 u16 16) u80 80),Z2438,Z2438⟩,Z3245⟩,⟨⟨(R (R Z718 u74 74) u80 80),Z4656,(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u24 Z1621 24),(R Z5550 u36 36),(R u24 Z1621 24),(R u24 Z1621 24)⟩,(R (R Z2670 u36 36) u56 56),Z3382⟩,⟨⟨(R u91 Z982 91),Z4999,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1995 101),(R Z5782 u36 36),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2834,Z3780⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4204,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z1364 27),Z5172,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2354 u38 38),(R (R Z7129 u34 34) u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨Z512,Z4480,Z512,Z512⟩,⟨Z1527,(R Z5412 u56 56),Z1527,Z1527⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7688 u34 34) u98 98),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3271⟩,⟨⟨(R Z774 u80 80),Z4700,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1799,(R Z5608 u36 36),Z1799,Z1799⟩,Z2691,Z3512⟩,⟨⟨(R Z1037 u88 88),Z5033,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u72 Z2055 72),Z5850,(R u72 Z2055 72),(R u72 Z2055 72)⟩,Z2856,Z3824⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z4284,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u27 Z1401 27),Z5201,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2385,(R (R Z7310 u34 34) u98 98),Z2385,Z2385⟩,Z3179⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z4540 u56 56),(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1544,Z5452,Z1544,Z1544⟩,⟨Z2578,(R (R Z7742 u34 34) u98 98),Z2578,Z2578⟩,Z3297⟩,⟨⟨Z907,Z4910,Z907,Z907⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5714 u36 36),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u101 Z2732 101),Z3572⟩,⟨⟨(R u21 Z1103 21),Z5083,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z2166 u74 74) u108 108),(R (R Z6840 u34 34) u98 98),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R Z2910 u88 88),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4084 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z5117 u36 36),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u44 Z2230 44),(R (R Z6942 u16 16) u80 80),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u57 Z2956 57)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4352,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R (R Z1494 u85 85) u89 89),Z5333,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2424,(R (R (R (R Z7447 u16 16) u34 34) u80 80) u98 98),Z2424,Z2424⟩,Z3204⟩,⟨⟨(R u10 Z678 10),Z4604,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1584 91),Z5492,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2632,Z7786,Z2632,Z2632⟩,Z3339⟩,⟨⟨Z935,(R Z4969 u36 36),Z935,Z935⟩,⟨(R u37 Z1961 37),(R Z5765 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2800 u102 102),Z3691⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4148,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5144 u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u101 Z2316 101),Z7011,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3091⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4428,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1511,(R Z5379 u36 36),Z1511,Z1511⟩,⟨(R u44 Z2446 44),(R (R Z7474 u16 16) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3252⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z4662,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5570,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2678,Z3390⟩,⟨⟨(R u24 Z1000 24),(R Z5008 u56 56),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1999 101),(R Z5787 u36 36),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2840,Z3787⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4224,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z1380 91),Z5176,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2361,(R (R Z7135 u34 34) u98 98),Z2361,Z2361⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z544 91),Z4496,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1531,Z5417,Z1531,Z1531⟩,⟨(R u121 Z2529 121),(R (R Z7695 u34 34) u98 98),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3280⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4712 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1812,Z5636,Z1812,Z1812⟩,Z2695,Z3524⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5061,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2070 57),(R Z5857 u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2887,Z3835⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4296,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u91 Z1422 91),Z5240,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2392,(R (R Z7357 u34 34) u98 98),Z2392,Z2392⟩,Z3184⟩,⟨⟨Z621,Z4548,Z621,Z621⟩,⟨Z1548,Z5461,Z1548,Z1548⟩,⟨(R Z2588 u98 98),(R (R Z7747 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3301⟩,⟨⟨Z914,Z4921,Z914,Z914⟩,⟨(R u37 Z1880 37),Z5733,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2748 u85 85),Z3589⟩,⟨⟨(R u24 Z1108 24),Z5089,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2170,(R (R Z6846 u34 34) u98 98),Z2170,Z2170⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1194,Z5125,Z1194,Z1194⟩,⟨(R u44 Z2239 44),(R (R Z6949 u34 34) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u72 Z334 72),Z4368,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R (R Z1499 u85 85) u89 89),Z5352,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2430,(R (R (R (R Z7451 u16 16) u34 34) u80 80) u98 98),Z2430,Z2430⟩,Z3208⟩,⟨⟨(R u10 Z688 10),Z4620,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u91 Z1591 91),Z5506,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2644 u123 123),Z7803,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3353⟩,⟨⟨(R u27 Z954 27),(R Z4981 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1971 37),(R Z5772 u36 36),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2805 u102 102),Z3743⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4164,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1344,(R (R Z5153 u36 36) u56 56),Z1344,Z1344⟩,⟨Z2325,Z7026,Z2325,Z2325⟩,(R Z3100 u123 123)⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4444,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1515,Z5390,Z1515,Z1515⟩,⟨Z2463,(R (R Z7485 u16 16) u80 80),Z2463,Z2463⟩,(R Z3260 u123 123)⟩,⟨⟨Z761,Z4670,Z761,Z761⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5591,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2683,Z3441⟩,⟨⟨(R u24 Z1008 24),(R Z5016 u36 36),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5799,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,Z2845,Z3810⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4252,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1390 91),Z5180,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2371,Z7147,Z2371,Z2371⟩,(R u121 Z3150 121)⟩,⟨⟨(R u91 Z554 91),(R Z4516 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1535,Z5431,Z1535,Z1535⟩,⟨Z2554,Z7728,Z2554,Z2554⟩,(R Z3288 u56 56)⟩,⟨⟨(R (R Z878 u85 85) u89 89),Z4722,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1817,(R Z5670 u36 36),Z1817,Z1817⟩,Z2699,Z3547⟩,⟨⟨Z1095,Z5072,Z1095,Z1095⟩,⟨(R u121 Z2102 121),(R Z5871 u56 56),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2893,Z3860⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4312,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u91 Z1426 91),(R Z5270 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2403,(R (R Z7403 u16 16) u80 80),Z2403,Z2403⟩,Z3192⟩,⟨⟨(R Z644 u5 5),(R Z4560 u36 36),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1552,(R Z5466 u36 36),Z1552,Z1552⟩,⟨(R Z2593 u98 98),(R (R Z7757 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3307⟩,⟨⟨Z921,Z4937,Z921,Z921⟩,⟨(R u101 Z1895 101),Z5737,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R Z2776 u38 38) u56 56),Z3615⟩,⟨⟨Z1114,Z5095,Z1114,Z1114⟩,⟨Z2207,Z6862,Z2207,Z2207⟩,(R u121 Z2939 121),Z3888⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24971 ok24971)
