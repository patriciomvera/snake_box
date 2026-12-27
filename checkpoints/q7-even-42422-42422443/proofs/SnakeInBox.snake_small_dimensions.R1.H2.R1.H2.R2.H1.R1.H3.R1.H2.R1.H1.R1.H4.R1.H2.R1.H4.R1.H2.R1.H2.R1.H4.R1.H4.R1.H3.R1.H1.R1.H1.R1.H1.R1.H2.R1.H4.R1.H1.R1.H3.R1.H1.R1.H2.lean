import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s36584 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 127554355527716) (lf 57349)) (node (lf 158336117080088) (lf 1135014320964337722) (lf 158336117080088) (lf 158336117080088)) (node (lf 1925339) (lf 1080987069293789256) (lf 1925339) (lf 1925339)) (node (lf 128108474212521) (lf 8781641045777941495816) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11342520455) (lf 3277117) (lf 1153051255569743942) (lf 11342520455)) (node (lf 1044936279962468516) (lf 1080949682676662296) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12618104422856248573974) (lf 693632411363393550) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 140203907735727) (lf 8560280119092047478796) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980732527781374738436) (lf 3211631) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1564857) (lf 1116998271174115356) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 1062957271447273523) (lf 69825364451359) (lf 69825364451359)) (node (lf 974935) (lf 120955809267726) (lf 974935) (lf 974935))) (node (node (lf 8043492070650799079562) (lf 1134992877333479452) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 17114325179) (lf 1080980470076440616) (lf 17114325179) (lf 17114325179)) (node (lf 128108474425541) (lf 8559928836122088685576) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304358985967) (lf 738675005982015514) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1335435) (lf 3227927) (lf 1044942872669454404) (lf 1335435)) (node (lf 99517413499043) (lf 963880284506996808) (lf 99517413499043) (lf 99517413499043)) (node (lf 16040714383) (lf 135798813253640) (lf 16040714383) (lf 16040714383)) (node (lf 7449960547) (lf 7231790286609372577804) (lf 7449960547) (lf 7449960547))) (node (node (lf 17985282052) (lf 3260747) (lf 1153043558988234832) (lf 17985282052)) (node (lf 129753983254668) (lf 6862900449926877265948) (lf 129753983254668) (lf 129753983254668)) (node (lf 8255135771) (lf 990869989521514510) (lf 8255135771) (lf 8255135771)) (node (lf 140753663541480) (lf 8117234003248553295886) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 7822230220957683957892) (lf 3473785) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120639541) (lf 9298167905236374257692) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918370892693662) (lf 135805256138822) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1153058410315186360) (lf 693635711844433940) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 237581) (lf 1144021518340046878) (lf 237581) (lf 237581)) (node (lf 1859779) (lf 900822191598796858) (lf 1859779) (lf 1859779)) (node (lf 9003074085041039229092) (lf 693629114774667272) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 70926889590881) (lf 84667764621338) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4630814725) (lf 3293473) (lf 8781650085962545086532) (lf 4630814725)) (node (lf 3154452519) (lf 1135023667417153620) (lf 3154452519) (lf 3154452519)) (node (lf 14430134419) (lf 16577003528) (lf 14430134419) (lf 14430134419)) (node (lf 1639378441399517284) (lf 7231862344203410636812) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11745353871) (lf 3473751) (lf 130857453863016) (lf 11745353871)) (node (lf 1071961176664227982) (lf 8412471988117571960860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 68725987057749) (lf 98416626024474) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056419) (lf 7231862345302922264590) (lf 2056419) (lf 2056419))) (node (node (lf 14429642887) (lf 878297595049787416) (lf 14429642887) (lf 14429642887)) (node (lf 483355) (lf 963864888861179934) (lf 483355) (lf 483355)) (node (lf 140752589668572) (lf 135804584968272) (lf 140752589668572) (lf 140752589668572)) (node (lf 16846119099) (lf 8117450179329202356244) (lf 16846119099) (lf 16846119099))) (node (node (lf 120956816359564) (lf 13087801516) (lf 120956816359564) (lf 120956816359564)) (node (lf 98530627489893313900199942) (lf 1035951071141085280) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365787996386) (lf 882780299124572168) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 141304224686305) (lf 122056126218266) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1543626759) (lf 3211569) (lf 15838576710) (lf 1543626759)) (node (lf 2751766537) (lf 1135032463510175844) (lf 2751766537) (lf 2751766537)) (node (lf 121510330785941) (lf 1112519958971924488) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135039063399366828) (lf 1062926485121712140) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10134659219) (lf 3457381) (lf 10134659219) (lf 10134659219)) (node (lf 3825639461) (lf 1080959578549895196) (lf 3825639461) (lf 3825639461)) (node (lf 139103322218709) (lf 16577232932) (lf 139103322218709) (lf 139103322218709)) (node (lf 7852433461) (lf 8781532962685419290638) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 878297595318222876) (lf 1269787) (lf 1269787)) (node (lf 173731159162932) (lf 7379508369780556333096) (lf 173731159162932) (lf 173731159162932)) (node (lf 59930162520133) (lf 1153057309863182440) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304224719069) (lf 1044916484390387732) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 122606218043535) (lf 963877534318641198) (lf 122606218043535) (lf 122606218043535)) (node (lf 127556839309448) (lf 131954818678856) (lf 127556839309448) (lf 127556839309448)) (node (lf 13282128667113555558440) (lf 9127460872) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227907) (lf 8707745998485074772004) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 286727) (lf 3244303) (lf 8781641061171104284708) (lf 286727)) (node (lf 811043) (lf 123158188351584) (lf 811043) (lf 811043)) (node (lf 5436465223) (lf 8486529204579442917448) (lf 5436465223) (lf 5436465223)) (node (lf 136904835670185) (lf 8707908112678497615880) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 13490004101) (lf 3547567) (lf 15570108496) (lf 13490004101)) (node (lf 7181131823) (lf 837764098891923480) (lf 7181131823) (lf 7181131823)) (node (lf 135254360342678) (lf 882783596854009870) (lf 135254360342678) (lf 135254360342678)) (node (lf 9372026984762366017742) (lf 8781650055176219508748) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516071190675) (lf 3342703) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564851) (lf 8486403079600620503068) (lf 1564851) (lf 1564851)) (node (lf 105785658228184424664121374) (lf 1112519962998456388) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2023639) (lf 130851414065166) (lf 2023639) (lf 2023639))) (node (node (lf 1286173) (lf 878300893987373086) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751483038) (lf 1080989266169593896) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 125909316706469) (lf 7231790284410349322248) (lf 125909316706469) (lf 125909316706469)) (node (lf 141304358756543) (lf 8191093043734633545754) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1597603) (lf 3162395) (lf 120959433146436) (lf 1597603)) (node (lf 95119098552453) (lf 131954818244680) (lf 95119098552453) (lf 95119098552453)) (node (lf 184723389923400) (lf 1112470480947937288) (lf 184723389923400) (lf 184723389923400)) (node (lf 1007723) (lf 8117234002149041668108) (lf 1007723) (lf 1007723))) (node (node (lf 11610988677) (lf 3211601) (lf 1153051255569743952) (lf 11610988677)) (node (lf 385039) (lf 8264852999531353325596) (lf 385039) (lf 385039)) (node (lf 16846135515) (lf 1071934784626606094) (lf 16846135515) (lf 16846135515)) (node (lf 958547) (lf 8781316789903305113614) (lf 958547) (lf 958547))) (node (node (lf 5838675991) (lf 3219847) (lf 5838675991) (lf 5838675991)) (node (lf 12953526453) (lf 9150611967044938924060) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 130853897093190) (lf 70925010329693) (lf 70925010329693)) (node (lf 8389615707) (lf 8559982885914686996500) (lf 8389615707) (lf 8389615707))) (node (node (lf 51129237020685) (lf 900827139132686376) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953868501719538221060) (lf 117660630483030) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9003074085041038983332) (lf 8707556831907562078216) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304359002353) (lf 1044919782925189146) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 13221568645) (lf 3227941) (lf 8781713136357328388164) (lf 13221568645)) (node (lf 11745435815) (lf 131955758227542) (lf 11745435815) (lf 11745435815)) (node (lf 51132995625029) (lf 1112510063367127048) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507057873069) (lf 882782498147827724) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9597722761) (lf 3178845) (lf 140753461313646) (lf 9597722761)) (node (lf 2490414) (lf 9297915703657241051164) (lf 2490414) (lf 2490414)) (node (lf 12839492374438441861204) (lf 135800021450778) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1859763) (lf 8117306060842591354894) (lf 1859763) (lf 1859763))) (node (node (lf 1677910025) (lf 900827138058944536) (lf 1677910025) (lf 1677910025)) (node (lf 8254873627) (lf 864790095105261598) (lf 8254873627) (lf 8254873627)) (node (lf 7181475939) (lf 135805524607056) (lf 7181475939) (lf 7181475939)) (node (lf 8389615709) (lf 8781532965983954173972) (lf 8389615709) (lf 8389615709))) (node (node (lf 4228112411) (lf 117660831809622) (lf 4228112411) (lf 4228112411)) (node (lf 57729259987013) (lf 864793394713935918) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720846502) (lf 8560172030501967134728) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141303956250817) (lf 8560280126788628873242) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 10134560903) (lf 3326257) (lf 1044956066809086022) (lf 10134560903)) (node (lf 3825541129) (lf 1135033563021803622) (lf 3825541129) (lf 3825541129)) (node (lf 134705007206549) (lf 98415686582284) (lf 134705007206549) (lf 134705007206549)) (node (lf 69826438291503) (lf 990868890010124300) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14161207443) (lf 3457383) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 7379535384781250838556) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135030266232520916) (lf 1112519960850972708) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16712114357) (lf 990869989521670158) (lf 16712114357) (lf 16712114357))) (node (node (lf 50031738707987) (lf 900805696709787676) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341807) (lf 1080966176425066536) (lf 4228341807) (lf 4228341807)) (node (lf 59930430971941) (lf 76974940848136) (lf 59930430971941) (lf 59930430971941)) (node (lf 1153060609606975724) (lf 120956211920916) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 999903581552459926) (lf 1116999921649516590) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 745551) (lf 1026943873228505184) (lf 745551) (lf 745551)) (node (lf 128108608659625) (lf 1062924286098538504) (lf 128108608659625) (lf 128108608659625)) (node (lf 3514795) (lf 999889283538534436) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 9518817198302440767492) (lf 3391763) (lf 990899676335620164) (lf 9518817198302440767492)) (node (lf 1351717) (lf 16107700363) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 9150620998433449492552) (lf 6375989319) (lf 6375989319)) (node (lf 9150634525732254580904) (lf 6051171644292049518604) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 13490266249) (lf 3260741) (lf 999920069864292432) (lf 13490266249)) (node (lf 163834346553378) (lf 9371756720948718764056) (lf 163834346553378) (lf 163834346553378)) (node (lf 6376104027) (lf 98415820718094) (lf 6376104027) (lf 6376104027)) (node (lf 9372026984762097385646) (lf 9445777877827245113356) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564823) (lf 1080980469271134236) (lf 1564823) (lf 1564823)) (node (lf 123710025097375) (lf 2023494) (lf 123710025097375) (lf 123710025097375)) (node (lf 13872528070710259515448) (lf 8560289127390813863950) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6241361947) (lf 900827138461597726) (lf 6241361947) (lf 6241361947)) (node (lf 140750441922744) (lf 1117024660258488360) (lf 140750441922744) (lf 140750441922744)) (node (lf 134705812644037) (lf 8117233999950018412552) (lf 134705812644037) (lf 134705812644037)) (node (lf 9445881521099734106302) (lf 882790194729222170) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1409359877) (lf 3293467) (lf 130855037943876) (lf 1409359877)) (node (lf 125906229502117) (lf 1144024269602144328) (lf 125906229502117) (lf 125906229502117)) (node (lf 5839167571) (lf 738665113665699848) (lf 5839167571) (lf 5839167571)) (node (lf 16040943843) (lf 7231817308207136849932) (lf 16040943843) (lf 16040943843))) (node (node (lf 1215997190170861574) (lf 3342673) (lf 129757136912476) (lf 1215997190170861574)) (node (lf 7449468943) (lf 9297870667660967264284) (lf 7449468943) (lf 7449468943)) (node (lf 14967070875) (lf 135799618715668) (lf 14967070875) (lf 14967070875)) (node (lf 111830139851395718072385586) (lf 693632412638461966) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 3383707) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953526441) (lf 1117024659453181980) (lf 12953526441) (lf 12953526441)) (node (lf 8657838175) (lf 1466448) (lf 8657838175) (lf 8657838175)) (node (lf 17114833147) (lf 738671707447132180) (lf 17114833147) (lf 17114833147))) (node (node (lf 121506572230805) (lf 131954482937896) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276696404162) (lf 136352328155256) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 57731273252903) (lf 738665110377365512) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304358969569) (lf 10335420442) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 11074183301) (lf 3457321) (lf 122052099571782) (lf 11074183301)) (node (lf 15503581351) (lf 131956428505155) (lf 15503581351) (lf 15503581351)) (node (lf 51132995510293) (lf 1044909888327450632) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104396091621) (lf 8707745985290935238668) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1163400) (lf 3293533) (lf 8781695135152958406748) (lf 1163400)) (node (lf 483379) (lf 954857689472204828) (lf 483379) (lf 483379)) (node (lf 12839492372788973043740) (lf 1112519960179884058) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389599349) (lf 8781388847497343172622) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428896601853558792) (lf 131954482806808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1126004372998078618) (lf 131954281529374) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789603) (lf 14764925020) (lf 15369789603) (lf 15369789603)) (node (lf 68727329366109) (lf 999880487445512212) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 4228112399) (lf 16107724972) (lf 4228112399) (lf 4228112399)) (node (lf 57729259986953) (lf 1008911881727639604) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273498665) (lf 74772159971336) (lf 57731273498665) (lf 57731273498665)) (node (lf 9482770506747171700928) (lf 8707908122574102265882) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1122313) (lf 3359031) (lf 1044957166320730182) (lf 1122313)) (node (lf 92919941079177) (lf 139654084452478) (lf 92919941079177) (lf 92919941079177)) (node (lf 1098999269653364884) (lf 9396215820) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13503584176538449985582) (lf 1071933684510752780) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 29138736029715) (lf 3309929) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098979476296319124) (lf 9150422815860589019164) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1135030266232471708) (lf 13154803780) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 16443547861) (lf 1071934784022298638) (lf 16443547861) (lf 16443547861))) (node (node (lf 10404369013426366930962) (lf 963877533110681628) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8523341871) (lf 131954281611304) (lf 8523341871) (lf 8523341871)) (node (lf 59930162274341) (lf 5460875831733246869512) (lf 59930162274341) (lf 59930162274341)) (node (lf 1153060609204256988) (lf 8560280123490093989908) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 2080612377) (lf 954870335466537012) (lf 2080612377) (lf 2080612377)) (node (lf 876635) (lf 1135030264285593696) (lf 876635) (lf 876635)) (node (lf 136904835915977) (lf 122054918258696) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227913) (lf 11006509092) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 1153029265336877124) (lf 1597573)) (node (lf 10773348927598900822020) (lf 138551351140476) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6375989263) (lf 1080990369707769956) (lf 6375989263) (lf 6375989263)) (node (lf 7449976939) (lf 8190993956846249820172) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171595) (lf 3227975) (lf 1153042459476590672) (lf 1171595)) (node (lf 15839109284) (lf 1144019868669952024) (lf 15839109284) (lf 15839109284)) (node (lf 6376087635) (lf 9529876494) (lf 6376087635) (lf 6376087635)) (node (lf 141303419363561) (lf 7231790287708884205582) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 6641530511650192507012) (lf 3375481) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2023575) (lf 9371909845535072895004) (lf 2023575) (lf 2023575)) (node (lf 9371954918371161194702) (lf 135804450734150) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153058410315284712) (lf 8781713106670514438158) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6241361947) (lf 1026927928028200990) (lf 6241361947) (lf 6241361947)) (node (lf 581699) (lf 131953073684526) (lf 581699) (lf 581699)) (node (lf 134706081079461) (lf 8781316786604770230280) (lf 134706081079461) (lf 134706081079461)) (node (lf 2105473) (lf 8560172040397571784730) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2483134469) (lf 3178785) (lf 8707854102468317904964) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 1035944475614822484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5839151123) (lf 135798813409288) (lf 5839151123) (lf 5839151123)) (node (lf 68726792478821) (lf 8117261023746805940236) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 9961593105864873598982) (lf 3490133) (lf 129757271130206) (lf 9961593105864873598982)) (node (lf 104465350049934) (lf 864783497901178908) (lf 104465350049934) (lf 104465350049934)) (node (lf 1810525) (lf 1062930883906732052) (lf 1810525) (lf 1810525)) (node (lf 2007251) (lf 8191048001141289992206) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 3277185) (lf 10671546515) (lf 10671546515)) (node (lf 16711622825) (lf 9372062967922403770396) (lf 16711622825) (lf 16711622825)) (node (lf 8657838161) (lf 135804450734160) (lf 8657838161) (lf 8657838161)) (node (lf 17114816747) (lf 8781388850795878055956) (lf 17114816747) (lf 17114816747))) (node (node (lf 990878240020267148) (lf 107214464712756) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1026937276495052932) (lf 131954818515016) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108203214755541699262988326) (lf 8191093033839028895752) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358772929) (lf 1062934181703188506) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1006706695) (lf 3244331) (lf 140746078945350) (lf 1006706695)) (node (lf 2751782949) (lf 1144037463741677664) (lf 2751782949) (lf 2751782949)) (node (lf 12544308438262509879316) (lf 1112518859460280328) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1135039063399416036) (lf 9395814412) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1812111379) (lf 3514795) (lf 8781713150650979549278) (lf 1812111379)) (node (lf 1532083) (lf 1116987276057837596) (lf 1532083) (lf 1532083)) (node (lf 123709890977949) (lf 98417297195044) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389566565) (lf 8117450176030667472910) (lf 8389566565) (lf 8389566565))) (node (node (lf 84122707067016) (lf 756690508633669660) (lf 84122707067016) (lf 84122707067016)) (node (lf 8389091381) (lf 900814494748966952) (lf 8389091381) (lf 8389091381)) (node (lf 8634112179769926238370) (lf 16577822828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224768237) (lf 1153002877057810452) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 87421577519247) (lf 139651064365182) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729796874249) (lf 1008911882130292794) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 1044909887320539144) (lf 66527500738633) (lf 66527500738633)) (node (lf 9482761497348356702400) (lf 882795691616272420) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 9740205152082650513412) (lf 3506487) (lf 1062977062656868422) (lf 9740205152082650513412)) (node (lf 128105521160357) (lf 6198808653873847435288) (lf 128105521160357) (lf 128105521160357)) (node (lf 1761367) (lf 1112516660705427468) (lf 1761367) (lf 1761367)) (node (lf 132507192090799) (lf 127552744914956) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190542357) (lf 3260781) (lf 46731190542357) (lf 46731190542357)) (node (lf 466967) (lf 1008911880117026844) (lf 466967) (lf 466967)) (node (lf 69825498701911) (lf 990899678147739716) (lf 69825498701911) (lf 69825498701911)) (node (lf 2023543) (lf 999877188910710798) (lf 2023543) (lf 2023543))) (node (node (lf 120407194837147) (lf 1035913685531148316) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575583) (lf 8486403086197690269736) (lf 12953575583) (lf 12953575583)) (node (lf 107598382910851810972958756) (lf 639585918575034376) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 115457138711704186634747966) (lf 8707908119275567382548) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 158331687895064) (lf 1135014320561684532) (lf 158331687895064) (lf 158331687895064)) (node (lf 1925327) (lf 1135033562820477030) (lf 1925327) (lf 1925327)) (node (lf 132506789388489) (lf 140746616209416) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178765) (lf 1062939679261327396) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 129753378816036) (lf 155653)) (node (lf 1335331) (lf 109964250579016) (lf 1335331) (lf 1335331)) (node (lf 1794187) (lf 9150593976835685220424) (lf 1794187) (lf 1794187)) (node (lf 136905372803273) (lf 8560289124092278980616) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13490004103) (lf 3309885) (lf 1153052355081388102) (lf 13490004103)) (node (lf 1044928033423917192) (lf 774711505085333528) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122609976631447) (lf 806229005224329230) (lf 122609976631447) (lf 122609976631447)) (node (lf 131407411994799) (lf 9445723834631716569100) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840614172431630340) (lf 3244399) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515687) (lf 1135012669683630108) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 1062957276212330564) (lf 69825364418591) (lf 69825364418591)) (node (lf 2040055) (lf 122055320911886) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539944263818) (lf 1135014318951071772) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819226783) (lf 9298113868637915480104) (lf 12819226783) (lf 12819226783)) (node (lf 128108474425509) (lf 8707502788712033533960) (lf 128108474425509) (lf 128108474425509)) (node (lf 141304358985951) (lf 738675006653104154) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1597579) (lf 3375385) (lf 1062957271447371844) (lf 1597579)) (node (lf 125905692565667) (lf 1008916280780783688) (lf 125905692565667) (lf 125905692565667)) (node (lf 53331750412361) (lf 129754385539180) (lf 53331750412361) (lf 53331750412361)) (node (lf 8255299691) (lf 666609715362562060) (lf 8255299691) (lf 8255299691))) (node (node (lf 17985404941) (lf 3293515) (lf 1062977062656868432) (lf 17985404941)) (node (lf 1433647) (lf 864778000342958108) (lf 1433647) (lf 1433647)) (node (lf 104576584825608357357961242) (lf 990869991333789710) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140753663525096) (lf 8191020979543525720078) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7822230220957885309060) (lf 3506553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825541145) (lf 9371954881531346681884) (lf 3825541145) (lf 3825541145)) (node (lf 9371950412022486253726) (lf 129749620408371) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 2056315) (lf 84672327663636) (lf 2056315) (lf 2056315))) (node (node (lf 6241361933) (lf 94569274826792) (lf 6241361933) (lf 6241361933)) (node (lf 1613893) (lf 131953878990906) (lf 1613893) (lf 1613893)) (node (lf 8707908163813707907236) (lf 84671522357256) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 1729453183866994784) (lf 10335338522) (lf 1729453183866994784) (lf 1729453183866994784)))) (node (node (node (lf 9463472261) (lf 3326241) (lf 8707908145663846449220) (lf 9463472261)) (node (lf 6912548903) (lf 1144030866671910996) (lf 6912548903) (lf 6912548903)) (node (lf 14698569875) (lf 990866690986631176) (lf 14698569875) (lf 14698569875)) (node (lf 200119438647396) (lf 738667310071709708) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 13892837519) (lf 3490135) (lf 140753058660456) (lf 13892837519)) (node (lf 1071961176664227982) (lf 8486258964412544385052) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555767837) (lf 135800021368858) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056403) (lf 738668408912248846) (lf 2056403) (lf 2056403))) (node (node (lf 7895918115861830975622) (lf 878300893584719896) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1007675) (lf 1008900885134966814) (lf 1007675) (lf 1007675)) (node (lf 17181712606) (lf 127555362160720) (lf 17181712606) (lf 17181712606)) (node (lf 9372081034554964132026) (lf 8191237155624174780436) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1302559) (lf 109962706640968) (lf 1302559) (lf 1302559)) (node (lf 98531217785703672605851654) (lf 131956429127776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 107761266884616) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224686273) (lf 127553684439066) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4764852231) (lf 3244337) (lf 15972810822) (lf 4764852231)) (node (lf 7046766629) (lf 1144039662764933220) (lf 7046766629) (lf 7046766629)) (node (lf 117112149942421) (lf 693631311851765772) (lf 117112149942421) (lf 117112149942421)) (node (lf 1957999) (lf 1071933684510670860) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 3539301) (lf 10403094675) (lf 10403094675)) (node (lf 3825639445) (lf 864790094971043868) (lf 3825639445) (lf 3825639445)) (node (lf 123709890928797) (lf 1112510065246175268) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980582645) (lf 9445615749340171108366) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673631771) (lf 878300893853155356) (lf 32437673631771) (lf 32437673631771)) (node (lf 173731159162908) (lf 1080962877890134056) (lf 173731159162908) (lf 173731159162908)) (node (lf 55531981545509) (lf 5682227753418909384712) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304224653533) (lf 1062930883168305172) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122608365592719) (lf 1008913530592428078) (lf 122608365592719) (lf 122608365592719)) (node (lf 127556839309448) (lf 1117002671636545608) (lf 127556839309448) (lf 127556839309448)) (node (lf 132506789404901) (lf 990866690986868744) (lf 132506789404901) (lf 132506789404901)) (node (lf 3252619) (lf 90165322760228) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3260687) (lf 9445723847825856102436) (lf 286739)) (node (lf 11208532131) (lf 123158390112352) (lf 11208532131) (lf 11208532131)) (node (lf 6376005711) (lf 1080989268317077576) (lf 6376005711) (lf 6376005711)) (node (lf 9150666052579048063176) (lf 8781695088973470040072) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 92919001325701) (lf 3178821) (lf 15838576720) (lf 92919001325701)) (node (lf 163831125229602) (lf 105564660236312) (lf 163831125229602) (lf 163831125229602)) (node (lf 135254830145686) (lf 882803942785318926) (lf 135254830145686) (lf 135254830145686)) (node (lf 9372026984762366017710) (lf 9445732841830971326476) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 3482023) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466535) (lf 1080973872201269276) (lf 1466535) (lf 1466535)) (node (lf 140202833862875) (lf 12013142086) (lf 140202833862875) (lf 140202833862875)) (node (lf 2039929) (lf 8560280120191559106574) (lf 2039929) (lf 2039929))) (node (node (lf 1946378261) (lf 878304192522305566) (lf 1946378261) (lf 1946378261)) (node (lf 12953567416) (lf 9150611973642008690728) (lf 12953567416) (lf 12953567416)) (node (lf 134706081112293) (lf 666607516339306504) (lf 134706081112293) (lf 134706081112293)) (node (lf 140204578824415) (lf 8707601877799440515098) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 7158066364012550996100) (lf 3195163) (lf 122058944790596) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 131954818703432) (lf 125905692598437) (lf 125905692598437)) (node (lf 184724396580942) (lf 806229004821676040) (lf 184724396580942) (lf 184724396580942)) (node (lf 16040960235) (lf 8191020978444014092300) (lf 16040960235) (lf 16040960235))) (node (node (lf 11611119757) (lf 3244369) (lf 1153052355081388112) (lf 11611119757)) (node (lf 909359) (lf 8412426952121298173980) (lf 909359) (lf 909359)) (node (lf 14832853147) (lf 1112519959374577678) (lf 14832853147) (lf 14832853147)) (node (lf 1007715) (lf 9445399576558056931342) (lf 1007715) (lf 1007715))) (node (node (lf 5838659603) (lf 3391869) (lf 5838659603) (lf 5838659603)) (node (lf 12416622761) (lf 9371972895929856196636) (lf 12416622761) (lf 12416622761)) (node (lf 6510338141) (lf 140749501890630) (lf 6510338141) (lf 6510338141)) (node (lf 8389615675) (lf 8707556838504631844884) (lf 8389615675) (lf 8389615675))) (node (node (lf 6241361941) (lf 954870334661230632) (lf 6241361941) (lf 6241361941)) (node (lf 11953940559313576148996) (lf 123158188621920) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8781343808202534502408) (lf 1892455) (lf 1892455)) (node (lf 141304359002337) (lf 1062934181703106586) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10000375941) (lf 3309861) (lf 9445804930211334963268) (lf 10000375941)) (node (lf 15503532199) (lf 1135024766928781398) (lf 15503532199) (lf 15503532199)) (node (lf 51132995624981) (lf 1112511162878771208) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104127639781) (lf 107761535320076) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 9530605704) (lf 3195229) (lf 8560289170271767347292) (lf 9530605704)) (node (lf 2490408) (lf 837764099160358940) (lf 2490408) (lf 2490408)) (node (lf 12839366271999406669852) (lf 1062947928685772826) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1728691) (lf 8191093037137563779086) (lf 1728691) (lf 1728691))) (node (node (lf 1677893641) (lf 954870333587488792) (lf 1677893641) (lf 1677893641)) (node (lf 138001528610971) (lf 864793393640194078) (lf 138001528610971) (lf 138001528610971)) (node (lf 106993846205060452603936802) (lf 140749501890640) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70926889492573) (lf 81369229738004) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6375596059) (lf 123158389948512) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 900825490267897902) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 8707745983091911983112) (lf 1908841) (lf 1908841)) (node (lf 141303956119745) (lf 8707854079378573721626) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 11208302727) (lf 3391797) (lf 1062970465587003462) (lf 11208302727)) (node (lf 7046897705) (lf 1144040762276560998) (lf 7046897705) (lf 7046897705)) (node (lf 134704470204565) (lf 135799081926668) (lf 134704470204565) (lf 134704470204565)) (node (lf 69826438094895) (lf 999876089399083020) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14161240211) (lf 3506535) (lf 14161240211) (lf 14161240211)) (node (lf 134702322458773) (lf 8264979100320919928860) (lf 134702322458773) (lf 134702322458773)) (node (lf 1008927827197329564) (lf 107764152582212) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16980549861) (lf 999877188910628878) (lf 16980549861) (lf 16980549861))) (node (node (lf 10404224882845128286226) (lf 900827138327379996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228341791) (lf 900825489865244712) (lf 4228341791) (lf 4228341791)) (node (lf 64328477483077) (lf 8190984947447971807240) (lf 64328477483077) (lf 64328477483077)) (node (lf 1153060609606975708) (lf 127553281785876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 999903581552459918) (lf 1135014320159031342) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 876623) (lf 1035951072483262560) (lf 876623) (lf 876623)) (node (lf 136905372803303) (lf 1071931485487497224) (lf 136905372803303) (lf 136905372803303)) (node (lf 3383707) (lf 1044925280483328036) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1106053) (lf 3490067) (lf 999906875724578884) (lf 1106053)) (node (lf 55528894308389) (lf 16107724992) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449731143) (lf 1117024662405972040) (lf 7449731143) (lf 7449731143)) (node (lf 9150666052579047833768) (lf 639588117598289932) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 110512261243017) (lf 3293509) (lf 1044956066809086032) (lf 110512261243017)) (node (lf 1342130966965370914) (lf 1008911879848591384) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6241869907) (lf 135799216062478) (lf 6241869907) (lf 6241869907)) (node (lf 9372022478413690945710) (lf 8781713105571002810380) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516071190661) (lf 3506547) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023615) (lf 9150539909450900865052) (lf 2023615) (lf 2023615)) (node (lf 140202833862815) (lf 120952453644339) (lf 140202833862815) (lf 140202833862815)) (node (lf 13872496543863466164280) (lf 8781650056275731136526) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1946378261) (lf 954870333990141982) (lf 1946378261) (lf 1946378261)) (node (lf 17181450424) (lf 1135039058768003112) (lf 17181450424) (lf 17181450424)) (node (lf 134705812644005) (lf 8191020976244990836744) (lf 134705812644005) (lf 134705812644005)) (node (lf 9445881521099733975230) (lf 107762474844186) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2483101701) (lf 3326235) (lf 140750642741316) (lf 2483101701)) (node (lf 125906229436549) (lf 963886881576763476) (lf 125906229436549) (lf 125906229436549)) (node (lf 6107603027) (lf 1112479277041090568) (lf 6107603027) (lf 6107603027)) (node (lf 16846282987) (lf 693631313126834188) (lf 16846282987) (lf 16846282987))) (node (node (lf 1216014782356905990) (lf 3375445) (lf 130856648556636) (lf 1216014782356905990)) (node (lf 7449468943) (lf 9371657643955939688476) (lf 7449468943) (lf 7449468943)) (node (lf 14698569883) (lf 98416223453204) (lf 14698569883) (lf 14698569883)) (node (lf 2023669) (lf 693632413309550606) (lf 2023669) (lf 2023669))) (node (node (lf 10268893331) (lf 3441023) (lf 10268893331) (lf 10268893331)) (node (lf 12953526425) (lf 1135039057962696732) (lf 12953526425) (lf 12953526425)) (node (lf 70925010313297) (lf 974928) (lf 70925010313297) (lf 70925010313297)) (node (lf 16980599019) (lf 738671708118220820) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230797) (lf 1116999921246863400) (lf 121506572230797) (lf 121506572230797)) (node (lf 954873085387358340) (lf 138551351410812) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 61029808365639) (lf 738665111048454152) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358969537) (lf 990876586591518746) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13221666949) (lf 3522857) (lf 127550328799302) (lf 13221666949)) (node (lf 15503515783) (lf 131956429316192) (lf 15503515783) (lf 15503515783)) (node (lf 64327135043605) (lf 1112516660436992008) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057823917) (lf 8781532961585907662860) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1147016) (lf 3342685) (lf 9445777921807710224476) (lf 1147016)) (node (lf 417827) (lf 1008900885000749084) (lf 417827) (lf 417827)) (node (lf 12839492374438441811996) (lf 882803944261713956) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8121131109) (lf 882783596988366862) (lf 8121131109) (lf 8121131109))) (node (node (lf 84122774184073) (lf 1116999920173121560) (lf 84122774184073) (lf 84122774184073)) (node (lf 137451705688218) (lf 783720904437121064) (lf 137451705688218) (lf 137451705688218)) (node (lf 15772475619) (lf 16577691740) (lf 15772475619) (lf 15772475619)) (node (lf 8389566557) (lf 1044916484390305812) (lf 8389566557) (lf 8389566557))) (node (node (lf 6375596047) (lf 136352529481848) (lf 6375596047) (lf 6375596047)) (node (lf 57729796874309) (lf 1026926280237154356) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 9127378952) (lf 66527500755017) (lf 66527500755017)) (node (lf 9482770506747171569856) (lf 8781695098869074690074) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 40134926082057) (lf 3408183) (lf 1062971565098647622) (lf 40134926082057)) (node (lf 128104447402149) (lf 1135043458626453624) (lf 128104447402149) (lf 128104447402149)) (node (lf 1098995421161226388) (lf 16577036300) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13503584176538181550126) (lf 1152998479011381260) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 46730922074131) (lf 3178861) (lf 46730922074131) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 9371783744745506291740) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1826911) (lf 16577495108) (lf 1826911) (lf 1826911)) (node (lf 16443547829) (lf 1152999578522927118) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404369013426501148690) (lf 1008892087766876188) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8523341855) (lf 1135012670488936488) (lf 8523341855) (lf 8523341855)) (node (lf 64328208785445) (lf 5682236760618164142088) (lf 64328208785445) (lf 64328208785445)) (node (lf 2089087) (lf 8707854076080038838292) (lf 2089087) (lf 2089087))) (node (node (lf 6509813789) (lf 1026927929504596020) (lf 6509813789) (lf 6509813789)) (node (lf 1486246157188972610) (lf 1144037463540351072) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 136904835915945) (lf 127552476479496) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260681) (lf 990882084149657636) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 13153992772) (lf 1204359)) (node (lf 10773348927599102173188) (lf 138551552901244) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 7449731087) (lf 9150621013826612281444) (lf 7449731087) (lf 7449731087)) (node (lf 7315742819) (lf 8559928838321111941132) (lf 7315742819) (lf 7315742819))) (node (node (lf 1269899) (lf 3293511) (lf 1044957166320730192) (lf 1269899)) (node (lf 129753983254668) (lf 1080973871932833816) (lf 129753983254668) (lf 129753983254668)) (node (lf 8255168603) (lf 12013649934) (lf 8255168603) (lf 8255168603)) (node (lf 141303419347177) (lf 666610814874189838) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7822122132367603810436) (lf 3408249) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9076653869361316282518) (lf 8412724189696705167388) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8265145767599913156766) (lf 122053777408070) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445854497302812360888) (lf 6051225691885624573972) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1946329101) (lf 131954482855966) (lf 1946329101) (lf 1946329101)) (node (lf 811075) (lf 105565197271092) (lf 811075) (lf 811075)) (node (lf 130307497435301) (lf 6051225685288554807304) (lf 130307497435301) (lf 130307497435301)) (node (lf 70927023841401) (lf 8707745992987516633114) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630618117) (lf 3211553) (lf 8781641078763290329156) (lf 4630618117)) (node (lf 8412526037914533249156) (lf 131955624009812) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14430150867) (lf 98415418146824) (lf 14430150867) (lf 14430150867)) (node (lf 1639378441399517284) (lf 8191048000041778364428) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10671480967) (lf 3359063) (lf 130856782774366) (lf 10671480967)) (node (lf 130854635823270) (lf 7379454319987958022172) (lf 130854635823270) (lf 130854635823270)) (node (lf 53332555817045) (lf 1112518860265586708) (lf 53332555817045) (lf 53332555817045)) (node (lf 2007219) (lf 8559982882616152113166) (lf 2007219) (lf 2007219))) (node (node (lf 14429642899) (lf 3309953) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 9372080982320913285148) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 122052099571763) (lf 141302345490653) (lf 141302345490653)) (node (lf 17114816731) (lf 882786895523250196) (lf 17114816731) (lf 17114816731))) (node (node (lf 120956816408724) (lf 102266125246522) (lf 120956816408724) (lf 120956816408724)) (node (lf 56630687899719) (lf 1008923975818674262) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777123) (lf 8707601867903835865096) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304224751857) (lf 1071941381092147226) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 1543577607) (lf 3309867) (lf 14764703814) (lf 1543577607)) (node (lf 2751782921) (lf 1035953271707844708) (lf 2751782921) (lf 2751782921)) (node (lf 12544308434414017740820) (lf 1071931485487259656) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1080994218402152620) (lf 990868890010042380) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1812127763) (lf 3228003) (lf 9445804944504986124382) (lf 1812127763)) (node (lf 1466531) (lf 1135001674567352348) (lf 1466531) (lf 1466531)) (node (lf 139103053766869) (lf 135800692539428) (lf 139103053766869) (lf 139103053766869)) (node (lf 8389566549) (lf 8191237152325639897102) (lf 8389566549) (lf 8389566549))) (node (node (lf 101165338640532) (lf 878294296783290396) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389091357) (lf 1008900885806055464) (lf 8389091357) (lf 8389091357)) (node (lf 1876069) (lf 1112516666074136668) (lf 1876069) (lf 1876069)) (node (lf 141304224768221) (lf 9932767252) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 105014032031887) (lf 107215270035502) (lf 105014032031887) (lf 105014032031887)) (node (lf 128106595131529) (lf 1026926280639807546) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500738601) (lf 1062924286098456584) (lf 66527500738601) (lf 66527500738601)) (node (lf 3162371) (lf 882795692287361060) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9740205152083657170950) (lf 3522871) (lf 1071984262045827142) (lf 9740205152083657170950)) (node (lf 128104447385737) (lf 774704908015468568) (lf 128104447385737) (lf 128104447385737)) (node (lf 52232641470535) (lf 1112518859728715788) (lf 52232641470535) (lf 52232641470535)) (node (lf 140203907735783) (lf 129751768203276) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801155093) (lf 3309933) (lf 46732801155093) (lf 46732801155093)) (node (lf 516119) (lf 1026926278626541596) (lf 516119) (lf 516119)) (node (lf 53332690001951) (lf 999906881429028932) (lf 53332690001951) (lf 53332690001951)) (node (lf 991351) (lf 1062927584633421838) (lf 991351) (lf 991351))) (node (node (lf 120409073885339) (lf 131954482839580) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114341567) (lf 1080973873006575656) (lf 17114341567) (lf 17114341567)) (node (lf 107598678058756990325784612) (lf 639585919246123016) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 115457138711704186634616894) (lf 8781695095570539806740) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1297089471254331416) (lf 1144021519816441908) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1695883) (lf 136355549544568) (lf 1695883) (lf 1695883)) (node (lf 132506789388457) (lf 8191345235418162102280) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195149) (lf 1071946878650286116) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 130852890460196) (lf 286725)) (node (lf 303139) (lf 116561320345684) (lf 303139) (lf 303139)) (node (lf 1053962173398139018) (lf 9298167929425630068808) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 136905372803241) (lf 8707863076682223829000) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 92919001325703) (lf 3326269) (lf 14764703824) (lf 92919001325703)) (node (lf 1044936279962468488) (lf 1080956279746527256) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 135254830145746) (lf 806234502782550030) (lf 135254830145746) (lf 135254830145746)) (node (lf 140203773485231) (lf 8560289126291302236172) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1515671) (lf 8265042150715703230492) (lf 1515671) (lf 1515671)) (node (lf 69825364353055) (lf 1062957272185798724) (lf 69825364353055) (lf 69825364353055)) (node (lf 2089207) (lf 127552879132686) (lf 2089207) (lf 2089207))) (node (node (lf 8043618171440365453450) (lf 1144021518205829148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325167) (lf 9298167911833444024360) (lf 17114325167) (lf 17114325167)) (node (lf 130307497681093) (lf 5682263782215928414216) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304358887647) (lf 90170288537626) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335443) (lf 3408153) (lf 1071964470836330564) (lf 1335443)) (node (lf 125906229436579) (lf 1026930679290298440) (lf 125906229436579) (lf 125906229436579)) (node (lf 1513262256791076936) (lf 666607515064238088) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 909419) (lf 666609716033650700) (lf 909419) (lf 909419))) (node (node (lf 147336437276676) (lf 3342667) (lf 1071984262045827152) (lf 147336437276676)) (node (lf 385063) (lf 7822131141761518780444) (lf 385063) (lf 385063)) (node (lf 14967087323) (lf 1044933529370951694) (lf 14967087323) (lf 14967087323)) (node (lf 974965) (lf 8559955861018387841038) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 8486529180390187106332) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 129754385449030) (lf 1843297) (lf 1843297)) (node (lf 8523849851) (lf 8117261028144852451348) (lf 8523849851) (lf 8523849851))) (node (node (lf 761885) (lf 107213927809064) (lf 761885) (lf 761885)) (node (lf 55531042054213) (lf 109964049088584) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003056068993060733092) (lf 8117261021547782684680) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 1729453183732744288) (lf 990876586591436826) (lf 1729453183732744288) (lf 1729453183732744288)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 8781695121958818873412) (lf 10000343173)) (node (lf 6912532515) (lf 1008923977362178134) (lf 6912532515) (lf 6912532515)) (node (lf 8043744303020015894674) (lf 990890333439754248) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507057873125) (lf 90169349013516) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 13892968591) (lf 3539287) (lf 130857722298476) (lf 13892968591)) (node (lf 20401471528) (lf 1080956280014962716) (lf 20401471528) (lf 20401471528)) (node (lf 68725987057693) (lf 98416626106394) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056371) (lf 738668409583337486) (lf 2056371) (lf 2056371))) (node (node (lf 1253401) (lf 105563317952536) (lf 1253401) (lf 1253401)) (node (lf 8254873627) (lf 131952939352094) (lf 8254873627) (lf 8254873627)) (node (lf 17181712604) (lf 135805256138832) (lf 17181712604) (lf 17181712604)) (node (lf 2072701) (lf 8560172037099036901396) (lf 2072701) (lf 2072701))) (node (node (lf 2080595991) (lf 109964250415176) (lf 2080595991) (lf 2080595991)) (node (lf 1646665) (lf 1144037462198173792) (lf 1646665) (lf 1646665)) (node (lf 1108013067185963174) (lf 8117450172732132589576) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141304224555201) (lf 129752707727386) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 4764917767) (lf 3260721) (lf 17180917830) (lf 4764917767)) (node (lf 31338833158153) (lf 131956831969382) (lf 31338833158153) (lf 31338833158153)) (node (lf 134705007206597) (lf 1112473779751305228) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826438324327) (lf 1152998479011299340) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161191059) (lf 3359079) (lf 14161191059) (lf 14161191059)) (node (lf 3557072917) (lf 1080962877084827676) (lf 3557072917) (lf 3557072917)) (node (lf 139103322218653) (lf 1044933530847346724) (lf 139103322218653) (lf 139103322218653)) (node (lf 16712114405) (lf 78070694854670) (lf 16712114405) (lf 16712114405))) (node (node (lf 32437673615379) (lf 878304192388087836) (lf 32437673615379) (lf 32437673615379)) (node (lf 173731159113756) (lf 864793394311282728) (lf 173731159113756) (lf 173731159113756)) (node (lf 64328745951333) (lf 7231754255613330292744) (lf 64328745951333) (lf 64328745951333)) (node (lf 139104664527069) (lf 1071938082557263892) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 855771350710796430) (lf 1026927929101942830) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15570903176) (lf 1144024269400817736) (lf 15570903176) (lf 15570903176)) (node (lf 136904835916005) (lf 999873890375827464) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 11006427172) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548883) (lf 3293455) (lf 107757508804676) (lf 548883)) (node (lf 15235063971) (lf 125357413367908) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 9150611991234194735176) (lf 7449747535) (lf 7449747535)) (node (lf 9150666052579048063144) (lf 9445777875628221857800) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11342651529) (lf 3195205) (lf 15972810832) (lf 11342651529)) (node (lf 163834346455074) (lf 954857689203769368) (lf 163834346455074) (lf 163834346455074)) (node (lf 1108007568553951382) (lf 882783600276701198) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8855513644349823500462) (lf 8707908114877520871436) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117110136283283) (lf 3359091) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466519) (lf 9150485866255372320796) (lf 1466519) (lf 1466519)) (node (lf 140202833862871) (lf 16576544838) (lf 140202833862871) (lf 140202833862871)) (node (lf 13872528070710259515496) (lf 8707854072781503954958) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1946378253) (lf 105563720605726) (lf 1946378253) (lf 1946378253)) (node (lf 140750441922744) (lf 1080990365681238056) (lf 140750441922744) (lf 140750441922744)) (node (lf 130307766132933) (lf 666607517010395144) (lf 130307766132933) (lf 130307766132933)) (node (lf 140203773386943) (lf 8781388854094412939290) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1089541) (lf 3244315) (lf 127556503011396) (lf 1089541)) (node (lf 125906229469349) (lf 1117002671837872200) (lf 125906229469349) (lf 125906229469349)) (node (lf 184724396580936) (lf 738665109102297096) (lf 184724396580936) (lf 184724396580936)) (node (lf 15906726115) (lf 8707529812508821061644) (lf 15906726115) (lf 15906726115))) (node (node (lf 774704907278172292) (lf 3260753) (lf 122060555403356) (lf 774704907278172292)) (node (lf 3154436111) (lf 1080950782456741916) (lf 3154436111) (lf 3154436111)) (node (lf 14967070931) (lf 882803943187972116) (lf 14967070931) (lf 14967070931)) (node (lf 1007699) (lf 6051225688587089690638) (lf 1007699) (lf 1007699))) (node (node (lf 5838725143) (lf 3416479) (lf 5838725143) (lf 5838725143)) (node (lf 12416622745) (lf 1080990364875931676) (lf 12416622745) (lf 12416622745)) (node (lf 70925010329681) (lf 140754065293382) (lf 70925010329681) (lf 70925010329681)) (node (lf 8523833435) (lf 8781343814799604269076) (lf 8523833435) (lf 8523833435))) (node (node (lf 6241361933) (lf 1026927928699289640) (lf 6241361933) (lf 6241361933)) (node (lf 11953940565910645915652) (lf 125357211877476) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 57731273482311) (lf 9445426594857286320136) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304359002305) (lf 1071941381092065306) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11074117765) (lf 3326245) (lf 655430) (lf 11074117765)) (node (lf 11745419427) (lf 1144031966183538774) (lf 11745419427) (lf 11745419427)) (node (lf 46734814781461) (lf 1044909887320383496) (lf 46734814781461) (lf 46734814781461)) (node (lf 130307900350637) (lf 8191237151226128269324) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 9530605704) (lf 3244381) (lf 9445732885811436437596) (lf 9530605704)) (node (lf 1466419) (lf 105564660269084) (lf 1466419) (lf 1466419)) (node (lf 105181121531399715726983196) (lf 1112518860668239898) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9224480056518695862450) (lf 8560027918612425900046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3825410069) (lf 963877532842246168) (lf 3825410069) (lf 3825410069)) (node (lf 104466155454618) (lf 7379535385880762466334) (lf 104466155454618) (lf 104466155454618)) (node (lf 15504023779) (lf 140754065293392) (lf 15504023779) (lf 15504023779)) (node (lf 8658067565) (lf 9932685332) (lf 8658067565) (lf 8658067565))) (node (node (lf 2080563215) (lf 125357413204068) (lf 2080563215) (lf 2080563215)) (node (lf 57729796874311) (lf 1026926279834501166) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 8781532959386884407304) (lf 66527500755045) (lf 66527500755045)) (node (lf 141303419248833) (lf 8560289133987883630618) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 1071977664975962182) (lf 10134610055)) (node (lf 7046766601) (lf 136355549569144) (lf 7046766601) (lf 7046766601)) (node (lf 1098999269653364932) (lf 9395658764) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13503584176538450182222) (lf 1044912086343876620) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7748434236364146507923) (lf 3539303) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828761849185206420) (lf 8412553052910864777244) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1135030266232520860) (lf 135802839941188) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980549845) (lf 1044913185855422478) (lf 16980549845) (lf 16980549845))) (node (node (lf 10404368998033204142098) (lf 954848892238331932) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523341883) (lf 1008911880922333224) (lf 8523341883) (lf 8523341883)) (node (lf 57731139018789) (lf 8707493781512778776584) (lf 57731139018789) (lf 57731139018789)) (node (lf 1153060609606910172) (lf 129752305074196) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 999903581552427150) (lf 107215270084660) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 745539) (lf 131956429291616) (lf 745539) (lf 745539)) (node (lf 132506789404873) (lf 1152996279988125704) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178761) (lf 1071946878650204196) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1044942872669372484) (lf 1204357)) (node (lf 10773132748219717271556) (lf 136352327884920) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 5302181903) (lf 1135039060915486792) (lf 5302181903) (lf 5302181903)) (node (lf 9150666052578913616040) (lf 639588118269378572) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7379454317793297612932) (lf 3342661) (lf 1062970465587003472) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 131954281480216) (lf 130303739076749) (lf 130303739076749)) (node (lf 8255152219) (lf 98415820800014) (lf 8255152219) (lf 8255152219)) (node (lf 132507192107241) (lf 5682263785514463297550) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 117110136316053) (lf 3539315) (lf 117110136316053) (lf 117110136316053)) (node (lf 1368215) (lf 8265105201110486532124) (lf 1368215) (lf 1368215)) (node (lf 140202699612319) (lf 120958292295750) (lf 140202699612319) (lf 140202699612319)) (node (lf 141303956283625) (lf 8707908115977032499214) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51129237069845) (lf 963877533244899358) (lf 51129237069845) (lf 51129237069845)) (node (lf 1597507) (lf 105564794617902) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 8559955857719852957704) (lf 128108474179749) (lf 128108474179749)) (node (lf 9445881518900173848766) (lf 8117450182627737239578) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4630585349) (lf 3440927) (lf 8191345268403510935620) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 1008922877850550356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5704933395) (lf 882803942382665736) (lf 5704933395) (lf 5704933395)) (node (lf 1126030764565946594) (lf 693631313797922828) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 1216014783430647814) (lf 3391829) (lf 140752253354076) (lf 1216014783430647814)) (node (lf 131403384938639) (lf 6641584557038233780252) (lf 131403384938639) (lf 131403384938639)) (node (lf 16846119067) (lf 135799618797588) (lf 16846119067) (lf 16846119067)) (node (lf 2056437) (lf 84671925010446) (lf 2056437) (lf 2056437))) (node (node (lf 10671562903) (lf 3506559) (lf 10671562903) (lf 10671562903)) (node (lf 16711688377) (lf 1144046257217454108) (lf 16711688377) (lf 16711688377)) (node (lf 6510321745) (lf 2023504) (lf 6510321745) (lf 6510321745)) (node (lf 16980599003) (lf 90169885884436) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506572181645) (lf 1135014319756378152) (lf 121506572181645) (lf 121506572181645)) (node (lf 1026930679425286276) (lf 139650863038590) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61029808136231) (lf 90169080578056) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304358904033) (lf 999883785980477466) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13221798021) (lf 3162411) (lf 129749620490310) (lf 13221798021)) (node (lf 8486285992611741450374) (lf 1117015865977405536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12544308438262509879364) (lf 1062924286098300936) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104396091565) (lf 9445615748240659480588) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 3162463) (lf 9445804943405474496604) (lf 1204243)) (node (lf 417811) (lf 1026915283510263836) (lf 417811) (lf 417811)) (node (lf 123709890978005) (lf 98417297113124) (lf 123709890978005) (lf 123709890978005)) (node (lf 8121131093) (lf 882783597659455502) (lf 8121131093) (lf 8121131093))) (node (node (lf 101715094446217) (lf 1135014318682636312) (lf 101715094446217) (lf 101715094446217)) (node (lf 137451504287898) (lf 837764099965665320) (lf 137451504287898) (lf 137451504287898)) (node (lf 15504007331) (lf 16577708126) (lf 15504007331) (lf 15504007331)) (node (lf 8389501021) (lf 1062930883168223252) (lf 8389501021) (lf 8389501021))) (node (node (lf 52228882915343) (lf 138550008963196) (lf 52228882915343) (lf 52228882915343)) (node (lf 44535120437257) (lf 1080973873811882036) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500754985) (lf 990866690986786824) (lf 66527500754985) (lf 66527500754985)) (node (lf 9482770506746634698944) (lf 8781713113267584204826) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9740061028098481635332) (lf 3424567) (lf 1071978764487606342) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 1144050657881211000) (lf 128104447402121) (lf 128104447402121)) (node (lf 9003002017000365523092) (lf 1112510063635562508) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192090855) (lf 120955675049996) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46732801122323) (lf 3195245) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098977826827436180) (lf 900825489059938332) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332690034775) (lf 990899676335603763) (lf 53332690034775) (lf 53332690034775)) (node (lf 16443416757) (lf 9530114062) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421711769747) (lf 1008913529384468508) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575611) (lf 8265042157312772997160) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280644) (lf 6051171642093026263048) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 70927023726687) (lf 8707863083279293595668) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 6509813785) (lf 131954483036212) (lf 6509813785) (lf 6509813785)) (node (lf 1695939) (lf 131956697727076) (lf 1695939) (lf 1695939)) (node (lf 128108608430249) (lf 129751499767816) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293449) (lf 999889283538616356) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 990899676335702084) (lf 1335431)) (node (lf 95119098552483) (lf 139651064529022) (lf 95119098552483) (lf 95119098552483)) (node (lf 16040845519) (lf 1117024664285020260) (lf 16040845519) (lf 16040845519)) (node (lf 8255283307) (lf 8707502790911056789516) (lf 8255283307) (lf 8255283307))) (node (node (lf 1155085) (lf 3162443) (lf 1062971565098647632) (lf 1155085)) (node (lf 15839109260) (lf 1080987066072563736) (lf 15839109260) (lf 15839109260)) (node (lf 6376087579) (lf 9530433550) (lf 6376087579) (lf 6376087579)) (node (lf 132507124990184) (lf 666610815545278478) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7822230220957885309074) (lf 3424633) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639465) (lf 1080987066340999196) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194654) (lf 135804584968262) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1153058410315284664) (lf 7231817312605183361044) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 237589) (lf 1116999920575774750) (lf 237589) (lf 237589)) (node (lf 1614019) (lf 131953476337716) (lf 1614019) (lf 1614019)) (node (lf 134705543946405) (lf 7231817306008113594376) (lf 134705543946405) (lf 134705543946405)) (node (lf 70927023841377) (lf 8781532969282489057306) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 2483200005) (lf 3244321) (lf 8560289157077627813956) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1117009268907638868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698586323) (lf 135798813491208) (lf 14698586323) (lf 14698586323)) (node (lf 200118431989860) (lf 8559982881516640485388) (lf 200118431989860) (lf 200118431989860))) (node (node (lf 11745222791) (lf 3408215) (lf 140752387571806) (lf 11745222791)) (node (lf 130853629116558) (lf 7822176177757792567324) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725987057755) (lf 806234503587856410) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056439) (lf 8707556835206096961550) (lf 2056439) (lf 2056439))) (node (node (lf 10671546503) (lf 878287699444989976) (lf 10671546503) (lf 10671546503)) (node (lf 1531963) (lf 774711505487986718) (lf 1531963) (lf 1531963)) (node (lf 140752589668572) (lf 122057803939920) (lf 140752589668572) (lf 140752589668572)) (node (lf 17114816699) (lf 882786896194338836) (lf 17114816699) (lf 17114816699))) (node (node (lf 120956816408716) (lf 107214867365946) (lf 120956816408716) (lf 120956816408716)) (node (lf 56630687948871) (lf 1144031964640034902) (lf 56630687948871) (lf 56630687948871)) (node (lf 131407277777063) (lf 8781388844198808289288) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751841) (lf 1153006175592775706) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617319431) (lf 3326251) (lf 14898937926) (lf 2617319431)) (node (lf 7046766631) (lf 131956697751652) (lf 7046766631) (lf 7046766631)) (node (lf 12544308438262509764628) (lf 1071955126732570632) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135039063399415980) (lf 999876089399001100) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5570256915) (lf 3375461) (lf 8781713156148537688168) (lf 5570256915)) (node (lf 1466515) (lf 1144008873822109724) (lf 1466515) (lf 1466515)) (node (lf 121510733455517) (lf 11006271524) (lf 121510733455517) (lf 121510733455517)) (node (lf 8389566517) (lf 8560172033800502018062) (lf 8389566517) (lf 8389566517))) (node (node (lf 101165338640520) (lf 94568470110236) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389042205) (lf 131952939434024) (lf 8389042205) (lf 8389042205)) (node (lf 59930430972003) (lf 1112518865231642718) (lf 59930430972003) (lf 59930430972003)) (node (lf 139105067180253) (lf 990873288056635412) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 122606218076303) (lf 900827139535339566) (lf 122606218076303) (lf 122606218076303)) (node (lf 15570903236) (lf 131954281758778) (lf 15570903236) (lf 15570903236)) (node (lf 57731139051561) (lf 1071931485487415304) (lf 57731139051561) (lf 57731139051561)) (node (lf 3195139) (lf 107763145932836) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740205152083657170948) (lf 3178813) (lf 1153049056546455622) (lf 9740205152083657170948)) (node (lf 128105521160329) (lf 864776900562878488) (lf 128105521160329) (lf 128105521160329)) (node (lf 52232641372183) (lf 666610813599121422) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507192058031) (lf 130851279847436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801187861) (lf 3342701) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123072213014) (lf 1035933477881298972) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701855) (lf 1044942877702815812) (lf 69825498701855) (lf 69825498701855)) (node (lf 1040503) (lf 1071934784022380558) (lf 1040503) (lf 1040503))) (node (node (lf 102815008776339) (lf 1116978478823964700) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325103) (lf 9150485872852442087464) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076773038304034852) (lf 78074452492296) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 115457138711704186097745982) (lf 8781713109969049321492) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 158336117096476) (lf 107215270133818) (lf 158336117096476) (lf 158336117096476)) (node (lf 1794243) (lf 138554572800124) (lf 1794243) (lf 1794243)) (node (lf 136904835899593) (lf 8560280116893024223240) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244301) (lf 120957285662756) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155655) (lf 3211535) (lf 8191345250811324891172) (lf 155655)) (node (lf 319523) (lf 117660831973462) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 9371954905720602493000) (lf 1695823) (lf 1695823)) (node (lf 132506789159081) (lf 8781650052977196253192) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110511187370119) (lf 3350935) (lf 14898937936) (lf 110511187370119)) (node (lf 1044936279962452104) (lf 783720903363379224) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1108007568553951382) (lf 1112479277443743758) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140203773452463) (lf 8707863078881247084556) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980840616371656237060) (lf 3309935) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2023609) (lf 8412616103305648078876) (lf 2023609) (lf 2023609)) (node (lf 105784551419033653416149022) (lf 1071964475467087940) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2023655) (lf 129751902421006) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539877081226) (lf 107213927727134) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325151) (lf 8486529186987256873000) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681061) (lf 6051198663690790535176) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304358887615) (lf 8117306067439661121562) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597587) (lf 3490073) (lf 1153029265336959044) (lf 1597587)) (node (lf 99517413531813) (lf 1035937878545055816) (lf 99517413531813) (lf 99517413531813)) (node (lf 1513262256791076936) (lf 666607519627640840) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 876643) (lf 81373255860236) (lf 876643) (lf 876643))) (node (node (lf 10537246853) (lf 3178833) (lf 1071986461069115472) (lf 10537246853)) (node (lf 516143) (lf 7895918118056491204636) (lf 516143) (lf 516143)) (node (lf 14832853203) (lf 1062947927880466446) (lf 14832853203) (lf 14832853203)) (node (lf 958563) (lf 8707529813608332689422) (lf 958563) (lf 958563))) (node (node (lf 2080579607) (lf 3187075) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 1080989265364287516) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 129750358917190) (lf 53332690051153) (lf 53332690051153)) (node (lf 8389615723) (lf 8191048004439824875540) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946329101) (lf 107215269986344) (lf 1946329101) (lf 1946329101)) (node (lf 11953940565910847266882) (lf 116561118855252) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 9003074083391570215076) (lf 8559982879317617229832) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304359002361) (lf 999883785980395546) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 9445777908613570691140) (lf 11074084997)) (node (lf 6912598055) (lf 1026938375871692886) (lf 6912598055) (lf 6912598055)) (node (lf 1744981) (lf 990866692798906376) (lf 1744981) (lf 1744981)) (node (lf 139104396091627) (lf 882782497476739084) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7600842271574514024582) (lf 3490139) (lf 140753327095916) (lf 7600842271574514024582)) (node (lf 20401471528) (lf 9150341751067296202780) (lf 20401471528) (lf 20401471528)) (node (lf 68725718556701) (lf 84670381948954) (lf 68725718556701) (lf 68725718556701)) (node (lf 1859795) (lf 90169483231246) (lf 1859795) (lf 1859795))) (node (node (lf 1677910037) (lf 107215269855256) (lf 1677910037) (lf 1677910037)) (node (lf 4228341787) (lf 1144008873956327454) (lf 4228341787) (lf 4228341787)) (node (lf 6913040483) (lf 129754385449040) (lf 6913040483) (lf 6913040483)) (node (lf 8389615725) (lf 8707745989688981749780) (lf 8389615725) (lf 8389615725))) (node (node (lf 2080595983) (lf 116561320181844) (lf 2080595983) (lf 2080595983)) (node (lf 44535120453701) (lf 864790096179003438) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365787996326) (lf 8191237149027105013768) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 141303956250849) (lf 130852219371546) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 9597689991) (lf 3309873) (lf 999920069864292422) (lf 9597689991)) (node (lf 57727112224777) (lf 1117019164512288870) (lf 57727112224777) (lf 57727112224777)) (node (lf 121510330671253) (lf 135799081844748) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438291535) (lf 9395896332) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403111059) (lf 3408231) (lf 10403111059) (lf 10403111059)) (node (lf 93091568007182266614972436) (lf 864793393505976348) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103053717661) (lf 1071955128611618852) (lf 139103053717661) (lf 139103053717661)) (node (lf 16712114389) (lf 9530032142) (lf 16712114389) (lf 16712114389))) (node (node (lf 50031738740763) (lf 107215269888028) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 7379535391378320605224) (lf 1564735) (lf 1564735)) (node (lf 59930430971973) (lf 630578719991365640) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445872513900345131228) (lf 1153002877057892372) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999886538786652302) (lf 131954482987054) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 647235) (lf 1135024766727454806) (lf 647235) (lf 647235)) (node (lf 128108608659657) (lf 1044909887320621064) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326211) (lf 990882084149575716) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548899) (lf 3326223) (lf 13153910852) (lf 548899)) (node (lf 1017911383462019235) (lf 126456924995686) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 5436465167) (lf 1080990367828721736) (lf 5436465167) (lf 5436465167)) (node (lf 8855486620552901755048) (lf 8781713103371979554824) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13490135177) (lf 3227973) (lf 17180917840) (lf 13490135177)) (node (lf 163834346553390) (lf 1008900884732313624) (lf 163834346553390) (lf 163834346553390)) (node (lf 1794139) (lf 1112496869630050318) (lf 1794139) (lf 1794139)) (node (lf 9372026984762365821102) (lf 8781695091172493295628) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339658901) (lf 3391859) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564839) (lf 8412670146501176623132) (lf 1564839) (lf 1564839)) (node (lf 123710025162911) (lf 1466438) (lf 123710025162911) (lf 123710025162911)) (node (lf 113643749955258445950943288) (lf 8781641049076476379150) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 237595) (lf 107215269904414) (lf 237595) (lf 237595)) (node (lf 17181450430) (lf 9150620980841263448104) (lf 17181450430) (lf 17181450430)) (node (lf 130307766132901) (lf 81372987424776) (lf 130307766132901) (lf 130307766132901)) (node (lf 9445881521099734106334) (lf 882790194058133530) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 872488965) (lf 3277083) (lf 129755526299716) (lf 872488965)) (node (lf 99517413499013) (lf 1135017070347386952) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728595) (lf 806234502379896840) (lf 1728595) (lf 1728595)) (node (lf 16846266603) (lf 8781316788803793485836) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3293521) (lf 127558113624156) (lf 1171471)) (node (lf 7449600047) (lf 9150296715071022415900) (lf 7449600047) (lf 7449600047)) (node (lf 16846151899) (lf 1112496870032703508) (lf 16846151899) (lf 16846151899)) (node (lf 811091) (lf 7231817309306648477710) (lf 811091) (lf 811091))) (node (node (lf 5838659591) (lf 3359103) (lf 5838659591) (lf 5838659591)) (node (lf 16711622837) (lf 9150620974244193681436) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 655411) (lf 6510338129) (lf 6510338129)) (node (lf 8523833403) (lf 7231862348601457147924) (lf 8523833403) (lf 8523833403))) (node (node (lf 86322065875085) (lf 1035935127954047016) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 16107700396) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 7231862342004387381256) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304358969585) (lf 1153006175592693786) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13221601413) (lf 3408169) (lf 120952453726278) (lf 13221601413)) (node (lf 15503515811) (lf 1026943873429831776) (lf 15503515811) (lf 15503515811)) (node (lf 64327672045637) (lf 1044933528968298504) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104127639725) (lf 8560172032700990390284) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1163404) (lf 3277149) (lf 8707908158857985982556) (lf 1163404)) (node (lf 434227) (lf 900814493943660572) (lf 434227) (lf 434227)) (node (lf 12839492374438441861148) (lf 1071955127940530202) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2007157) (lf 8707601871202370748430) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 1026927927625547800) (lf 3825410057) (lf 3825410057)) (node (lf 137451705688242) (lf 1008911880251244574) (lf 137451705688242) (lf 137451705688242)) (node (lf 15772459235) (lf 14764703795) (lf 15772459235) (lf 15772459235)) (node (lf 8658067549) (lf 990873288056553492) (lf 8658067549) (lf 8658067549))) (node (node (lf 6375596055) (lf 126456924831846) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453641) (lf 864793395116589108) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 9445615746041636225032) (lf 57731273498697) (lf 57731273498697)) (node (lf 9482770506747171700960) (lf 8707863086577828479002) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 11208351879) (lf 3473717) (lf 1153042459476590662) (lf 11208351879)) (node (lf 89464347826474012186542088) (lf 138554572824700) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 990909030104334484) (lf 12013633548) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13503516619794991923246) (lf 1062926485121794060) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 3228009) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319140) (lf 1080966175619760156) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1135028616763703452) (lf 107764152664132) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 16980549813) (lf 1062927584633339918) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404369013426501156891) (lf 954870333855924252) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228243487) (lf 1026926279431847976) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918533) (lf 8781280757807751200776) (lf 64328745918533) (lf 64328745918533)) (node (lf 1139548161054703836) (lf 130851816718356) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140077751713934) (lf 900827139937992756) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 876611) (lf 1117015865776078944) (lf 876611) (lf 876611)) (node (lf 132506789404841) (lf 120955406614536) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211529) (lf 1153011673150832676) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1071964470836248644) (lf 1335429)) (node (lf 10773348921001831055364) (lf 136352529645688) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7449862223) (lf 1080989269927690336) (lf 7449862223) (lf 7449862223)) (node (lf 1925227) (lf 78074720927756) (lf 1925227) (lf 1925227))) (node (node (lf 1155211) (lf 3162439) (lf 1071977664975962192) (lf 1155211)) (node (lf 11611177100) (lf 1135012669415194648) (lf 11611177100) (lf 11611177100)) (node (lf 6241869851) (lf 135799216144398) (lf 6241869851) (lf 6241869851)) (node (lf 141303419363565) (lf 6051198666989325418510) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 117110136348821) (lf 3252619) (lf 117110136348821) (lf 117110136348821)) (node (lf 2023591) (lf 1080981568782778396) (lf 2023591) (lf 2023591)) (node (lf 140202699579551) (lf 120954265763910) (lf 140202699579551) (lf 140202699579551)) (node (lf 141303956185273) (lf 8781695092272004923406) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1946378253) (lf 1008913529518686238) (lf 1946378253) (lf 1946378253)) (node (lf 565315) (lf 1008901985586118702) (lf 565315) (lf 565315)) (node (lf 134706081079493) (lf 8707529810309797806088) (lf 134706081079493) (lf 134706081079493)) (node (lf 9408965512754617893054) (lf 8191237158922709663770) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 8560280149878373056580) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 1026937276360065108) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6107619411) (lf 98415418064904) (lf 6107619411) (lf 6107619411)) (node (lf 1941613) (lf 84671790792716) (lf 1941613) (lf 1941613))) (node (node (lf 1216014783430770703) (lf 3473749) (lf 127558247841886) (lf 1216014783430770703)) (node (lf 131404458745999) (lf 6862945485923151052828) (lf 131404458745999) (lf 131404458745999)) (node (lf 9224371956933029675162) (lf 990890334245060628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2007267) (lf 8117261024846317568014) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 3211649) (lf 14429659287) (lf 14429659287)) (node (lf 12416524441) (lf 9298275991627431346204) (lf 12416524441) (lf 12416524441)) (node (lf 8657838173) (lf 120958292295760) (lf 8657838173) (lf 8657838173)) (node (lf 16980598971) (lf 8117306064141126238228) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321998758028) (lf 1144021519011135528) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412670170696942895236) (lf 1008916279237279816) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798886) (lf 8117306057544056471560) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358904001) (lf 1044919782925271066) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1105927) (lf 3195179) (lf 130849266335814) (lf 1105927)) (node (lf 1384489) (lf 1135030264486920288) (lf 1384489) (lf 1384489)) (node (lf 12544200348022960848916) (lf 1062924286836965384) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104127590573) (lf 76971183226892) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 3318163) (lf 8707908159957497610334) (lf 1543675923)) (node (lf 1482931) (lf 131952939335708) (lf 1482931) (lf 1482931)) (node (lf 139103322218715) (lf 135800692457508) (lf 139103322218715) (lf 139103322218715)) (node (lf 8121131061) (lf 107761669537806) (lf 8121131061) (lf 8121131061))) (node (node (lf 828746454143238280) (lf 878288799225069596) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3959857181) (lf 105564660367400) (lf 3959857181) (lf 3959857181)) (node (lf 15772442787) (lf 16577790056) (lf 15772442787) (lf 15772442787)) (node (lf 114852675792889672658419804) (lf 1071938082557181972) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572064459407374) (lf 138551552737404) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 57729259970569) (lf 900825491073204282) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273269289) (lf 999873890375745544) (lf 57731273269289) (lf 57731273269289)) (node (lf 9482770504547611443392) (lf 9445804907121590779930) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9740205143286557491204) (lf 3473719) (lf 1153043558988234822) (lf 9740205143286557491204)) (node (lf 101716168319113) (lf 1144052856904466556) (lf 101716168319113) (lf 101716168319113)) (node (lf 1098999269653250196) (lf 1112511163147206668) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140203907735787) (lf 122055186694156) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004497941) (lf 3244397) (lf 29139004497941) (lf 29139004497941)) (node (lf 516153) (lf 963875883843239964) (lf 516153) (lf 516153)) (node (lf 69825498701915) (lf 990899682174271556) (lf 69825498701915) (lf 69825498701915)) (node (lf 9298276040562678857908) (lf 990869989521752078) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008792731) (lf 1026927927893983260) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575599) (lf 8412616109902717845544) (lf 12953575599) (lf 12953575599)) (node (lf 107598678076773038304280612) (lf 7231763262812585050120) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 115457138711704186634747998) (lf 8781650059574266019860) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 6509797401) (lf 1116999922052169780) (lf 6509797401) (lf 6509797401)) (node (lf 1794255) (lf 131956831944806) (lf 1794255) (lf 1794255)) (node (lf 136905372803301) (lf 130851011411976) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326217) (lf 1044925280483409956) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 999906875724660804) (lf 1597575)) (node (lf 99517145063587) (lf 954873085252239432) (lf 99517145063587) (lf 99517145063587)) (node (lf 14966972559) (lf 1117024664419237990) (lf 14966972559) (lf 14966972559)) (node (lf 893035) (lf 5682263784414951669772) (lf 893035) (lf 893035))) (node (node (lf 147336437276676) (lf 3195211) (lf 1071978764487606352) (lf 147336437276676)) (node (lf 129753983254668) (lf 774706007795548188) (lf 129753983254668) (lf 129753983254668)) (node (lf 6107586587) (lf 16577052686) (lf 6107586587) (lf 6107586587)) (node (lf 140753663541484) (lf 81373390077966) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3825639449) (lf 9150593952646429409308) (lf 3825639449) (lf 3825639449)) (node (lf 9371954918371161129118) (lf 127555362160710) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1121531563521933496) (lf 693635711173345300) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 6241361941) (lf 1135014319085289502) (lf 6241361941) (lf 6241361941)) (node (lf 1728707) (lf 105565599924282) (lf 1728707) (lf 1728707)) (node (lf 9003074085041039229124) (lf 693629114103578632) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 70927023808609) (lf 9445615755937240875034) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630683653) (lf 3277089) (lf 8707863109667572662340) (lf 4630683653)) (node (lf 8412526040113757855876) (lf 1135023663659057236) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14698602707) (lf 12013600776) (lf 14698602707) (lf 14698602707)) (node (lf 200119438647402) (lf 8781343810401557757964) (lf 200119438647402) (lf 200119438647402))) (node (node (lf 13892706439) (lf 3424599) (lf 129757942218856) (lf 13892706439)) (node (lf 130854635823246) (lf 8264898035527627112476) (lf 130854635823246) (lf 130854635823246)) (node (lf 68725718605909) (lf 882803943590625306) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023635) (lf 8781343811501069385742) (lf 2023635) (lf 2023635))) (node (node (lf 14429708439) (lf 107213927677976) (lf 14429708439) (lf 14429708439)) (node (lf 4228341787) (lf 105564660285470) (lf 4228341787) (lf 4228341787)) (node (lf 15101313244) (lf 122053777408080) (lf 15101313244) (lf 15101313244)) (node (lf 16846250171) (lf 107762072190996) (lf 16846250171) (lf 16846250171))) (node (node (lf 990878240020267148) (lf 12886311051) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848834) (lf 1026943871886327904) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 131407143526567) (lf 882780298453483528) (lf 131407143526567) (lf 131407143526567)) (node (lf 141304224751809) (lf 120956614574106) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4764803079) (lf 3178801) (lf 15570108486) (lf 4764803079)) (node (lf 3825541157) (lf 1117018065000661092) (lf 3825541157) (lf 3825541157)) (node (lf 121510330785989) (lf 1071931486091722760) (lf 121510330785989) (lf 121510330785989)) (node (lf 1135037413930598572) (lf 1044912086343794700) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 82814444134824463330082835) (lf 3391845) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1482805) (lf 864786796436111388) (lf 1482805) (lf 1482805)) (node (lf 139103053766813) (lf 12013830180) (lf 139103053766813) (lf 139103053766813)) (node (lf 7852564565) (lf 8707745986390446866446) (lf 7852564565) (lf 7852564565))) (node (node (lf 101165338624136) (lf 107213927710748) (lf 101165338624136) (lf 101165338624136)) (node (lf 173726729928732) (lf 864790095776350248) (lf 173726729928732) (lf 173726729928732)) (node (lf 57731139264581) (lf 1112518865902731368) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304224719085) (lf 999880487445594132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122608365592731) (lf 954870335063883822) (lf 122608365592731) (lf 122608365592731)) (node (lf 13490487432) (lf 1008916280579457096) (lf 13490487432) (lf 13490487432)) (node (lf 66527500509225) (lf 1152996279988043784) (lf 66527500509225) (lf 66527500509225)) (node (lf 3219847) (lf 8117450188125295378468) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10268778631) (lf 3195197) (lf 1071986461069115462) (lf 10268778631)) (node (lf 828755251310133384) (lf 8264843990133075312664) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12618104422856248672278) (lf 666610818162524174) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203907735759) (lf 140746884644876) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83417800140907063963435012) (lf 3162479) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515699) (lf 131954281512988) (lf 1515699) (lf 1515699)) (node (lf 69825364451415) (lf 1112516664463523908) (lf 69825364451415) (lf 69825364451415)) (node (lf 974951) (lf 1152999578523009038) (lf 974951) (lf 974951))) (node (node (lf 6862900449933387776138) (lf 1116999920441557020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325087) (lf 8265096200508301541416) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132963) (lf 8117206978352254140424) (lf 130307766132963) (lf 130307766132963)) (node (lf 115457101795695841518534718) (lf 7231862351899992031258) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 158336117096472) (lf 131954483085370) (lf 158336117096472) (lf 158336117096472)) (node (lf 1925315) (lf 139654084427902) (lf 1925315) (lf 1925315)) (node (lf 136904835899561) (lf 8707854069482969071624) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260685) (lf 122056797306916) (lf 3260685) (lf 3260685)))))))
set_option maxRecDepth 524288 in
private def p36584 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14e4216922b078a403c758c59507693a6e1f590610c7e23ec46b8801081e491470992290146482c0cb803703123ba47588e9b2493026c923524587d6418431f88f5125221842039244a48f038c3b852458132034c03380c724870a8c16452418342028a8a0c40f1dde02642059073228206240cc81ab1f563d5491fc0e3096206028a0d1411cc2103c77783e9099e234446788cb11ae24144948867115a20ec165842d0192376c0398200a2830fa40d69140a47b18fc830523b89ca48e60558bb2a46f147c5f692358cee1a7a919c02f014148c6216922f859648b68f888aea45722a421683d51ba548a61f5920ca44f1c243828522a44b149427652238e121c1428c522184ee025290fc5392169487616f823aa43700bc03c482f920a20ba90cc0a30ff2485e4938829242b0d040b752138f0a147a908c0490129483e15c8692a38323cc47d892711ae20a440091c0a41b4804050520b8eaa06b4904c63f21f6028a903c63f240b1484468520385ba0b6c0155201a1f618fa8ffc69d23fb09b45bd51fb8a6a42b28fcc00702d947de205905ca29b00bc136914ca3eb095c16551f38e8a18fa8f8c8d710cd47be45888d3084e0fa42654609807618228f6c3c720c947ae13e8155012947a602984670765479e01b819b013d47961218228a3c714d4216510b806e442c052452191ae23ea28ec52107ee14728f0c3f90802146a33bc67f0cee1012243c13b090d1e4e3828792869b1cdc3b442ef85b20bc4177834d00a20884071802aa3bf0b5c087832d05e1474e16c91d283df0c1418081ee914b22941f951dd911a22a28edc03b23b302848ebc42723ab200c44388b0a3a70dfc1a6471d8e061c7223bc70308ed474648b87f08e431c0c19a86030e4126ee381872092bb25741ad89ba931b111c27443fb88060fec28f898d0a3146761988094925f467449751cf900e473649488f4a2331c0c88c4a09867644624c6c09b01320de409f81e4928b28244c68944a38b18148e251cb86f61edc1c851c9860a0c040f24931926224ba8e3c097142b026406741eb83d628528e2c70306721c6a8e1c0d902d9470604f800302d946fe403888d925222328dcd0ff0ff118268dc809e88ef182423b51bd827e46ee21d8488a3730ea48dbc803110e22528dac899122e20228d9c383057117be2f791b1849617128d7c57f0d9945e6381833922f146b638185ff0e3546ae38191788587092416151a98e060ce437186050e35469e1c2868ca3231bac8c851a58df61b5487a87131177467445d51a3835638e28d0c7050e621e3a45ac92d116946668cc8150a33f0b5c19486ef05e14676498891890a3242c428519b8caa1db20b1c0fd0986058c792491d923e24724c6c1f5131946663f4892285eb0b5c17a51978bf21a8a8c1c2d923054656428890b1241464e16b832905e146463288768943345f448d41eb94121e8450c41e783ce0c440f5518f8ff64636494883aa3171bac328859f0d821d9a8c4c6ef0ed5461e7e4818d1d0146162a6859ea3070dd41a648c1918223a648588e8921b1c0c374832f0e351fae3f5890d0d6146068be8824a2ff15342e2517d925a21aa438c7eb10e20bf2472c93111c9442617e9109104545ee128867d0b8d45e6371871a904f0f1c61b47e98fd2209a8bbc2d90e0a1cf4366517585ae0bba179c2d705e545ce30f863e857f24c445d42bd857a0c3c15f516f875245bc0805171841609528b7c89122db241440d477189560602176c2d705d91db63b886b50ed92ae655c8b5f06ae2d928b5c2d90e6e0d528b4c32116bd454616c834c8b531bb43b745a38e0645421c9c6b50d8611c20afc5a30d6e16a20acc15f060a05621c7c39306020e3a8b3c0e3030145963dc837b0f2523c619b82848fcb1f94478516391ee458648b888ea2bf0c3c1c644818e0212028aec3350e41456e02783b4a2b31c0c23bc3390e4111be23786b908ed455e35a86c308d90a1e09b815c85070a0c1818286a2ab0454239515386761c828a8c33b0e3d453e3728718a29b0284163914b8ff624a4430514987a244728a3c92710a945160c484ee90af0e5c2b3803507551f7e3ef88570519450e2b3863ca283028c267913f8ffe44f648288cea2770e5c2b8804107550936315824d0052005c10785c50b361a241dc86590e761bb421e86cc849b093c126868ca27300cc133807890b71f9442d51378c56101289ac3ab0fc71f8c447513380820e5c1d582192263224c425c8d7109544be25686cca25b02d4895d0fd051944a64948856a24f018c892c2b1016921164028844a24702d487ed0fd10ad44862588404a1f300e487c80a0a23f010413083cb223b017c03c511b8c4a0aac14651198dc61c7288bc04104c615b410b511586660e42889c47f0d6222f4888c92d121d1f8e3f187fd0141225e4938896a21f211c49487eea21b187c31e510b90021f9447d863ca21324c4438510780c602d2882c8070169440e05a83eb051944063fc8805924e201287fc927105143f64948806a1f723ec46b8800a1f3085c3fe8849922e212287bc5690c7943d6218847ea1e71c1c125831aa1e3108406350ef8666056a876c33302b943ae382868721d309442e450e7983e17445c850e58b9e304a871c0ab0381438605582a0a1bf04dc24342298a8e16da10ec21d045200aa386c6fb0e19) (ReplayFast.packedGroup 6 0x20a4731c927111522fe48f88be9bbf0b641a7433f867e4132695c14b1d36210e0fc84239052249c41c433f867e108c830875520b5108e21191f6903722c4401c8871085108e206840f067e1d1420384a508463bbc6498ef10e9a398a211c40d10060cfc3a283e90846070c0ee81e110361d347d58539031e07f441d89291056485240dc4a5012e101c40d8f57071e34ac6968faf031e377c7ac81b509de259c23484611f5b20f42024ddf9d3620a4493883903f2052c0648dde9eaf129429d878509d21464730c709237537768a88742907b18cc31886cc903712948418fad0a76063c27681b51eae3a6c4148927107207e40a580c91bb9108e19f87451006108c3a690608847129404b8407084649441c7881b0312063c0ce8faf22ce3d6240dc097080e206c0d9818112ce2bfc00d84050cf2031a40dcd2b012e101c7d7881b018e007c202863306aa0d045cf80ab15cd206e15182c910c244a48404423880e103420580c924aa129404b90830a7613b42748189036a06cc2238f571f5a052c06c80310202206440d8917120a218c41e87f3059208041518423018e015c03b4803867e200c73090550eaa413a730c33f1006398420383e9081e068492088010ff21fec46b89271252219c414883b05920a8c93391f724b2070c0ee81fd0a6a48547d2525981324962933ceef0eaa3ba2730ce610eaa396a401c80324cd4896194838a9007413440190609cc73bcc29d8d23a4a21e1427491bd0a31200e19f874d081a12943a2840707d6033c069809900ce398c9208d231002200c1ce804911ae221c47d8867116218f4164855b05460ee41da80c708ce0f140ee81b7244a10b2731c4a518ce3994731853b24a21e1427684e903ba078428c925d036d348e04c840f1a46129420383e7248220043fd88d71252219c41d82c90546031c0e181fd0a4a108c27484470c12403a691cd230342384a935c23b24d30ba418d5267a3ee4132932d07520ae105c8285075881a102c83a52638d020a745d75261828a046a3c6c78d0a3d497e3c2868ea4b71cdc1a7524b87421b32922c1af01c6046291ec14b00e9388e711863e90ff24a443f521786660e2a904c529099d470e198838ca1030fac92d507fa28e23ca835c15506353a6e1f491c2867f0cfc8264e33888e1342711c8f9120a2204693c34106c5348e04c8d2303ba38ca691c189034238cc0ce84b122ce388a436c905110121064438802867f0cfc925477f806a0ea23bec785094a06d429d84eb24ba146219fc33f23ed0d4e34c87810d1d0cfe74d81c307d607744368353067e063c7d58faf0c7e14e447a89291076218445481ff059601cc216433f87d60cfc7d58faf0c7e14e447c81fd0d4b241441f433f87d60fa419f877d0c7d0cfe205840d07d242046938d230a7207f441d88411252235c415887f10ce24ec0b7816d06ca0b2416587a3067e0d1406c80db048209a4130877f20fe1a92436ce9b038607748359209031e21b2904c0c91b3d376e43082c890db0fac436863f0192376a8a0c855124e217a835ce9b038641ac719c1a1031e38ca835c3eb20d638cc9048faaa0d70fac91e886d87d21df690b88f286a73a6c0ee92450f0a078c926877d06a6063c0d28fa486a7101c1f5886d0c7e41ac1a9914110c22e8e49488ca90db23e44828881119e0d8c8a083411f491df674d81dd249a10340e192450f0a078c205840707d60fa43be863f1f56063c1a9886110ca24a4482882b10fe20fc0b6836503f2035406c82df028a3d540da804b02310d4e7d582c905960a8c13690790d321a3c319835306822bbc0558ba28efb1e1420384a50a76146438481e103ba070c47a88f91252241441d886111020b24165824104d20984136877d0312063c0ce84eb24ba3c7a3bec79903f20d8c1b2814b02920b441b486a5123e24cc1a083431f523c7c3be8699036a2cd2352c87510da0bf435282e6a4bb1184244524d80e2034a922c40d20c53a6e2078e9b1dcd45061f4924ca0ff247c499506d8e12122274dc40d1d36102c20383eb07d24914064906d1bb6495431f925f1ba941b68fb8e9b07d60fa492e907f0c7e23e448288cf20da4934837506d87d641fc31f906d080e45043c2851f0802498283fd06b0a6a41fa930c40707d223d447c8929120a218446782c905960a8c136868f0d3241a4926c535249d45061f5852520fe18fc47a89291076218445482cb085a01cc9268200a0ff4504835506d881a0fac1f4907f20da18fc92fc535034a23e489e84cea4bb103474d9065080e1294913809907d6494c3c187850f1241fc694863f11ea23e4494890510c2220416482cb0546095c130826d018e3fb483d8013003a007c037806d080a0c6c92e82df05d20d940ce8f56a4bb08ec2c18634a4b70d041475259818e495e03380d2a4ab375c6ee8ddf24a312943c29250a4a71294928c53b0a3d3a6e2078e9b1dcd492e2078ee6a4571bb43b44e9b9d360fac830863f11f2241446788f51252492c04b8861080e0fa416482a3018e0324009801f00da14e49158dd5249f0694267522b926e14e43d18773115210b41e28c390816375c20384a52456148c6df848908be0eca758c39d009e3ac2925c3eb20c218fc47a89291d36025c430840705960b24130826d0546031c009801f249549360d2905aa49722a40388fe520be)) (q (ReplayFast.packedGroup 6 0x63c07381dd1f61039e0ce818f0312129404b833f0812101c1f592270a1e1d3431f88f511f224a44828861126e22043d187730a460d84944877101d6039c2444361812e012c5a880ad05ae0b7c164836105460cf4063838900de01b493482988a1f3d9c9238fbc877b0cfc1f3877f10ce0e3c252809708261024203888f192e143c5f3896715fe2bdc20283bd0cea2bf25f3c0970812101c272908f0e9a2ff450d8be7080a0ef433a8bf8992f12941c78097244e325c4b38aff080a48d433c86330a46031c03684890d7210ec3b484ee992f423c3a6923a96a3025c02582c90546031c00d806d24ba0482433c33f07ce1044204853b210d1dfe06785250812101c4338e6f03421dfc92048678812104c29288670a76129420383eb16a2070c0ee92190e9a18fc47a88fb1252235c41d8801248207f464ac18f1c692d4604c838f24b22d440c481a1031e067471a92471c492d4604c888f053a2ebc4e086790809223e855869f0e9a2bfc2728bfc90cf10542088409080e39ac77c81a125021dfe40087fb11ae24a4433883b059207f42abc2a3038649621f3c33f082a104420483eb0aae0e3c900809707ce3be477d8eff094a1d3431f88f9120a22043bf8189031e067427684eb1d663a7437680e30ed21cdc0c2477f8822102420a8ef9094a104c77e8c95192e025c2038363067a0d044478eb287cf480404b838f0822102420383eb07ce428484e874d0c7e23cc47a88f9124e24a4482882910c222043bf81c316a206240c7819d24f63ed47af84ab01c613ac0c286ed06992d4620884130812427c20383e906c60d9416f8b5109563ed474d816d1ebe035402581b50242136c5814b51867a350469e809706823ed4447c1b31606259c0c284eb080a03ac376883c8eff025c16482a3018e006c3bf8189031e1dc47da477f86c60d9416f8dea87cf48041c783e70812104c85384a5080e0fa43bf81c303ba3ee40c7888f0e8a0d041b1816f21fe21f2447c18f0812104c8538d491a8e025c20384ed09d23d640da844720463d8c06c916f019237a23bfc0970a3e2d443408685142610121f3c4a524020e3c204840707d60f9c6a5863f11ea23dc47c8929122e241441d8861111e220491b81c303ba37b40c4818f251213ac223846701923e443bf8da09bdb10246f64f65882610247dd8e9b1ec937b604b84071bda1a7c94381b51606259c27584050dda18cc3b45237a4862d4628f8097018e007c91b923516a137b69428bae9a97025c2098409080e1d143a684ed09d235348558d4b031206d40d984471eb23d9c7de902701b245bc0648dec8eff0f2c3bf5201882a10241f5928d2516385477d8eff0e9a4804920528d882210241f590a1213a1d349009280a517102420384a51eae49f673792411002235c43382c9054649640e181dd1a463ee27abc40907d63d5c0e181dd24321d3431f88f911f6241446b88811002490471a9263831e349a90cce731a463ef27abc4130812101c1f592590a3e0a8c7ab874d0c7e485647a89291bb53d5e1c7926321551df61ce83db23d1155e19f8413082a104420484070aae352484e8efb214e49440e181dd03c23ee40c78d231cde1df47ab8f630e8a3a6c414892710fa349a691c18f07d248622abc33f082610542088409080e0fac691863f11e623e449389051052220490a80970aae325c64a8ef91dfa12943c292510a32070c09f877d1d3a067474d83631d660cf40d9818509da009c07587611f59155e2ab927c9bd7025c0648de505920b2c151825704c2031c7fa801b0026007411a80ab0ee20d047da455787d618fc47c8905110223d44948861107623cc49388290826102420384a50aae37ac3c292510a32070c0ee81e10e121df4943d28901924a1a944c18f033a3c82943c36303f20d04790814b1b4137ae20383e9059603246f582611ff6013494381c303ba3eec0c78d2b02da0d940fc8f6501aa0b7c0a281b502314a1e92987a90f5a2fb45a8cb51175e07cc942c0ab15fd48561f58d230c7e23ec46b8801067e10542049281242a490470a5281882210249208e6aa42b0cfc1f58d230c7e23ec46b8801250223cc49388290812101c1f49251038607749208e35031e4852941c3e9248238d40c78e9b02da0d940fc8e2501aa0b7c0a2811ca503104c20492411ce149fe2ad863ca4f706240c784ed09563ed2812c0ab15dd155e2098409080e12947ab84ed09d206240da81b31eca3eec06c8447094a104c2048407019237ac695916f03864094027846508be155a8b7c03f07ce052c1e5916e9a471d1419f8413082a1044204840724f6325c77c8efd094a348a93dc33f0e8a104c204927b24fb10442049086a4f7101c7ab908ca4df1e149375279920a1fca93bc03b0ace44d23c5c78b0d9949d62659273974622a2938c8f5125222a2937c7d50f9e0cd41c581e3056e147c200868ea4db490c3474f57a4a207847ab52678202205e3f7807d9252205a03dc07d000201ea92ac311071546f616587f18fe2245c4314f59873a3d6427451bb88ca117c41e5167826a43b2841c33d06bd42063ff90558d4a08027acc46508be3eb24a2c7092379155e913851b091204dc09d85568f131f543e783350715155e913851b0a3e12243c18789060a0c340a086cd07160e844a284050aae00aa40cc91710313bc606c81709ddf) (q (ReplayFast.packedGroup 6 0x249c43947db924e1f6a450c92711fd227e49388d48d632454358489d92261ac243cc9110d61152e46d854a8947231c25143f391420fca43bc89f07e521d645183f290e722741f942fd90f20bf2410c87705f9204e43a82fc902321cc17e4131904204c206fc81301bd1f7640880de80231f7400847e78fce00423f0c7e100211f6e3ed8010a20f1054883517b80920ed2504c70314111c863e48720a2df1c1c8d845ef8e0e17ba243c441090d0ce619c91aca2d31c1c8bd51658e0e45fa8aec70522c91dc604d8770a2b70c948b451538e06454a8a7c703229d4446381915c8307026c0c1417f813605fa0c2c09b0309061e04d818690af0f5c42b50f1813243c2063c099018d1e3e382878e86ab0b641aa47978e0a1e5a3c8c7050f21060604d8180888b0e7c22240ad812e02b238fc7030e3d1c6e381871a8e331c0c38c47958e0a1e52076c2dd01d90bc616b82f08b8b1c1c2e250e98e0e43a22e4c7070b91170638385c08b871c1c2e145c78e0e171a2acc3a10ab10ec61ce83b087730e741dc43b7873a0eda1dac39d0769083e16d820ea1bf1c2486f44858e121212246c7090919122e384848aa13b0e7484e50ab873a47a2853c7bb235142861ce915aa13f22343f7509d80aa11942ce83b89c4712a4711509787ee13aa483c8d7120d42462c085910d99408e1ce83e507693eee30f910a80d700ec2b8913480d301a40354fb98b56183a035c06b06353ece8b1863c9ecb0f1c01d8f6508511fde44387f69ecb22a43fd809e9ec70f342144f5f879e10a27abc6eb0ed13bf63aa84ce9df7017c90d4e7185fa1ac488888729cd709e418d423f853a08de11f8017046d398e375876e9c730ca419981189c67076418d4e23894e1b326f6d2650822104c84f4deba40a19026f4c11f037532560d08c949a97216c418487b85fa222443d4d278a8a147a415c929105520fe93c883e9a470cc41c54cc78402232e8c688ca992f1854309854d0b910ece1ce83b297f31fbc3fdc9290ff52f9e115828296a30e7c2024afd873a01541da4af7805e052253dc09b247d24de5058a1d0f3e285a467c8cf120a2242487c73b0f2523ee3aa863e91eb452c16548559cc62152447d14b059122063c382b70d1d20de1bc883703d921ae1c5830503d121a60d0818f034a38e2433c74f21610d4616c8350906f0c141c548298d9a20f41d08404902b20a4080892710291e8e13682ca8ceb1d548594407910e21a21b0c17100160a421a7c43b0d990cfe2de8717063505261369148824b243c35840e7867e10542088409080e0fac1f480e7024a0d3c848909d1df21d540d2863f11ea23e449489051076218444088cf06ca0d8c26882df088e0d840e18149091219d47af41498822102420a81491df10d862238097019237941a082c905963ed4151825704da098424480c721363fd47af8013003a08ec2288595203d0d3e19f834f06c10da691c8b0286c31024845434f824a039c19f841508120fac1f4834f03860da477b8755034a18fc47a88f91252241441d8881119e0d941b184d105be111c1b084891d3a19d607d81f88913012c0d780e302410d8620a840906c10da61a7840903ba0da41f3c18f034a3eca1b4c34f03ba070c20483eb07d2122433a863f11ea23e449489051076218444088cf06c60f9c268814986ca1b841b1840905920b2c0fc80fb019205246938da082930c741b48241059e052413082e710d624b443982fd0682331a33ac40707d21d143a6875521323ecc1f3816f1052249c42f88390cea424c34c926f0eff14940fe4675859609b40648de28913104c20483eb07d2425c7dd87550c7e23cc47a88f9124e24a44828829107622044678f6502da0d94268804b01aa0b7c223811f028a07e21a7c09708261054204840707d60fa4244834f1dee3bf43aa863f11f2241444088cf06c6133c29285371dfe1e1428f84b106c112260c4818f033a06947d9923f1eb90d3e04b841308120fac24484b10cea0d3c31f88f511f224a4482886111020d8c19e81870036490c8784675880e0fac84b87550c7e23d447c8929120a218444082c906c60a8c19e80c70036061a244c4070192104c20483eb07d212241f590971f761d547114489869e18fc47a88f9125224144308881119e0d8c1f384cf0a6e143c29284888a1f0d047de44898f0a147c20083411b420b2416582a304da1a3c34c8fb687cf0d047d9434f8eaa0d3a1dec01d04710d3e2049084824b039c19f841108120fac09290911cd6482c84e412581ce0cfc20a840907d6049470a8ef724163bea092c33f0812101c93e833f0812039c28783eb07d204940e181dd037a0d3c3aa863f11e623d447c88fb124e24a448288d7105220ec44088cf100238cc941434f9cd2348c7d94125867e102420980e7082a0ef404c850f0822101c92c82b7053a0f9c092838f0eda2ecc3a68755213104963cc8785024a2b343e68ad6824b06f40e081610962038c9138523030e0b641a786c30e461224092830507162cfc5da83730dfa1ddc0eb893511b220da1f3c40908260ef42039259053a0adc28783e7037a12c49098f568a1f06840d28e6887cf2b3454f8ad3071607d41998a7a877b0fac84b920b1ce1039e1f388670a860cfc204908b067e105420480e71de90d861a08eb281cf0cfc1f3877f10ce0e3c2928409077a) (ReplayFast.packedGroup 6 0x224c44a884b0fee085c9c6c00900f14c961519324a7170f9485053899bbe1cfc20253878ab642829c2c61926f24d129c1d131042d4b2e20992caa7031fdc03c537f8a9a1b329bec26115054dee25784ad26954de62908874a6ef01042b883aca6eb018c20a80b2a6e7111c9305371846245d29b7c61f10ed4b961ed92e4a6db1e14344536b87ca42aa9b4c2b1016d4d9e30f828ca5e306149788180a6cb09ec11d5361a6c20ea2892c41b22494d8e228929d26c3233c940535f86421c3a9aec3150575215642a83aaa6b7224444a916d0fee4d5e9ab8100a6a700fc02f83cb26a54d6627684eb0dda1ccc3665357800e01da9aac0d926410e0639e83810f214d4e975909fa13e4a729a8c37f03094a7601f929ca69f070c0fd483f907e07ea9a6c4b509664d2e2c285970d994d2602f803107a241d493b92eaa5ff00c402c92eb0fde1fb4415880525fd4d1e1278555041d4d162b89340a68701142338ded02360484379815522e94d0630c863ca417125c990852b21fe482a99fc61f22854cf620b8872a6770cb41785339874a283299bc20322354cd615a82b706354cce23092d8a6630784997c1e306351106220906ca50314ac940532d83624cae0718184a65310140c2873f1bbd4c9e25284e88907120c22253258386031a991c22500554c860e5849d02d94c7e312828ca63b01b4037831aa0eb104c83a4e3383b638ca98dc459263322e444e5317a5b2101298ac4310a8e11642bb88b791be22da989c43108fe116445a88bca623125c0e3924302d94c3e00e823aa61b20f489045e38d1e178c349530b8f0a1512984c14f260f21ec4625305a1fa02da981d2fb03f64c06352880a927706c449d52fb88324bea97fc1c71d3602ca97ec0d902014bee0e980b2a5f3018c20a81c7031a440405952f78eca11a427752f58c56448604d9120a5e713bc0c292f186fe2362977c26722914bb6196815ca5d7052c03b523f8ab648fa974c58d21413bbe77783a886930aa41029102868f0d1c1a48e7081e3081410a80f10fc14b9e14a91b7809a02b28aad1b722a94b0637492c0a5cb16348bd52e38832075405b52e182321bd408d52df882616bc1df52dd807615b405091b707554b6e40387fb01414b6631792d78c5a1b3296ac11902364b4e37a9174a5a31bcc17a52cf87860a8c2d5868c8567189410282b2a59b388c366862f08094aee04c84210d2a18ac2c792baa597189443b52c98bb22b1a963c39d08094b1612b8078a58717441e152c1865e1c7295fc0e508894af601282389df7166c57e4bf984c22fe477d4123878646d4883411d8246005408e52bb8b064aca95cc5850b2e0ebc71184ef0c97192c20252b789661b3295ac8e711ae15da959c65916a31d943ae8e2316a21b32958c37d11b12bde57b8bf997f248ca957c1a908a21822956d1d100ed4aae3fc92a9900a4a32953c3c9253d4a963378901120644a444c911b254700241e152a18ec6196294fc56d07554a7622883a8a5374a3440387fb01454a663ed9292a52f0cac37a82f0a52b1d1432c52938ff20292948c0550b360ee2880d10101491e5e1c0873d0f2d46be2c591aea51f15342e148798aee237c43c528d8552441a945c7a70ed54a1e3a284d0a50b18ac34a865aa507125c0b852818922132a93ec841013d49ee2cb865f0dda0ee293cc6ed0ed549de44b87eca4df197c27383b8a4d3002405852658096048292ec7850a31496e06c819502d9494609c813d0055491e40280b2a48720bc40580b2a47f1d14320512ba25602e291dc74b0c8548e6102828ca243107489052378de2168291ac03d0436041490dc55b2433111c1dc52138e9618fa882c2a9220a44a430f82a910ee003c14647e78c3e08143f388a4a247427c1d549398552448c49c5201a4020a32905c8c90995480642e88a48b0708342c151eb824a239a159c2b3051947a624888a4a3cb125c0b751b188c61b328d6c1a9006e02928d4c0530771463631f83f1099d45fe2c4859d0d99455622883aca1eb43fc24b90f502d944d622384caa1eb003443950e5892e3bc283ac5af07853d8e337890711353d7e07181809bdb014c23383b89a57016405945838b0616ec2ac493b81c6046a49cc61f05520a3a496c73d0702377a495c2b1220d24a600380b2924f18641588670849b0fdc126491f831634aa48bc03b226924562048f62922710247af4911872e49da035c39700d52206210888086a718cc1a9490b808a47aa3c6c41d0f19241637f91e491ff1bd48aa42298dfe08a22dcc6ff0b7116de37f85b687530e5c1d443ad872e0eb21d3c397074d0eae1cb83aa88ff1c0423f48ef8e0243d2388c6fb0e211c3e37d870e8e271bec389477b8dfa1dea3bbc6fd0eed1de637e8778877f0e641df43c387320f0a470c5cd21c90b9e16782e687830e641e048d985b2496a444cded081241d2443c41d24a1214e44488529027247c40947e7910e1f9a442c88711092176443885c909b221c4264833910e20ca40fc887103d203e443880e90ef24a443b401192520042423c929108d128e46c84a281bf236406f48c391b2230a45cc8d91171237e48588e0824b24b409247dd925a1f7246dc92d1255235e49688de91ab235c49d488391ae220a463c9051271152e48b854a8263245c09847e1922e1f82451c91711dd226648b889890e7)))) (q (q (ReplayFast.packedGroup 6 0x2d6a7580b4a78b21fc1af5273a4e6133a923d3c50849018603081cd01650ef692380768027004c1de54eb901a241c33852ef80664bba7b1c4131ec6532a484c66f10ba2422a74c54d0b8149de9df8078a293017c1e8914924ee41d21f6c74f06c500361f6800d07de47e41a0883110b60a428fcc341033205c2058c1c703fa20ec41c882b100a02dc05883e923f1539e0d281fca9cb03840a9811ea9c70aa405a54e18b32161c36654df8a4e5376205842aa9b710342059040876f01241db436b85a20dac43d45b98a8e16e2a40c1d3290107460e88d2aa75300d445488a71156223444b91d127520eaaa6cc40d0855508620a9420a9af16642c38e22a9ab18643118878a59f0f4ca2b946890eb163c14a9284905f018c4028897259e02d21f9c61f06820fcc43a882f10b605c4005941aa9a7125c0c8816c9dfb069429584911df9534630f842b299f49c431e54cd806a0f541d4543187b645eaa10c897100a018ca1080b308f250c2146c28d0451532e02f83c2a99316142cb8e2309d1531e1f5863ca98b163c33054c3899e49f693e88d2a98303ac22254bf8dda11c2a5ec26100f54ef68dc809ea27f129429d93bc8d53068c22ed13f0145115e22e86a908ad52ee09688ee8eef1c943bb54b986421c42a5bc037013e4754a2753eb83664faaa5ac1dd030d52ce8b58341173d52c64928712a95f1e342e454ad811e0562a55c04f07714f6e9ed8076a953017c1e58076802f009400b811ea94f02ac14e54a5811e0572a51c38f15e952862188458a93f22b421351d7a3ae027aa4ec13720d9526e188830102b9526611d8298a92f084c1b2549587aa109aa49c013261d286650c82e6a9234edc214548f80a2047ca46c0250475522e02483b8a9131054a10476789c21bb43b354878a260e1c3ca4ecda90e3b0476685671d9d521ea43856d0ae23c52a43cedf0ad23b72a42d17f290701541dc4acd959a2e7c1ab8b9aa90301649238078969b07541a08b4ca8ff418481783c7211551f65d98b9f06b22e6aa3dd47b209a0f54807547b87960f3c80d54799a8a0f1c6905123806a448ca3b4eed9dda07547d4547787aa00d403b547580760282a39c40f0169499616b82dd24c9516e01a803319a55166a2c945b1b8151c60c484f0a8df229c214546d905e22b2a35c7fb115210a210dc26305ca086aa34c56707a60eaaa33c697280551960488282a8c704ec015546188020fdc34c85bb0d19517e27c88eea8bb103c05b4b778ad22dda05cc063082a02e2a2dc3d707a24032a2cc3d3079a0f646df5457a3ba10a2a2ac03f075150ee214803f282950dea1d9436a8a7100434b8658a6bf1b5c9af4b2d8baa2cb2a28c03b0fc60ea2a27c4090851513620083f728971c1c3828688a8930f341e4901aa88f016403c544580a2046248bc397122d510e16480e7275f47c49d75441879e37caa1fd43f28820f446f05441a09a50fe1e683d91ba54e46028811d02360b5c9c8543d87a60f34807543ba8762e442ee8c1ca877177c2ec8b88a87301a404a543796f6302c2ed8c12a86b18642068872a86710b431e83c50ab60edaa18c1c30a3550be0d491ad227f44fc265542da83a0f1ca15c8a9111a4a72a14c491081621daa13c52509e1509603183c2a4d30aa4164886110be44a4402926926cd4bfe0c592fea847063405153dd80764f72a10c0630781496e24b925a910b221446948cf8752233c265541fa3aa10aaa0ec3c72785506e30f8290a83318e4267541780be0f02a0ad1dd0751504e01d809ea3030b9c8c08150a823090c2e8826ea81f08d411c85f712195036369870c8e6b0f1c1e58de08e671ccc39a84048ef30dc43bc540b8b9a08a2a04c013003a08f2608c2ab051d30361e3842698131b5c3894b7d8e4a1de235fc6b30d7e11ca5bccc0916fa2de42e68b76981330342ed85d51811303660885d11819501e1f588ab085150162078429278e02d2a01c62b0cb950063988792a413124490453ff894a107420253bb80aa4eea9fec40d085143e62b490f8a7f74f1c88353f98a4e109244dc05f27ee41d23f2c7e511354fde9db8912a7eb1d1427453f38c2e1d1432e51e187f2478428c83870f210a361038247051921be428886e9ebf4d447af53f1a5e606029f7c4a527654fb6200865aa7d712ac27553e9880213aa9f3c53b24b94f9602581b501594bae01892eaa7c711ac8d853e189624f7e0d78f5ea7bb068c04f53dba77e109a9ecc33d27af12ac0c2525d883a4972923d2470fd94f56381860ca5af198432d873325ad4f4e2c68deca533081494c53d18b1a4a129e7c0550b2a0ee2081d21d02054f36317862d08ca4f2e22f86cca793081400853c7901e22c29e2c873114d4f0e29a8426909b213447e53c180664bbc48a93bf8fee22c23eec7dd10214ea69d483c2a77b1d8c27453bb8b36408a9dcc205042d4ede44c88aaa76b49cc26953b3883e146a9d8d2bf10794ebe4578428a75b475405053ab892e21da9d4c5d122914e9e16380b7274b201442f522182aa48829d1c53b09d94e860049366a26344a488d5117808215b488b913107554e7e29d838ea73b0cb40ad539b896207b29ccc231023924e620a8938a72f18ac3475395806a10541e58d2b237e0eaa53dc1dd14f54e4e1fb80c31ebd4dc63799370843b09dc138821d2723038418d538f8756) (ReplayFast.packedGroup 6 0x200c4538897115e172c6368c7118de22cc29285390a5e39fc73b86990f0a1f3c0f181e1067e1a2ab0ece791cb2583eb078914ac37072cb0648b3911a44a48e683970c3e443443b863f2bfe1ca42b0856f11660ea400083c10786586621b9617a3d60a32459c729097e10cc3f588b308b206740fe56158c3e48e2b09ce332491501e89d80410ae24584a038fb287e7125c1f956118a5e47eab07d271267d573e31295ceac1b063c0fe560b870a0ddc3e956058a4244326a1cd0b0792350aaffd1f12bdd57a624b96049ba30e8caf495ff28f61cd46e856098c3e4ee44268640ac0f0aac338410580160412b02c1910995580e07383f2ac03006c0d980bb0ee157de71985bd2bed57fe06495e91ccd57f615b81e321e141fe30f907ea70b0e5c9c255fb8a6207f2afcc2df020d57de71980c122e157d61728364abe714e45f64e6b84e639aa87ad4f121ea229aaf8c7730ce141fe83f95d0abd30f1c1ea95e91ba557be15582c8abdb06ccaf5c4ab09dd57a606495e7878e3962af2c19d0401578e2de9170abc30aacaef507fa0fe48e240ac14b26aa062c06c88149a97063c1a08c111a96569a903cefd0eaa481a1f9c18f07e5577e0c7834105920a3c42f55dd86822f22aecc19f2bb1576e07181af023557662289280abaf06ccaeac4ab0305574e0648e66ab1712c4ac555d18ae218f29acd3590809573e155866eab9b080c11c55cb878e417aae4c3790715571e73683c91cad57160d79532919706942958efd119607f2ae1c3d31cf153b625594eca65b12ac99655c18a6e07f2adfc09900ce011c90155bd831a068c792532384664c8a95ec015257956ee0e0958b037956e60ee90f10036061aadbc4090816375aadad3ad085156ce2b6820527054c7e102931eab63068c94055af8826505aab9d5732a7156b620595ab893a21ca99ec4910c4a4cf2ad4c00701fd569e24e81cb02dd569616e82d90309568e09c8135288943362978539219956861e38428ab3f0f4c214559d878e513a4c6c5251319566e3788472a56f12d495b54dd8a5e5372accc40d29e1565e1d49595a3ba10b2ac9c8a929bd53b604c9249036253b2ac8c85d1161563e00c80290469563620f80c6ab17038c0c3558987f2197aac3c6f322e9561635a86c10b494f5638393d4a9cb1f6c3f65481826a056a9c1c0412705086e01e821aa3030c7c8c0529980724a62988c1912621510620c9480a83b1024a0e512387aa448a44dc3d9113524e60318938a417064490551f9892e47e2006c00f00194abe1e69440a54f0104953454b872e4aba1cdc39b0a95037e16a80dea84b0114a72472f882a50921b6c36d0e5d30261908c08a1cb065487249058ba224127d9cfb30755560e20f81e3070a031aac0c04f076555fe37791de8b0718c42c144878e12121a19cc6e5067155f61fc865caaf70b4416995798c4a0a42abbd573085155d63ed87ed00f155ce8ee83aaaae304d40f6556f86ee0b02ab6d1dd27f955ae1e993fcaad312fc31d55678fc22022941c2d505a24a0a8d3d1a70d11455601d915523595596299842a8c130e5c30455638a6a132aab0c04f015949260d89248a8ef017ca3b542ba8564f0aaafc409079e532a9b1c19f26c5540e315868ca24f018c20a9503224d55762c78238aab70cec38e5559a9e2555e8ea94fa9d37062c74d546daa7251b49aa5555914e201445491290552554e9d094e2aaa3042401544d789ae10129fcc40b27f154e62059538aa9f1244267554d880a492e1cf924aa5e706d407184ab25e64f7a9aac18b26a94d5e14a865e903f14d41ea803508a2052c0cf91ef0fee207c9ab554b835e29ea97ec18b25f95526a678912aa8f00cc13092768e331b9c38c55459092218a7d6c39d08be13547d64afd8b2a2bf2aa1c3990922104443955418a261e4a811c053204554fe08b8236a93f132c205913d293d443e8878214a7074e0c1d5553d84c20164019953b869201e2a9cc52f084d54de20793c286931fb440287ef22520d22881c2a922054e069c08894aa6b10ec242530387a241d2348c1d326051a2e34883f90d1554ce071817eaa6313eca5d533b8dea045499d552f8da6176c387c3250e1d54b648e8710aa5718148ac55298652549e3779174a2331efc19a9118aa4b13942a25523821e056aa90c10f036d52e636b94b8aa3f1b8c38c551d870a1e52a8dc7250ef554661be868e81630644058428fa28e43fc147828b07e2002c0b840b5883602d24bcc5d512f146e6a6991b929f5545e22383ac8e5f1cbc3bd551583a63f02179c32b0de608b41795513a89e4754051550f8dd2543aa88c32f05e1543e197871eaa1b0cbc3749174905f10544175109a2120542a85c6f5022e464aa84c18d03463efa51fc215221e01d24c0c1c703963c0a4b6c96d0986131451f496d92da13044c05507873e5272a82c1b303cd452e165914b0145540e8da9074aa03508445354ff816e4e969d282c8a45b48b416453fba7f62452a7ec1b3015953ee0d680a2a9f3081488d54f78072028206dc0db024e05b2a7ad4e3100a51ba48fc193038e052c48f4d2b8552538c9d282c6923f247c0fc93011a5553ce15482c6a9e314d421554ef87fe1a4aa76c1db01c64ca2608c62518210cde19b827ea9d74efc216527780be0f3c93b891285db0cb417654bd829652f2910c0472441)) (q (ReplayFast.packedGroup 6 0x20ec4159320a4c3446c8a095ee912b07e406a92609087072c421935490af1bc423647f79bc2215c3fb954b1f611fde0ac96532c2e00d49cf84470752224444a916d0fee5944b2780071e9659360ce8100a73f585c7ad8fb1033a06cc9f5939f14f9528e0c781f890af422c42b964d2109215e6f0908b10ae0e8c0da818f094a107c1ef8af5294614ec98c84eb0f5a1184929851903c241b2b29d08526b63d6ab0bc14b1eb5215e42b88950fee580eb28904c90af039c01a839710ae0ea41d5856f0ac2413402f96510fde1fb48948897282e0f0c38084310c3e580c1a0941b094230441699616aca3017cb27d2eb1eb5593624b83972c05592e30c841310e5592630c841310ed4e3601a913b0ae2098444a93830fee4e32889c44f0892444a9adc03502964a74228819f26b5591e3e6838e910b22141b25643a65e0ba411f4269867e3744134963cac7f149c2129429115147ce0d984ab23e613ba251c4a31139532e45491e2a8e34dbc4544c438e7e0d52243c18f06a70d04ad3431d81c607a2134c31d04d20d4c24394071886478c7fe4c439152310c29a8d17974647343bf4c43a80e3ff2243c4872c8503d607a8214890f00d445488ab1056211c44691d12006098403d8079029600240038261299a111c01a821505be42c47b6848923f23f121a9c35318850a1e243812102360cb4143472ba3e656a21a9c31d06a609a4454888d299a111c8e6940709720e5c8b987450e5651c47988d17094a56a2a38c8af23e257bca654d179e62591c7f4472b91522234a6684471162200c45591d122524734a03814b25d651dc004805728e2446c7f6435384d20d4c18e4675840a19d21a9c3532c5919d6172821486a70d4c7b6829927c90d4e45591d1029601ec130900284d30d4c134872b0cea4ff48f190b28ceb22bc8f895ef1152473433a91729a270494098472b8e56310a2acc20d0ab11cae134831d115e47c425c95ef2996418a134c353063a58fc134891323c6416a134d63f0cc622a48e691730c3e00d444683ab0ac2533436f839701ce09a443b84bf0e5210cca658d131a2e4c6a134c8a9239a45cc01a888d07561584a6686df11564744894881f02964bac22694cb1a2601ec004805b1a2e09a49b3941b02621cac092563f988600d41cb88a9115e22c444691f1100653341d584470ab60b2416582a304ae473430f91730e8a58fc24780e710ed591e2059646ac7f13bc0c4963eac8f473430f917310ee1d1424795a8a997102402f94caa8e3187c9b3863f05461d1487881c303fe07e4292947086a70d4cb2393fd2189591e45791f12bde4312b22c2570475590e8f190b086a70c741a98c42ac830d040c78ae6988f189c0924c2184b64ad237cc18f04010d4e01a88a9111a0eaca6682110dbe229c44b88af23e2198c16587a304b64ad4aaf9060863b0d4c62c8c39081210a44538897115e47c44549129239a501c6198c210df20e5c6238663063a0b240028001054a187c99f910d28360f041e18873045215bc2b08343274710dc8f55319894a4e8a1a9c3531bea501c6da518d834a0b2c16494e70402097c12c82af024e44226d6c431263252821a9c3531b4b311c9fe8df6988f22bc8f895ef1bed0d4e1a98c4381ce10a21a9cdf501ce0c74002803f06a51dfe3aa81a523190d4e4549129239a0e5c30f933f26ce506c31f887705460cf424783530efe0d043aa932b1b491dfe2478d912852125c6c995b91b090d4e45491cd0c3e18fc3a2833d221a156c4588803115e47c421082cb06820d6c3a682572c7e1dfc6c28c2b1b5a369c234846106a6160c366477fabae06cc0e1877f09d90c76454888d075615841d486df088e47341cb861f10ee18fc24784330e8a1ca425f831d01de56a46238c43263556a60da84ee863b22a41cb861f10ee22341d491cd0c7e12fc39484330756158436f831d184a309c98d431d91520e5c30f8877111a0ea48e6863f097e1ca43a28433091e0eac2b0855b0dbe111c96788b11006229c44b88af23e201f4331821105920b2c0ce82a3054a095cb1f8dd5188e310c358812510a6239c13785b7029a0c74ad483c2ac7f13bc274852503fa070c87880ab00254cae0d7932aa56b151c95a85b6aa5f54bc4748920a91f0ba4a47563d867e034aa65c035122649dc45488a711564ea412d888d112e47441d483ab2996505c97586df0452528445cc8b911d558ee4559538867f032419f56398ede1f4219fcc7301920cfa7d9c6191f663fc2738c5712c0905560aa8e70867f0cfc7335221808e09ec03380952442054c997d33521e2578c9975435892e50d29aec31126b958de3c2853b0fad58d62b88a5cac6754e4214840920b93ece02085711f6546568ca826eac630b5c16d823aac5f00fc967433f81920cfab16c42908124182b15c5af2b9d58a6020929eac4f24548ee92a690230f7404a417d82fa4cb223ec27704e20c6a19fc33f1cf504c615282a71021035e06b8065028e11f40985625a21a446c2ad82032c41588e46188ee867f396420495a1115e0cfc15191f10591587e2ad910c867f0cfcb0f8e58ac430a7411c561f88125684b0ec8af2bfe39f2a22c135063505f616c827b00ce57dc0aa95f702fa05dc738c2e928890cfe033961d21e239646e8833e916710dc738433f8812568445491cd0c3e18fc3a281c31162) (q (ReplayFast.packedGroup 6 0x34be69783d31a65580e09a92d4abf7137c32f51d5a3aa5072afcc213200143360cd8fba9e3f14d48664d0f8336063478f4c13a2a22b32148c3c71a1d05be6098c0f0baa2dea0b5c16b02de002c1f88290abd74e6c0c255e385460cf414555d188a242c2494c1c71252534a606c409181949f629c9064a3b714b48ed5209807606b493e874f2411572e0e58eb29927324464986ccab7310042774fb98ab63ee2acac4190779554eaca83aaaa9f1d64366474783a64dd21a1c74706860d8a3c6c1df0f19550e397948926ea441c1238229118254c2a63d2c10e3a1b9411d548f86f61a3aa34c7070e06184a935c2d705b608d28ead1d527b900760289631003a01b4935531382524c4a98dc2d726355146498877aa8331c5c998541580de578a9dec3412836002c0b553458f7a4b026a1cd4307a60f1c68f532f89ce1dba993c3c71e994a4e35986bd0e0a58e2936c4b51bbe05fa914c3c720c5488684383c720b9429639a83a328f6374a738c30f0b9133466688e710792374a738cdf319a30f5c1e5905e999f333c668831a98a7243411d4c4f98a6313c18d43bd80b20ef2264c491099139ae1f884c89a67572c697d08907924132488c7030e0a1f5a427d08508a23d6a2abcef5078e3b9a226c0a110021fe442d88052aa50a3ea0a842882fb05f4375861482fb1854309854d0b4d041e1a08197051e4a4a081c18d039657ea079c1b12bd501de0058203020501ae03b809d01a601dc01d8e6b21160284400885b0a4201ac8468619268a450c7f880f3211101ae03b803b1cd6422c050880100d639c47f8406b80d601dc01d8e6b211602844008521221a011c03383c500ee00ec735908b01421ffc89e87f91a6234d404e83970ab6159c1d2908904f6413404a8145020e3d6c910890b210e56c484296210c3e082c85296131f61041e1d2855b007602843fe8819013a066c08382df047d01ae03b8e6b00d6423401d80a12bfe2002079c27b008e422c04e962481bb14acaa7406b80ee02740698e6b01e6421c03b908b122e00ec05087ff227a1fe4826806b034614ac24894192a8501ae7358077211601ac7f88911211203cc8439451122e15842b7803b01421fe487f880123e202742268f5b210a10846978d331a6a0b2406e82a31f6205f492c444d80d624440388421122e15842b79451007602843ff86a51002220c8f88d2f1a6602740cd844d0592155c42740f380ee02740698e6b00ee422c0358ff11222422413d80670842514422389170ab600ec050880123e234c469a809d01e63d6c91082c9054649640f0808f291e4cba079c91728a200ec05087ff0d4a1fe487f880123e202740cd844d084215842b78d2f1a660b2415182cb24b209040e181dd03f23ec40a3832301e60d1c0b54e9b86820a3a735ce6b00ee51a4afc8e9b007602841e388012bfe418a74dc03b01421fec45494dd078e20048f885210842417474d8fe50ae25744a638617085614e483286990f0a49b274dc3c707aa0f146e98067007602843fd88a929ba41746878d110ffa2064400885b0a4209ec0239221012a3d340a2819b221a0e949de810104060364a0d93671f460cf415184b12b7139ae03b95f9007656d4914874528a202843fd88a9085a1304292844708164ff49b9940720c639ac7ff93271ff939ae03b94692bf23a6c01d80a10ff622a421685392b6a48a4a2884c126e61ff48b096331a22343c7a690651cd6416a74dc03b01421fec454842d0a7256d4914945109824dcc3fc90ff2c66419482d88870386077474d8fa2abf3580c03b803b01421fec454962c9cd7014401d83ab0ab6027444381e103c639acb10801d2c8551a603b803b2bf202843fe916128d2572c01d80a10ffa4584a34937320bd29ee0d88a7aabf357e403b5603874651faafcc03b01421fec45490bf20c21024acf54d58c32450a18ec0e10639528e1ba88d881bf037c44e53bd8ab60e94afc823aa14b1044ad55057a0ae42929cfc18d277a4e7aa50c3a1041a00aa427c1f9029a03ec1b2874705960494120884f04dd415e1e49056a84f176c59353ad8956061a9cfc18d26414e3637585a6a6e74eb4a2753618c42535298dc32906354876446913aa40b14e4216516381ca11b2777c3411821374630c929d22c623ea343c6810d0e183254cd2050c8522e624b8451032a132a44ac2e9023920c683685228fef0aac3128205240117862d785e08a0b528445c890488474cec17886ef09e10cfe124828084d30ddc1c640779ba20cfc13480772c790d4e101921c80ef1fdc6f0908b271a3fc403b9087084600d41a9804b210a3ec40d28cc701c606bc9b9936086a7072c465908480ef421c211804b006a06d403b87ef0fe620ac44686a50752111c97988951f6101de21181b5210e012c1d18077028a0d4c7d8924901c64e4c0ed811929da0f7c174838b14050d4e01a818f10620d4c2238eee80ef00d403b805f2099108eb298159210e585c01a83972c061fbc3f687f3111a1a941d4844708463ec425581b327d613bc29285430f561f140ff8a990c3e141428088728847072ca514345831e0d4c211961a81bb063c99095a7068a037498d48958396063c44a9320998f14ac77e81a5198d20c60e5849d031e4e7c0a2811d02360b7c06a816d106243fc441883906ca07f43a29426a73f072c03b81f9000e) (ReplayFast.packedGroup 6 0xc2415c82ff071604ac15482cd01562e52166c30905fe0e2c16c82d717922f1c1ab8ade82570c2417f812b011202fc166838b0d921b1435d86cb19260f1c21a80ab05b24e6cb208c82886b025c5d289c101050b36185830919d6032464582b90552441c40691f106120bfc16b838b058a2f1c1098bcc825702fc044812b1a0633ac30f8409059a032464542cd840a0aa467d8063225504ae10282cd072e010403589a3184634946538063078e4a34154880710122014894888d00222264453923907520eac21a94892a7218a431386df113a04acb1149a3a80e41fc1e382a91921209e1549404817f025c18482ff05b2034405f80a9015605944d188271855268e5e980d1017e02ac04b80a902ca268c13082ff061609fc184838b1571268e18482ff05b232f4413c38b2c81059616c82dd02fe569405d83fd240502fe0688bd30112025c16d82dd188a326c65b802b00ae02f405f80bb104e2dbca2d816519aa0c2417f927704da33944d18b990d360e445ca49a38556339c3158695250a1a342f38bb882cb02245e98c45012e0b6c16e8cb70056015c5b7945b104e0bfc185827f04c201e43f787ed23a2211c4558b53167a025c16d82dd188a02b465b802b01120bfc1858bd304fe209c5ac83e105b22d544d1805706120c3410293b905561f6c2ad8165250a341c6678d292c0206bca0e8b4a96df209c17f830b04fe0c241868c2f186a30dc1029117189e2dbc9c18b530ab60aac9428c5c96df0bfc1868309061630bc1029117189e10245ce86952b422dbc89888a8973b0814204804105ae332c1d582131739332e449888b10b6225c88d83c318ba16aca814cb786120bfc1c589c09937029c18482ff05b20b5c1c58acc988b2f4c044806b19a630d4130803324ee33aa5e9c089012e0c2c17f82db05ae013464d920301a202ec65b823d046a156c142858f188a4f945e94cb786120bfc1c582d905ba0a54055806b02fe590465f4c9b8112007c64d829507fa0c2417f838b01560344ad2806b197e32960c789669937022404b804d05b60b74015882706160bfc16b823d046a0a142fd860114553116035882719d630d4b1c8cac97a703440358ceb1a0633dc204853529a12f3e87e9614975b0f3cb1c4b9f914e53c25a5c30d05fe055c65b8c4502964df25a4c03115f709b493b4a93879e4baa53ec2a9172902260448afb06120bfc1c5804f2cd60c3416b82dd01a202ec0738b9f175a0a640558a932cc60bfc16d830d05ae055c53e8525085622bc8f882cb04ae08ec551c55b29a12a4e16c82d716922a8c1ab8b4a94fb29f40fa81f115f129f654981f314f92eb636286bb05fe0c3416c82d72ac251f459f876f09ca59c45d5815703ea2a2a5cfc6c50d760b6416b8bad015651f45cf876f0682597c6654bad85b20b740bf96411995022657d830905fe0e2cb35830b05b20b5c03382b9175a329c154808917922f1c1ab80ab15bd2eb657d80e72cd6019c02b839d012e020c850855b175a538c64d4bad900e2e6e8e6910c81130c2417f838b073a025c36286bb05b20b5cab0947d01064cbc0444b6f98ba09846734afb86120bfc1c58afb2cd2337a57dd6692cd60c2c18482ff061a0b6416b8b6f04fe2e6c55c826304c2313c2c68bd3175a2f6c1ab80ab15f52ae616c82d715712e6e16c82d701a202ec5cd8ab996ae02ac55c4b9b85b20b5c16e826104262e6c5e780ab068205fc6154b6facd259ac1ce809706160c2417f806725ca0ae41408b6f0ab6020c8504b6f979a0aa4652826316e22d5c3298b6e979b0b6416b8b9517922f345e380ab0cae0d5cb3353fb85524feab34c04f052a59a2b38c46724c959be1f884d0acdb0d64a0d566b812e0e740279202a75b0b6416e93acab8f00f4ae3539b86120c3416c82dd02fe4e6cad24291852233c2b34c2db05ae166c11e4cfb85b20b740e181c703a632fcb348cfa904f209c61a83cf19d5209e1ea8826a3af00dc8eb565f8366597a932c1b524c958960339624acd312c40c3566796060d64573566585fe0c340ae4089ac4a560403380ce8107020c0449202acc7057408c531181b24c42b30c07f02b9597e25595a4acbb046c1968120acb7162c9665655a1f64d0287ac19121e920fe41f807a89a70694269520d8e8a48322e1d655210d154e2a985c2acb31bcc36656579a621b32b2ac52b21092a362378a8caa93156caa45435a86a229ab29c3c71b85552630c9548aca311e4222564f87ee13bab21d0ab1bda16541f2563d8ab64e2ab1cc05f12264efc9754423865a108ab19c49b08fd4ece25881dd27654fd671193f4ac631d8c330530380be4c0a94cc0d925314ab69568858ac5b0c0c2e447dd82561f72a4bc745292d037e09580deab170774ac551498066099c8a444d38eaa134a951c54f0c69240e30c84130cde2404481912911324a8c9b35629909a18f2a67c61f0ad2533c2125625873a0124901409f831a027cb10c7fb1152537298fc539085519b627f866c92131894484931ea0eb513c9db90748bc30f342f049cd9372084c4e64c13836e304ab09c137091555e61029578ab8f0b9410c4ff79fee388401e8e409fef00e401b8f2e9fd749c49a043c99fd63fdc1e48fe29fd70f1c1e98feaa0f70f1c1e9907aab870f4c1e48d0caadb55b489d51dda3ba58a242ac04110aa4c7a699d5c32b8d))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc2e88ac695e32bac578879f15e557aeaf5817ea1cf176c4d84b899712439c60e55f9898e131451a4c75865a0dd41c54b198342069463a4b1586ea377a553caa716322c542818b22963313f427d8b18954f2aa455384f9156557762938c6eab672b4c56d84c115a156569919586aaa3044caa8507f8492030483f558d8c6610127abc4a5073a025c0da8ded08ce341c27595a90a761ccc7ab557583a6565296dc03b25b64beaaa7d1a7280155362079555085544ae0e9912a8657089c19545518aa200aaaa1c4e108dd54ee39c878eaa2b0e5c99e55038d3615faa58c49128e144de04c8421226d4ed629a93b527854b66b2a80a293032604a8a8eb48aff15fc96c875f0b1619822bfc65b0cba162c2bf954ea77b00cc03a4f5fa77a3d7c6db53bd84c609846fe50fd905644a49de40b9817243f4145545b86823e62a27c46b295550ce2a8820ea85b1b1c36084b6a8570cd438f54238d6a1b042d34b89a8462e242e68b8ca847176c2ea8c188be717cc8b7541599a240b29fbc5dd2bf14f7e8a88ddf01c612d49945389861e0c0413f4f638c4a3d8a422c033108921369dc884d22194c5e1ce937b262d077e25893df2656077c9c453db881e24a4a9b53c5a6ea4f1c60653ad8eba191c3b2954ca75318ac20e92c6a707014c9a583b4813f00ec04f537f87ee4ae29bec06326e5475e0d491d69fd73faca6c514180be45029bcc83d19052f1615b90f086570caca934bbd86f207b25ddc2272a19219e3a68866968f052cb264b4196822eec5a1850317892d065de8b4109f22d1a5dec4fb09fa2ef26a1cd4317fd4dcea9c93c725f54da61cc805f079e55d29b2d2fb278e537288ec03304c24472965c2611ebf09b48004165813605920e7c2732829035e0e780d6902b00c440a492787324b2a20dc41b124d2e760718f5e863f1b8418f4441808e2e7209dc13b0881351e0418d46a68718dca21532981364ca21a3c2d1068d4ae61ce92b8a65f06749e243d787ae4ea2609c73908092116946884518252e7e2048b9f12554c464028cbea61f201444b95428247018c3c2841d0d1e1a2415185ab0245497e1cc964a88bb117440087fb088e14844549432a20700040029102a4bb00ec1e39372a4af0f6c7584929915224a445351dd87a64774acf51bb8066098403c51b58afe596a609cc1304c20f149c393b8a28310241e793daa27318649bc9340a2630a5432d4f638b5e0aac7b1512b88364da288bd1b5291142f634083850f213bb677690709a87350c5fd507f87060b026a1c79b17f934a63cd879f17e1349623392f28d0712ac0d884ea8aa71a0c12885528a93152443c4d1f81c606c49a14d1788424b1a68ac55b2955341ea5595610cae13ba681c04922f60ecc3788cfb8a9e1682226c2a908992e7e4028b9e925320ac402892899ef4f349634ceb8c3223ea673c1dd0a3d339625684af080210743c2869728ce196c344875f26fd335604b958119a746ec6414ccf8a6a53c468b88a899974dec9634cc180ce56322aac24f0aaa171265fc1c726e90dae093836b296132f619a86e50f961c7218fc31f01f60b9a65bc52d194d14a629490b50a4e423a294c5290a5a4212653d0bd210e14cc8564c9b8f4e1a22648c05f08120f549d4959e991714cc2164c8587a610b24a2c4a524ba25144434c83873a4ffa637d125278e10b262ec047261e0252627c59b00aa08e2622c76328cd2176373871c86c320cc42e8360986f020c6774c35a7ee557a609c2611825029e18582ff179a029c2c78284985f001488d4c2b883a497a053c2db05ae0a5497380a70479308e23984e898270164a9d4bd384c656ca5e6c2db05ae013414a823497974f1c4954bc988a64ad25e3c62b27fd2e7616d82d70b1e4d925a9c0392b692cf613193b895bf0f6489c46c9840a0984362d11b05564504163408381061b245a9806b0d8a340c5ca80d28d8b1b245a9806b05b60b5c5ce8adf172a334c0238ceb0d8a20043fd852111522cf413d961f04751b165a98adf173a1b240358b9519a656fc1fe86c50146508c0c495a5197d2e7604180d30d8a53dc3fd88a90d922d4c0358b9519d60a44a274b95813258925b7c0af019d2d4e04180ce9697495c8784b3d922a513c04c830b06120bfc1868d431a3e33f41e79625189d28562c6865882f305e40de46c986120bfc1c580830d920a5c04180cf142a034a56fc08301a5285616c82d72b7e27b44fe83591436268e32a8a128d93020c18482ff07160b6c16c82d705ba2b34a3e8a151382034c06780670056011460981c1275a12ac27280c1018607745d58b95080a14bc155862b21751b160418c6e886b14d401f942b08a20fa4467412b878e501a05fc06326210226204942c8107268c1858309011202fc09580c905721b2436286bb05fe1b2c1c58adf01060aa46428c93052a0f1c21a4083812e2cf466a83c713b6020c5e54b3d8086025c16d82d7052a08f411a858f010202446a189dd24052b7e18583090572334c645829514f9268e04480bf02560324021830905fe268c1c58b3d08122b7c64582a919f653fa59ec30b06120ae416c8d251922103c15495552bba53c4660965f1a292b7e16d82d70812209c65395a1115222bc8e691f1221a0b2c2ad96449573201445395a09347334c66a8c85104f0f1c166c063104d04ae05f80c90616) (ReplayFast.packedGroup 6 0x31d45c895eb05da23840879521065a108c9b8895d09e243b49ce83fb22ea0a841c786cf0f9e1a6c8d48e791f8642bc844902d0a6a027c57544459676302c590892f166d0fee1c787cf044254841bc896d07f6147485b869b05390fee189933b2c260fec222496d89e6584c553496592ba0cb4211937111c2043ca9082ed2bd60de41898b9118ea4cec374950d05e20884113871d0f92543c0ae896d2c262a9c4b2496d86f20c4c1fd851d0212527404386c7087e52bc307496589e242b4222896d12e5257621188e1021e548417695eb2b7a2e44b23838f0f321f2c570832d26e22c9c1b38b330db22cc459a896512ba2b124b2c70f123224c41558b7c92bb089c0469388925f1e7c5c34423925e4cec17688e1021e54845c88ad10dbe57ac1bc8367153e257456c842315a6591c56b442395b62b743cd84fd0845257656b87c9071d24be470810f2a420bb456a8c7511c2043ca90895d2bd60c4c5c8933b065a1bcc1789587044a11140ae44598daa1b6c59b442395b62b7456c951b125e1c32087cb8f021d05be192824104dd043e087933b071e108c60e816e88471f0cb2384f082df0cb408782ed11c203b41c7939d27ca4dc40b7933b2c96025c16f8b1d0f8a057460d95b909de023403f94370c2a0ff4653965b040608848009089205a42fc82f83c70ae244ca0b7c10f012e4cec1968525084613c487393e52a4e0884b309550821f0bb499d832d021e55fca9392e70eda1f0c588810f0dde55fc196952725ce1dbc361876d0f861efc3e295eb0f32467c1768379172231d4577845902de25c459886d512c925c627990df154d2596386891912620db459a4459aafe0cb4a93804d065602b2087c10f071d10be3d0879d1671043e47082ed2bd60de41b38b9126761e64087939d01de2c244b28aa515621b6c217870d155e1f24556442f8db62acc48c891b126222d4a8d8aad09e6591c5538aa921be1304217845892cb2e4417688e12bd60c4c087939d16124bb44b88c7506f203b44b280c9065a4cecb258097011a023c03f8b2d2b2a329ca52822115aa2b3c56883a515424b24ad987cd0f961852596c113012e4cec0148109130b0a640564971a6764b9ca86808d00fe58e4a83896f12fe26144ad8b2d12e125964b2949b00fe58e2a4dcacb2676025cb268298a5930d047ca4c0b96422ac427e8b3a96130cb4605815c958f2c245634c0b8b960cb4470810f05da543c6059587050246dc0478b06a36f46dc2ee92c8a36f2ca42ef8ac098174e74af583132676025c5c88c752c9a2384b2a810f821e06ea470c32d2a4623825ccc5cb0b8a2de2591c4ab09d12bae58f8aeb16462e1e386892f06d92c1e5c38b0691c331d4af58379065a2382176d5eb06f231d4196818905da2386a99815a8b8f238460542ed865a4cec5c895bd0b8e0e3c3e687c51732526c0c491b72caa0bb2a4dc5c7071e1f343e595eb065a4dc4a4d808f011a1854a1b818f1f852e660c488692b72593c3478b992cb74a8471fd3710cb9171e0c495eb06f256f45c88c7526760e3c9ce95330b8e21a427893e9212e1d8c3e1868f17330a740c78b99034238fa5ccc2ab17313f2e0d28fcaac73025c97394a49f97063c7e545c798ea57ac1bc8189273a58e41c78b910b8e5954196831302ba0cb49b881892a664cec2788097011e01fc046965b0d321f3ca8682210211596ea87854d16f215542e283a12aa1592ea5593712ac1171e0c4963918ea57ac1bc939d2a660e3c1898b91065a171cb2a93712c96062499d84f1065a4b9c8ba950d011e023435b87cf0b921a6c5bc854cacab044c056564ba676025c19693712c965936110844580fe0426175810902260b5caa894a107fa0ffca838444ac970cb48ba950d0d6e1f3c2e4869d011e023430845c783124cecb1c8c752bd60de49ce953302262e4419685c6ac8b01ac06845c7831213c41c780ad01a24dc4a55964100d64b9c9c485c72a1a1f3a2e3c7c90d3615341f085c6ac8306940c78f948b8f171c5bc5639812e06249ce933b065a549cb1c93e521ce0884aa8807f21d958e60c4832d2a4e4e740899639044e02b2b1cd39d0312044c056838f0f861efc1968c752bd60de40c4939d2a664dc460d94370c2a1532b12c52f2a99588e15495de96ff2dfc2638b84abd70cb41c555bd865a0ddc1c554a5865a0bb48ba95510d6e083a653c32d2aa200ac176804702ad03b6196810901d914a62948ca6a8b71e7c59d531b8f362c8a4b0c9610482256a8d1c20b0471439e1fe84ea9c3f17243084c1f8a0652ea550cf991dba516c5504c1da2321f2c2784b8d8b1e1852596c325025a140c8d24b0d8e9e1d3481c4aa1838e2a822a6c1a5031e3f220b7c16f065a52920b7c1130b964ceca1b816f0a9a0ecc2cf416f961a05bc2e985df171927565988b2d158925764ae89d496132c242e985df15852c2655d85d51611303e2778544888b11143a186cc97231c141bd931a965f0424a5085c4961b05bc60f85d717210796af581e4958f2c3456385d7165d23864709623181d306e04790ec9833439c5364b8f821e43ba5c5cb8b171e387c0cc8e28971f064c8d14b8b834e56f25c3cabb0bb62c325bccb8716f103b617886b901d92e1e5c385cf0bba17645c74b87970e174c2eb8b8a970f2e1c2ef8c1a9817302c60c85d31839588e2ec8c1e95e7)) (q (ReplayFast.packedGroup 6 0x18c0e980b3260207f28b1c11d22c60462a31c58f1cf1516649593c727f9515e0c48b8b09664bc2714c1a1034a06747145445a3f645943444b138f7e2c4a427c84f2035507e25694e0a7e712bca7053a785523b829cec31903d94e3e18785c5234d484e65383b48aa30e842a85105883212448824a99ab024284223855b15321342735d1cd174614cc3a58e6b24254dde273927885830c0418180c11f5a0b0427986630eed4d663e1832904d14cee1bb921699cf12c420f8ce6826f04dc09a852290df1b54389432386461b4c2ed8712863f0c8c137886f063d4cce36887a10e214c760558296a33713943e0919a9cc7195c731531ba8d6028a98bd31d018d2c2607e80f91285142e2858b08a5ef155c76b52ed8a6e423a964c95b12c6084c4bb528f8f6e0e3a93ac041051d09463838251063549c62fc83dca4574724ae451fb8d12094434751d38b36196a8e7c5550b8a0e8401551bf881e24a4215514b8c561a54344482988c211a4414512d8d3658c2353c69b0eb219622bec1a122951136154844d0c3e0014000912c8af315e4353857ca36f074c9d34b8580822e128dac049076533ee67d8bb4a34318ac210944b2496388c89b5187880644da484c9092b7146168a78719077144cea0f80a0a1db117c86fce2326b1425e711845f107a4b1a83acf5b00d63a7c2078f4d078e018c59784249f5b0c1418081ec9a2b0d34566492f8daa13e44974cfb97661e6c5d84403894e100c1fb91b4994f4dec9d44c75894a14ec4a284e8985f0ca4198823a983f4bc48b54c1d8dda11b260dc7590ebe492a567c2952a1a24b45678a168c770fc431d4c0b87aa2fe601a938e979f4e246914b918dde0bc25c7c409079e4f0a5c3c73324552b2e187830105092a7e54f91d315952e162b693b89707103c05993c72a6d2dfe5d1887727e6133a0b3c03d01b2059a5b2c5270922527a5afc7fb29952cee1e69074967344a4a7c4b35879e2fe2599d4f92b224ff2597c8a7100a538a596c40f07aa515a588cb1115ca03ec5404b2ba4ea10aa592c4471205242620092f72665240e93a8424920316bc155890890ab16bc15589028b67108459244f7a7fa4ad4aaf44bb8dda10f423844a3878e10340208397055653e431289090fee215442c885b225216cc2b99161115e24041d484250ce210cc25d84f70e5a128a594c3db15f92c9e30f88fa964b138c26e84e71eb12c862328fac963f30bc0504b1b8f4e500245dc6d5183e22ec3884b13866a1c6a587c3350f962172584c37b121d2c1e36a843102492bce1c1944495e31b9caad49358a060dcc60f951b118624d2577c6e92a212bb6369871282830504a314aebaa76468432e4ae1a5ce166c94893cd09ce4d5a56dc4471a292b56271846c95a3138423648a58c4a104c45247e7a37e4dda16cc2d905ba12c4a5a41698922149ca614167840a1f9c0b487e1100e2164059816728352b3e3cd8a1c901b53e442d880d12552496368816f0f36214c492870e958f19543cd8a1a9587151c47388d70af52b06479914729f12afe05580d2957b0b6416b8b5f06b22d92559d10d239e538a558d12924712abe886927112292ab62e98a5e955701ac5ca8cee9553020c6984aa5881e5554214402f805e56d2550d271085527561548bcf251921c61b7812710e105a6894820526de00440b4941a92fb165c98b497980b2448a4b9c68d0f2125a65988ac50bbe2c2a3f1c39d07420ffc2d285a70d3625a21d6c03b0fc60eb2322c64519f525c63a1924a92db0c3c140496b8d42163c34f4969873a19742d34965864a177c389495d86f61ecc1c8495996222c742608b3282bb011c0ae40b1855202c247ad41519a25162470c7cd0d45147603580ce898b246c38944599242246c46f88b50af61abc22a44458e0e4f545c48d5a8847111421184c509822af2222cb83170a130c564442396fe2afa176c40307fa00aa112c61521e6182a10fcd2f2059057613891a2821f010c05640eda30e06447e1409387fe197a045c8f5014101fe196807f010f0c3c1c5408589fa0dcca8d407f80fe172ca87807f11c2043ca9080ed05da021c2e5832d050223c40458085012608b410f815d044a17644bf897d005508964bb91c7005505764b4896b0055021e03f88e1021e54841768087236e2c1c04780d2822704245798b288213042456085cd158504262ea85db1649021e470810f2a42044c03f85cb05da57ac1898b9118ea05748b28423010e0cb437982f12b0e089499d8108884725f44bc895884670fd4a774087810e034a0aec32d0de6561c1199371022601fc2e588e1021e5484176933b07662b1c8c2928f28ce0e3a089c2ed11c2043ca90807f065a549c8cf809f02ba108c08985cb11e2021404985c7238e2cba211c2ed11c2043ca90807f065a549c04f815d183650da0aec5cb045a45944ea409f8f860e3a03fc32d013e1bbc03f87bf0e3901fe04f83fb11c2043ca9082ed2bd60de418995bd17220e3c3e1896d065a057499d808f00fe023458e80cf19822d2c0638c97212e47ec84d43fb8f8a0e3a04fd33b18ea2e44af5837905da23840879521065a108c9b8895d12ca027c5768aab16562c3c5948b1b09fa1164497409f92ca2574470810f2a420bb4af58379172231d499d83fb013e2bc4222842f26362c7a1fdc6d30dbe2c4a04fc9652676) (q (ReplayFast.packedGroup 6 0x268e3cf87a114ed25765398a750f3a2952471c3ff07fa0e7c189837b06ea1d0c8d7485380c631ba35ed5ff115d15e6184839081270e3c04989c0850300a400c955c81271af414b895d0d7a024c1408637042208c4506857911c6214c4e589db1346285c926816e93470ffc4d1895d0462196448685eb135d272e14082110c6e25741188a0d0af2237447283ff13461964049867d141e241433186a1135f25741188a0d01260a0410886370af2283c471885304ae0e749608a170c220c94a08807107bd19f61d0867d21d125760498257005200644ae823b0ca6284a4aec2970d7b284c35e80a891af0d047c846bd8caa26ba2baca130bf2280a240c0290032163c11d438d97762572049c093071e0e3414089a70902257450b863707420e741cf8a130ca2181c2f78a0d1406283c36985470aea235c48d86bd128e527450383bb201d1af61938aec89030e3c4d1809284e71bb4568409384e60e3c1c682810c6e02a41d089cb012626dc50986950bf6181c2f78a03141e285c35e8a0d143609e4a8e86d90a8e1e844c784f30aea282c46e850d057e281c1dd812d0901272e1c789a684e70e3c13989a68d7b285c50e8ac7142509e60548a1b142e1e6c3d08a1d290e282a139c38f071a02a413982790d7a26bc04949b787fe18142ff8658935f286c05594af183e2b3c4f646bd871e268c4e04279852e2702139c38d04f209cc13d858f01520e740148019003e0fd44d789b7052a029c11e86ef05e24f94ac6918901a21af406393310a82272a4dbc27b01a526be13d858f07fe25ce9ab80d281270ffc32e85fb012525761ff86050bfe196a2ebc33512b90e36140833f873a40b2140c3a10b960a042eb8973136e19544e9838d067e176c2ec8a2722de26a219fc5d7136e194432a8aa90502172c1ff83a10052006401183f5071a176c19f87050e622d448c4823d135e457e33d85c0935f51944d7433f8ca21954535915f135e0cfc11986a0867f0cc4014801926b208f419f515f87421714181915e94d70e84507916f134d0e3632883a114b61714181830f071a28324dbc9730bae0a042e580a9074226dc53585c10b8a19ec8e596310bb629843cd8a62ac630c3c1818391142d17762ee85df14bd472e2eb89730ca6274c2e583a10502175c4b989b714d6170433d80a9073a177c1ee964c94d70e7453385db0bbe296c9388a26936f25cc2eb82810b9602a44db8a67141e29a44d7879b0662472c53549b7874226dc2e04aad8742296c8b789ac936f0e848b7867b136626d43cd89b692e7172c1d089730b8a0c0c4dd49738b960a048888a0e8e37143424245d78b960a041d08a650b8a0c0c187839114250a062eb871b155a172c2eb871b235616ac52e8a6d14260cc4b1880a907fe0e741fa865d14de08ac3cd9585050229c4187824912e558c632b89d0a35746ac536471b8b961c6c19a8a12955b173453649cf8e0a1cc492545d78bae273c2e5965b2c9e173e2e78aad1449173e2e79630acb754ac2ebc9cf0b960e74b2d85d10bae0f74512565b8b960e744d685cf07ba26a24e7c6530b56273c2e5940f2b7959562ea85d7145925d62608974939f0ce42d586530b96593c4e789c4ac9f0e7404883e0ac9b28b4517879b146134261ce8ced0b5e3422b25c283050a0c1ca7053a785564e9aa07c3a1073a00a400c940f2c731b942d256318b9a28b2af5ca6d14ca46ae2ea89b08e370ffc8d5871b0dca19624e7c9d30ba6273aadec9d3139e17544d255b39362084c4fa558d8a6e14e480e555baab6294aabcc40923b1556e53787a114d95556a3d8dc29ecb0e7472543d780be0f5a054d065015239fc1ce90330342423c2048f64a4b7018c15880b58c3202d245cc8b925fa07d492d54b5a55651d29d6c3fd07ea541c2915325a75a263a96dc06325b53d9e99281fc9dff092c2e449258dde08ea054c3fd004e2494a5a9059015242a40358eff2a6e02ac1c78967031e3ef40c28a7b867a24e2054c92507fa009ca9b80ab071e259c0c781a5033a3ef484c8f67030a060497884ed0386150c53d80a8aa6f0e3c4e04c1f87fa009c4b3835d183e286aa99c9ed2a5f0d644fe5339a67228129d6c1f5141547b64dc90d5937a0d644eb4925a96a548449286a30d3e198c8f690d4a32f1c1c18983170e0a483a86ac38f1406465c30385ed0c0628344d38a0f142e402ea978904924b548400c838f275a1024ad088a922522494a9992e7015a259c32a81a51436402c1ad96272af2434c34a90d4aa670e3ca914925a75a1024a9095a1115e47c4454888d078e0e3ca918a0307fa0e7400c80ad12ce195416582c9143613bca57835d088e24b44f694cd24ea4b041ee8a1d142e172c49253adaa420e3c04183fd00460fd46969533275a548c97384ef09da3fbc8f684470a4a0104acb5533871e41bc0d289672a4702ac4e051bf8a6a46faa90c38f142554460058214a3db0e748f69032a9df0e741ee54cb8daa1c32a61c6eb0b3d52d61ce9032a95f259c4fe835b143502a697380a91d8a3f8c154841529fd02a61c7833d01a202a41ce94af1da902a619e80a9295f0814a5740a9804e02a42ab8eff1406286c0478acf023152be154828b294b451c42f82c8a93f107c04c84af2b1908be110822f00554666094832723321c422e1d6110b85526e37889c6a8d7009c97840b38822) (ReplayFast.packedGroup 6 0x17aa46bc03529511a9e31786a6914b0e64452486facd22b82222c7030889210e1e88f628f3b1e6465b40858f3a0212410c32710dd0cce19994808fd7012caed41cf856a073a3c7c6e31625142e3dc850a80e71d140394713817657da126d44d049903c642480f082471054091401d80de007237dd469192d17ce29d8944886b067c21a45758e064a4a286d07b20ad13160c5884287030e64b24436b834a57021a6c3a10be50ce61ce82fd811e0f7a039c38f00e50b3e4e689a484f3235c51a407384d2024c1d0839f143a01cc4f6827914260ce450682cf074a281437391772a5d0b3e13c80a9059e282c50987eb128e01cc4f683fd0032009c501940f140a13a408f84c101f614e47ae42cf84f2284c8af8a052a3a024a13cc2790152285c3d08543141509e60548a170f42282c03989ed06420b3c1348a1d09e614342898a07131e54bc0968a170df6284c1348a1d07420e7c39e9177070242f4331867b13b6283c1b7824710420bf447488c3281623bc50686f1140901ce1348a1d01520e841cf92c1142e1b443d08a0b00e609e48bb94ae84f34b0450b86d101521e84505807307fa1bd4607407384d228741ce8279140a01cc501871b140e0d3435a86f3161228344c7812d07ba285c5098269143a172c30389a7064a1c4c8d2891909e62394a43878e869b285c501871b140e1bec50982d70e0a0e841cf924b22ee1c8c4fe82d129de172c2ba86070bda28344d38a0f0a8e0c9458384c480e709e4502809300e634ba13cc39d073e045c271834c80e7285c50982d704d22874382809307420e7c1d28a0d0de617ec9259177134e27f44b2892110a201cc8ef894680e7284c2fd89a728ca285c19285cb0df60e74039836b04de263c10882790d2a508a3f5c339141a024c19d8af1140a0e9450186031375058e01383fd030a294c4fa89ff12f628ec0b1899a8e43257c1ad89bc88ef08ac0af426984d202a423b879b18a517ae1ff83fd06260dd44b8457b873a0e7c47f447784d2286c05487731832591c4ae4269812602a4014801927ee09a42bd915f14764b042f589f90dc2444465e85cb14c20e9423b8a2e8bd702a4134857b22be28ec36d93f7012600a400c9111197a172c3a58a2b08ef11dc2f8823b015229bc37e872513ea29744d88a65059e084c2a385eb2a0e292421887eb11ba1d342bb45eb93ea111c00c8027023e254407d8f348af729bc3ce8a5284d34fdc390833904d229849fb8335012628bc1d2885d148109a619c93f7066a1dcc05483ff07ea1e744a58a4f0af64b04512894f22a609a4a8385eb13ca1a4c5238a5b0cd20eec831494f867227cc2bd8a2522be28dc00c801f004e253c08f80fb2222181404a89ad00e6363a4a5d3f70e4202a43ce93f7066a5504aae894b10ba28d24a5d3f7066a1dcc014801922be4b044f8894b22a609a4a959507298e17ac11989df135628cc51c866904260eec7f6494ba2be0cd44f8894b0052006400f952b298e26ac04a821300e636d2aaeca2322be287aaa0d3f701521e7404983a52c8e288a9fbc773012602a49fb915f14262814a8ec3390af628341d28a02a91f29041d28a60a90f284c33186810cf6276c50782470451519650982430482283c33e89daa2bf0e7400c839f004e2bc4373885d22be0cbc4d7540f8c061c62531ca3114c60e945214339a8ca0ce42fb940ea8cb194c586515f873a0e7c271915ea14f27941d289de933326641d28992983f0e8451385ef13512c261c3954091af0e94527474b94ba0e9451d4457873a0e7c1a6c6f508e903f658489f101ee252a049c45703120d348538c1f1542235c1c7809301520e7450d89ed205e1d2c7a080f701fa251c5788a04a7ef287450d879d1415429e60f88d7069a1c0c22b8189071e024c1fe839d0052006401386e31552492c39b818527ee02b450990a7161a52629fbd3f70336064c71853f79e3a065c7104c1f91ae0d3422b81890032009c0908af102312a861fe839d073e13bc373847291af4b041a6c38f28ca314c60f8093069a115c1c780a905ae1bbc4e7802703120ff40c28745073a28744fe879f205e0e7446b818f1f1e10245509172a1d31bb41ce839f08d9307e1c789ed071e115c0c48357183e27f2629c38f142d0d36377834c961b0e841ce86e50bee167a45bc5fb02bd15ee1ce860307b9116687089c088af0e3c4e0845721d2024c8704457871e024c054839d08ae4fdc50d4457a90e2c3425c90e9071e13942738a0b140a284c1c78a0d042200a400c845708b2285c8bc8c5288b31b7c1c7809301521e7c50e873114ea1da450786ef0b9a27b422c8c0888af0e3c50686df0422024c05485cb08ae285c3cf8a1d08b21cc460487690dde27b222bc5cb141a1b7c10880290032429c2f5823b141e2bbc2a380ef0af622dc22b5487961a43a41c7809301520e841ce948709ca1bac3b48a0b0b3e1cc450e879f142617dc50b5487871e519604980a914360e749fbc74d205d2c361c78093161a1db450d53598776299238dc39f0e35472e37985a6a2bf1b9c2364b0d812602a41ce8b0ca1d30e3c4b34c1994da29c43cd8a6e95db1e7c536492580520064375892495a30ffc1fa8acf86ee523a563c39d206129d61d0915e94ab26d45178a6127ee27e24e5cc1914b926be08c847293470254069495d92ba268c52c879b14ad)))) (q (q (ReplayFast.packedGroup 6 0xffc3e6865900d60db4068808d0fcd0db60a182c10742006400f806b01a20254198838b061e0ddc56882250b92143464b89e6813f050c134808505820ff400c801f07ea1f3c3e98279013e542c1b6809506620e2cae4837706ea147c06389cd019e02ac4c090d513110db690b8111062243ba04fc2c1028609a43e787d304f202141fe83a10052006401384ed013e0db422b808d242e08ec18783751732061439082990d36153496483c886db0ff427682690fa62aa41ce8019003e009c04a8331071617ac970846e84f30e7447a816f81a21a6c035409f828609a43e98799058229cc5308a7714ae260c36985d913ca1c3448c893106da28041ba921703ee2552042c2c10286298c3a5809f04d21e64a478a5f0032007c0b785d90eee1a6c03580d126721f3413c940d123224c4042899906f2485c8ce838a82df297c1608a37013e523c368814314c61c9413487990f0e1d2c1ff83a1072a05bc31b865f0d3617042868a5b0ba6199c332870d1236236c3ab84bf098e21cc1d287f9015651d4699416f94be0b040a18a630e961e1c04f8269291e1b4439287990d3a01ac2e5870d123224c427f86110cfa429c3bc8143013e09a43cc8a5f0582523c368874b14c61e1c34e85cb0e1a01ac0688919126213fc0b7911089ff1c941d085ef14b626ec15e90a682df050c04f82690f32297c160948f0da2172c386892110a22464498807114c61c943c3874b074200641cf801f135a184404a867d0b9205148538315061e0dc4335816f0ef64e14279850109fe12344a6497787fa0fd445fca190a311e1e3a581430582027c3c38268813f0b043a5809f26711e1e34c8d2e844b185451a860a828725dc82b89ef12ee22fc0a189ab06f60e444d58073005200641988329185e185452a4143858222fc4bb83a102860c3c3c385c90c1634ba0a1c2c1214a25dc45f82c1028608943f3c6151a5d0896160827d1a5d050e16088bf12ee27bc148844707fe19641d0801f004e01ac69790a50aae1854305822504f609d404685c90f0a54d40a181c3222246cc1e393750fce3fc28d9d6351fc944461ce947e93e729cc4f989f8a0af22fc3a5c74b058127be4bb88bf058227bc523c2c105230e741488d30943f0e841cf905693df363c3a5497792ee0dcc0418d3106e5177e1d085cb0bbe174c50f89b0934703048d94337811a0cda4bbc8bf12ee268c4f78a1b13de291a42bc39d073e215a523c2df148d287e8b78a6493df1ee40398a6e939f1ee41c74991a42e006400f8990934722fcaad80a90fb20b041bd8019003e485c691893292ef22fc4bb89f4932302ac69189a292ef22fc4bb807313221c14526878106521bcc16083a1073a006400f9175168e08b42cf86fb062a01fc4994991917e284a4bbca6f117f4a3c45f48b7845622da4a4d5850d36508a1d2c96f074a25da22bc11508ad24ce04a90a4923b02ac28e48bf95520b0445f8a1b1b1e0dcc99c48bf85821d1448e8a0d074a281449688bf2a6524763a2892d143654cc88889c0917f1bd41ce839f295e045c23947779a5e0b02388c019003e1a6c2fd806b01a207b409a809486e71bac4e742c194060b049478a2a85830b0485e8a23146228ac3e180a90f3e44645164367815a1472160ca2f00e60b043db8a2a85f314bc84442c1945e01cc3cc90bd144628c439282f91352286451084f90e22289c3bb8a2d2caa1b443868919126226ec1b9951b13ba26441b382c107151c4650c8a2f00e61c443bbc7c914551c465188a23144213e4517872500e61e6451687cf064a19f499989dd12320dc4a2842f9945e28c403990bd1446095c51587c9183e0bce50c8a2d0da201cc3cc8a2109f21ddc499891d117e4ccc38694b90e220be42e789ef1292517c1798115143d1dde39280730f3226ec1b9877713ba2644331907ea17b42f4515437386e6140ca8d51e187420e742cf8613057216f415e51cb80e61e64368952d126542f685e8a2f00e6457e3e68a02a223194c5274ad5873a0e7c3788ad4a17b1f041c78a0294bf28f451683a514bd41ee32885f90b3d415e16b86ef0d993fb639886e325153d8e27c8a489dff0e841ce86510b4d38e600c80271c7138fe183831307152bb65768a5284e70e741cf827288eb1bb423a4d8f8dda273a65ec3cb1bc911d61ce839f09ce11d265bc2bf11dd325e538866914c9314e18b830b1835306652f85d514b5303e1ce869b07b9278e4f187cd13b5279627984fd09f2267c4f28a4a897b12f443945cd936617344d64bbd873a0e7c37a846c949f08c45274b4787fe38fc32c4b138dae27ca584d53314352c1e1ff80190046007c1fa802723f6473c3444ae19302266a527c3a1073a472a526c3a1073e0b5cb2c4a47925a54ca51cc7030e0a1f424ffca6d149225444fa89ff1475252e5368a650b9a29722ffc5ff129528d61d08efe929b2654ab8894c94670c1418a828494330ff41cf83f5090a283e836813f0a3d27fe07d919893e70c8450c94b893cb0e7c09f848c939b0ff401395c9030d1c4619387108dbb1b7436889f6843f0e7410f49bd8b9e2ab451385d914cd26ee3348778935701cc50d426980e609a453b4971a89240324a5c3ff07420e744a586e5045619742cf496593160d644c4494f826a2ef227dc4fb1499252e1d0839d2c7125160188b4691d310048f045eb86f6) (ReplayFast.packedGroup 6 0x56c371807f0f4e1ef455486cd18361cdc0c2817d87fa0fd450c806b0501058e88c808480ff0e3c509815b02c60214371807f005200648e28b0d04760a6468a4163810a056c371807f0e060e841cf81630d9a0e3ca9087370caa2b320b1c3fd074a020cad28ca51989056e042814302fa0b041ff83fd1a5e1a6c32c855b02b613bc22383ad02c6579c7334163810a0ff40ad84ed0f620ffc38182c11a5e1c541d0839f05221b343a1817d0d3619642f283f522964c643e590a50032007c4db80951542054c38b802901920af412a831b06fe0d2c4c0898e82b70b04697808507fe05f434d86590cba429400c801f136e025438a871700fe1c0c1fe839d073e009c236812102b652041868311030213fc8a887b102c505f61608d2f0582021403f817d214a01ac38a87170e060ff41d0839d00320e7c00f83f5004e2aa436682c30e7a0cbc2768a190a32455c910812104f220dca4087d50c0a0252197c7cb143627b41ae8966858701fc04283ff07fa0e7400c8027030a1d0c3d887af0f0613b40f391570242058a140c5192442079c13c417d810a050e13485d7135501fe16090a500fe1474042870305ae0e841cf86e90d9a0cbc1ff814322ea05f41c6822d121a1d6432f417d8032007c04a82810b45050e042870305ae0e841cf86e90d9a0cbc00c801f17764dc404a871d0d4e168a03fc08500fe4b9ca86407f803202b4042801f00fe2eec04a407f803202b4527808515de0b040a9811500fe4ce2042c3a1073a006400f808502fa0b0c37586510b3e17ec0a18a4f09fa0254abf8366828705f40428395058619441d0839d0dd6167c2fd8eff0052006411a806b0d321f043e1814307fa0fd4013851d01564bc415e916b09f20e2445f85dc89f305f41ca82c30f8213e21b6d5c328f10b0e0be8085073a0b0c32988b7010a0b0c0be8653149e0e543cc855b02860b0400c801f004e1ddc34c90a500d6444404a950706da1f4c292851d0156173c2ee853b10ae048430985e3210a19962288a048c273fac91445e3a64e3d6a2eec17d072a02141fe80270e224d440f345cf815601ac52783fd07420e741cf83f5004e148c0c0853f09de1bc423985a701de08444c0899d162626221b6d50707fa0fd43e6836c89f3050c1fe83f5143214640be8395010a0b0469792210e2209e2161c17d072a050c16083fd07ea13e4a8389c10f9a485c28c8379058513eea82853e89f305f404282c10032007c69790a50bf602520bec39502860ffc00c801f09f21ddc2e7861302fa1f4432e84fb012a59122e9c9d913ae27244c38935138d05f62e7877709f20214375817d171a563c1608019003e429404a91df06cd05f63bb85cf0c2651a41ca808502860ffc1d0839d07ea05f43b187590bb2306c526830b0106172434782b901820c343cc839f10ae41b42e987c50a05174e1fe83f50a4609e469e45cf8eee0e5404283a1073a173c27e827d0ba61bac2d385d90716284a2ecc3130612306a2e9c3ff028613e41ca83fd004e1f4432e85d300d60c441bc8375030e143457045d39a461f422e7c777010a163c13d96448b271f442bdc38b0af30c242f5450d87fa0e7c1fa88308a07285c5028a07143a140c4c744f989f2284a281d15b117513f685282c089f302141d084f90dd60e7432b85a70456167c0a183ff07ea01ac27e86fb0d1e2b448f044fd8582006400f830f242e24ca27cc395010a050c3e884f909fa348c115830911c60a6227ec143072a1f4404384f91c7e02141ff83f50df61a3c568838b05fe264427e84fe8a03264c4ab84c7133d13fe1ff83fd07420e7c8a887430d9a46bc2c9829889fb0ff401389a30301021e181808689f70ffc1d083f52676485c3478e7089f3050c1ca87d1010a0b0466884fb09f229b227dc3311a4608ac4b644f98bbe2c1c3e883fd0032007c0138095242e0de41ba93ad030e43047e18d4b216d115e1ce86be879303f45884395872a54821d2c2ff0af10e56042814304d219443b6814304d20e54272838f12ce0fd4042814304d21bac1d0839d0ca2167c1ff8eff12d6178c151806b072a139401385fb23221cdc9eb84e10ab60b0400c801f01a2147404a80ad028a293c09083c9074a4eb48e4948087930f1c94443a580e648543218f5520e613147d5439582860df6054838f126d021616080852149027e5768a70810b1ddc042809f06fa1c1c308827b011a0c1c1ce8019004e43a435f84e725a90df65238085013e1bb40a183a1073e1b341ca837d126e02a43ad90e886fb021404f86ed073e0e74239837d071d0e560428273013d0df600f87771216027c3e1822515a20e2a1bbc3a10b9617742e789bd155a45bc2ec89b286db14644a782c3a44209e613c8a5909f6268213cc279132e13e44ca427989fa140c5224233823211ba04fc14304d2021416083fd073e0fd41b687d1072a0e9413c809f0eee1a6c34c827b04fa01ac83f92d305860c441be8e61106254cc9108a771496140c4cf409f828609a41b687d1072a0e941d085ef04ae027c160823306ee14345358a1d0cd2276a1bbc2790a4a1a6c13d806b141a44442ab857106ed0e961608019003e24ca1cac14304d20db43e8809f0a4a02141608029003215ec5068d2f214a1a6c34c806b011a44442ab823b0c2215c433e837793c60ac49148ffa86db027c0a182690582)) (q (ReplayFast.packedGroup 6 0x1a6c4bf92c90476473c084900083df0ff41ce802900320e7c1fa81c1037602ac0bb82350a3e252424682cf03dd0d9e13483fd09d21e6400c839f07ea009c08f811b065257241c5851f06220dd424695bb0156174a1a5c09f02860d2c194826907fa13a41cf801f07ea009c1c5831106f20dd4b05851f030e031c24681bb04f309e44c0850121590d2e04f826902861f3c1ce92710ded0956182925482fb147471481c10ca6257a0a1c09f04d20e740a1871507b9050e04f83350af5044e1d0839d298502a60488284813f01fc0be82550226027c05489371426180c0a189c0813f044c04f8a12865f30642ed85d114cd027e03f8c0f0226027ca91851c8227044c03f8091066259141c785d90715044e1c78e3f0226176417e8c1a8227027c1c78e3f04aa05f41d0839d0a3a01ac0558113065e1bac2d3958f233e0ca40d795c9143e0ff41fa8a190a321d6c4c085c3132d0cbe1fe802900320fd411c8a190613146441b81ef84f23ffa0f2cda91bfe4f6c6c1411384220b0ca9482ce813f09540be836706e6284c04f8e3f00fe044cb228091011e006428e80ad00d60c241d0839d03ca0c3c1ba8ad106961724af58299124a492c3ad897b0a9a07bc8749163065d07961b3897b04aa05f41b38a13071638e4182811300d6528c1fe839f07ea009c0c281e50a3e123413c819d031e3c9a184c36714260c2417e4373813e1efc1b38a12813f0d9c12a817d0152027c88c8a1286cf044c03f83670c061eec351436784aa05f41be811304aa05f403f839d06ce59140358373143e1cdc3ad83dd03df023c1fe8027030a00641fa85cb21d2286408d8519172207bc4c08993132e26744d0898b125e26521b9c25500fe0e7400c839f004e023c08c837321ce1d84239437384aa05f43e18a0b07fa0fd450c85190b850d9e1fe825507ea488c18983190e12044c0be8d5500d607b413c411380fe0e84014801906ce2aa41ca86550ca202b411c8373071a1d8c34d8697183617041838b190226549c9649000871b0dcc12a817d06f90dce03f83670caa180c3c789c086cf0d9ca90870307fa1d8c3df8c1b2b4a020c1f3896686cf09540be8a13013e02a42ec82fd1c7e306a17ec2ff07150956013825505fa01fc37782730672006408d82f1060e287c39b83730eb60b5c60d8301060a05f41c6425586e60bf41b382d709ca438c05583a5060e0ba412a43a585fa4d141b380ab09ca0dcc3e0832b05ae4dc44e583a5183614721d2c44527aa351469091d518f10dce17e807f06ce09cc19c8019004e0dcc5c8811b233654821b9c2fd00fe0d9c0be83ff07ea0c0c18083291426050c32a85ed00d6483c34f436780fe0bf41b38373004e0ce400c82730236467c5094373804e0ce400c827302361bbc0148373072a08e417a43958c0e593a1b9c3a1073a41ea1b3d5250f821f1450942fd85fa13942a287c5004e01fc19c801921d2047c87189c085fb0fec4b382fd0e6e0fec4f6835713f90bf603f839d0032009c1b383730232550c1ca80fd05f90e560138019023225bc4b1893d010603ec6594373811e59921b3c07f073a0f7c1fd8a1306ce19544e04367804e006403f808f02320fec1b389670a4a1d9c07e907486cf01fc1ff801907ea009c3e083672896492c376876102420a7c047832f12f50d9e1b98367062a0c5c187924b18361d840be8027071b01ac0f2850d0a7d0d9e03f839d07be0e842e4831f071a009c00c807f011e0464375924b08ae0c4c38480910f320c7c1fd817d1382195c731806b06ce140a1c6c7c100fe0e261ce83dd07be0244306437386960d521b3c7610a764e74925434b87fa51aa18fc7030dc6492a160c7ad138105f60be82c113a10b0e1d0839d27190b060be87a92a6d05f60be81630e0a1cc450f807f0052006416086070bf25262160c2c102fa529a160c2c10f4e1eb40b185cb0e0a1cc450f807f07420e7400c802705861bb4375876102420f7c038808f012218348758a05065e4b244ad896312c20c7c49e432f81fa06947b442c38f5605f43828731143e01fc1fe839d00320e7c013876f09d60ce44d742c182fa01fc160809105850bf60418cb285871cc43b48925053105f603f839d02fa02441ef417d82fa2aa46c742c180fe0a7e1ce83de82fb01fc1ce82fd0e0a1cc450f8019004e047c0be83730cae020c65989c7137203ec49f417d82fa1c143988a1f059e1954140d5b314b905f638281630e62287c240828102fa492a140c08319b105f601387050e62287c00c811f02c612043af8765071e3ff43328f3482c753bc03f41438caa1a8a03fc08500fe050c0b180850dc605f403f8019003e284c8e2809509f905f603f8073010a0cec578871d010a0b0437186e5291d056e0ad83c707aa375a0adccbd20a101fe04287771552056c1cf87032a06147414f807f0f5e274203fc0850eee0b048528019003e2aa40ad839f0e06540c14080952a0e0e8438a86cd00fe0ffc1fe874302fa1f1c4e8417d87fa0fd428c817d244205dc13c429f858202143bb90a50032007c554815b073e1c0ca818281012a0e8438a86cd0e2e01fc1fe80270f4e1ef439b817d030e06bca404281810a18144e8415b80fe02ac0ad829684ab306c14f415b80fe02ac042870315520e841cf87770e2a1b3428e858f0d4d01fe042870305820ff41d0839f004e) (q (ReplayFast.packedGroup 6 0x26ac0f7869b0d3203dc1ca891d010a0f14035809f07fa13a41198109003200a411c8085078a008c04f8a0513ae13040be423387fa0fd48598f0120b64214a8093fc83df046c07b809f004626ac042869b00d61a641ca83c5021200a400c85250a760a7c48e8239046605f60be908b1f6642320bec51d00d610b40be81af114e2014454888d01ce07bc89d8f0712523f120f7cfe51d8e24ac802417d88a205f4a038f34823703dc04f80231356021434d806b0d320f141fe8019004e13bcb22808f023607bc2928233053e11447b78e9f1eb62e7c7a6429f80462812119d0b31e02416c429908483df0ff404f84ef010a0f141fa81431e02416c8429421114e567207bc0850672027c01189ab0d360e54084839d005200641cf802701ee11b45de846f0476116497040f7873a021419c8447013e008c4d5869b00d61a641ca83c502120e7c0f787d30a4a14ec2428889141a08cc07b847301de0a7c1ce808507be01c4846809f004626ac3cc82bd055627ac4f489e112821b648cc429f878a027c01189ab0d3601ac22386991112109cacb88a9114e001489488052206446c78440f78032111c0358085078a042401486f508d208ec07b833d053e109cacb88a9007e44a46088f38853f3fe47f189391d8908ce93a8571211507be1ce809f004626ac34d839502120ff40148019073e1ed427681ef08e61bd411d845883df06d428e410982c604242fb85f9010904260b1839d073e04243788473046603bc0f7809f14de008c4d58799073a02143ec8a6d06721c6c1ef86d112a2292403891988467058c04f802313561f440f7c5fd00fd042604f8023135628e40b1807f0bfa1f643e88109149a1c8c3c181ef03e629b40b1807f0c02008c4d386d1149e18dc04f81630b96008c4d587990e1e246c46d8757042712e429f41f3813e008c50d41ef80462702084c3a1013e008c4d5816300fe17f43e8839f01ee45dc36787d906721c6c3cc839d02120f7a07bc023013e2c22039d515114d008e1ce81ef00e607cc3e4808524e207cc0f780730f9202141ce802307b9021e36891988047008c0f7807303e61f240428339010e027c10983fd09da0e7400c802701ee08ca109c1f303de01cc3e480850d3601ac0438023072a1edc1fe802900320fd4a85891d04762864167830883e7027c043807f00460ff41ce8019004e03dc10984ed08de0464047916712f6294c0f9899a84270ffc04f802304261bc432c8269a94e2742109c09f0046021c07b81ef00e601fc10987cf06f61c141e2844707fa0e841ce839f22ee11b4239932d09da06d40c482fd0c12492c3c18e771c6e072c4358964842707bc03980870046027c1ff83fd073a0e7c38186e70f6615e4236847309da06c417e8ddd249507be04f81ef14e629bc01183350f9221720f7c09f0046111c385808503de0e5419c89b512aa09a442b8a610646176c48c89211236239446f917d29de17b453482430a8e16e44828413177a027c4da8a610bb61b4c192870b010a0f14014801913f208ec10982e70aee00fc6e8828f1fe509a604f808700461c2c04281ef072a26d41fe84ed2a1627e413494b9181225742e585d514ea29a2134c09f00460ff404384ed2a1627e4385808503de0e544da8325073a248442883dd07be17b42fc807114d22984109941083e30e7c28b848481ef0ff4a8584ed1779021eb238023161e29b404f8023161e021419c839d07ba172c04382690f320f7c0488071078a14940f786d10e1a246449189310fd207c417b829f12f6254407b89f485ef027c01186f50af2489214fc09f07fe0e740148019073e009c08c84731e9a3d6c3788c0d0cb208ec4548f6d243a3cd20f8c2690f320ffc1ce950b09c62b54237853f0cb203bc27981f105ee0c9c190951b152107c60f88b13294e0b3a0f8c9fb1286546c17d8150810f1ee403985450a862554271851312f607c44cf40238046273c04341f792de03f449e80fb12c5042603889fe810f008c1bd92170696027c14f83fd09d2008c1bd8109244a438c04f83fd09d20d9c0438a5712aa07dc4c1436787923da21a5c09f00460dec496922523d90a7e947802284f3092434641ef813e29ba0a1c0871482260c2618a56810f57e44ba896e8047027c1ce826900461f2c042808707b9042600c8027244a047a043c09f04d2008c084851d010e1f340a180ab12f5050e04f8143004505f6ae88f6c828709a43e689d0810f0ff404f818909de008c29f8087244a0c441bc850c810f027c13480230f9602140849645012201ac1fe818909de009c19c801902360f1401480fd028608ec2f380871d423d745528f72828706240848019130a1472084c023013e09a43e5808506720f143e6852507fe0ff400c80270cb219742c7855b0b16179c2bc9225023e04240b784ef12f603f40a180878046027c13487cd07fe0fd434480871c520324ab78f6f192e27ac26389de82df163c98e4143804e006408f809f07fa062407e84ef1eba3cdc02095528213008c04f82690f960a7c042402380fe0ce404f826902861f3c1ce802302de0f82011c09f07fa13a40a18367069615e413487cf072a2aa41ff83f5004e464c71f838b24960c14181874303de008c0648109030222fc7d6410987fa13a41cf83f52456147c2468278804700a400c8023003e009c28e8e2902fa) (ReplayFast.packedGroup 6 0x252c19783950b9902a6011809307fe0e7432f865b186e1a5c34d8c1b1a1233fa043ccff29c101fe00f8023181e024a014c5cb0046024c1ff91ab0cba00a41608b068053008c0498c530b96007c6848c1b05fe02a200fc0290046024c03f813700520e8404385ef04ae007c2e589bd02c619440894163805201fc011809322be01fc0438257005228bc0b18a31183e0bcc511416380fe00a401180930f6e280a05ac02301261bcc11687e2810f007c043817d003e172c014802301261e644d48a2d2caa0c942ed8a27144a19f453a94e913ba28c4331869706e2044c51791cb16f9021e014802301261f24501807f82fa007e0fd801f01a6007c0b1807f0a5e00a4011809322be288a03fc01f00520ff404380b5217a288c0f8853500fe13b405589c4816b008c049839d11ea1a6480b83cf1b99021e20680290046024c0438429115e47c40f88a2f016a04dc51641f18052008c04987c3140502d6014802301261e64368870d123224c41648a03055e4a3ca8d8a30810f058c00fc023073a007c8158029003e008c0498087043e1a64444839d016a403480b852f085622a445387fb225220148958ed301922c7c72340b5810e07eca6e88a7100a1d1c1ce94dd11521fec92080b5027f032497b40b580463d92043c01f03f6008c1ce8087205a0e7c2428a21004600a4049915f03e5007e0118029012608cc34c8019003e02d44bb85250f9a14ec501813f03e2025413d8023073a403c80d90291fba104c2158b9f11524bdc3fd80c929ee392a0f8c02312ee14941ce8145275a070c0ff86a5201e406c4568413085502d6014802301261edc50183f507fa00a401180930f6a1edc0f8851b03862aa4382878324961ea43d7839d0d3640bc34c8019003e04fc30c900f2036104c05a8095042640a487a8b9f1f26077497b42138052008c049869907fa0e8427486f108d21844b169480816b0e74011900f01261ed4382869b205e1a64554827d04ea4cc410980b483e30e7c0f8949d264a251a119c023067d02d61ce897725ee04fc3b980b4844b1024a10946e8427008c1ce93a683f7008c1ce901a83e7008c1ce802901261a6c8178699081610a451188a909ea403c1c09030826f1f245014087873a008c815407f8046024c1ce90370d3240ea014c029004607ec0f9839d201e28ac00c801f02c602541a6807e8053008c049808703f61ef43d881f3073a403c6788cf3145600a41ff83fd07ea0cec0b182131c9603240be901b043e4bdc38a8225249614ec29181370e8640a41bf8b9f063647ec09f4213834205142929081014507ee1ce802320360e740118087042605140f9900f0a4a28ac01480930f320f342048a3b14da292436a94cb0862246448d82bf116a115422d84b929e2067c29f88b109e6200ca5d81fa844b0e74011900f00c6051429283fd205614fc8a28690842707cc0438a2b0052008c0498799147629b452489510bbe1b54a658431064e04a448d91a5116a13cc109845483e70e74011900f010e14945158019073e007ca4e8163203602542048257245e10aa0f7d1f10595021e04383f514560a44011809307fa0e7480d81ef063e1e9c3ad8a190a3240a4815852714a507be1ce80232036021c515817d0052024c3cc839f14da28ec52986d52996246c45a81ef1492527450c81f112a21eb499241ef804610c429a8454810f00a4043417d80460e74a1e8970810f0ff42748023073a28ec529808714dd04fe0118ac68237008c1ff83a1073a408481e90370b3e16949fc865d052a555ca314087898240a203fd359149100a6011839d14560a446798029073e0e740be847301de046c03f80230126006400f924b0eb604fc0f78ad512f629bc5248087012a23fc1ae89f4810f29bc038802301261e642ff808d14da021c4a841ef8046024c03f817d24961d6c014839f073a11cc08d83fd0032007c2768111012a17fc3ec85eb1a4500a6515807f02fa008c1ce8cf119e6492c09f811b01261d6c807901b079a087c00f839f08e6242c0f78029003229241dd8a65069a025447f823b05023f7209fc02301260e7c1fa848520da04fc3c1925283df008c04982250f02164a0bec11b00fe008c1ce86f10dea1b9c2348a2b06ee087c30a827b1e7e3f7417289f482c7008c1ce95548237008c1ce9555145501fe01183ff073a0e7c874885708da11bc5de86590dce01fc817811b13a2058c10880ef0d9e008c1ce817d0eaa40a20bec02301261e644f9416387fe196400c80270506182c125833721c24b8208dc39d0052006411d94370c2a4004a0a95b3144901fe1ce839f08da1b9c42b802300fe50dc30a902c80ff0e741cf846d07fe43a442b865908de0064013808d04d24b82011c07f0046284a084c06b1e0d03de2048c0d013f4edc1e14085a0f23c5486b937d214501fe0b180850c0601fa042c39d010a0f7404f802313561e641fe839f0d3601ac07b810902361ed4242851d0a7e13bc05584fb0ba5046e04f802313561a6408480f70d36008c04f89ab0fa61dcc1fe84e9111201ac04283c503e6046c0be8429209a423492d8ef4816b018c05a417d813e0ff4274817d0eaa3c020bec8af120e008c04f89ab0fa61e5c3b9817d0836418a0bec8a7100a0ff401393750386061c4c0411ba1623c1c83090c5211642e403195dc8213021408d8023013e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x229a18fc8a9114e44a440291250012446a18dc69716fd048e315869702450c265dc80ab16150bf6005828a85f7490c8f242f7957224aa179c3c5088e2d92177c26305950b9e00c913702fa129c254934b27150b563a08354801b00341f942d3879a2152167c07d108e48d2161d4f92b225682160c2ab26850afe34d92a0855f006484e842101320ed41d985890b662c84876417d803218ac89b86950842025c5e3817d080616ec32c92a12a9e452a14fc3ab099e156c94a42918c4a125c1a0836111490a061f28cd484e74c2c291426fa46e0f94ac042698ab6408a12dc52723ad094e44394192c6d093e20483cf0732244c61a9577051e49dc45488a71156151c2b7890526de225c8e888e711d610cca0b88d7024a230c094963284974cc498b4233806a0f3c03888a9114e223444b83ab2abe0f7c7dc422d894a4f9a10fd3e508ce06d49cc8dec8433244c61a88a9114e473489488970c3e45cc886936f051a505c39486d90a8e4e8a109c29727d907fe8558467036a37b49bf8d0683f755dc14786df256907de30f936f22e64434146849509261d442a391ea83e7096c27b41f188120f3cace9577051e30d445388ab0dbe151c121889723a215dc95a95af11ae23740948cb682fb006431584210132461c959416f8c8259b410c4163a45e322a0a1c2951df64f441f24137841a08f209ac2d305aa1f6a08fd0031c8a4b64802411b8de20d3a08cc1b527ca025c2558112820b0b9408295c682270064071804b265606045ce81ed1f5a04d409e92e105de046207dce7b2a9a385a05ac019036212ac07192f1173a4924025932909da4e4c2888fad2c0607b2054d259019d027e00c824f04a600aa049c019121e304c3c9407f879e4472014c409013e2452011c515121d007e5e08bbf0ba22d6a00cc019003e008c049839d02c6180c50987cb0f66294c4bb8a1914e23d8c815401980460e7480d8019003e0f14011839d07be00a4064900f1dae1024a48872e8053008c1ce900f0032007c1e28409005252441e140298812007c1e28023073a0004ada8e4a8033044c03f8019003e008c049879907fe0e841ce802901f6274c4eb80a90cba02d436885f90de626941f085a504860c9438780710422465207dc02900fe008c049839d01f61a5c34d8653208a408400f83c500460ffc1ce93fd023622a480087fb22524d5c58f8e4e8237007c1e28b3281fb2ce445440fb80fe00645a38329142501fe00c82d70b56008c049839d022600a460d830719fe549c34d858f01520cac3064019822603ec07e80190046024c03f81f11836009e71f89108033007c00c802704e605ba07ec0fd0312007c1e2802301260e7409b80ab022600a408d869b20424054a898e4e823703f409b8113005203ec00f83c50046024c1ff839d0032009c32c814319fa33fc0be808f023e1bc456a924b0f9e24b43c08783208a40f46a58f99265a046a0bec39d07c6007a0b7c339023d050e1ff816f0cb104de07d8113003e008c04983ff073a006401380a90cba17e41ca83e12b1e023c3f186f1023d03ee07e8189003e008c049839d022600a409b8aa9072a1a6c0be83e119fe3d14055808f183626e4054958f127e1f8c07d949a826f044c01480fd003e0f14011809307fe0e741cf8137195a3d146578f3b183615fc32c80ab0b1e38847fb81430a4a55e479e414387fe19642c583fd073a0e7c61190e2826f044c01480fd026e0ffc1fe839d073e050c32c865d03e6438cacd84e883e72b5400f83390046024c3cc81f713f227dc4a189f10dba07cc41041f78046024c3cc81f7147a290436b935f1236236c871802301261e6425c913f0eae1c8c3928a0522ba290a0fbc01f0672008c04987990dc203ec4aa895326be07ce48d88b511b6438c25c87570d5a11520a1c0fd08ea044c01180930ec6007c0e080ab1372271c07d94ad127d044e011839d026e40ba07ec14301f900a608985ab003e00a41ca86532b7900a608985cb003e00a48d5809117cd050e00f8019004e0ce408c40fd826e16ac0118093073a058c07e8f470d363cf40f98023073a3cec20483ff01261a6c6568caf183619642c78f2f003e0f141fe84ef1e82050c2928427114e20140fb8d8903f63fdc8ec8e2083f7008c1ce8f3b01924a3474c41f7803e0f14011839d1e7610241fe8cad012632bc60d84ef1e82050c29284271156474488e40fd873a04dc01180fd205d07ce00f839d073e11cc378838881fb008c049839d073e1a6c0f980fd08e60ffc37686f10cb103f607e81f683e752b400f4163873a0f7400f4137803e0e7409b927102c505f600f83c500460e7481090151e8a52dc7274163826e18dc4e88a4f02c60b0c53789f506ba43844bd41638c6e04dc53689d1149e058c8d589b1048627d401180930f324d7c4908851123224c447283210ab60844137807102fa1d1432188fd080e284c2d5802301261e643d682c914e2325c4dd86ab0b6d05f64fa8a6f06ba2afc4bd4163803e0e743008476826f04dc0b182ab003e0f14011839d2686406a0b1c1630046024c34c8ac682c7007c1ca81130c6e16ac0b1869d0cc605f209bc5ab026d07c6011839d19e105f650b802301261e64506900b134d058e01180930f6e007c31b83c507fe0e741fa90150d3a40843498409054648b421441378712007a089c5ab003e) (ReplayFast.packedGroup 6 0x37d422a81d1171e229c44b955f1152099437f9129239a10241cc8cdd03ed099602f83cf171e22ac8e892eb114e0e6419383991d8e3cd47c2954b267a3ffa0e8c455200504160ce810480c30f3c0319373006610241cc88a71156201444b813523a2441c03081d12abe505ca2386ff048e099443d88ed118a11fc357843724be16da249d09108d9122649582b1274911de23b8ffc890b4ecc0dd4477aa8e37ba236d4ab289e46c222cc2ab26cd115e314887683eb4e540fa897888734c24a5d43ff8312111c1e2846c84bf22ac8e8805f006a4b1445488a7111a225c1d58fb9078508ce20e837708e908a601a805f078e102445488a71156223444b91d1299a0eaca0b947725d615cc98940fd845203f4119825f08360ffa076c39f091e02649728ca7072a522c07691348837392c9728e7884bf020c12f841b205a355c02180970a6a069421c83c50192484c78280b3216d10e60d2853501923c1405993db216e0e547e1441ba5ca14d40648ed7034a02cc81583951f2632fc0e3880b0d4a539a12fc0970a6a102412f900107ca4abc23b84852b024f0c22388a917460694265425f8d2a18ac204825f009e163450a83b921421d1422383c5034a4ed212fcdc308aa3f72119c0fd045239d412c90af0c561a5422c8a150b1a1d1485083c51ffa10246a88d4f1bde00cc03f8261040a1fbc3fa87ed26d2211c43f91f1112e085493182c5282e0b9417082a7054a10e43ee40fd845208cc29a825f0836115c972900101fa3a3a22bc2290466097c29a8e5301fa390220dc23307ff391422a8d6884bf097c1ff92e5200214d407e90c0880b032476043ff8a6a3f7407e903084bf115c12f83c5079e4ba46e1425f88124f0c12f88a922521154a7c8df684bf10249e188ab23a222a45d185351b6a40147ee805f25d62e7c027858d1e6a3b1c1dc84472bd206947c292812a963ffa119c23304b340a497290ae84673ff485986c91bdd08a612c823304be50744588803115e47c4454888d10fe14d433183c71cf2391434a804107560ea41148e170ab639140d294e703862d2c1518297058a525c330425fa83a22a44468663078e097c800804107560ea41148405053f0324782425f8d2a097c064941d115222345d188a70a6a02243158663078e0a7c02083ab0752156c22386590452106a14fcec700c64dcc417841d1ffd097ea0e88a9111a2e8c31583c707fe123c29a825f034a0a7a1ffc39f01a1097e01a80411b6908ce12c8e75215e1a5431583c71ffa08cc0648f0100c64dcc8568123216a15141c795f284670e8c1ef84891bde447c13082330fea30348f8961107fe0b1212cc25f2002124c73c900108aa50744588803115e47c40448f6b0986069412c4493878e2ccc868425f84be01c424980890a6a507445788b123e2200c2618e451cfa31c4636918c8987130c064941d115222341e3804107560ea489494f904523c22261d41d115e47c4af790048927123445488af225247c424994f92165124eaf7900884bf0e8c1ef8493283a14d41e384c10d3608cc12f8db4846722ac8e883c70746017c01a92c5046513062a2838f17bd124e7fe848d115222ac89491d1223e53e4700448d878e4ff485944898a8a0e3c90f83c717bd02fe81b8f451dba02fc7cc4485891e12449d484551c0512063a78e0c88ef40dc22a8dc888eb1074a258473a25e08fa237c1a5110a0372236c7452769116e0a5914088b33714aa38fde88af14d480084551c1603f607e94d884b33144626853501de096222acb8f088b4efc03f442587560ea436f84490a91106e3a2809708260d9c1968ea3034a0372209c1a5099e123c24b823f083a037475c4405a002198c1e384050a6a507445488ab174622348e883ab0752447c2ad82291b0206941cf848f099e1d143a794531c1910166fe8f5f24ed0cb63f58489065a549a114d41d114e225c40283c700c64dcc5c191070e5e08a4a44425fa83a22c440188af23e222a4894808929f214d462f8c5b034a096616582c929ce080412f825910e2049c411815088070f4c94f43ff854630aa1f1c03b07a656d213ed17b076616442c0845f0b662c841f14275883e020c12b827d04ea0b1c99882a301510ff638387030c210fee1bb84b687eb0d34454422f973622a200cc019045d0fce00c949e87df006432543e38032437a1e4c019170d0eee00c84d6875b00649284141803205020efc01903bd0e9600c955087430064aca439f803244da1cec01927bd0e5600c92f4871b00645e3438980324c8a1c0c0192b7d0df600c92cc86f70064901437780321cca1bac01927fd0dce00c9328843b006410e437180324c321b3c01922410d3e00c8676847f0064202402b803200aa08ac3db009209ec04a8595076e045411f434da39a108404c936f221a45cc247855b0e8a0ee45908f58869743f4403433f808210241cc94f90fee216442d848f22c222bc1d4898d08490ce6155862525490cde48a88af11aa22a444683c70e9e14cc0b187a50bb617541d580010051084e00c8695226e100c109432f803253b4061924886570aa40b94327a86a4ff217bc40f05ed0c960d980eb27e10bf6232859129550ab61589404842f018c2048d2a82e70d0424e81d525c6201c415912905fa05ca007c00f07de58a410b4229a9760ab44608228864711442654321a552)) (q (ReplayFast.packedGroup 6 0x586c0ce8f9302323cfa304d0011fba400c2efc0830b164b9406845798a0a17e4041860b0c2615e478290bf1aae032417345798c26020c2ef85790b164b946be45df879e177c85c860900fd177e03880830bbd184e041902f1dae162c81645f98a0a184c2fc89d500c610248008fdd015e0344a1886678ab62aca2fcc613012e0dd430b85f90a2f145c94646138a0a184c33380832a8e178c3358d7d193e3c141ed8cd48cd7013c20483990192310466a8669878a0fd42144667a002020c33384f91b6a03241ed8c8719a9199e04180711fba013c32e80d08ccb185c0da84671bda48fcadc465d88120e6467083f51225184e04b838d0a0a020c2fc861320863c546af8cd50c2b03241f246138106184c30a464f9dbe192e0648dca8c2b025c1c684a508120e646ac8f6d205e00f41028cd505fa0f141ed93791bea117c02f8a930fde1fb4008889701aa5944a0b4613883a025c1c68f57205d17ee05789811f824dd44038341031e20ac894816a8a0b209c28245f9812e0e3480145058a0a04ac31b806b1d8d17be20e84a52446025c1ba8633036a20a49f445058c26185425c86630c9614141e385fb0bf217bc19781188bdf0a7c2f745058a0a14bc85b464b80820f1c041864b0c9e06cc2558f032a7222a444683a9088e4fac27785430ec63c1a327c041078e020c32581e71e0614bcab9855b1e0e18ac34a92a10a860e3c4c08b4e8c97162c03546498c564a8230ac097071a0422309c0830c174004801858b1d8d0d2e0c7834a8c134744b1d46058a5e10ac301c81b2c3517fe76d80c91b8d17f620483991d963ab4a9c849d28e117ee0358f148bf3010404b838d0bee03247888ea52a720b940ce88a9105621fc446935506ca0ea475d8745088e57b22fbcd951b02380c1cf9539095622a46d3882b26a917be6d385cf1c0507c601a81f124ed17b604196450bbf03442c5c62b0d2a05f4210944a867f03f419f85df0912162a2cfc0c91d3d162e2c585df0b3e178ca7c885b228e22bc47993fd26820f149c345e3aa8e370c0648ed68b3f177c2c5859f175a3f7479a95491bd9177e2ef89d52009177e80295470bb237da2c5c3c70b1651641e3863700d655b4763458b8256401219fc0fd067e162c862880d200507d61e3806303ea4bac59687ed261e53322c5c0fd067e162c244903108ee4b9486045b7836a119c683458b81fa0cfc17b80fd200a01041e3806326e6162c3b190bb227e4c6422381b307523f1c988888a8b170734251c5392191091e9e38cbe839b0f1c031937300824f1460680f7039a22a4453888d100a225c1d483ab220e52242b1824711de23042db433f84520cfc25185799e0e15c60648df489471b24862433f8452400a161c409058508a62c5954704520cfc2bc80830bbe1d8c6f98dc30d3609fc50a433f8ae21d8c251833e8bb3032478445cf8a5e0d122bcc5790bb2178c2e745eb812e129429d913f088a107c911845f12fa4e2a2e7cdf30b9e370a2f1c763067f0f1c19f8df68bb315c403f87ef225253e481890c10b9f1634896457180fe47442e74229845217642b885df8192177676b92e51e0915c6114857084ff19349c5827f295517662b884a381923c2464e8c990aee058425145d78e8a498a2e9c043019253f42e985d725ca578475d45d7a74e577c75745d39dc24b9478b45cf915656722bcc043019253f42bbceb52bc23c222b8cdf7040a4982114c071079e017c11485cf0aee0f942eb90a10c9a01fc3f791290af2169c2b84579a9f23c5a2bbc05f079e15dc2b8c6c90af215c22bbc071010615dc2c694ab04fe169c068427f8b1a192413f45cf845201c42e785d307ca017c1e786a115d6175c0279561230a0ecc273838f1a86430a2ebd0470a7215c22e9d3e500be0f3c2bb804f0b1a0bf4a55956129fa0bd493784e7071e310ca3e45cf80e2017c1e780830b9e0f942528071012e15dc350804f271655841d984e709c6117cabe922312f9173e02f83cf00e2020c2bb80d1088b169c20f84a50889170635e85c08b9b00fc79a45c1878e4ff22c5c58b0b3d169e04b84a5083e08fa2d2c0c91d8d168e0da84a5012e107c064823f1866193c484459f9d8e164e0648db48b170f3c802857f8d7a4ff213fd3cd060e0c5c13f93d48af7013c2c6926f2ac111162c6956129564f342719222845312e422284090a5e08a4ad04445888a30322bcc5390a5e436a282c03300be0f3c204914101ee30340a588a9114e22ac114888d112e4744ab994cd282e01e42b985048aef15c429c86c9209515c6a7591ba89f310146d741d180be0f3c2048035181a03dc8a088a9114e052c4468897299a0eac1e086df26290186030891281fb03f413284f881fb03f40e88e7489f303f473d81d183a2099427c45498a6a553228fc0c91d5d146e1cc84090a6a52c421541d189f2140c0e8451785522ac4403450d85721a2a281c409064253c2280c803040113fe031853520920f1c04493c526e64f6c7be81c321b24f847ea41d183a213f60648f0689f73b3c0358fe089f313e485889d51ff90d2e65f81c70695041601e810489f3135c0e844f581923c2a26bc0c91e01131e0648ed88987032476441d183a211de05780d0886f1d540279581076a111c2ad8deb09a5074623b826503a10c9e3aa924e84cb102466741f78dfe1c041df41d188ee) (q (ReplayFast.packedGroup 6 0x14d42f194d88cef3934335c6bd28391216030827d004e4932121c06b1ca104ae030827d1cea009e2428265004d01ce0648e06804f121429a8073004e04ac121860b21ae1826a6c84910bc7249c4544243a4ae37d42ca9483088e3ac41e2925725ce06245b28df08257009c039812b0c164372095d2571bed009e0398485004e1af45c7402780be2e3c45591d1152601c401393bb21b9009e1e7853f218a1654a41844701064b9c013818916ca3dda039c485048619ac0958609019250740398e028257090c095816780d640ba095c53525ce163c2f180c90112507445488af114e2e8c8f88167025606bca8a8d928cd708441cc8b8f114e19dc335933d03e240f233bc39900d64cf481f466b879e10245c7805f1156474454988a9174614d4108839925ce163c0c485f90cd603743a293570c2e58fa335c1f11f2e06bc7a14243848619dc33580c91c1519ae29a840907324b9c2c785e301920224a0e8d99115206bc2fc8daa84872e3c45388972abe084433b866b208a07ee01a83cf081249dc12181fa8cd7017c5c788ab23a22a4c2c7866b1edd19de03590488cd72e3c454853508120e6497385f9035e3f1a31dc1f120811216242863b0cee03246fe463ba1661af44894485890a084431d90cf219614bc0648dfd079e017c0e8842d206e22ac2cd902323a22a4c7b8463ba16618ec3358677a4ae37ba335c4090192371432ec6bd2b4118ee041863b0a7e42c4013961100be0f3c21688ab23a22a4c7b44027a5ce0a542ca94831d62513c2318117046e181c32d866125ae18bc01393768c77084431d83cf0d7a10b231dc52f03e240d2280c06b207109f613e82650a01045603381148c2701ac729427d80c209f473a407780fa44a422c800500ed1406030827d081239d4309863b0a023a347478efb078a1af49e1450180aa14d432e8e931ada0f6c033827b012a0454a6c81451c5a22c40cf85008cbb4b94069463b80c209f4926461380c209f473a85350c26394c30ac6bd29b1184e030827d1cea5874a0e44858c6e01ac814427d84fa12142dac265215d0c9e3aa863b064d1216242859524ae520c22384090b6a333c6f745b58b6a14d45c788a91746134a2dad0b312262eb44548f69225216d2242c63700d6099481444398d364b0213ec27d0872121430490bf0c17185477d460981923722242c05f00e212148578b8f115222ac89491d115264eec86e8f792a963bbc7e8448580be107c04c9045206e2e3c45488ab124e474424b8a931f32077c7a24439887214e429a8525010640a42ca94832162354c85a829525ce540c231843b090910e621c841f08120e642f1859501923ac4a418def1bee37d41e28447052a4b9c9e18189115222bc9da89030c4a0aac2fc89070e8a123c6d18671298a07743b9869b1a4d178e20480c91b9a1af4215443980be0f3c20f8099081210e42ca9483088e178c85893c3115222ac5d191d12bd22a4c7e281df1ed9178e1e78409052a4b9c0c485e327864ed44538745112e4d5ca6294170c5e1a6c23c854511d1178e02f83cf216610b445488ab225247445498f690b6b552c7778fbe8873017c1e784f30812178c6808d05209240e49e188a9114e22ac4588c351746225c8e888030b6a505c5498f472a963f2c7cd81fd0df257a40e281c90871178e2c7805f079e107c04c8409073210b445488af115644a48f891d11526178c2fc8f9303be57bc7a445f997464b9c0c493ab092e185c267874526ad178e81d8f412a963bbc7ca427d84fa032427982110bf214d42f145f983e237f22f1c0c909e6084460681f1115222bc7058dfd23e202246ca954b0c4a04aa13ec0c904fa14d46f784f3042207c213ec0c9083e13cc04c8211181a22a44578ba323e207c4035858f02ce04ac0ef8213011257bc7004213abde36620b3d2e703120fc430b93570e8a133c3128e00825744a4204839901fa4eac7778e0081fb57bc6d54061867e39e407e833f0586084c09580831c8a09f47258e1700c601849b28e7680c3018c6398409073201846b4804907b61df4a1883b31c4e164422f816706e238da13ec083013210846398e4b2a8e35a402483db04f90ef614d8bc2842704ac0418e45042639e473d84091c2e178c7258e7708364f4c0e983cf00660ef40a58e268bc7385c1ca8e4b083638dc9e983cf25fe389a109ce791cf607362108212825707340958e44839b39e41e381cd0a7214bc73b85e31c2e39ec0918e7e8bc702641c68e7a839b020c7228663039a385c210806b042718ac34a944b0425164e04c838d00d50b0e19f82c30b2639f47228e790c32392caa38d692862156c560863c8b270f1c2c994591cf9164e1e386371cfa01acab68e108af30f3c20dc41b1ad10b0e19f82c31c89141674792e51ca50b0e1618e7b1cfa106c3648d6885870b0c73e433f81fa0cfc2fc857907ea275403193651ffd0fd628285f90af2164c2f1840907ea03247818f050a5e2a8ca1843f5809e10241cc80832a8e37c46be8c410a5e0fd421545938af214147ee8ec70b26020c027865c8af317e428285790c12184c30541ff812e07fa309c613217242fc3a38807101201f442391d100fe37d41ed877d286256047b6855b088e0412309c0af0bbe42dc297874710161a94059961b033a3f0c08c8f6a8c1702bc815852f03a61d1c40586a503fa) (ReplayFast.packedGroup 6 0x57bc7a48bad1b990196068806507be163c14a912d009a53f431b81f1084a04b48a385a710be18b41658257064110961c983c7181a4ff425143939f263bbc818406587be163c14a912d009a22bc8f880650596169c12b862d064308dc8d192c11c3d07c62978c0d085a0f3c6ce8d4b1b9904b609684092b4257847cb4065915e47c48fa8064825b084431d807280cb22c440188af23e2163c14a912d25ce0e3c0c4804d27ca18dc1088239046e468c1068aef0b921834032852f03fa072c14a93e5046e2bbc02694fd025a57bca9d864719f63f5a096d2e7052a4d5c03bc4e51755019645591d1115e47c4032805f03e22a4c7a14065abde381a013c061004e01dc10c8065165239e2032c219025a018401380771cf22dbc032941d1c9501961328064851b01ac72540658486518c032824f878e392a121c2431c3901960328e17114e225c454821108120a34000824f0b560efc3808e4b111a0e6473b8c6d285218a4212424f884209ec34a862b049d0a3613d84210d2a18ac20483c30b56093e306914b234e2c6c32c40659c2e019472580891c4d01964588803114e225c4549129105601c429a8211049e0024000800700ca0a34a7391f9038638c466095e32b150a3607788b1100622a4446887f105614d41d4844f034a47e41008e372302420cac5424f84f6107434a862b08120f0c2d5860d22963fb432c421980c2009c03b80d282ab038c0e18e3303fa06240aa412d80c2009c03b8e74810b10249e188a7112e22a4446882b174614d41cc81912506125c9d595e90a36133c30d861d0c720eac000800307860f04a6986ff038a444a03bc0850812333c03b4123825a444a042c07708120214031812304320f1433390a0843301dc552808482472a941e39028810b01dc0428123078a0f3c75884f51bf9048e85792570432048c78042199bde2eb47b441238b2a160c041861f1aa652ac231944f0842025c204839908da20f41f9823f2c22123c9234085810a0f1c1e78ed9017f03246e2408580ee135c04240b1ab3a229c44b88a92252473420483990c3e4dbc8b9910d2b5a127c25086d90ac2049447388bd051a0f0c1df806508fd021633184090732021467c8cf504323712042c63700d6328c6508d7f006a093a03bc40900ee048c190808507fe42fa042c32100ee048c29a80af0162410c1e38089010a4f149ed8f7903864f847e840b1864201dc0918535015e1024973818903f60f1c05880bf072a02cc81e40b1a5ce06bc0588f98864301dc190925708ed0c8643a8077024607ec1e3902e83f7102419093c2824702bc24690cf0c560a549738123206e166c77d929123a6197c0688697012208dc08b83932311048e03183c726e6432c1ca81231f92434c0e385392789021e2578633047d01de204808300ee021c0fd84811e2a0ffe31592e70b363bec94883ff26ad07ee043808300ee14d404b86630422120478a8edd0c564b9c044941d03f6062475288a9116206bc5d1887f10063aec20983410df258340e28753099746041af448190ea3c1a0fdd41d115647444538897115222341e3805f006a5334aaf83ab00f2113c6104087810601dc29a8409010e07ec85f839f25ce3bec948848f03120f1459241fb884221d492b8df50b2a102475883c5278622a45d188ab23a2160c43a805f152652ac22385352bd2025c0d284cb16ca123c11f86331eda025c2368d5d03be3332043c08300ee134c06483e111ea10249e188a9174614d40b3862b073e0a54973848f0312133c3a2935728ce062429a8409278622a45d1839f091e133c45388970cc60844041838f09022f7caaf854103f60fcc256808689a721d40b3407780ee3c3443a8f0a80ef032403b848d0286433a246c8752161045640b92fc80ef14040648211073e21d414a8dfd1ab640dc0e885390a5e434c67290ca804f01840138077022a385c73a8b9f1cf9045608a85b4864f0c9c56d84d2822b09f424681150a6a13fc5e594d889ff123408a90310642507208ac48d022a42ca246c2651e0101de0138061081201dc24684ff1d1a3a047478e1b1df60f145e593c289ff39ec97280ca891b018401380771cea385c5cf80630812394c597941c80ef01dc246827d09fe14d49738efb252206241e2844723de203c282892b1e0914169468f16891b01dc857827da4ae034203bc07704fa123427fd0dd173e3c52246d2e7091a19ac5cf8edc891b411478b83c701124f6c7bd81af1fa509f613e848d0cd640ba0f2c5351b06372c9e283c70112070c0f293e11b2d123627f8f1884fb013414a80d10b1e09ec0ae8239041a172413e84858a6a185213ec2950b1e08dc973853508120e6413e8ee1274e441c40388050bf2229c7ce93c3035e0f14577861084fb4b9c29a840907320224a0e88a9114e17e4402928d02573aa40d78ebe80ef01dc780811585ee40a203bcf0f20764a3440288a70919009e0308409073209f4013812b0a6a1214282924d0bc6536445488a7267a015431b8e851ad616541ed8067022a09ec1db92111c56111c0a280768bc718dc29a8e8f1d1235bc2ca849107b604541db8e2f088e067c59545058c6e14d420483990c2601ac726849128e25362242c12b0a6a018413e80270bc60e8c24285050c123a1474392e51ad5141674985051add178e095806104fa009c73e86770922)))) (q (q (ReplayFast.packedGroup 6 0x168c19380db036a4b9c05a808327ca0274030821700e24b2c14191bd25de210c2da938b0b6e07fc13f865307ee512c67445b587c216d47bf421781b606d4973809d00c2168c1938083042e03242f08daf186607fa2f0c083036a4b9c14180b527ca102413189010bc24e2c2db81ff04fe194c1fb944b18c117861f08d9d0b6b063c55d421781b606d497385a30106085c1668ec1190e07fa10bc0db036a4b9c04e80610b46020c204821712023b5c9f28ded0b6e07fc329864d07ee512c655421781b606d4973809d00c2098c10b45a381b606d4973809d00c2324406d81b525ce027403080db036a4b9c05a808327ca1024acf96271152229c4159129100a16d406485a31b36121c6dc45b5836a4b9c05a8097251a3ab424385679d963bbc1c68ed0864f036c0da92e7013a172c19f4235812e18ac210839f2896123c04384ad235e4a1c32c40db813a036c0afc3cd004d036e2b380c9091a036c811855b02be0e8c1938235155e42c2193c5670192057c1d1848d1ebe0c9a2bdc0970af60b2a2bfd3030fca17822bdc55b10c647c48e888a3115e1784216852f0af6017c56f8ce32012329c803457b989238046538dfa8acf057c1668f0081b7057c1d182cd01b63b6405f89150a3722bc8f887a289ff098c193c2cb23e222bc48a425d8a6a0c9a0afc48d02be036c16683a309fe146c06482352046156c55780ef122a22c44018535034a0804a738127115e47c4165944304da097413582a718aa315c884451b922a22a48e68ba3046a14d41938f0689ff13fc28d80c90812333c76f451b89fe10240688ccf02cd13fe48a88a910fe10241cc92e7052a06240d7853509fe03247578485092e0d047708b7f07da1a5c77144ff852a0f84250c53517722e94b238bb682bf123406d82cd074612840af84ff01920e8c204848d01b60b34250815f278622bc8f888a901060bbc8e6804b08120e647678c8705a6187c8868ed12c7e4eac2ad8ecb1d5a0ee4a27846306e113fe811855b122a22bc8f888a9239a0bbc886900282bf057c48a88a9239a032422acedf1d9a44320afc3e10506057c29a84551b5e09b461a8b7b16ea16ac35187c716f1115613184550245128624680db059a0e8c27f84a10a0a1692250c097204612840d78409278622c440188af23e222a429a8083073214143d18d751866366cb0d93ab1b72185c285c41f1995141620484f5278512860689023009602b43298409278622bc8f882830a0a1e8c811804b015a195c329864d094257bc1d781a51b7a256457f8421073e142ca22450584c6069456244ff881214d49e188af23e2134c202c40509eb22bc8f882ee89a70a0c1f082ef1b5e09b45b58b7b2c8e2dd211ad2e7052a166c77d929120460244a9f412387c2372c0af8b7681b7123409180db00d612fc786960f1e15036e09180db009602742048027097e134c9738295019206240d78eb72b3e22a4457887f23e257bc1a092631e1e0b2c209835f0e8a095c22382df28ce08d41c78017011e2e92269c4c3013a589c01344bf813a05b69fd802682470e8c2048399278622a4446816d03f6048c08444138812567c45488af114e0a3c44691f1112e00041d392c305950e8e04e80268247102406d93c3115220ac04e8027111a07ec1d180c925ce06240d784d3114e2e8c44b88af23e214d4077839909ea104c0958497275617e4af484cf0e4e156c1d5800100062cec01483c129a632a4091441388124f0c454882b25ce062426988b11006229c44b888d174614d404b83990c56104c3a293570ab608040fe83ab074e049c00084bf00520f0492386ff0b5a1c9c88944f5a5ce06240648295278622bc8f888a9111a20ac5d1853501de03743a284f5025617e4990855b00060eaa095d2e72bde04aa27ac4f328ce0e3c2a08baa89a74a0c64043a388124f0c454888d254e07ec2d2416d8ace0e9c8e6816c81b7036cb2241e58812027401384cb27860f5c03583a31b06079403193731c09132e648806b1afe2a946ff44a3912a4e420b6c61f2ad24dba06dc48d01b603f604e802707460f8464884092b3e589c4578db723e24b9c14a81892bde0c245d28e010d2e0e3a06dc09d004e10249e188a9111a4a9c4588803114e225c45791f110fe20ac5d183d70a6a12341d183e1094206240d784a301b603f420493c3114e225c454888d10562e8c1eb85350732125c94195e9275617e426787270ab60eac0008003167603dc1e0932102da317c091c5ad0245036e44692a710562e8c1cc8c31185a366c6de84970df257a49d580db2c364b7c31186212225128e0d7818901de128c14a80d1073e123c267874528ce1302251cd9b092e1be4af480db089e0d0426544a18a6a06945828b0b2c8e2bd224fc349223d123604e85cb004d1206a27847f883a021c119876b0b764db2222d1cd2476486c73544258b2a160c2364087883a021a1fcc4af047d0a460cc8290857710942ca8afd078a37b46d28bad0afe3dba08ac05f0062052c08a8a9284fb42742ca804d1bda020c437829504fa0c641838313062e53f42bd844505e20aec0f483f92812031a212c06507270e4c06842c185823aa21c9c12d00d610240b3842b122614942978dc71b9a187c15595ef2bbe217c6ce88a12be2339a096c8af23e201ac190832f02590c864549129072507c61c78be0825b) (ReplayFast.packedGroup 6 0x102419f856f0b63032474b96271d31168e0968cbe8b3f36748ee8d9a8af7102481791dd192236ea2b8cd752c4e35da2b7cd8923ba361a084c1091e8d15b60358f46810b000c7df809d004e021400184c709ad147e16582e506824cbc43044c7997e20144538914810b02740138085098e04a62e581288a17108441e823e898f021400184c7013a009c2e580db01a2142c3058b491bfd142e2e5860b1ee5131e04e80270b96000c7af8083010a036c0dd9561053215ec9c5407f8062081403f40858006021406d809d1e823e540138b491b8a24544538805197e131a22dc0db1ed9010e06d8f3e8007000c1d1804308b602145a4850b122a229c402851f251a15860648eb48a3f245445491cd0b9636a4b1e910c8a173e6c6ce8aa50a3d116e1d18915115e47c4454882b000610241cc93ab21ca101614482c88643142c6ce404380864b9c06d81ba835700c429a845a80870e8c001808503560c84202851100863e2c55280c91d5914467cd8f7f086315a45574405880a125c20483990986400a202c915115220ac872839908124eac45791f104c61442190cb49122a22a48e68321080a36a46cd8569221910165a484090732125c2b684c31b7506ae1d18003010a10c420285611f0a010e02189151152211c03e8263035515862b093db0b49158648a88a9032a03640218560880b10c448a88a7100a1014285c0c9251a3aba202c431122a4f6c20244319692245445488470b960c842858d9b007a098cb1e93b8835700f40d582e52a2210c2285c08316922454454882b1746025c20483992756185c2b68c330a6a4f6caf493551aea111c6dc850b295515b648a88a9032a03640278561908e01f413184308a230a24163443185ca48d2190c5cb05062d246ce8daf032a172c1f0826303cb2aec0558b5880ff098403f82e5221d05c601e93c880070e8c0018321010a036c9fd81e5122a22a45d180db08120e6424b93ab0c2e11a42b0936f029f032475340038746172c190808501b610240018f1d1b0a226c79683ff1e5604a6b1e8aae80070e8c48a88a917460c8404280db08120e6424b93ab0c2e14442b085352bd2064426786db122a22ac8e888a7112e22a4415840907324dbc3138d9719722bec1368c35282e000c03d85b1086205c4094814f068d158697392910b360624223928726ad144648a88a91056036c6c48afb000647e2261d47108510c8604e81fb004e0c8406d859e88d3032474c432188124f0c45791f101b614143d18d86848f098c6c341e581923a52042c085048e027401380db0812079401f92cf097e11a406483211e1911a604e8027010a132c2e580fc83cb036c2048f251922567c6c888a70192201465f8ea0810b02240f2808508a9079606d8247011207ec0f280c91d4e0c860dd92e683cb027401380db048e022420493c307ae229c44b88a910562e8c29a83991b0a07946128c27092e06449d595e90bf2133c22784490ab61c9cabb8627113a000400188c30782534c99094ba848f11a404e80270b96036c2048321007e091c234809d004e1024abb8c910ada130c6db424788d2027401384092c4e3e1c123959e88d3027401380db08124f0c04488a907ae22349538f1b1b0e4f6c230c0c91d2d115631b80db00d62a9474a410982123a9a0c9c19301b208141a087e1105a3bc21a5cf1b23ba3ca2190cf3723ba3dc210bc03f05ee018c2048399251a201c4048805111a004444c88a728aa0eac10282070e5e567c5e440f7a51a0814ab340db813a036c07b83c5078e0f34855833f042e0c84197932d14f63b5a190c0db01ee0f141e383cf079a027419f82172156594c7c980c906963b5a10bc1b525ce42ac817412d900e20ac894821e81ef036c09680f700e20cbc06840f781b604b492481c3081210a4453880526ea22a489492f308c211a4996833d2cbe349407b82170192323c08c837118223b8210bc0db01ee04b46928dc2825b036c04e832100e2244c45791f10a22590c06d821706421154489807101a2020c45491cd01ee025c20483990c3e4dbc247872b08d211840968421047e33cc41e45118f46018222ac32100e203dc10b80db01a21154b2181b51f36063c1a085cf207e169c1ef8c4315d11156190807101ee085c06d809d00c2172c9b5902e87ef185c1ba432181ee036c204832707ee10a422a8321019207cc76b43219152473445380db08120e6430f910d26de45cc2ad848f1bda1cac6ce95ab06421d342ff85f31b9d115620483f7085222bc8f888a9239a036c10b80f7064e025c04e80610b96144406484551bda19942ad934105de3b441ba85fc8a23027403085cb081210a445491cd01ee187c88690f70ab64e2c6d743f781b6085c07b832707ee144406481f31dbd14462b880d087ef03dc10b80db013a018432790ab09fa172c1f24327a51a0aa49d2421f838e0d040c7816a83e742ac047821e8213324401a8b2d251a53341d58809100a1b7c8e88899114e07cca2340f7842e036c03581b5012e03dc255811901c649240ef92f10a2213b207bc0db042e06d42048399064e042430f959d1152229c8e6912926de225c99f910d22e6123c39485610ade1d1439584ed088e1494147800500021164a0d80f707820b4437f9618864f036c041821700c60bdc9b9928d154a20144538c0d0a4a17ec2f790c4842f)) (q (ReplayFast.packedGroup 6 0x3fe43f9129239a027403080b1809e02c2042c40900ca10a445791f1115221fc89491cd01fe04240328085175a036c0e44109809a02c6165818f0245021607f840900ca10a4453880501620214b178321081210a445791f1115221fc89491cd029d0216058840900ca10a445388051152473431b808501b604240e480db081232fc04b860508d218dc03594d522863a8c1fb8ea8816303fc20480650852229c40288af23e222a443f9129239a07140588115819201945528eb4816310240328429114e201465f88a90162062c8e6912910fe22bc8f880ff038a2234165825701923b5c026803f022a0eaa058c06501b602c40e4c4551e3902c60328409085222a48e6912910fe22bc8f888a7100a03fc0e280c900ca102421488a7100a32fc06d82c101b6102421488a7100a32fc63e8c7f1d32198c05841c58c6e036c084814f1b3a01ac16482a91ae5053e0c5804d026b0b2c091c257221a04561a0855b28360d4c1af41099b0a362465f806b1ae103fe06d809d067e03fcaa38bad19223cba07fc09d067e1024032863700e603fcb178511081258bc21488a9108e131c27c803d0ad22cf207fc09d067e172c2048429114e201406d814f197e16c2039c5cb050659146d782630245019604280db00e601c403280ff03e204242e5826d2716156c2bf8b4903e23cac7be81f11976020c14085cf1ee90426042805f00e2116c0a58a93033a1fcc35282010a5e42fc0278083012e0aec2ca90b91ab2334c1dc40ff80e6027419f80db16924f0479a406580e6036c10b8065192203fc5a48f4681ff01c42e583e104da3244042808301b64b9c14a80d101fe2d244218f4881ff31142f0839f00ee16642c384a70952388c18b964a80cb021410b821100e612e406d8065021203fc7958f9b1d7a0bdc0fa81d0821301cc10b806502cd03fe108805f073203fc06c803102960454549891f0fde1fb48e88edf0022225c455912308a6081c27b40ff8422036c0844065810a01c406d840925ce0624137806501fe3f4c32e8f9881ff017c204839904fa0364018814b022a2a4c3f787ed0fe601f40088897026a1a9407f94172abe1be40fc82e30e0209140e481c5260e54c213ed5e11ef509be068829525ce020c2c5839f188a17841f084a7095213641c794e117be14e46b0421780e6017c03880db013a102419f85cb192209b42bd83e105062dec10b814f15264d248e88f9d11561a5c9028f9e842f01c404e833f0b960f8413680710b960a0c0c781e480ef0e3c5b54073810a01cc03b821703e23f1210bc07700e63f1404e833f01b6085c2b08085012e018c89393731f820e347e342178b964e2c6c28d9b0ab6098c10d9545059501de039840904de085c03b8f9b2b3e01ac45392a91d7901de04280db081209f4064807727f60ce475f4077852a4b9c04280db012e0e343158c45071e4fec74a8eaf1d7200fc29795730ab601dc32f427d852a4b9c6ce8d8501a2567c01f88af2aee47c42ad95ef0bc236aa10bc08504de01cc06d809704fa3cac7cd806b1d7a4df417b8fcf1faa0dd430b928d0552085c403800b0fbd09f6042804d052a09f4064827f057a3aec75f827b0b1e08e41019260857b021413f8295057a018c17b8c6f1f3214e42c7912d1f3d0af614a8fd30b1e44b415e838f14f909fe04b838d10ea3aec9be8fcc84fb369c43a82ba84df01cc04e8409067e167c1378f9b23ba3e2a137c09d067e021404b840904de032475791dd1d5909be2048063224e4dcc137838d1f3a47747c6426f9f2e47747c4414f86963c72039c08500e6053c0f8826f098e13f4042808300e6053c0f8826f08b651b42e5840918b2381414083391c1d09be6fa9257217d07c602792e72522166c14a886f09c6139c93787030e0a38fc330862b0fa609f4350414f80e6021404e833f0b96131c0f8814f28da3c1c0648e052716169c2a7826e829f036c0a78d9683e3027419f808501b613ec2b6809d067e51b406480830aee172c9c585970812168c2d3827f0c8a0f942f581f08b4736e44808e068aef025c173838d189515b604e833f01b6021427d946d012e15b41c685768adb16d476544fb9d3e020c06484091b0e30a448082e71b3101ce04284090b4615b427d85b70ba6059ca3685cb052a03241f080731b8e0d042d38c43174101ce14a92e728da172cacf803f115255dc14791290ab6111c2f08073227e0e3c3508be080e73bbc03945e18c5657ec1cf45d39e0e021404b829528da174c76d95df071a4e9a2e9c409007e55dc2ad85770c56311432f838f296516de04285a30ada13ec2db85d300d6192a2e9c08301b603242e982bb2bc2382a2e9c0970b160e342fb45b7810a168c2b684fb1e0e021414a80d10b6e174c43a8edc8b6f0214ace88a910564d542bb8097071a21d478845679d9e589c76f44fb813a0cfc27d856700d6193a2b3c09d067e159c06485b6867316bc19c45b78b6a36ba2b3c09d067e025c204959f17a622a4415912926aa03246dc8eef071a36f227dc4090ace13ecb13864e8acf025c2b38ec10b6b098c28f4567ab3e2f4c45491290b9e159a2b6c5a3010a036c2b785b50b96025c2db856d052a03241f083411742460c5d245b79d4e173caef8ea305560e3475445b581b616d406d80c91b1236542f682ba8b6b3a9c75288752bc23aa22b7c0db013a) (q (ReplayFast.packedGroup 6 0x27402b82c30b960a0c03986a10ec613b42778525088e10b445791f109a61024b1385cd051d01ce2e583e1000601940d980db16162dec0ce810880af010c014809d0586172c039828307c247fa021c029000601940d995610086032402b92e70162172c9c5869d0ab608ac55783e523fa37d2058c00300ca06cc02b92e70086032401480db08120aec9c5855b016243747048f792bde017c3f892ea816308bc21440578006010c03280c90366558401480db013a0b0c2e5938b0252165c17a80be8087000c03281b32ac200a404484ab01b6010c9738d0701a2119497282f504523a7c0958409033a0ce47898ed101fa048a021c02901121024068804324ae015c78a83391e31015e0148089081210a445791f100ae0b4c2ec4057abde3c5a021c09d058603ac48a40298006010c03280c9036600a49738057011210240588f07019210a445491cd1dae50ec223861f23e5010e0018065036600a4973805701a201ac021806501a2000c0d9802925ce01ac02b8bad1b8501fe45491cd22e500a602b80890006019401480c907ea01fc1ca80d782563b6cb138eca80ff172c7668aaf0acd00a602b80890006019425580db081200a41cf83f500e624549e08bad026900a602b8089005215c46488ed680af022400180650366036c03f80c9025e4b9c92b80d7193e015c78140d79e0a3a7c783852f085a22ac06b852f085a22bc8f884090732326464e84c3155e0b2c1648499093615942ae826b1a2504be001807f00ca032404483f502520e54781812b8a5e10b4075c8af23e20bbc763407f81b602240018065036603ac97384ab073e3a7c6be807f1d8d03ae00180650366597c25580db012e10240689601084208fc094909d025604bc075413181fe0f92097c23f0c6214942758d59212d04ae84e84ab012e108411f86310c66185c0d9804f2cbe10a445491cd23e618f484b855b0e0e0c1c189870521424e2c17883731bbe0094aea823b0182181c34540eb884210b445788b123e2200c16482a321e2070c0ed81fd06e606740758cbb107904a6001806503660a64ab0412385ca2b9207ec6a10caa4c62044d3fb011102fe2e5938b07ca194c32b830917aa0d7460a4089800601940d9808925ce00a202bd09d2cbe12ac04b805681130aa4a21405786e2334c1924029813a0182001c02900060c9c26b40298746172c091800301b6022401480fd1b8a015c7a0402981120e8c09180290006132c81c40898746172c09180290006022406d93bb1ee637fc02bc05f25d609b48de40298c6e000c06d809d081200a403580272c5e2a9475040298006036c04e8027154a00a47a08ed9169202fa014c129154a0274013800301b6032448a88a7112e22bc8f888a910fe473420483991d42328c650819d05960b242619173155e0a9c152834304d61b642ae85d100520efc09788b2800702740af826502ce022406d809d08120e64001816100ae03240138535278610d445488af114e47c4402928d1d4e0a54973818902560e54751833709220c6c7554057800609940b38057013a009c9fd80c908124f0c4588803115e47c44548ba30a6a036c1cc8edf1d323234644819f090a3b841ca820105923b6c0a3814d01ba4a04b1f81310db61d242258c4682cf015c044809d04ca08640688167052a172c1f083cd0941015e04e81c500ae009c1e684090a6a109c45791f10112072427e83ff019257bc78441c9879a07ea0d5c3cd217d015e0e28089091a0e8c1e6800302c2072423b80d10c1606ac0cf83cd08124f0c4588803114e225c45791f111522e8c29a8c5518ae07f4af781c304020b2ca218e0f028e053412082a306de43c4409887b00ae20d41e183c103ae16b406e847b0e921d4c35841c9879a10249e188af23e2036c0e48d9707fe084a0e4c3cd0812146c9e141c5813a009c48a88a91746473412e4129813a04a410c414f8922149c93994de81130224091c09d02bd0456031855b08122aca044c3a30246022425f81c50192053c03284bf0112048c1d181c50b960a0c7af84310a02172c1f0962716f63714977914923a2045445583950d2e3c7c216414f897e022409183a3038a0324027808902460e8c2e580db1ebe07246c8803d029d072604481230746172c7af91bd25dd071606d8ea1007a589c1318ed9009e053e17282cb033a21844239511059d048e7fe8089824612fc1d1850501b6102404493c3115222340648ec1253a3a5a044c0db08124f0c09a81ab011236ba09acd8707ae3cba091c1230a0a0e8a091c4bf0746048c2d2840901b64f0c4578907026a053cb158dbc829f226c0d58f38826b102406d8065278622a45d18083009e04d46dd8d751b0e30cc1ca839f033e36e425984b525024d2c90c41358812036c9e188af23e206ac08482ca82470e8c2048535299e0e8c25f85a50251045681d8c911c0103fe84e85830b2a425c1dc40b181b63a7a042c47904590196042806501622eb407f8123022a04a2091c09d00c2368c92b8fc281ff01940588085081210a445791f1115221fc89491cd01fe102421488a9239a44a443f88af23e2229c4028cbf024604a416582630b49048e04e806101ff062c02781348163036c79180850812019421488a7100a22bc8f888a910fe44a48e68cbf01fe048c05880db08c204a2091c40909ea10a2084c26d048d) (ReplayFast.packedGroup 6 0xc04181350a5e04f4301842d181a15e209ec39f095638f463292ba826b31dc95d8e8481df00a401381510006059c09e81351c2e10241e68429115220ac2438027073e123c1cc8409079a10a445388730c4e22a40b584a7095200a4297889703ee227c45791f101de12e4041800318c63194a708ded02c238c41eb8d6300ce0d541c782c908260a8c14490f117b6070c36f8dad0a0d04f6315809b095606c492480e3047e0e7c5ce81ed027a568c00c838925e2562209ac4b90106386463b8099073e12a425384ab29c238ec0b081350a720d541c78341031e2b9c26c8bd882cf12941cf8e1682a30f342048429115220ac001802702620e640a880bf073e12ac24380031c6d054645791f1115220ac4538e191c560e7c24784ab10e638ec0c584051de104c6252839f019d009e0b680031c2e000c73a802700e2049e00180d2823f18ac34b8688804f047c01383cd08124f0c457890700060496b158e7c823f047c2048027079a000c9e188a9239a2e8c29a877f1cf5047e2108027079a10249e188a917460264014862b0372000c7258027079a047c29f85cb07ba14d460086970981047e00180d3023e009c1e68409278622a4446816900520144453889703ee22c440188af23e222ac29a8003073204943138150824b04c40779129174631b40e28e37032257a42248167024a209409341c580ce02640ee80e32b163304015833d0546080c145411f8c56108401383cd08124f0c4548ba3013200a408f81b9a58e4a442478447034a558a08fc027079a000c08f84351c4d054610485ad0abe0e6a093c1fd0402049c0a8416b8936115a0b4c56b089e0e9a0b3c26b0595058634b864882bf427402a83b90ab24f2a0a6c5270991051e8e8814882470f3473c409f813239dc639841f094a33da02bc123013e01c41ef83cf0006102445789071c96097c34d8056824700a42c783cf00064a440a380292522163c0418003085a31cc29693cd0245051e0418409115e241c63993cd057e015a00ac015291904fe31783f8813f000cace8e4a80af39fc3ba86252c0d00b604f91ce8053015c0168028826b3a2c1c68e828263125422b405789fe015a097c41d0a461004349412b910e08b40e18479222e4dd2016c02d00ae555c48a402d8256015c7fe8915114e20149468057122a22a489487fb0256337c670840907323b1c04c8b1f014240148f3925d014600b42108f351fba06248558ded069a4ae4801412b80ae10241e68b5282530e1c5e2411f8006392a06bc0031cf501863b9939680af018492e805680e750a4ac9405781ae01cc02b94f71002216ca7c4057823e015c818411f81ae01cca7b880110b653e406b807300ae430459a8df725ca431459a94f7100237dc1ed8111a2f6156cb0240eba7ea190a039c0731fb902263fd9129163d01ce80080d700ae0224204900325ca01cc6da4089a002000c31b808901d636d43be83db22f63cd42ad819b023d035e0018e4b0052015c00180db01ae0442091c2bf1cfd035e00180d71cf250c42ad8ac12681045637a84708223551c20d8e7a81b7000c73e40b180920f6c084405780c2102402b80b101b600e4a7b88010ff21fec42d90ff1152044489994dd205614e48198887038607747c9818d068205aa088c05700c202c407ec4092ab240a206dc06100ae3f74058c40901fa02c406d8b9529ee200401c81111aae04541cf84a9094e4d2c8bd83c52b69045604c95b522660f146818c8305f242da088cb9500924b941ed94310212156cb028d5881b72cd401c84210132000c2048df3188230fc06d8df5226614940888df1094a0dd47ac861724190446b1094f68213108404c83b3076a11942c09096816303f4a7b87fb1152200429087f9166a00e4001840901620424aac90ae82134b940849559216104261ed92e500ce0124a7b880123e200e489995590a4a170c29c8d5304ea42d404a86990f0a339c14d950915ae58140dc855b02220eda058c409073202646f98def187e55946fc8699016237d43158a150e8a1d7c23f81ad02d237c207ec4210132400407580fd00922e541ed9431076616442c08ce1212d03f60448db481d71024aac8ffc80af015c76b806100ae03ac76394f7100214842ee8f051e0e587ca1840eb9d8e2cd46be40b1816244ca06dc0830399035e00195471ad102fe0018e168163187c25e917281131024039c3cf005d015e02b808900ae000c73c405780ae01cc02b80031c96000c9728e7b022a50c2044c089200101ce03980891fb901ce97280732006022695594f680e710242264065852e4f4202bc003015e0332014ce45000700a402b8065027e00a40328003078e12248184065800600a41e6809d00ca018492b90c109120a7a032c3c5079a02749578eb10585000e02b80c901b6000c01483c5079a015c041809d00c2019419392f680cb025cac092571aae3dac66980c9033a42dc78282f90165015e01483cf2ca60f341e2809d255e3ac40304043884204c415740298112000c03281b30052010c02b8071019201cc97382290ade172c05887632632035a058c6a1071e067457f40738006019402b80c9008600a404480db081201cc160842911524734784861923e6111ca1d8ed680e73c64155944280af010c014800300ca06cc02b92e70725015e0218029000601940d984ab01b6))))) (q (q (q (ReplayFast.packedGroup 6 0x500c2cc944501f60ddc3b587ab0b862eda085c697071e2e9200ec20d00a2026400e94a104760e94085810d0945038644084212896014404c801d027a08841748019074a042c07280e1021a128c36693350b7e45c209ec23b0262155464d4131847615545c4402997662e948c583772312024411b4027825e000c014802702a2032400181312002379c7b082610066017c10282e5029628fa098c39f01920a0c001862b02da04c409e94aa826305ac210862b2896000c027839f0b2e195ca2282f5125a02ac0bd83e7026105ee0b2934c82db4b2c1318db2824f52ac32c86ed024d05ae210862b28960e7cab0865b03764d34185966b02cf459405e868c82a30e7c064862b0d2e0544329938a82a3013c93d956105ea0e3c0dd84b502f61daca3e4027852a009c0a1405780060e648008de71ec23edc130803d00be08140a580d929ca4ef2014c39f0c56000c0b3805701920f8447a828302d200a40a8816b259622048718abb07ce12d46ef8b6706ae2dac9128b608053424c81080291bcd05ae0a892cb02d9015e1cf862b0842026414a80c90cb6500c053859906ee015c3b5416780061a5c0b580c907c223d40b3816d850601da0a8c1511b8105ae34b8295071e03241f088f5174905a61418b5902cf4b2c6e08de702a32f4c6d9401b803605fa09ec4bb0cb104c65648ab706b22ad2097c0031ccd04ae029862b24f6108404c859b23a6197c34b812786ee1daa088c2ff06160a1493540a9884202643408093070e02a207dc39f07e6507a065c03527020eaa05fc30f22ca469a02bc62b25ce1a5ca3387592896196ca7084b3037500a69ad8f60804f009c0648e6e804f0154948862b24f6032a002c0c91c49000e09380bf00062ca40144003804e068402b80bf0222000c0148027000a4974204931b01460f1440087fb0a4222a498f94dd206640ac09580050812009c05187fb115210ac29288010a42497407d917320621d142f984f0825709ec31b8047221a0a742ad8013046e025417591de82231024013955924ba40a205fc0bf022104961c4812082230444013925d00ae102498d83c5079a42bc855902c82231024aac802680af015c05fc1a1004d015e02b80050812009c98d83c5014604444004057817e015c013819b1e7d03f699a8713169502fe013929b0812009c09283c701fa00a405f8ed7078a03ec023827b00ce025405187fb11524c7c215852f010640c4679902b2066073c44386990666094a07ec125078e03f401340bf817e0496a898026824703841d04005804e0684002802701f70aac077c88f014502fe1e383cd2059001600280ef004e00a42048b29035602fa077c029004e102477d83c5017d036e948846b00ce108404c862b0b36011c1bb876b27c61a5c440820d2942474c10e810d0475032e238843d073d001602b902f00ae036c065808301de018c0578027081203ec9d3929b29c6201c3fd91290142479c0028f4905160cf499681971f3903ee014858f04f61a5431581610cb20b341e28b8d2582282462e40ef8052009c20480bf206209ec2c783c507fa4aec97b40db81de51fc06d40ef8196015c07785cb0a06096206dc05701b503be014802701b6172c12c83c504f6011c0d1853525ee019ca7d80950ffe051482a40db804e102481495572785032e02b902d079a009c20480bf83424c6a04fc1ad253502160d4929a80af4974013c003004e02bc065800301b600a45948123017e5164013c0030052036c01380571652590c6b48bad1c4d015e0018e7900ae0b4c05f405781b6000c70b80031cf602fc013802900063bec04283e5013e39dc02b8d68810b4b9404f80291df60f140428003081203bc297842d115e241c0928e7881df4b9477d83c506723a1204fc0292522009c041800309e6027a06dc0031c96170405fc0db010b00a4001808501f602fc03180ef1cf22bf41e2813c81df02fc013802901f6427402a8083094a03bc2c1859515fa0ee41e2845f083a018c2048429280a229c1518805112e4dd4a44872f038611e42d592270f1604ba077c003024602140018c79017e009c01480fb213a020c204812b1d224c7c4538805112e32fca448e3d08f204c205fc02701f600a402a8083000603bc05f8099084231cc07f40ef800600a4041802701de021407d815108120e6470d808318f2015433482ae82a3015463d8e1d1d1a026421080fe81f7000c12780fb00060544031813c81f7000c12780ef083a054401384a5044a1494057800301f505460018e1701de000c146413da6e639da098c4a501360dc466994c0810b04c4042413588ce388c9d892c681af026402a8042810b000c70b80850842026406b8409079a245445491cd004e00a484e805500060e6409a848f098504d604192c70c2e18c409e863c81af03bc06b408581de01ac0018085079a00a41218e4d2a7214bc45488af1162473489491f110060b2416587a30546095c6b28b4b008e070c14e81fd155e45cc1ad855b2b9a506a042c003019e020c0138099010a00a484e805506ea18c420e8003026a04f62ad83b918e6425a09ac91511524734077910d01ad0216013809906ea185c077806b079a000c2048243122a2abc45488af114e47348f888970c7e0b2c3a685d11caa02141df40ef81de04c60578003019d03be013800301de04c40678029004e) (ReplayFast.packedGroup 6 0x114001862b0b260d9c7d892f91de9032e65a8cb30d99027e69a965680cb01948d44045838a011404f80be808b009c97280032036009c00281c50196019c34a8421000600eca3a88010ffe216c352913d1fe2163c0229397018e070ca73836b0b861e1484740458346011404c80670c560a8c0838fb101c600ac101828b067a562c84380dda52a0372065c04500ce084421080990d2a18ac00180cb0d1a031c9a381c30056035407191b91f61032e0d1800329ee1ffc89e880110b608141088099013a1a5415182b505160cf40428fb101c6562c0159087286603743a282970cc1021601c810680cb0ddc9f1403784c2538c1a48065101100160019085006e001401380cb010a000c79e92e51b1a4aac91940cb800a52d401bc169000603f408280371dea00148d687ff227a1ff48e881a9004e1a543158003013210840b380cb03520e646e08f9100be4a620b3c42101321a543158181203500de08280fd02d2000c77a809b000a46b43ff913d0ffa47440d480270d2a18ac001842102ce00dc065c58d142a4b1c3a2848f09a2111c1d88de1078a447201bd1ad0ffa474401b80030732370402f80ca82cf108404d80270d2a18ac00181670303285496381d11fe1059e001901a820b03f400281690e6a152a07ec02700064b9480d800502d246b43fe8819006e06a404e80270006152c8aa855b01fa3fc40828003006e46b43fc90ff0ffa20643ff913d08a222e47d841058a9611448d687ff227a0414ad89220820b46b4400885b000610742588ef500ce077410280c7054648e414583f1067a50bc0c3852502764eca07ec3c508a21a54220827b008e4f545c6860f15de16f462e82370476051419d80250202438c06c8fb1019e03f4719831124da0602078c08708e9032e130806581e201d2002c327004e1a543158003000a3d747348ef710ea0e7c7f980f5203a03246f1911f04c21fbc423803d0ce9001600181c900ca001409780cb020a3bd401386950c56000c1cc839f02ce00f407a8dc11f22017c06c826102e21fbc91e41058196000c0828ec503aa35ea082c027000604140ea869508a230ec6d0819501b2482c6f28235119243fc8fc410580064d4c6d940cb804e1a5431580031d3a3634790839f01963cf407ac58d295610f40f640cb80063ccc130805f079600fe88f80cb0fde156c43f85d70cb10016013800325ca0014097803f01923b5201fc0c90aae00fa032c1c9004e04140b4806500063bd41ca80270d2a18ac001839908420e7ca25848f096612d40eb816703da3704677901f00be09848d786590e8a081401e819f029614ac03a87ef1746211c26680f502e107b62c68a15297e52aa0ebc003033e4d4c61d8db31bca46bcaec865911a21d1444195f483ab0f2c84f911e80cb000c6b3935300ca3922082c1c9004e1a54315800325ca00140ea8ec51daa11441ca8ef905ca576423788d1119a1d1442588190cb2156c08241d58006574a030c421038603040308508800b001474e41d189764a420e4c027000621d473341c5800642120dcc0370336440497d41ab8682075417d419180c6000c97d8cbf1f6905ee1a081c705f505a60018f5a82cf000c7f84027864e009a06fc04100c610541cc94e30552145c10288071012189c31480112252223444c828b07524a74a448341089e112406f412b908e086a013c0032112000c77a816902ce18dc01380db037218dc013816702d2036c04e862b03562e540338049073e02642c28191049a04aa06dc62b0842512c1cf8efb0b364a441f28659087a2e5437680db08e105a6001908900063bd431b802702f6000c0b4417b8c6e009c0bd94490006406c96e8ff082f7000c84283dd02ce011c03394490006071480d81670c6e009c315891728ea20040d191f102f507162a2908f0a6e30020dcc62b00062bdc6d994f71002212c6d98039022202749dc855b03570a5c32d41918c5610841cf8b952896511439d937b269a12da0bdc421013a15f416485db054605ec34781c115fe1ecc598417b9102108404c868d1856031c18e802c82db068ca7d88010ffe47c4352816b9ece0b220b3c0032112059c1e28637004e000ca248efb02d5059e001908902ce18dc013800302d73fc4045c03904c6022a0b3c637004e000c77a86970c56000c04c842102ce4b1c247908525da4a4422386a882d32bdc6f041678d2e000c8428003211e0f7429b84c082a30274069413d8d021454660412b888600aa093d2792521042e1318063082a34aa013c027017d00a634b8097052a00a45d5841d0a8102fe0018ef4807f4a74448913d22da222c87f8451007e4d8c45c8ef9072a3aca05dc09b269a08fa028c52b0689009e01380032115009e028802680df000c6b38e6d1c86099c97780330fde211c5c293b904d23922028c12f073e012c028862b0842000c0648283022202ec81180bf0d2e512ca22878500de06bc0bd406f884218aca22839f0e76161402584b70d96039412682ed00de059a05fc62b08420e3c5ab86530cae02fc5b98abd021502ee0018051025e03240888283009618ac210809907c223d40b480ab15760f9c07180770d2e22041ce95c501760304016868c82234b2c0b68de682170e7c31584210132512c0939445194e243a028c62b08420264028812f052a0324095811107c223d4085944b0cb6)) (q (ReplayFast.packedGroup 6 0xe3482d80051cb253dc3ff913d010614d404580b301320e3480a8d2101d9014600280a101be3964a7b87f9113e020c028869525ca07347c790132022125c205852f00c20a8c0424051a9ee1fec45487f921fe020c21080990c56014404590151f5234848389069258e4d54a9c84a9094e3d4c1e2938280a353dc3fd88a900a1037e050800501ba07745a582a31cb2223ca7b40dd81ba02d2030c0611695037600294f70ff622a4a6e905c816b001472c40b3a5ca403a020c0410806098c0f788928143015c0028ee7000a3f9406780a125ca0014059900f0082025c1c6800520ba14bc00281d3016a03740c78fa281bb074c0fe8839100a0aa4a2e40b5812e0e3400280b5036612ac06e819d1e99037605381fd02c21d8c41d855b09de2234a8b40b3812e020c34a80050c5602cc20e8087289608fc25691af0cb211fc3af838f24fa15145f640b3a0b6417415481a503a602cc82e81d30a5e07f205fc5390a5e41da05ccd19237e330a059d30128b9028600280b31fc63b948298263040a0aa4162886110be1fec41588472252201410f828b2472440c7d0833d07d6085405080b705ca395c0e195c51e9502ce00280b901663b0cb118f808167001477380050172033c82f8097081e02fc1c680b2817f098c20782cb10c247c44159129115e53c410f8fa4817300143158367007e02e47618fe90552074ca7f40b9800a18ac1b3803f1dce18ac1b3800520be0014059d05d04c60aa48db40a7871e150c57c4081a87a34bc80a4057800a4132028d4df20b900fe205840f1dd500f64548ba3029900ee0cc83ed1d3621f2013c37723110046255839e800b000c31580050076025c9738875052a01340c4802729fa0dd4622803f002233247da8fbd008a14c40598eb28023001401d803f10ea009c0268295188a0e3c001862b012e0dd4a7e803d002100fe0268097179a029c040837a807b0c641898d4103d200f2008c00500764b9c43a8027009a0a54622838f000618ac04b837529fa004401f8045873e535c2f0403f9df2079c01ec1cb167d004605781e7038e2cfa002c011000a00ec04b803d004e000c315803f010e0d9c1aa8051008a3fc2028c0970d2a18ac2c68a15289e34c423f404580060f7c80d87351bc23ec4130834116ce2f3c5eb403f8022001401d804b007a009c34a862b00a2000c00880050076025c01e80270d2a0714315803f008a163450a8057235210841cf846307f5011600180f7008a37944228ff480a306bc068816508420e7ca2584b5096646bc32c832d24f21bb444086cd073a518406095c4807f00440e2803d0006009c34a862b07ce01446f28ff5203e056c7da805f04c200fa028c003017e02e40288f90817f01447c140b9800602e413083cb223e2fe43f7855b1746037205cc0511b41011602280031fea34ec69f901f02b6037a022c0450332018c20a81aa807b004401392e50d2a0014315803b012e00f406481af072a4e6c0878113096a12cca2691af0cb23074196403d802200ec0e2800307ce00f40018fb100c610540bd40579d66014477c403b807604ba01bc087235e4a12008c037002212ac1cf80be802300dc01d80030c5602e4008809706ea015c6d98cd919b63b147fa8f830b160b9c8008fdb006a05243f7882b090d015e315803b006e02e4008809706ea000c8438003017200ec01b8011017e03f4130839f09520d5402b81b50096042c2c58283020e3ec2085c2dd05ae0c3417f9662820f0d040c78ab680af000c05c803b006e004406880fd04c2015c6648cc505ce05f4944828311ea0f840f24057800602e401d80370022034407e805f00660e7c2478399032632cc65a848702fa20b40a3805681fb0e7c2548355187a30ec6d082e702fa0d04141811101b323d4037c3e116cd004600183991c2a390c6b38c691c6a017c01981cd1cda05243f78205002201bc06c8e24817300dc01d8003025e00f60648ef4806f00ec05c8395007a018c20a80af00060e6473381191fe2378401b8f5a807b000c0978ff1000606cc0578395023200f40859088807b4b9401e40f7800603f419580031b422114022c003008a3e4205cc00301720aa40b98fb08173000c01d812f0c56025c1ba8fb5025a064201ec0030172010401e8f3c8173018c1cc80f726ea201c10282a9002202e406ac0d527b103de031839903861dc406a80f681fb0cac7c14037806600da022c0630006368424f8f8280770274067803b02a2011404e80030c5602641cf8375095612a407e80470702040c64a8355071e041c9729291230a150c26d84dd15f22c0c5738b010f42143a083d01f1f22409c298834481fb000c0a880450076027407e8ff1020e02741cf84a90956129c315901b155234d47d88049269606340e58297068249bc54f41078c5602641ba80030116426a07ed2e5186e073201dc09d019e00ec0a88045013a000c0338421073e164c2558ff10702040c64a941310021fe43ff91f121fe1a9407e9086820b4aec0e64103873e12a40b086970b0e16648d040fd81fa3ef4298816a81fb569c081850e80770544022809d0006084407e803b1a5e2aa496d81cd1de900eea7b87fd22c24a9c001908929ee1ff48b0803b0756156c108809d052e4a1207ed4f70ffa4584953821102a2011404e800301fa426c69e81cd296a3be207ec03b02a2) (q (ReplayFast.packedGroup 6 0x18ac9ab859b0a8200141ee811981022f7a085c01b000a18ac08580cf0a8214a41c7812b25223bec32c80a9078a1c6402d81188257011406785290216001400d8085025615045f681490152016a0a4c70b0292095c165886523e2231c45787a50e9e413c642901082932434023823b0aaa14f45b68beb0ba22fa2085c10b0036166c2c38045008e18ac067842100ce150429480a9271e2fb41c8911504ee2042083c1070291042e00d859b07ba006c2cd8005229e150429481470216052682c906f1cca018480c41478036166c0028081810234bc8064107a0b240641e9907c808b006c083811327760f8402280d2810b4164732901920fa021483b4045803600149738295071e03441cf804509b21c0c382810f1a5904be72e852d1cad04b6829853320d104ae72f906920e2482480a4119a0b241bc7329077035a102c98d4107803618ac083897282270f1477d88f4820f006c0698541052a166c47a83e1020d043e5f28d2917c5042e6038c050f36300a083c529176d03f62c7865881ef0a5406740f583a6572a076c4ad27e5037e2a08529175503763cf8bb481b31c7c3e8404195960cc402040bb95ba2b643cf8ad28167195401382368143060c0c281d908fa0052045caf900ef10bca2d8b3680df076c5e2405b97e634a45f74059acce2b8a02bcbf117a20d645ec4051a3f60ae4347404194660a14879827880772b14a138b30806f102c12d4017802e5094835401b80ae00ec002808b003600dc02880410bda3f6201dc051000a374c002801b011600dc028804128f600ea020c01b0116177c01b403b8066025c1c680830b16010413085ed28823b4a01bc0050116025c00d838d00763fa40288db120020f6401b8ec300b24dca01bc00500a200ec6d8808b003640041ec92cb0506335c0418011073e0b9c7c082d5006d00ee045809700360e340418051000a0a0c01d8c392b6e3764131805b1af247746df94f3271607fc430855b0256362a02dc051000a30e400d8083011600441cf82e71b3e0b5447a8036807702cc01d840b00b647742e7801b0022020c0458051000a330c1738f8e80b7022c1cf801b00220b5402880050506020c6908fa905ce0d0413080d88077022c1cf801b00220b540288283012e0e3404180051f4e3474965907105ce0f6401bc34100dd006e00d80830116025c02880050c563f9c66b8db100ee1a5401b8ec300b63fa420e8395010e08fc7c084ad235e0aa41a08659007611fc3af8fee80b701642078b2f0a4e4fe4a4a83c525d23f6201bc6951fce020c1cf805b072a00dc7c082d503320d04812405b873e108434a8fe70c563fa402d85cf1f01016e293848f19ae020c25a84b300b646bc7ec81a5103e19641ea8035119e03b47984077800a006c7f380511b62022c80083d900ee3b0c207805929e901de6d8900107b218ac1cf82832596058c7f786971102037c032c7411bbd00de3158097083a08fc2568695289600da00dc01b016500f601e93f88083404c1ea953d1dd5006e045839f00360e5416a84ad012e021c002808300a218ac0208dd51872367c1a0819900ca1a548d7865908fe1d7c1c78bdc80cb0a0c6ec826301b9010600d808b073e020c04b862b0082019434a80f5142a163424040658082022c00d8395000a020c04b805104c201947d28d19194e408c28f8f4e80cb022c041809700a2001429a81071a42329c9c5404181160e7c00d839505aa0014041809700a218ac13080411f4a40441ea8c0b17a60d042ad90690d2a196423f875f01be02845ee404184c2022c041801b073e12b404b8087091e1084028862b00821a54a2591af0cb21d1413081a50a6a133c0f788d080830a0c47a83e116b202ac0d28aba80370104045842100a20014315801b1baa375c61c80f700b7020c05d80768037010404580050036016c041839f285a019413080fc80cb0e7c21080970c561a5407a858d2896019207ec53501fa041e1ec923081fb3ea42e7907081bb2adc0558b548037010400280830116108431582610036346483380bb0a5e42841e2923080370e7c25a848f084218ac29a80fd0d2a4f4450a80dd0e8a006a07ec0830c5648c41e283d92142348405d4077834a52ac17990a08083001402880770082375c07bc5cf1b3d010603b80050082016e7d285cf20cd0106a3d862b000a022c1cf807700a2010434a848f00b6404c02ec5cf1f1d016e29a81a504c200cc60588cf0ab615cc2b184490cb21d1426788d1119a44f444191d1115a0d941b191bb2a720b8402d805d1f4e346c1a34041850623d41f0826116b202ac55d96410082153203bc00500a2374c045839f096612d40028083091e108431580770d2a512c06e91af250a19643a282610036404483383d50a5e48c200dc1a50a6a133c46888d323e2200c16281fd0546070c87880ab003503b6223832c80ef022c1cf84b500a218ac14188f507c2098403b8b5916d61a5c44080ab244a2c5455d8b6106ae2d9a06fcb5d16d202ac562835706b62d8c5b895291725037649695191bbd02d6315869711021e22059c05101a102b60558ac48097012c0d780ac81434e248e1406580ca1962045c0d300a3014402b408588160f8a028c00500a23f92030cb5f27b9014605080c90142001402880dd0b26416c05a80a100ce108429a816c80a3028404c800500a2) (ReplayFast.packedGroup 6 0x2e2c57a4025854600dca1680c102fe06240128e57201a413c2a58f4a804b00946ea914d1cb500960a790131cba152c7a840218036166c00fc3dd000a011400c80110d2e195c0a38bb880230e3c0084013808250da008c01b0026013404382950022025c1c68005008a006420e813f25ce462411e820b004a08dc1ca9279003e03244788de8803f0044009841d012e00140228019027e0e3493c801b009a021c14a92e7231208f40128237072a03440468de88027004400280450032006c009801f01320fcc1c68126803f004c00d80111df601540438005008a006401093bb071a284432a8091003d008600d8013002210740028efb00aa021c02280190042195400f809100364eec00940218c56049c3608731271e0142009c011000a011400c8013071a0f7404089c30caa28a2009c011083a021c00280450032006c31580d3008e033c04c80670026041cafe80b9004200a41ca83f3073e12b41a8865504e209dc022803f005a1bbc0de8acc807f33b46868d1906da0184633402d84961b348b485588053004c04885c722de1adc360876a8043107405980270261007e20e862b046e08e437791970042083409f847280271b8c1f9876a8023006c0098011003e3bec0488142803f006c00880870c5644c4026829525ce025c00280450032004c8bc801f29fa178426f84e522d6079c068834f0122020401490771de62d347d74029812a00a2008c0130036004477d80912775004600280450032004c8bc80870c56007c01f8099084200441cf83bb010a137c016865515fe016464a402d800a011400c80990c5610841dd802c807f00140228019002600fc32a80cd012202045f0403f800a004c066809101022e92016c62b0cb6006c002804500322eac04a87050cfe19ec4df855916a1007e00280450032007c32a8056803f150400f80130a520014014c0910231007e078801a8027021c00280450032006c315803f0caa08dc0098c4f0aaa007c3ae8ded02be0c1c5c8401f800a011400c803f0caa037a009c01b010e00140228019007e1954045809725ce004c21085e10165004e002801b008a0064043803f0caa08dc486808b009a4af40098097005a4b9c068802929fa137c27281e7069e007c04a80bf20b1025606e8bb0803f007c7768b428053006c0438005008a006401f8655046e022c973957f0026013404a83c50e8a14a4014408b8036021c0028045003200fc32a8237121a004c95e862b0116026421080a901a6011ca5080b3010a00442f083bb16a202ec6338197198503c608983e1174900de82990711cbe41a401b8f528117006c0028045003200fc32a8087019a0f740238239041a057411b890d1732417a01fc087000a011400c801b0c5644c4045803f01321084a25808501da47ec9cb86890b8a0adc35b86c1003a1dac00883bb036e2fb457f8d0f025d03b6a008387070a2d2a01fc62b0036021c898803f0117021c00280450032006c315906522624a4438c80571bda139c2708aff17da04bc0d380ed1ea500fe0458087000a0214040803f01db2fd45fd85db16e100fe8299071202a397c01f91da81170014022951f0031021e00280450032194432b8bae80b302fc5f640578a8214a45f640458106342a00cc62b008a107402b838f008a1074315801900af1a5c3c294450cb10066022801b0c56015c043935701e20264033838d2bfa00641ca865f07e60d4411381bd10d2016200cc04501e202641c680570a8a019cafe801b01da18ac0439357008e00141ca865f07e60e7c1a884ad027a06f4434810325221c6407d8019011634b2081c54507ba041c0408161021d01a613b80690439006600c94a127c62e2c0df805881f70054086811481e3006c043862b26ae033a076c62b010e196205cce5f20d204b40b64087808a006c00280870172194c07d87030e0a33ec69640b9808a021c04c801b0b32161c0784087808a033c1ca801b0b32161c20e80050c56025c1c6823f010e12b40768c930172343202bc3e5003618ac4b9801b1df6011402b8099071a044c002855b01f630e46768d0d1a3234b401a85332aa503c631580f080af006c315805726ae033202bc01b008a107431580cd012e08fc8cb80ec808b18ac022869700ae196207bd0e31c5200ec03bce5f202a41a42a58f5280af006c03b804700ae011434b862b0b0e166411180f7013210840338103073e00aca25810b288903de00d80f700ad042e39d92b7088612da03bc01b00ae0a54069405ba86e417a02bd467008b006c0028045008e042c02b829529fa01dc00d8057052a0e3c02d812b0299016e085801b00ae0a5431593570b32161c1c78543280604ac0a440578216006c022804702b6033c008839f02ce015c9488ded230a13543158659000a0e3c054805b00ef416483b85cf1f5d016e02d8077025d015e002815b010a042c315801b019e059c32c838f00ae02a40b2852507ba058a03bc1b71a1e01da0b3c39f0952161c2cc865323410596085801b019e01141cf84a709521c0ca70816080af00140428011073e0b542a18bed00ae02a4486805a82c702040874161921a0f748ac915318b9056e085801b000a18ac32f855b0b0e166c2cc80cf073e388c6338ced06da245a0a6cbb30f422ec20a4c1eb00b61c14711834e825718ac8a7865e82170e3c085801b0a52)))) (q (q (ReplayFast.packedGroup 6 0x760018e58801f422c022800f003a0f940288021215605640348a9a804314fc0108c00803b0074007804501920164027806308ca119c04280ab00c20ebc048908900b6067457f942b0075018602780c900b2018c04280ab08ce1194850908900b60184115819d12d250ac57f406181923bd4030904c80c742140328ef480b3422402c804f01920214ac0808f012252ac03181f300b6067403b4085a9fa03d40f38b4480ef02ac1188b1080c73fc41318b5d00c602ac02d811d16e20ca4ac3406397022a145ae80f90159016e0b48f4a80b314fc8428021178602ac0d28b1c803b00740694051a87e422200ec00f008a01640288e6708ce54d400e8ef5209a3d6c03181b8803b2aac04c845f08ce11948448d35209a3d6c8f3819b10021fe4290890721fe225c9aa8fb10956016c2ad917b078a007403b850b211901de20886190b5e19b492f401d9a6a2c5c96f801d2119016e04c910b2682185c68b908c80a30114028805b1ccd01467338aab00b2003c02280770a4a01241dc855b211234d40428f5b0d0601447d88c95213a162424e81cb238203aa042d1e710021fe429090ff0c864d543a28b231f6101de02c804500920ee42ad83b3219a3d6c047893b192a3ec4b0d918f0145014668f8ff11f6200e4028800b273d016629f804500420a745e1400f80ee0164022800f1d620f1402780971bc20214826805f2c86585c69a8d311eb600c497595750fea3bd48f880432bde4232042cde10a7e013c8428021010a232c3aa81cb198e11bc7d8814505be4912042c1592c2e2a72007c07700b201147f8800f05fa378402780851bda119c0da8581050e49948478d351c4656a495f875b013d021613081592c2e02141e2807b0fde021ca558447209a3d6c1cc805f102a3ec40d99129040a05c406a941a810f18045424085a142156cb0b803304c2413402f93bd0fde211c9dc400f9fe2378484280210066098429f8085010e118c235800f078a124482683990822017c8dd936f0fdd003e24880972142156c2c0800f00ca3bd48478d351a62423404f8421107a1e041bb86890bca1f3a043d4ab2b02156c3008b5b0156108c3a29608810b42140ac80212c2e2a3c0558a7f033e3d6a007c41704c200cc007913880ef01640694069ac2e3782032c1d31195016602c804524ae032477a841900c23f8c0e982a9260a5852030c9d51fe1016e77a841908990166594805907b645ec2ad877d1cce43347ad4059808a008429f83bc80af4ebc3d1405184c643e2022d08700064172020c76f0b5216741dc403f8ad2098c01c884c806f166cac34029855602246ed4027806a0f54abb401b8296579200acbed17fe1e7c5fd401180ca454404d823e800b18ac00d8011000a1a542c18045002a02640138029007e1d7c1194029804e004400a8005008a1a543158421289600a400d8875071e0d9c0de886915fd009e0088015000a011434a862b0842512c014801b0b0621d401b8acf004e01043d6875f0eb21f143668255073e12cc21f81bd10d207a4553905c8083004400d8005008a005443a858f004e1a543158421006e2b3ca258029039e5314a29838b04aa348c9128335292614fc05a892d0d0e031c06981e901420624871804110760554b08802120a101063fd80a31cb100de0088015000a011434a862b0842512c014801b0b0621d42c7803f004e1d7c3ac86cd006e019c13d853f00823fb434380c7073e12cc0bc88690b862be2020c011002a001402286950c561084a258029003600dc13d80270a7e011c01f875f0b061d643668881039e21d408f93970fae1c5c2f8943904a22bccb09815302660704a2b8af9154e58448284027807e004400a8005008a1a543158421289600a400d81cf013221d42c78037008e09ec29480ed272e0adc0138377047649e400b81c11c52029a01fc01b002218ac34a80fc806f004400d887501a500b6038943e8053162c0824025894e0c92010c4f30b85007e384811a802712b4009401d813216ca00cc09b03bd005600d801110ea033a009c0e90905004600280450036006400886970ec6004c06d80288027004c00f8020802700440028045003200543d68697003618ac2108881288a1a242aa8013008e30bc1c54013802200140228019002a1eb43158697084247ec34485c500365114898944b11021e3c3b1811307c20104009801d00ed008600d862b00221a5c0124015800a011400c80110ec61a5c00d802901b6006c0148005008a00b400886970c561084a25801900420054440809922621d8c1ee8081177201a40e08e2915fd00b631580110d2e006c010913101a500560108005008a006400887630d2e006c00a8029005a036c00d80110d2e18ac0028045003244c43ac875f0ec6417c023943717120f142aa823901c203da016c005008a0064008801b0d2e00a43b180db000a004434b8021002a0f8402d40298036004434b80210c56009689880ce802b008400280450032004434b801b0c561c0c3d38015008e0094210888123f61a242aa85c50476007457740258036008400a8047000a011400c80110f4e1a5c3af950f0e3e08ec18183010aaa143200ac005008a006400887a70f7a1c0c315801b0d2e008489887630e8a044c0668421110247ec344939711b215542e2801d15de005411d8055073e0f840128ce7037e) (q (ReplayFast.packedGroup 6 0xf401d80090b1e009c13d804716de0a5411c820d046e05742e580050b9200bc01083c50001008630784390c21002601780030042016404080018c4a0ac41cb803d0422103c01d863727fa00d415688a9115e0024000912910ee241c149957708660b4436f80ac80b30c7cab5402f815e0164017831f00c100be031802f004e00f402380af0076001401094fd274e577c7c94063807a00ec14a802e80c30084acc9028807b00f402ec003016600ea01ec07705625294159403b807600f2021c74f011d00ee01d809d0a3a010a01dc05d00c601ac01d806080c7009c01d80c900423b5a02ec02f00d6017201dc2a9059200ec42f404380060084807403b900a451c9d09472805f392c010c043004e020c01d808b000600bc0318021012a416a010c08b005e000c82d80970076018c0458003004e020c0248d11055e0f1403280210859019600180271a22018c04c80830076019493e8073110e31d447c81dd0e8a21b49318fa2812f022c001905f007e3f9204ac3db01621df48bd8cb10ab64332045c027003a0324031c00300c63b9a03fc42103ba09cc9d9407386ea334c30b927f2915018e02180af00b200742a4806300060194aa640638006416c0018083007634440318cd480b302740674043812a00ee02180030075015e96882f508ca522a01dc059007601cc77d81f100ad01ce013805925ca417c05c8fe480cb14bc82e4059a0c201642ad86190c7a016e47e84072bdd016602c802721420f14064806480b300a472c4057878a4ff445487fb22522c7c72c403b80b21214021402fa9f61fec454853508560fa41f58027009253ec0d1845c804f028401383d9005e18dc0738056806700c4933807a804f00ec06980d1004e00bc31b803300b601cc046902b206653743a6807e80e7016c21080970006013c039808b0106344407f408b80b600cc04580bb11522e8c001802f20ba3bf482d407380b600bc03980830006013c0198d1120ba3f94084840b0a5e537413094d1078a22ac2ad91d11bda027c03d4073809e00cc29f8033011602ec4548003005e417482d861f088a01cc34c906480b7009c019805b29b6172c001802f017e084405a80b6817f016c05b86c9004e3f72019c151003a00cc2e580270006033480b80bf081a009c001802f042202d6af7886110be473489488a101690336019805b819a000c02d40cd8b96009c001802f0c6e084475883c501ce10a445488af239a44a44838043016b44348b986d908b2573c10380b480b70334831403381a205440018e59004e000c807805b0106000c04c80d50106000c017807700660984426855b1a22334ca5540d59a22035a02dc0d101aa016c06d80330062000c04183f31a223f942128f4c80b7009c02d40db8006035482d800301b623dc2908849115e478c1e290a11d62156c7f282612771036e593802e81ab054400e40bb800647dc215408b805e18dc3ce808b0a5102d656185b8805f000c6e9803d00060014831802f01b6000c05a81f1019902d601380030d923f64026829529fa57847c7402f816a103400180bb01aa3bec1e2802f1cb102ee01380030176391a06dc0b50006121482d40d5800603363648fe4817f1b247ec40bb881a51ec01740b984c6081436240b7804e40c2054c41d0151009e0139644806b10341568001051d009e0508003000a418c01a83d50c6e0e5c20693fd004e0a3c45488af23e2241c89494f90dbe189405b843310ed02de89482ab2af6573c16385d1015902d600180b3800a418a056c0ad26c221dc338866f0e5a151c43c40ad8dfa1bfc33940a98f0a1a6434440a7871e2a52051c6eb235102860018dd28023377c39f8010813f052c7a6409580060252039c52714a201ca04ac00520c1023e1c7876d06d102363cc808b8d32003a044c75510021ffc290913d2cde23ea043c02b0d8e083a042c6a3000a1a8203bc0031fc90176af38003154a384a02dc003201d0166001905a8087000c831403b8006417a00dc0491bda347c23381b101c60492007c00f008640bc007804300b2011400d800300b9006e02c805b008600ec007804501a201dc001852f29ba22c4401832f00363cea03bc0031b7d016e02d80c900b20114021800f0a5e553476b405b80b2010c0078045081614bc001842b11521fec9208e4680b3003c80d804380b201ac7838043008a102c297842b114e20140e9805a80c70f14552405980b2010c035806180063b9a02cc0452c4a010e845804500b2074c934403b808600ec01e405b855202da021d08b0077003c02d9029008600ec022405b808601ac02d80031dd25844aa6405b808601142488397081651c4a6f4043801e406c021908480b301ac77a404380d63bd402283970832124430f82a924020024882403ba9be22a4293840b09220162007c03b001e00f600190608077003c022803d00760324001852f00b500f601d800f008a00f403180031ba614bc2058aa329ba22ac8e888af23e2000c29790a11bda0f140218f4d297a3f92021c083009e025c0308003059657bc12b93d50086418a032caa51dcd018e205938b0ab614bca68403d8076003c022800320b614bc2058aa3214252ac1e284470a7e00f2030c00300b75534773403d94a2305c01e863900e500ee007803b003901669b7853f14a100ee007804529ba008645487fb2481) (ReplayFast.packedGroup 6 0x18dc03580810ab615a4a18805c806f032400e402b8342069404b4021803a003c00bc023000a01ac040400f803a0324024800f0ab60ee2007c0172522003c0108097012a443447e88412481008600b9291013a000c88690fb29f5006e3c2808c802f46d41ed801d0192038c01d80eb005e000c01f805c802b04ec043906c801f00745ca80490132522c1d983db002e0c141888319004202148c28391002a427494885891c46006c21092c7107a004c007401b860a00741888391010a006c3ca8543013d006e18c831506220c1400d4015809246140428023060a00741888391062a01240338099000a108401590f128660504026800f801e150c049801480570c5404c94330759008600b83052916007403380990042048ca124021802e0c4400e80230842004400287992916008401586790d0a003c0f092528057007400b830506220e2c210800506322e5404c823f01be12a4253948501920a8402b81b71599008600e830506220e2c0028067013243c406481d902720a740db83a11599006e9ae80d4802f01241d983db291600745ca8067002e0c4c010848b003600ac3cc803700961d8ca64403780920ecc1ed948b061e45941898b9500ce0264210806f056e04a406486930802153c9f484e90ec204d40db402b80920ecc1ed948b002e0c3c8b2801d00ce021401182b702521a2a011c00b003900861878099083e57f4252958303c64b1c291854f027641b401586c328664a4431a401b802e007403380210a76122c00d8bc50015006e010853b003601241d983db29160c3c8b28301062600745ca809903b60de41c1838706fe008c3e080370096108406486930a9e56e414e81b728fa1bcc09a40378f8200dc0584023801e1d8c2cb80d88043006c00e854303c602ba00dc01d00ce1e642a195fd0015005e02483b307b6522c00e8099002e1e641c78085230a2fec00d80210a86107c2528cc101224b1c2a98b7117ee175402e4021803a1e641c78bfb002a2fb43d0800b00422ff200dc01d0f320e3c00d8015004613a400580218dd61cc40028768803700743cc838f0132150c289841f094a350c1bb86eb07de1da200bd48b003a2e54033809900c6011400b848b03d212ac00d80db0042015494887630b0a165c02b84ef02ee02c405f864d01864b1a05fd57d28fa38fc1be40b18ca61f34a3e4055803a019c00d84ab0192005c02483b307b6522c04c804b001e108447087c100220a74277947d02ea0e2402b4021803a019c00d84ab01920124a45855b172a026459184eb0eb61d843b1818902ea154436680bf016a3eec010401780920ecc1ed948b172a026420f81dd094a14ec89f8055258e13a427592230a9e1d842d086cd002e0394058401780ce026401583890416005c058c0c9036d0116031948b003a0264022841f094a221c29d913f00aa4a8c96340458916018c02483b307b6011400e80670016001487880c9001e0a7447086810f822cfc5da8ba9176624d45d34045803a019c0058045000a43c4064800f053a1a045a040af803a330406482a3015e0684077404d883e0264252823f27de148c29d8685009a1e4204fc015009501ce30f820502dd0076071801c80b7038c002803a80ab1b0c257804d141e1462026c4af0e7208fa025c69d001d00ee005801c80531494352934e801700a4001800100d6020400580c900e657bcaf0886110ca02c489486a500aa304403b8069067a06740fc81c32bad002e000809d00e6002402d8cea800300a4001809900e60004078804d25ce0a54a7e80c9036a0aac058815900d20d045438a89018a0382000c029000601cc07880011df60f14948859b0192009c05082ab25ce062414a8099155200ec20f813f009601dc0348031013e002c00392ad2235027e0189291088e3bec1e281010066207412b885b266e313a025c04d08da045c09b403b8192011429f85c3172e03045a181cb0162012c0ac8069151d0006004808100e600a400180f105564b9c0c480c9052a027c000954b007500060ac806900022a3201dc0b100e60a4401d409f80120e5c31280450b86105c248933d2402027c464800b10660c8c9908077009602c2078c0730052000c064802f0d92009a014c02900e503b6258878c81d7001404e409f872e47a2021c0950086027a074c76d071e020c1b440e3864e00ea070cc4305aa08fa041c74d0eaa020a06fc09b095608fa02ac05308ce06c407180f32c860484b2e9526804b12ac11f863101ae009441e404186ee015402040dd800a023200dc09b0035033e35d80ce81b712cca6040d788ca425a00bc2db002d035620f824a81a3015415740cf8d661ae435a846b2909033611c929704790006000884e80a300040284069800201a2065c001022102fe00080ca817700041f340b98002585a05bc001199102d60008d488167000469c40b180023ec2057c0011ce502b60008d4c8143000469a409f800242a204ec0012115025e0008e68812b000484a408f800234da045c0012125020e00090988103000480d407780023d6a039c001211901960008fb680c7000484740618002331202ec00121110166000909a807b00046a2403b8002413201ac0011a1900be0008ff0804f00046f04021800231aa00ec0011de9002600090848007399c000c05d0052009c00080c9003900060018ee700ba))) (q (ReplayFast.packedGroup 5 0xcc36384ad005200dcac08cd5003e02ec008800d0a4a070c016883e805312b40278001076a52ac1e2806b087601ec05d8011001a00a43f94033800209b4554801d006252148bf844700d60ed405d83c50066001c015403b80ba002c02b8081000200149e78699005e17cc05d81bb150100e6009803900020014017838f05322a2a01cc06300ae02040008005007601340098039010a4f3c017838f00d21d3454b40138026000201dc0010d3e004c01cc001000a00bc053403780e20f92013c07102ad00960388284803701c41414019809a009200bc04d004d004e00280b8802300dc28c400d806e148a004c077000b008c002804500a60034000807107ca0ecc231902300da004c2c48011001e00242e1803880270034022806d000201c4065828307ca01445ac80ab15760694004400d803201b400280450046016c07382992ac206240d7800d0082023434c801b003a00ec00b8013000718c40014013803a014c9f184932b0200fc2568013257e01540258014808303a4021401980da0014011804d00b64f3c2c1804108c60044046853f0a520e3c0238bf080230014022805b01ce033c026806d0032007405d800d0d9a02d40598011016d00360478061001a351a00bce3f002d01b6000924d000a4f9402d800100e2590c14c4015a38e0052012d1c7004901068e3804080d7471c669401d87e60072034d1c70791019e8e3814080af01ac00e4055817a0072026c4210039012e15a801c8093030400e4011892e0042023c08310ce431a008c7550c3e0d041b088fd11a6190456d84d0801f03ac011400ba38e00741ca841f0962077491382d900d60204008800b001e011c06995ed2562575a023c01d03ba107c5a59601018d004600e839500d6020425881dd083e01fc022804f008e04ec0c38011125a0c4415b80ed1cc21514ac08699007d011e00e8045019212c403f839500d602040ee841f008e031c03683e51cc25602023c01d008a0324028801d008a03240ee93e100d200748e384b1008a107c11f8679019207749f0815907ca2a6a022c0d300e2000201fc68b0bce0ee201cc755034a00e201dc5a901461dba01cc43707e22a6201bc41f003900be0388158805746f403c40278136002a010c261005d005e38187050aea350c056400b81ae18c406f40038b7602a2000c02700020074001802f006e016c0058021003a01ac04080a10842119c02383810132034406b83af041a0a740664003803a0324001805b00560024a7d8021088e022404e4005802e0072000c027003a032400e80030072027400280008073068401c80a510021484425885b007600e4039403b803a) (q (ReplayFast.packedGroup 3 0x2a434584010492083c02a8049001a019c00a401b8bea17a41da40198d321e1402788870be6012401f9580802f004c0088001000a4b2c00d8299005e2a0a003c00100ae020406e92cb000d00460008057010200e401180090062187c009804f00220374554801f004a09b402c80170772167490384c50116006403240178002111c40a8065002e481c04540258002001e01882cb10c2218c03e91d100f601d41e280072b02111c4a2401f800200f401a826d00be0f44015401180ae02040008005001600ec2e5826d00220c641838317016e009c012818b003b2a0c0558a78802300042e5826d155200743c2800b009e) (ReplayFast.packedGroup 1 0x2493402d800f00ae020401c8023002600240088007002e002c0008013000a00bc00c80bb0006008400e400380061a643c2804f0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36584 : (runProg 6 (evenMask 217) (s36584,get4 s36584 0) p36584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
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
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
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
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5943 := (m.poolC false [53] [24, 58] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6163 := (m.poolC false [6, 54] [58] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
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
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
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
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h24 h30 h38 h44 h56 h72 h80 h85 h94 h99 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u22 := (R u30 (R u24 (R u21 Z1097 21) 24) 30)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u32 := (R u30 (R u24 (R u16 Z1620 16) 24) 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36584 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R (R Z7548 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R (R u16 (R Z803 u8 8) 16) u32 32),Z4508,(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R u16 (R Z803 u8 8) 16) u32 32)⟩,⟨(R u101 Z1901 101),(R Z5770 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2689,Z6872,Z2689,Z2689⟩⟩,⟨⟨(R u72 Z173 72),Z3602,(R Z7795 u99 99),(R u72 Z173 72)⟩,⟨(R Z1037 u88 88),(R Z4917 u56 56),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2195 u44 44),Z6105,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2841,Z7023,Z2841,Z2841⟩⟩,⟨⟨Z481,Z3820,Z481,Z481⟩,⟨(R u91 Z1379 91),(R Z5145 u32 32),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,Z6557,Z2398,Z2398⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7152 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z666,Z4182,Z666,Z666⟩,⟨(R u91 Z1592 91),(R Z5386 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2570,Z6744,Z2570,Z2570⟩,⟨Z3239,(R Z7311 u99 99),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3425,(R Z7744 u104 104),(R u65 Z29 65)⟩,⟨Z914,Z4560,Z914,Z914⟩,⟨(R u101 Z2000 101),Z5874,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u37 Z2712 37),Z6907,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3666,(R Z7811 u104 104),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5061,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u37 Z2296 37),Z6145,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7047,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z510,Z3862,Z510,Z510⟩,⟨(R u27 Z1398 27),Z5176,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2433,(R Z6588 u99 99),Z2433,Z2433⟩,⟨(R Z3103 u108 108),(R Z7180 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u30 (R u16 Z685 16) 30),Z4252,(R u30 (R u16 Z685 16) 30),(R u30 (R u16 Z685 16) 30)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5444 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2589,(R Z6771 u104 104),Z2589,Z2589⟩,⟨Z3276,(R (R Z7362 u99 99) u104 104),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3473,Z7761,(R u1 Z45 1)⟩,⟨(R u27 Z941 27),Z4616,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u121 Z2106 121),(R (R Z6004 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6949,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u72 Z334 72),Z3721,(R (R Z7828 u44 44) u108 108),(R u72 Z334 72)⟩,⟨(R Z1199 u88 88),Z5082,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2341,(R Z6258 u99 99),Z2341,Z2341⟩,⟨(R u121 Z2939 121),Z7085,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4068,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z5214 u22 22),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6612 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨(R u121 Z3150 121),Z7251,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R (R Z4328 u22 22) u32 32),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1787,(R Z5489 u22 22),Z1787,Z1787⟩,⟨(R Z2641 u99 99),(R Z6840 u104 104),(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3304,(R (R Z7378 u44 44) u108 108),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3546,(R (R (R Z7779 u44 44) u99 99) u108 108),(R u1 Z99 1)⟩,⟨(R u24 Z1001 24),Z4688,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z2150,Z6024,Z2150,Z2150⟩,⟨(R Z2805 u102 102),(R Z7006 u99 99),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z434 65),Z3780,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1318 30),(R Z5111 u56 56),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2367,(R (R Z6376 u44 44) u108 108),Z2367,Z2367⟩,⟨(R u57 Z2956 57),Z7135,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,⟨(R (R u30 (R Z1522 u22 22) 30) u32 32),Z5342,(R (R u30 (R Z1522 u22 22) 30) u32 32),(R (R u30 (R Z1522 u22 22) 30) u32 32)⟩,⟨Z2547,Z6700,Z2547,Z2547⟩,⟨Z3196,(R Z7268 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z768,Z4392,Z768,Z768⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5713 u32 32) u56 56),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R Z2670 u56 56),(R (R (R Z6856 u44 44) u104 104) u108 108),(R Z2670 u56 56),(R Z2670 u56 56)⟩,⟨Z3321,Z7528,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3385,Z7555,(R u1 Z10 1)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4526 u32 32),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1959 37),Z5774,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2693,Z6878,Z2693,Z2693⟩⟩,⟨⟨(R u72 Z180 72),Z3620,(R (R (R Z7799 u44 44) u104 104) u108 108),(R u72 Z180 72)⟩,⟨(R u21 Z1057 21),(R Z4954 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2220 u99 99) u108 108),Z6129,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z2853,Z7029,Z2853,Z2853⟩⟩,⟨⟨Z488,Z3825,Z488,Z488⟩,⟨(R u91 Z1383 91),Z5152,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2406,Z6564,Z2406,Z2406⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7156 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z671,Z4204,Z671,Z671⟩,⟨Z1603,(R Z5404 u56 56),Z1603,Z1603⟩,⟨Z2577,Z6754,Z2577,Z2577⟩,⟨Z3247,Z7315,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3441,(R (R Z7748 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z921,(R Z4574 u56 56),Z921,Z921⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5964,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6911,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R u72 Z285 72),Z3690,(R Z7816 u104 104),(R u72 Z285 72)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z5066,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z2310 101),Z6163,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2917 57),Z7051,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u27 Z522 27),Z3868,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),Z5180,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,(R Z6594 u99 99),Z2438,Z2438⟩,⟨(R u57 Z3111 57),Z7184,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z689,Z4276,Z689,Z689⟩,⟨(R Z1734 u38 38),(R (R Z5456 u22 22) u32 32),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2593,Z6776,Z2593,Z2593⟩,⟨Z3292,(R Z7366 u99 99),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3491,Z7766,(R u65 Z65 65)⟩,⟨(R u91 Z967 91),(R Z4636 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2122,Z6008,Z2122,Z2122⟩,⟨Z2783,(R Z6993 u104 104),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z380 72),Z3742,(R (R Z7832 u44 44) u108 108),(R u72 Z380 72)⟩,⟨(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u32 32) u56 56),Z5086,(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u32 32) u56 56),(R (R (R u24 (R (R Z1225 u8 8) u22 22) 24) u32 32) u56 56)⟩,⟨(R Z2350 u38 38),(R Z6264 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2943 121),Z7089,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4084,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u21 Z1467 21),(R Z5236 u32 32),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u57 Z2493 57),(R Z6620 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R u30 Z3168 30),Z7255,(R u30 Z3168 30),(R u30 Z3168 30)⟩⟩,⟨⟨(R u16 Z727 16),(R Z4340 u22 22),(R u16 Z727 16),(R u16 Z727 16)⟩,⟨Z1821,(R Z5521 u32 32),Z1821,Z1821⟩,⟨(R Z2646 u99 99),Z6844,(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3308,Z7384,Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3551,(R Z7783 u99 99),(R u65 Z116 65)⟩,⟨(R u24 Z1006 24),Z4704,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2162,(R Z6070 u104 104),Z2162,Z2162⟩,⟨Z2824,(R Z7010 u104 104),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z447 65),Z3789,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5128,Z1347,Z1347⟩,⟨(R Z2376 u102 102),Z6396,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u121 Z2976 121),(R Z7139 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z637,Z4150,Z637,Z637⟩,⟨(R u27 Z1564 27),(R Z5359 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2554,(R (R Z6724 u44 44) u108 108),Z2554,Z2554⟩,⟨(R Z3206 u94 94),(R (R Z7272 u44 44) u108 108),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R Z773 u80 80),Z4412,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u37 Z1879 37),(R Z5732 u32 32),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2677,(R Z6860 u104 104),Z2677,Z2677⟩,⟨Z3337,(R Z7534 u99 99),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3403,(R Z7735 u99 99),(R (R u1 Z18 1) u5 5)⟩,⟨Z883,(R (R Z4538 u32 32) u56 56),Z883,Z883⟩,⟨(R u37 Z1969 37),Z5780,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2697,Z6887,Z2697,Z2697⟩⟩,⟨⟨(R u72 Z186 72),Z3637,(R Z7803 u104 104),(R u72 Z186 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4990,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z2278 37),(R Z6134 u99 99),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2857,Z7033,Z2857,Z2857⟩⟩,⟨⟨Z498,Z3839,Z498,Z498⟩,⟨(R u91 Z1388 91),(R Z5161 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2417,(R (R (R Z6576 u44 44) u99 99) u108 108),Z2417,Z2417⟩,⟨(R Z3075 u44 44),Z7163,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z675 16),Z4216,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5412 u56 56),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2581,Z6758,Z2581,Z2581⟩,⟨Z3259,(R Z7354 u104 104),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3447,(R (R Z7752 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z927,Z4588,Z927,Z927⟩,⟨(R u57 Z2067 57),Z5975,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u101 Z2738 101),Z6922,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3696,(R (R Z7820 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1158 24),Z5071,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z2317 101),(R Z6200 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2929 57),(R Z7059 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z534,Z3881,Z534,Z534⟩,⟨(R u91 Z1425 91),(R Z5187 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u16 Z2445 16),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨(R u121 Z3132 121),(R Z7206 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z704,(R Z4300 u56 56),Z704,Z704⟩,⟨(R Z1759 u102 102),(R (R Z5461 u22 22) u32 32),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2604,(R Z6797 u99 99),Z2604,Z2604⟩,⟨Z3296,(R (R (R Z7370 u44 44) u104 104) u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3512,(R (R Z7771 u99 99) u104 104),(R u65 Z69 65)⟩,⟨(R u91 Z980 91),(R Z4659 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z2135,Z6015,Z2135,Z2135⟩,⟨Z2790,Z6998,Z2790,Z2790⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3747,Z7838,(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5093 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2354 u38 38),Z6288,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2947 57),Z7093,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4108 u56 56),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1496 u94 94),(R (R Z5264 u32 32) u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2523 121),(R (R Z6631 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3175,(R Z7260 u99 99),Z3175,Z3175⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4356 u22 22) u56 56),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1828,(R Z5601 u32 32),Z1828,Z1828⟩,⟨Z2651,(R (R Z6848 u99 99) u104 104),Z2651,Z2651⟩,⟨Z3312,Z7392,Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R Z7787 u99 99),Z141⟩,⟨Z1018,(R Z4720 u56 56),Z1018,Z1018⟩,⟨(R Z2166 u108 108),(R (R Z6075 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R Z2830 u56 56),(R Z7014 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z462,Z3799,Z462,Z462⟩,⟨(R Z1356 u94 94),Z5135,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2381 u102 102),(R (R Z6542 u44 44) u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u121 Z2980 121),(R Z7143 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4160,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u27 Z1571 27),(R (R Z5369 u32 32) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2560,Z6731,Z2560,Z2560⟩,⟨(R Z3210 u94 94),Z7279,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u16 Z778 16),Z4436,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u37 Z1885 37),(R Z5736 u32 32),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2681,(R (R Z6864 u44 44) u108 108),Z2681,Z2681⟩,⟨Z3353,(R (R (R Z7539 u44 44) u104 104) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,(R Z7740 u99 99),(R u65 Z23 65)⟩,⟨(R Z908 u22 22),(R Z4546 u32 32),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u37 Z1973 37),(R Z5853 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u37 Z2703 37),Z6896,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3645,(R Z7807 u104 104),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R (R Z1143 u85 85) u88 88) u94 94),(R Z5011 u32 32),(R (R (R Z1143 u85 85) u88 88) u94 94),(R (R (R Z1143 u85 85) u88 88) u94 94)⟩,⟨(R u37 Z2287 37),(R (R Z6141 u44 44) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2890,Z7043,Z2890,Z2890⟩⟩,⟨⟨Z506,Z3858,Z506,Z506⟩,⟨(R u91 Z1392 91),Z5171,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2429,(R Z6580 u99 99),Z2429,Z2429⟩,⟨(R Z3099 u108 108),Z7170,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u30 Z681 30),Z4232,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z5427 u22 22) u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2585,Z6762,Z2585,Z2585⟩,⟨Z3264,Z7358,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3469,Z7756,(R u1 Z41 1)⟩,⟨Z932,Z4604,Z932,Z932⟩,⟨(R u57 Z2080 57),(R Z5996 u99 99),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2758,Z6926,Z2758,Z2758⟩⟩,⟨⟨(R Z326 u5 5),Z3713,(R (R Z7824 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R (R Z1195 u85 85) u88 88),(R Z5077 u32 32),(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨Z2329,Z6223,Z2329,Z2329⟩,⟨(R u121 Z2933 121),Z7063,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),Z3890,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1429 91),Z5191,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u16 Z2455 16),(R Z6608 u104 104),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u121 Z3142 121),Z7213,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z719 u80 80),(R Z4320 u22 22),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1763 u102 102),(R (R Z5469 u22 22) u56 56),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2618,Z6801,Z2618,Z2618⟩,⟨Z3300,(R Z7374 u104 104),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3521,(R (R Z7775 u99 99) u104 104),(R u1 Z89 1)⟩,⟨(R u24 Z990 24),Z4672,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z2140 u44 44),Z6020,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R Z2800 u102 102),(R (R (R Z7002 u44 44) u99 99) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3763,Z7846,(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5099 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2359,(R Z6370 u104 104),Z2359,Z2359⟩,⟨(R u57 Z2951 57),Z7131,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4126,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u30 Z1507 30),(R Z5317 u22 22),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2537,(R (R Z6644 u44 44) u108 108),Z2537,Z2537⟩,⟨Z3186,(R Z7264 u99 99),Z3186,Z3186⟩⟩,⟨⟨Z761,(R Z4368 u22 22),Z761,Z761⟩,⟨Z1837,(R Z5656 u32 32),Z1837,Z1837⟩,⟨Z2661,(R Z6852 u99 99),Z2661,Z2661⟩,⟨Z3316,(R Z7522 u99 99),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3578,(R Z7791 u99 99),(R Z164 u8 8)⟩,⟨Z1030,Z4905,Z1030,Z1030⟩,⟨Z2170,Z6088,Z2170,Z2170⟩,⟨Z2836,(R (R Z7018 u44 44) u108 108),Z2836,Z2836⟩⟩,⟨⟨Z472,Z3814,Z472,Z472⟩,⟨(R u27 Z1365 27),(R Z5141 u32 32),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2388,Z6547,Z2388,Z2388⟩,⟨Z2999,(R Z7147 u104 104),Z2999,Z2999⟩⟩,⟨⟨Z648,Z4170,Z648,Z648⟩,⟨(R u91 Z1585 91),Z5377,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2564,(R Z6739 u99 99),Z2564,Z2564⟩,⟨Z3233,Z7287,Z3233,Z3233⟩⟩,⟨⟨(R (R u16 (R Z798 u8 8) 16) u32 32),Z4464,(R (R u16 (R Z798 u8 8) 16) u32 32),(R (R u16 (R Z798 u8 8) 16) u32 32)⟩,⟨(R u101 Z1896 101),(R Z5745 u32 32),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2685,(R (R Z6868 u44 44) u108 108),Z2685,Z2685⟩,⟨Z3372,(R Z7543 u104 104),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R (R Z7549 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z830,(R Z4516 u32 32),Z830,Z830⟩,⟨(R u101 Z1902 101),Z5771,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2690,Z6874,Z2690,Z2690⟩⟩,⟨⟨(R u72 Z174 72),Z3603,(R Z7796 u99 99),(R u72 Z174 72)⟩,⟨(R Z1038 u88 88),(R Z4937 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2209,Z6106,Z2209,Z2209⟩,⟨Z2845,Z7026,Z2845,Z2845⟩⟩,⟨⟨Z483,Z3821,Z483,Z483⟩,⟨(R u91 Z1380 91),(R Z5146 u32 32),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z6558,Z2401,Z2401⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7153 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z668,Z4184,Z668,Z668⟩,⟨(R u91 Z1596 91),Z5388,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2571,Z6745,Z2571,Z2571⟩,⟨Z3240,(R Z7312 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3432,(R Z7745 u104 104),(R u65 Z30 65)⟩,⟨Z916,Z4564,Z916,Z916⟩,⟨Z2016,Z5943,Z2016,Z2016⟩,⟨(R u37 Z2714 37),(R Z6908 u99 99),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3668,(R Z7812 u104 104),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1148,(R Z5062 u32 32),Z1148,Z1148⟩,⟨Z2299,Z6147,Z2299,Z2299⟩,⟨(R (R Z2911 u88 88) u104 104),Z7048,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z511,Z3863,Z511,Z511⟩,⟨(R u27 Z1402 27),Z5177,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2434,(R Z6589 u99 99),Z2434,Z2434⟩,⟨Z3105,(R (R Z7181 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z686 16),(R Z4255 u22 22),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1712,(R (R Z5450 u22 22) u56 56),Z1712,Z1712⟩,⟨Z2590,(R (R Z6772 u44 44) u108 108),Z2590,Z2590⟩,⟨(R (R Z3288 u32 32) u56 56),(R (R (R Z7363 u44 44) u99 99) u108 108),(R (R Z3288 u32 32) u56 56),(R (R Z3288 u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3475,Z7763,(R u65 Z62 65)⟩,⟨(R u27 Z945 27),Z4620,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u121 Z2109 121),Z6005,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6951 u104 104),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z335 72),Z3722,(R (R Z7829 u44 44) u108 108),(R u72 Z335 72)⟩,⟨(R Z1200 u85 85),Z5083,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2342,(R Z6260 u99 99),Z2342,Z2342⟩,⟨(R u121 Z2940 121),(R Z7086 u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z560,Z4072,Z560,Z560⟩,⟨(R u30 (R u21 Z1456 21) 30),(R Z5215 u22 22),(R u30 (R u21 Z1456 21) 30),(R u30 (R u21 Z1456 21) 30)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),(R Z6614 u104 104),(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,⟨Z3155,Z7252,Z3155,Z3155⟩⟩,⟨⟨Z724,(R Z4330 u22 22),Z724,Z724⟩,⟨Z1788,(R (R Z5490 u22 22) u56 56),Z1788,Z1788⟩,⟨Z2642,(R (R Z6841 u44 44) u108 108),Z2642,Z2642⟩,⟨Z3305,(R (R Z7379 u44 44) u108 108),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3547,(R (R (R Z7780 u44 44) u99 99) u108 108),(R u1 Z101 1)⟩,⟨(R u24 Z1002 24),Z4692,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z2152,Z6037,Z2152,Z2152⟩,⟨Z2806,(R Z7007 u99 99),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z437 65),Z3783,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1319 30),(R Z5116 u32 32),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2368,Z6380,Z2368,Z2368⟩,⟨(R u121 Z2973 121),Z7136,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z621,Z4140,Z621,Z621⟩,⟨(R (R u30 (R Z1524 u22 22) 30) u32 32),(R Z5348 u56 56),(R (R u30 (R Z1524 u22 22) 30) u32 32),(R (R u30 (R Z1524 u22 22) 30) u32 32)⟩,⟨Z2551,Z6715,Z2551,Z2551⟩,⟨Z3198,(R Z7269 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z770,Z4396,Z770,Z770⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5714 u32 32),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2674,(R Z6857 u104 104),Z2674,Z2674⟩,⟨Z3322,(R (R Z7531 u99 99) u104 104),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3386,Z7556,(R u1 Z15 1)⟩,⟨(R u65 Z859 65),(R Z4528 u32 32),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 Z1960 37),(R Z5775 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2694,Z6879,Z2694,Z2694⟩⟩,⟨⟨Z181,Z3632,(R (R (R Z7800 u44 44) u104 104) u108 108),Z181⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R Z4955 u22 22) u32 32),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R Z2221 u99 99) u108 108),Z6130,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨Z2854,Z7030,Z2854,Z2854⟩⟩,⟨⟨Z491,Z3830,Z491,Z491⟩,⟨(R u91 Z1384 91),(R Z5153 u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2411,(R (R Z6570 u99 99) u104 104),Z2411,Z2411⟩,⟨Z3052,Z7159,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z672 16),Z4208,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z5405,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨Z2578,(R Z6755 u99 99),Z2578,Z2578⟩,⟨Z3251,Z7317,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3443,(R (R Z7749 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z922,(R Z4576 u56 56),Z922,Z922⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5966,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u101 Z2729 101),Z6912,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u72 Z287 72),Z3691,(R Z7817 u104 104),(R u72 Z287 72)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z5067,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z2311 101),Z6164,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2923 57),Z7052,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u27 Z528 27),Z3874,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1422 91),Z5182,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u16 Z2439 16),(R Z6598 u99 99),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨(R u57 Z3112 57),Z7185,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u30 Z690 30),Z4280,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z1735 u38 38),(R (R Z5457 u22 22) u32 32),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2594,Z6777,Z2594,Z2594⟩,⟨Z3293,(R Z7367 u99 99),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3495,Z7768,(R u65 Z66 65)⟩,⟨(R u91 Z971 91),Z4644,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2124,Z6012,Z2124,Z2124⟩,⟨Z2784,(R (R Z6994 u44 44) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3743,Z7833,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u32 32) u56 56),(R Z5090 u22 22),(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u32 32) u56 56),(R (R (R u24 (R (R Z1227 u8 8) u22 22) 24) u32 32) u56 56)⟩,⟨(R Z2351 u38 38),Z6282,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z2944 121),Z7090,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4088,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1489,(R Z5247 u32 32),Z1489,Z1489⟩,⟨Z2511,(R Z6626 u104 104),Z2511,Z2511⟩,⟨Z3172,(R (R Z7257 u99 99) u104 104),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z728 16),(R Z4344 u22 22),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨Z1822,(R Z5532 u32 32),Z1822,Z1822⟩,⟨Z2647,Z6845,Z2647,Z2647⟩,⟨Z3309,Z7385,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3564,(R Z7784 u99 99),(R u65 Z117 65)⟩,⟨(R u24 Z1007 24),Z4708,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2163,(R Z6072 u104 104),Z2163,Z2163⟩,⟨Z2826,(R Z7011 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z450 65),Z3791,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1353,Z5131,Z1353,Z1353⟩,⟨(R Z2377 u102 102),(R Z6534 u99 99),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u121 Z2977 121),(R Z7140 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4152,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u27 Z1565 27),(R Z5363 u32 32),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2555,Z6726,Z2555,Z2555⟩,⟨(R Z3207 u94 94),(R (R Z7274 u44 44) u108 108),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R Z774 u80 80),Z4416,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u37 Z1880 37),(R Z5733 u32 32),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2678,(R Z6861 u104 104),Z2678,Z2678⟩,⟨Z3341,(R Z7535 u99 99),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3408,(R Z7736 u99 99),(R u65 Z19 65)⟩,⟨Z898,(R (R Z4540 u32 32) u56 56),Z898,Z898⟩,⟨(R u37 Z1970 37),(R Z5783 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2698,(R Z6892 u99 99),Z2698,Z2698⟩⟩,⟨⟨Z187,Z3639,(R Z7804 u104 104),Z187⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z5005 u32 32),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z2281 37),(R Z6136 u99 99),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z2858,Z7034,Z2858,Z2858⟩⟩,⟨⟨Z499,Z3840,Z499,Z499⟩,⟨(R u91 Z1389 91),Z5162,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2418,(R Z6577 u99 99),Z2418,Z2418⟩,⟨(R Z3076 u44 44),Z7165,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u30 Z677 30),Z4220,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),(R Z5413 u56 56),(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨Z2582,Z6759,Z2582,Z2582⟩,⟨Z3260,(R (R Z7355 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3449,(R (R Z7753 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z929,Z4592,Z929,Z929⟩,⟨(R u57 Z2070 57),Z5976,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u101 Z2740 101),(R Z6923 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3707,(R (R Z7821 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R u21 Z1164 21),Z5072,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z2320 101),(R Z6202 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2930 121),(R Z7060 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z541 91),Z3883,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1426 91),(R Z5188 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2449,(R (R (R Z6603 u44 44) u104 104) u108 108),Z2449,Z2449⟩,⟨(R u121 Z3136 121),(R Z7207 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z706,Z4304,Z706,Z706⟩,⟨(R Z1760 u102 102),(R (R Z5462 u22 22) u32 32),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2606,(R Z6798 u104 104),Z2606,Z2606⟩,⟨Z3297,(R Z7371 u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3515,(R (R Z7772 u99 99) u104 104),(R u65 Z70 65)⟩,⟨(R u91 Z982 91),(R Z4660 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z2137,Z6016,Z2137,Z2137⟩,⟨Z2792,Z6999,Z2792,Z2792⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3749,Z7839,(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5095 u22 22),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2355 u38 38),Z6362,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2948 57),(R Z7128 u99 99),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z593,Z4112,Z593,Z593⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z5313 u22 22),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u121 Z2525 121),(R (R Z6632 u44 44) u108 108),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R u30 Z3177 30),(R Z7261 u99 99),(R u30 Z3177 30),(R u30 Z3177 30)⟩⟩,⟨⟨(R u16 Z733 16),(R Z4360 u22 22),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨Z1830,(R Z5602 u32 32),Z1830,Z1830⟩,⟨Z2655,(R (R (R Z6849 u44 44) u99 99) u108 108),Z2655,Z2655⟩,⟨Z3313,Z7393,Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z161,Z3574,(R Z7788 u99 99),Z161⟩,⟨Z1019,Z4724,Z1019,Z1019⟩,⟨(R Z2167 u108 108),(R (R Z6076 u44 44) u108 108),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R Z2831 u56 56),(R Z7015 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z463,Z3810,Z463,Z463⟩,⟨Z1357,Z5137,Z1357,Z1357⟩,⟨Z2382,(R (R Z6544 u44 44) u108 108),Z2382,Z2382⟩,⟨(R u121 Z2981 121),(R Z7144 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4162,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u27 Z1572 27),(R Z5371 u32 32),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2561,Z6732,Z2561,Z2561⟩,⟨Z3211,Z7280,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z781 16),Z4448,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5737 u32 32),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2682,(R (R Z6865 u44 44) u108 108),Z2682,Z2682⟩,⟨Z3355,(R Z7540 u104 104),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R (R (R Z7741 u44 44) u104 104) u108 108),(R u65 Z25 65)⟩,⟨(R Z909 u22 22),(R Z4548 u32 32),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u37 Z1974 37),Z5854,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2706 37),Z6897,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3649,(R Z7808 u104 104),(R u101 (R u65 Z238 65) 101)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5017 u56 56),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u37 Z2290 37),(R (R Z6142 u44 44) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z2896,(R Z7044 u99 99),Z2896,Z2896⟩⟩,⟨⟨Z507,Z3859,Z507,Z507⟩,⟨(R u91 Z1393 91),Z5172,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2430,(R Z6583 u99 99),Z2430,Z2430⟩,⟨Z3100,Z7174,Z3100,Z3100⟩⟩,⟨⟨(R u16 Z682 16),(R Z4240 u56 56),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z5432 u22 22) u32 32),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2586,Z6765,Z2586,Z2586⟩,⟨Z3265,Z7359,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3470,Z7757,(R u1 Z42 1)⟩,⟨Z933,(R Z4608 u56 56),Z933,Z933⟩,⟨(R u121 Z2093 121),(R Z5998 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6927,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z331 72),Z3716,(R (R Z7825 u44 44) u108 108),(R u72 Z331 72)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5078,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z2330,Z6224,Z2330,Z2330⟩,⟨(R u121 Z2934 121),Z7064,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3891,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1430 91),Z5192,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,(R Z6609 u104 104),Z2464,Z2464⟩,⟨(R u121 Z3143 121),(R Z7248 u99 99),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z4322 u22 22),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1773,(R Z5481 u22 22),Z1773,Z1773⟩,⟨Z2621,Z6803,Z2621,Z2621⟩,⟨Z3301,(R Z7375 u104 104),Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3524,(R (R (R Z7776 u44 44) u99 99) u108 108),(R u1 Z90 1)⟩,⟨(R u24 Z995 24),Z4676,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z2141 u44 44),Z6021,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R Z2802 u102 102),(R Z7003 u99 99),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u1 Z417 1),Z3769,Z7848,(R u1 Z417 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5100 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2361,(R Z6372 u104 104),Z2361,Z2361⟩,⟨(R u57 Z2952 57),Z7132,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4128,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u30 Z1510 30),(R Z5320 u22 22),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2541,Z6660,Z2541,Z2541⟩,⟨Z3187,(R (R (R Z7265 u44 44) u104 104) u108 108),Z3187,Z3187⟩⟩,⟨⟨Z764,(R Z4380 u32 32),Z764,Z764⟩,⟨Z1860,(R Z5657 u32 32),Z1860,Z1860⟩,⟨Z2662,(R Z6853 u99 99),Z2662,Z2662⟩,⟨Z3317,(R Z7523 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3579,(R Z7792 u99 99),(R Z166 u8 8)⟩,⟨Z1031,(R Z4906 u22 22),Z1031,Z1031⟩,⟨Z2181,Z6092,Z2181,Z2181⟩,⟨Z2837,(R (R Z7019 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z475,Z3816,Z475,Z475⟩,⟨(R u27 Z1372 27),(R Z5142 u32 32),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2389,Z6550,Z2389,Z2389⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7149 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z654,(R Z4176 u56 56),Z654,Z654⟩,⟨(R u91 Z1586 91),(R Z5378 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2565,(R Z6740 u104 104),Z2565,Z2565⟩,⟨Z3234,Z7288,Z3234,Z3234⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4468,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 Z1897 101),(R (R Z5747 u32 32) u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2686,Z6869,Z2686,Z2686⟩,⟨Z3373,(R Z7544 u104 104),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R (R Z7550 u44 44) u108 108),(R u1 Z6 1)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4520 u32 32),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R u101 Z1904 101) u102 102),Z5772,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2691,Z6875,Z2691,Z2691⟩⟩,⟨⟨Z175,Z3604,(R (R (R Z7797 u44 44) u104 104) u108 108),Z175⟩,⟨(R Z1040 u88 88),(R Z4948 u56 56),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z2217 u99 99) u108 108),Z6114,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨Z2847,Z7027,Z2847,Z2847⟩⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,⟨(R u91 Z1381 91),Z5150,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2402,Z6559,Z2402,Z2402⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7154 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z669,Z4188,Z669,Z669⟩,⟨(R u91 Z1597 91),Z5401,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2573,Z6748,Z2573,Z2573⟩,⟨Z3245,(R (R Z7313 u44 44) u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R Z7746 u104 104),(R u65 Z31 65)⟩,⟨Z918,Z4568,Z918,Z918⟩,⟨(R (R Z2032 u38 38) u56 56),Z5961,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6909 u104 104),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3670,(R Z7813 u104 104),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨(R u24 (R u21 Z1149 21) 24),Z5064,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u101 Z2304 101),Z6154,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2914 57),Z7049,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z512,Z3864,Z512,Z512⟩,⟨(R u27 Z1403 27),Z5178,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2435,(R Z6590 u99 99),Z2435,Z2435⟩,⟨(R u57 Z3106 57),Z7182,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u30 (R u16 Z687 16) 30),(R Z4256 u22 22),(R u30 (R u16 Z687 16) 30),(R u30 (R u16 Z687 16) 30)⟩,⟨Z1726,(R (R Z5454 u22 22) u32 32),Z1726,Z1726⟩,⟨Z2591,Z6773,Z2591,Z2591⟩,⟨(R (R Z3290 u32 32) u56 56),(R Z7364 u99 99),(R (R Z3290 u32 32) u56 56),(R (R Z3290 u32 32) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z7764,(R u65 Z63 65)⟩,⟨(R u27 Z951 27),Z4624,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z2112,Z6006,Z2112,Z2112⟩,⟨Z2780,(R (R Z6952 u44 44) u108 108),Z2780,Z2780⟩⟩,⟨⟨(R u72 Z336 72),Z3724,(R (R Z7830 u44 44) u108 108),(R u72 Z336 72)⟩,⟨(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u32 32),(R Z5084 u56 56),(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u32 32),(R (R u24 (R (R Z1222 u8 8) u22 22) 24) u32 32)⟩,⟨Z2345,(R Z6262 u104 104),Z2345,Z2345⟩,⟨(R u121 Z2941 121),(R Z7087 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z565,(R Z4078 u32 32),Z565,Z565⟩,⟨(R u30 Z1457 30),(R (R Z5218 u22 22) u56 56),(R u30 Z1457 30),(R u30 Z1457 30)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),(R Z6616 u104 104),(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,⟨Z3158,Z7253,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z725 16),(R Z4332 u22 22),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨Z1818,(R Z5493 u22 22),Z1818,Z1818⟩,⟨(R Z2644 u99 99),Z6842,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3306,(R (R Z7380 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3548,(R (R (R Z7781 u44 44) u99 99) u108 108),(R u1 Z103 1)⟩,⟨Z1003,(R Z4696 u56 56),Z1003,Z1003⟩,⟨Z2160,Z6040,Z2160,Z2160⟩,⟨Z2817,(R Z7008 u99 99),Z2817,Z2817⟩⟩,⟨⟨(R u65 Z441 65),Z3784,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u30 Z1324 30),(R Z5123 u56 56),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2371,Z6386,Z2371,Z2371⟩,⟨(R u121 Z2974 121),(R (R Z7137 u99 99) u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z630,Z4144,Z630,Z630⟩,⟨(R (R u30 (R Z1526 u22 22) 30) u32 32),(R Z5352 u32 32),(R (R u30 (R Z1526 u22 22) 30) u32 32),(R (R u30 (R Z1526 u22 22) 30) u32 32)⟩,⟨Z2552,Z6721,Z2552,Z2552⟩,⟨Z3201,(R Z7270 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z771 u80 80),Z4400,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z5716 u32 32),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2675,(R Z6858 u104 104),Z2675,Z2675⟩,⟨Z3326,(R (R (R Z7532 u44 44) u99 99) u108 108),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3388,(R (R Z7733 u99 99) u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z866 65),(R Z4532 u32 32),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 Z1961 37),Z5776,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2695,Z6880,Z2695,Z2695⟩⟩,⟨⟨(R u72 Z184 72),Z3633,(R (R (R Z7801 u44 44) u104 104) u108 108),(R u72 Z184 72)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4957 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R Z2222 u99 99),Z6131,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨Z2855,Z7031,Z2855,Z2855⟩⟩,⟨⟨Z495,Z3833,Z495,Z495⟩,⟨(R u91 Z1385 91),Z5154,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2414,(R (R Z6572 u99 99) u104 104),Z2414,Z2414⟩,⟨(R Z3073 u44 44),Z7160,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R u16 Z673 16),(R Z4210 u32 32),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5408 u56 56),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2579,(R Z6756 u104 104),Z2579,Z2579⟩,⟨Z3257,Z7318,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z35,Z3445,(R (R Z7750 u44 44) u108 108),Z35⟩,⟨Z924,Z4580,Z924,Z924⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5973,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u101 Z2732 101),Z6914,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z298 u102 102),Z3692,(R (R Z7818 u44 44) u108 108),(R Z298 u102 102)⟩,⟨(R u24 Z1154 24),(R Z5069 u56 56),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z2313 101),Z6194,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2924 57),Z7054,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u27 Z531 27),Z3875,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1423 91),(R Z5183 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2443,(R Z6600 u99 99),Z2443,Z2443⟩,⟨(R u57 Z3117 57),Z7186,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u30 Z691 30),Z4292,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1737 u38 38),(R (R Z5458 u22 22) u32 32),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2597,Z6778,Z2597,Z2597⟩,⟨Z3294,(R Z7368 u99 99),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3496,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),(R u65 Z67 65)⟩,⟨(R u91 Z973 91),Z4648,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z2126,Z6013,Z2126,Z2126⟩,⟨Z2786,Z6996,Z2786,Z2786⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z3745,Z7836,(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1254,(R (R Z5091 u22 22) u32 32),Z1254,Z1254⟩,⟨Z2352,Z6284,Z2352,Z2352⟩,⟨(R u121 Z2945 121),Z7091,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z577 16),Z4092,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1494 u85 85) u94 94),Z5248,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u121 Z2516 121),(R Z6628 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u30 Z3173 30),(R (R (R Z7258 u44 44) u99 99) u108 108),(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨(R u16 Z729 16),(R Z4348 u22 22),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1824,(R Z5536 u32 32),Z1824,Z1824⟩,⟨Z2649,Z6846,Z2649,Z2649⟩,⟨Z3310,Z7388,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,(R Z7785 u99 99),(R u65 Z125 65)⟩,⟨(R u24 Z1008 24),(R Z4712 u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R Z2164 u108 108),(R (R Z6073 u44 44) u108 108),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R Z2827 u56 56),(R Z7012 u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z455,Z3792,Z455,Z455⟩,⟨(R Z1354 u94 94),Z5132,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2379 u102 102),(R Z6536 u99 99),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u121 Z2978 121),(R Z7141 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4154,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1566 27),(R Z5366 u32 32),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2557,Z6728,Z2557,Z2557⟩,⟨(R Z3208 u94 94),(R (R Z7275 u44 44) u108 108),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4428 u32 32),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u37 Z1882 37),(R (R Z5734 u32 32) u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2679,(R Z6862 u104 104),Z2679,Z2679⟩,⟨Z3351,(R Z7537 u99 99),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z7737 u99 99),(R u65 Z21 65)⟩,⟨(R Z904 u22 22),(R Z4542 u32 32),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u37 Z1971 37),(R Z5784 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2699,(R Z6893 u104 104),Z2699,Z2699⟩⟩,⟨⟨Z191,Z3641,(R Z7805 u104 104),Z191⟩,⟨Z1140,(R (R Z5008 u32 32) u56 56),Z1140,Z1140⟩,⟨(R u37 Z2284 37),(R Z6138 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z2886,Z7037,Z2886,Z2886⟩⟩,⟨⟨Z501,Z3841,Z501,Z501⟩,⟨(R u91 Z1390 91),Z5165,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2424,(R Z6578 u99 99),Z2424,Z2424⟩,⟨Z3089,Z7167,Z3089,Z3089⟩⟩,⟨⟨Z678,Z4224,Z678,Z678⟩,⟨Z1659,(R (R Z5420 u22 22) u32 32),Z1659,Z1659⟩,⟨Z2583,Z6760,Z2583,Z2583⟩,⟨Z3262,Z7356,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3463,Z7754,(R u1 Z39 1)⟩,⟨Z930,Z4596,Z930,Z930⟩,⟨(R u57 Z2074 57),Z5990,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R Z2748 u85 85),(R Z6924 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3708,(R (R Z7822 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨Z1193,Z5075,Z1193,Z1193⟩,⟨(R u101 Z2322 101),(R Z6204 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2931 121),(R (R Z7061 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z544 91),Z3885,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1427 91),(R Z5189 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u16 Z2450 16),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u121 Z3137 121),(R (R Z7208 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z715,Z4308,Z715,Z715⟩,⟨(R Z1761 u102 102),(R (R Z5463 u22 22) u32 32),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2613,(R (R Z6799 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3298,(R Z7372 u104 104),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R (R Z7773 u99 99) u104 104),(R u65 Z71 65)⟩,⟨Z985,Z4664,Z985,Z985⟩,⟨(R Z2138 u44 44),Z6017,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2794,Z7000,Z2794,Z2794⟩⟩,⟨⟨Z406,Z3750,Z7842,Z406⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5096 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2356,(R Z6366 u99 99),Z2356,Z2356⟩,⟨(R u57 Z2949 57),(R Z7129 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z605,Z4116,Z605,Z605⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5315 u22 22),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u121 Z2529 121),(R (R Z6636 u44 44) u108 108),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u30 Z3178 30),(R Z7262 u99 99),(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z739,(R Z4362 u22 22),Z739,Z739⟩,⟨Z1831,(R Z5613 u56 56),Z1831,Z1831⟩,⟨Z2656,(R Z6850 u99 99),Z2656,Z2656⟩,⟨Z3314,Z7395,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3575,(R Z7789 u99 99),(R Z162 u8 8)⟩,⟨Z1025,Z4728,Z1025,Z1025⟩,⟨Z2168,Z6080,Z2168,Z2168⟩,⟨Z2833,(R (R Z7016 u44 44) u108 108),Z2833,Z2833⟩⟩,⟨⟨Z469,Z3811,Z469,Z469⟩,⟨(R Z1358 u94 94),(R Z5138 u32 32),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2383,Z6545,Z2383,Z2383⟩,⟨(R u121 Z2982 121),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z645,Z4164,Z645,Z645⟩,⟨(R u91 Z1580 91),Z5375,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2562,Z6734,Z2562,Z2562⟩,⟨Z3219,Z7284,Z3219,Z3219⟩⟩,⟨⟨(R u16 Z784 16),(R Z4456 u56 56),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u101 Z1894 101),(R (R Z5739 u32 32) u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2683,(R (R Z6866 u44 44) u108 108),Z2683,Z2683⟩,⟨Z3357,(R Z7541 u104 104),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R Z7742 u104 104),(R u65 Z26 65)⟩,⟨Z910,(R Z4552 u32 32),Z910,Z910⟩,⟨(R u101 Z1998 101),(R Z5857 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u37 Z2708 37),Z6898,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z247,Z3661,(R Z7809 u104 104),Z247⟩,⟨(R (R (R Z1145 u85 85) u88 88) u94 94),(R Z5038 u56 56),(R (R (R Z1145 u85 85) u88 88) u94 94),(R (R (R Z1145 u85 85) u88 88) u94 94)⟩,⟨(R u37 Z2291 37),(R (R Z6143 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7045 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z508,Z3860,Z508,Z508⟩,⟨(R u27 Z1396 27),(R Z5174 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2431,(R Z6584 u99 99),Z2431,Z2431⟩,⟨(R Z3101 u108 108),Z7178,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u30 (R u16 Z683 16) 30),Z4244,(R u30 (R u16 Z683 16) 30),(R u30 (R u16 Z683 16) 30)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z5439 u22 22) u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2587,Z6769,Z2587,Z2587⟩,⟨Z3267,Z7360,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3471,Z7759,(R u1 Z43 1)⟩,⟨Z934,Z4612,Z934,Z934⟩,⟨(R u121 Z2096 121),(R Z6000 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6928,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z332 72),Z3718,(R (R Z7826 u44 44) u108 108),(R u72 Z332 72)⟩,⟨(R (R Z1197 u85 85) u88 88),Z5079,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2332,Z6238,Z2332,Z2332⟩,⟨(R u121 Z2935 121),Z7065,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4052,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1447,(R Z5193 u22 22),Z1447,Z1447⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6610 u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u121 Z3144 121),(R Z7249 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4324 u22 22),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1782,(R Z5487 u22 22),Z1782,Z1782⟩,⟨Z2627,Z6804,Z2627,Z2627⟩,⟨Z3302,(R Z7376 u104 104),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3525,(R (R (R Z7777 u44 44) u99 99) u108 108),(R u1 Z91 1)⟩,⟨(R u24 Z996 24),(R Z4680 u56 56),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z2143 u44 44),Z6022,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R Z2803 u102 102),(R Z7004 u99 99),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3775,Z7849,(R u1 Z424 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5101 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2362,(R (R Z6373 u44 44) u108 108),Z2362,Z2362⟩,⟨(R u57 Z2953 57),Z7133,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4130 u22 22),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u30 Z1519 30),(R (R Z5323 u22 22) u56 56),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2542,Z6680,Z2542,Z2542⟩,⟨Z3192,(R Z7266 u104 104),Z3192,Z3192⟩⟩,⟨⟨Z765,Z4384,Z765,Z765⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R Z5659 u32 32) u56 56),(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2663,(R Z6854 u99 99),Z2663,Z2663⟩,⟨Z3319,(R (R Z7524 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3598,(R Z7793 u99 99),(R Z167 u8 8)⟩,⟨Z1035,(R Z4910 u32 32),Z1035,Z1035⟩,⟨Z2188,Z6101,Z2188,Z2188⟩,⟨Z2839,(R (R Z7020 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z478,Z3817,Z478,Z478⟩,⟨(R u27 Z1377 27),(R Z5143 u32 32),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2392,Z6554,Z2392,Z2392⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7150 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z656,Z4178,Z656,Z656⟩,⟨(R u91 Z1590 91),Z5379,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2567,(R (R Z6741 u44 44) u108 108),Z2567,Z2567⟩,⟨Z3235,Z7290,Z3235,Z3235⟩⟩,⟨⟨(R (R u16 (R Z801 u8 8) 16) u32 32),(R Z4472 u32 32),(R (R u16 (R Z801 u8 8) 16) u32 32),(R (R u16 (R Z801 u8 8) 16) u32 32)⟩,⟨(R u101 Z1898 101),(R (R Z5748 u32 32) u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2687,Z6870,Z2687,Z2687⟩,⟨Z3375,(R (R Z7546 u44 44) u108 108),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3384,Z7552,(R u1 Z9 1)⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z4524 u32 32),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1958,Z5773,Z1958,Z1958⟩,⟨Z2692,Z6876,Z2692,Z2692⟩⟩,⟨⟨Z176,Z3613,(R (R (R Z7798 u44 44) u104 104) u108 108),Z176⟩,⟨(R Z1041 u88 88),(R Z4952 u22 22),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z2219 u108 108),Z6116,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2850,Z7028,Z2850,Z2850⟩⟩,⟨⟨Z485,Z3824,Z485,Z485⟩,⟨(R u91 Z1382 91),Z5151,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2404,Z6562,Z2404,Z2404⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7155 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z670,(R Z4196 u22 22),Z670,Z670⟩,⟨(R u91 Z1598 91),Z5403,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2574,Z6750,Z2574,Z2574⟩,⟨Z3246,Z7314,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R Z7747 u104 104),(R u65 Z32 65)⟩,⟨Z920,Z4572,Z920,Z920⟩,⟨(R (R Z2033 u8 8) u38 38),Z5963,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6910 u44 44) u108 108),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨(R u72 Z284 72),Z3689,(R Z7815 u104 104),(R u72 Z284 72)⟩,⟨(R u24 (R u21 Z1150 21) 24),Z5065,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u101 Z2307 101),Z6158,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2916 57),Z7050,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),(R Z5179 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2437,(R Z6591 u99 99),Z2437,Z2437⟩,⟨(R u57 Z3110 57),Z7183,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4272 u32 32),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1733 u38 38),(R (R Z5455 u22 22) u32 32),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2592,Z6775,Z2592,Z2592⟩,⟨Z3291,(R Z7365 u99 99),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,Z7765,(R u65 Z64 65)⟩,⟨(R u27 Z954 27),Z4628,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2117,Z6007,Z2117,Z2117⟩,⟨Z2781,(R Z6992 u99 99),Z2781,Z2781⟩⟩,⟨⟨Z352,Z3739,(R (R Z7831 u44 44) u108 108),Z352⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),Z5085,(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨Z2348,(R Z6263 u104 104),Z2348,Z2348⟩,⟨(R u121 Z2942 121),(R (R Z7088 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4080 u32 32),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u21 Z1461 21),(R Z5221 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u57 Z2490 57),(R Z6618 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u30 Z3167 30),Z7254,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨(R u16 Z726 16),(R Z4336 u22 22),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1819,(R Z5510 u32 32),Z1819,Z1819⟩,⟨(R Z2645 u99 99),Z6843,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3307,(R (R Z7381 u44 44) u108 108),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3550,(R Z7782 u99 99),(R u65 Z115 65)⟩,⟨Z1005,Z4700,Z1005,Z1005⟩,⟨Z2161,(R Z6068 u99 99),Z2161,Z2161⟩,⟨Z2823,(R (R (R Z7009 u44 44) u104 104) u108 108),Z2823,Z2823⟩⟩,⟨⟨(R u65 Z443 65),Z3786,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1331,(R Z5127 u32 32),Z1331,Z1331⟩,⟨Z2374,Z6394,Z2374,Z2374⟩,⟨(R u121 Z2975 121),(R (R (R Z7138 u44 44) u99 99) u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z634,(R Z4148 u32 32),Z634,Z634⟩,⟨Z1553,Z5353,Z1553,Z1553⟩,⟨Z2553,(R Z6723 u104 104),Z2553,Z2553⟩,⟨Z3205,(R Z7271 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R Z772 u80 80),(R Z4408 u56 56),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u37 Z1878 37),(R Z5730 u32 32),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2676,(R Z6859 u104 104),Z2676,Z2676⟩,⟨Z3327,(R Z7533 u99 99),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3390,(R (R (R Z7734 u44 44) u99 99) u108 108),(R u1 Z17 1)⟩,⟨(R Z878 u85 85),(R Z4536 u32 32),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 Z1962 37),(R Z5779 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2696,Z6881,Z2696,Z2696⟩⟩,⟨⟨(R u72 Z185 72),Z3635,(R (R (R Z7802 u44 44) u104 104) u108 108),(R u72 Z185 72)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4959 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2276,Z6132,Z2276,Z2276⟩,⟨Z2856,Z7032,Z2856,Z2856⟩⟩,⟨⟨Z497,Z3835,Z497,Z497⟩,⟨(R u91 Z1387 91),Z5159,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2415,(R (R (R Z6574 u44 44) u99 99) u108 108),Z2415,Z2415⟩,⟨Z3074,Z7161,Z3074,Z3074⟩⟩,⟨⟨(R u30 (R u16 Z674 16) 30),(R Z4212 u32 32),(R u30 (R u16 Z674 16) 30),(R u30 (R u16 Z674 16) 30)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z5409,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨Z2580,(R (R Z6757 u44 44) u108 108),Z2580,Z2580⟩,⟨Z3258,(R Z7353 u99 99),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3446,(R (R Z7751 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z926,Z4584,Z926,Z926⟩,⟨Z2064,Z5974,Z2064,Z2064⟩,⟨(R u101 Z2734 101),Z6915,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z300,Z3694,(R (R Z7819 u44 44) u108 108),Z300⟩,⟨(R u24 Z1157 24),Z5070,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u101 Z2316 101),Z6196,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2926 57),Z7058,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u27 Z532 27),Z3880,(R u27 Z532 27),(R u27 Z532 27)⟩,⟨(R u91 Z1424 91),Z5184,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u16 Z2444 16),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨(R u57 Z3118 57),Z7205,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z702,Z4296,Z702,Z702⟩,⟨Z1752,(R (R (R Z5460 u22 22) u32 32) u56 56),Z1752,Z1752⟩,⟨Z2600,Z6796,Z2600,Z2600⟩,⟨Z3295,(R Z7369 u99 99),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3509,(R (R Z7770 u99 99) u104 104),(R u65 Z68 65)⟩,⟨(R u91 Z977 91),Z4652,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z2134,Z6014,Z2134,Z2134⟩,⟨Z2788,Z6997,Z2788,Z2788⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3746,Z7837,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5092 u22 22),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2353 u38 38),Z6286,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z2946,Z7092,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z582 16),Z4100,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5261 u32 32),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u121 Z2519 121),(R (R Z6629 u44 44) u108 108),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R u30 Z3174 30),(R Z7259 u99 99),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨(R u16 Z731 16),(R Z4352 u22 22),(R u16 Z731 16),(R u16 Z731 16)⟩,⟨Z1825,(R Z5587 u32 32),Z1825,Z1825⟩,⟨Z2650,Z6847,Z2650,Z2650⟩,⟨Z3311,Z7389,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3568,(R Z7786 u99 99),(R u65 Z126 65)⟩,⟨Z1013,(R Z4716 u56 56),Z1013,Z1013⟩,⟨(R Z2165 u108 108),(R (R Z6074 u44 44) u108 108),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R Z2829 u56 56),(R Z7013 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z459,Z3795,Z459,Z459⟩,⟨(R Z1355 u94 94),(R Z5134 u56 56),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2380 u102 102),(R Z6538 u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u121 Z2979 121),(R Z7142 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4156,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u27 Z1570 27),(R Z5367 u32 32),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2558,Z6729,Z2558,Z2558⟩,⟨(R Z3209 u94 94),(R (R Z7276 u44 44) u108 108),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z776,Z4432,Z776,Z776⟩,⟨(R u37 Z1883 37),(R Z5735 u32 32),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2680,(R (R Z6863 u44 44) u108 108),Z2680,Z2680⟩,⟨Z3352,(R Z7538 u99 99),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R Z7739 u99 99),(R u65 Z22 65)⟩,⟨(R Z906 u22 22),(R Z4544 u32 32),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u37 Z1972 37),(R Z5839 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2700,(R (R Z6894 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3642,(R Z7806 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R (R (R Z1142 u85 85) u88 88) u94 94),(R Z5010 u32 32),(R (R (R Z1142 u85 85) u88 88) u94 94),(R (R (R Z1142 u85 85) u88 88) u94 94)⟩,⟨(R u37 Z2285 37),(R Z6140 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z2887,Z7039,Z2887,Z2887⟩⟩,⟨⟨Z504,Z3854,Z504,Z504⟩,⟨(R u91 Z1391 91),(R Z5168 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2427,(R Z6579 u99 99),Z2427,Z2427⟩,⟨Z3096,Z7168,Z3096,Z3096⟩⟩,⟨⟨(R u30 Z679 30),Z4228,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5424 u22 22),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2584,Z6761,Z2584,Z2584⟩,⟨Z3263,Z7357,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,Z7755,(R u1 Z40 1)⟩,⟨Z931,Z4600,Z931,Z931⟩,⟨(R u57 Z2076 57),(R Z5994 u99 99),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2753,(R (R Z6925 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3712,(R (R Z7823 u44 44) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨Z1194,Z5076,Z1194,Z1194⟩,⟨Z2325,Z6210,Z2325,Z2325⟩,⟨(R u121 Z2932 121),Z7062,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),Z3888,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1428 91),Z5190,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u16 Z2451 16),(R Z6606 u104 104),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u121 Z3138 121),Z7209,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4312,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1762,(R Z5466 u22 22),Z1762,Z1762⟩,⟨Z2616,Z6800,Z2616,Z2616⟩,⟨Z3299,(R Z7373 u104 104),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z88,Z3519,(R (R Z7774 u99 99) u104 104),Z88⟩,⟨Z989,Z4668,Z989,Z989⟩,⟨(R Z2139 u44 44),Z6019,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨Z2797,(R (R Z7001 u99 99) u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z408 1),Z3756,Z7843,(R u1 Z408 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5098 u22 22) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2358,(R Z6368 u99 99),Z2358,Z2358⟩,⟨(R u57 Z2950 57),(R (R Z7130 u44 44) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4124,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u30 Z1506 30),(R (R Z5316 u22 22) u32 32),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u121 Z2532 121),(R (R Z6640 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3179,(R Z7263 u99 99),Z3179,Z3179⟩⟩,⟨⟨Z750,(R Z4364 u22 22),Z750,Z750⟩,⟨Z1834,(R Z5653 u32 32),Z1834,Z1834⟩,⟨Z2657,(R Z6851 u99 99),Z2657,Z2657⟩,⟨Z3315,Z7397,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3577,(R Z7790 u99 99),(R Z163 u8 8)⟩,⟨Z1029,Z4732,Z1029,Z1029⟩,⟨(R Z2169 u108 108),Z6084,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨Z2834,(R (R Z7017 u44 44) u108 108),Z2834,Z2834⟩⟩,⟨⟨Z471,Z3813,Z471,Z471⟩,⟨(R u27 Z1363 27),(R Z5140 u32 32),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2385,Z6546,Z2385,Z2385⟩,⟨Z2998,(R Z7146 u104 104),Z2998,Z2998⟩⟩,⟨⟨Z647,Z4168,Z647,Z647⟩,⟨(R u91 Z1584 91),Z5376,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2563,Z6738,Z2563,Z2563⟩,⟨Z3232,Z7285,Z3232,Z3232⟩⟩,⟨⟨(R u16 Z790 16),Z4460,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u101 Z1895 101),(R (R Z5743 u32 32) u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2684,(R (R Z6867 u44 44) u108 108),Z2684,Z2684⟩,⟨Z3359,(R Z7542 u104 104),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,(R Z7743 u104 104),(R u65 Z27 65)⟩,⟨Z911,Z4556,Z911,Z911⟩,⟨(R u101 Z1999 101),(R Z5863 u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z6901,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3663,(R Z7810 u104 104),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z5058 u22 22),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u37 Z2294 37),(R (R Z6144 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7046 u44 44) u108 108),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z509,Z3861,Z509,Z509⟩,⟨(R u27 Z1397 27),Z5175,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2432,(R Z6586 u99 99),Z2432,Z2432⟩,⟨(R Z3102 u108 108),(R Z7179 u99 99),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u16 Z684 16),Z4248,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5443 u22 22) u32 32),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2588,(R Z6770 u99 99),Z2588,Z2588⟩,⟨Z3270,Z7361,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3472,Z7760,(R u1 Z44 1)⟩,⟨Z935,Z4614,Z935,Z935⟩,⟨(R u121 Z2102 121),(R (R Z6002 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6930,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z333 72),Z3719,(R (R Z7827 u44 44) u108 108),(R u72 Z333 72)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5081,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2335,Z6254,Z2335,Z2335⟩,⟨(R u121 Z2937 121),Z7066,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4064 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u30 Z1450 30),(R (R Z5211 u22 22) u32 32),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),(R Z6611 u104 104),(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,⟨(R u121 Z3149 121),(R (R Z7250 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4326 u22 22) u32 32),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1786,(R Z5488 u22 22),Z1786,Z1786⟩,⟨Z2633,(R Z6839 u99 99),Z2633,Z2633⟩,⟨Z3303,(R (R Z7377 u44 44) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3545,(R (R (R Z7778 u44 44) u99 99) u108 108),(R u1 Z92 1)⟩,⟨(R u24 Z1000 24),Z4684,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z2148,Z6023,Z2148,Z2148⟩,⟨(R Z2804 u102 102),(R Z7005 u99 99),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z429,Z3776,Z429,Z429⟩,⟨Z1307,(R Z5104 u32 32),Z1307,Z1307⟩,⟨Z2365,(R (R Z6374 u44 44) u108 108),Z2365,Z2365⟩,⟨(R u57 Z2954 57),Z7134,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R Z4132 u22 22),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R u30 (R Z1521 u22 22) 30) u32 32),(R Z5341 u32 32),(R (R u30 (R Z1521 u22 22) 30) u32 32),(R (R u30 (R Z1521 u22 22) 30) u32 32)⟩,⟨Z2544,Z6692,Z2544,Z2544⟩,⟨Z3195,(R Z7267 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z766,Z4388,Z766,Z766⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5710 u32 32),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2667,(R Z6855 u99 99),Z2667,Z2667⟩,⟨Z3320,Z7525,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3599,(R Z7794 u99 99),(R u72 Z172 72)⟩,⟨(R Z1036 u88 88),Z4914,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2193 u44 44),Z6103,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2840,(R (R Z7021 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z480,Z3818,Z480,Z480⟩,⟨(R u91 Z1378 91),(R (R Z5144 u32 32) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2394,Z6556,Z2394,Z2394⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7151 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z665,Z4180,Z665,Z665⟩,⟨(R u91 Z1591 91),Z5383,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2568,Z6742,Z2568,Z2568⟩,⟨Z3237,Z7310,Z3237,Z3237⟩⟩,⟨⟨(R (R u16 (R Z802 u8 8) 16) u32 32),(R Z4500 u56 56),(R (R u16 (R Z802 u8 8) 16) u32 32),(R (R u16 (R Z802 u8 8) 16) u32 32)⟩,⟨(R u101 Z1899 101),(R (R Z5749 u32 32) u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2688,Z6871,Z2688,Z2688⟩,⟨Z3376,(R (R Z7547 u44 44) u108 108),Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36584 ok36584)
