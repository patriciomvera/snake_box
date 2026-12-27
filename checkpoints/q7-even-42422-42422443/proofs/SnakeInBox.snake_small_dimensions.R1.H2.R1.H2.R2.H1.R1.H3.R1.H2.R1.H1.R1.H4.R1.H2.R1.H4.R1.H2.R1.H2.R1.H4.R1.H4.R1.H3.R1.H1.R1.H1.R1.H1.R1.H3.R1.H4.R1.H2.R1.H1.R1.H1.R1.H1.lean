import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s33439 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1153051255569743940) (lf 57349)) (node (lf 97318121824393) (lf 1035953271707844708) (lf 97318121824393) (lf 97318121824393)) (node (lf 15906611405) (lf 12013748250) (lf 15906611405) (lf 15906611405)) (node (lf 8657952849) (lf 129752707727386) (lf 8657952849) (lf 8657952849))) (node (node (lf 1155211) (lf 123158389719136) (lf 1155211) (lf 1155211)) (node (lf 3288703017) (lf 125357748519012) (lf 3288703017) (lf 3288703017)) (node (lf 14967070931) (lf 12013142084) (lf 14967070931) (lf 14967070931)) (node (lf 141303956283625) (lf 17180917840) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 1134993976845107230) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 9371729701549977747484) (lf 16711622837) (lf 16711622837)) (node (lf 53332555735073) (lf 8191147077034557440008) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445881521099733975230) (lf 1153009474127298592) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10625756967207516209176) (lf 963877535123947578) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 96718788228421268288241696) (lf 9372062976718496792620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047258153) (lf 792710503452672012) (lf 7047258153) (lf 7047258153)) (node (lf 3227941) (lf 1062971565098647588) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1204363) (lf 3482023) (lf 1153043558988234832) (lf 1204363)) (node (lf 1342130966965370924) (lf 109961364504600) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14698586323) (lf 2023504) (lf 14698586323) (lf 14698586323)) (node (lf 958563) (lf 557092) (lf 958563) (lf 958563))) (node (node (lf 97317584773261) (lf 109964250251288) (lf 97317584773261) (lf 97317584773261)) (node (lf 864788446912512144) (lf 7084252369413516525592) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 139103322218709) (lf 1062970466325332060) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980598971) (lf 6493974574551758274586) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129505521691) (lf 1026927928699289640) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738222026805) (lf 8265105201110486532124) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 8560280116893024223240) (lf 6913040483) (lf 6913040483)) (node (lf 8658067521) (lf 1071944679626932256) (lf 8658067521) (lf 8658067521))) (node (node (lf 123708011454617) (lf 1035935129564659776) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027619828400288) (lf 1026930679088971840) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1117020816129196200) (lf 8560081960708442816524) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522869) (lf 8707755012281399296048) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1155205) (lf 3441021) (lf 1155205) (lf 1155205)) (node (lf 33538393350157) (lf 1144000076923781148) (lf 33538393350157) (lf 33538393350157)) (node (lf 5839151175) (lf 1112516661644951578) (lf 5839151175) (lf 5839151175)) (node (lf 2007157) (lf 129754184122416) (lf 2007157) (lf 2007157))) (node (node (lf 12147957893) (lf 878300893853155356) (lf 12147957893) (lf 12147957893)) (node (lf 466983) (lf 6420178592157042720796) (lf 466983) (lf 466983)) (node (lf 105785658228184424664186958) (lf 84671522357256) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852675792889672121417788) (lf 84666959233050) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14832378013) (lf 1026927928967725100) (lf 14832378013) (lf 14832378013)) (node (lf 33538661785629) (lf 7084324435803647606824) (lf 33538661785629) (lf 33538661785629)) (node (lf 107598678076773038304280612) (lf 9395732492) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1157564759124410592) (lf 8781713116566119088160) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 55528357437477) (lf 138551888011388) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007083520135) (lf 9150593983432754987092) (lf 127007083520135) (lf 127007083520135)) (node (lf 8389501029) (lf 1152998479011282956) (lf 8389501029) (lf 8389501029)) (node (lf 3195205) (lf 129749620391996) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110510650499207) (lf 94567664803884) (lf 110510650499207) (lf 110510650499207)) (node (lf 11142328850567662002214) (lf 864785696119324716) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120967253) (lf 140749501890596) (lf 8120967253) (lf 8120967253)) (node (lf 16980549845) (lf 15570108484) (lf 16980549845) (lf 16980549845))) (node (node (lf 14429642899) (lf 1135014318951071772) (lf 14429642899) (lf 14429642899)) (node (lf 2023575) (lf 6641602571436743295004) (lf 2023575) (lf 2023575)) (node (lf 9371950412022486253726) (lf 8117261021547782684680) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726687) (lf 1071941381092147226) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 999887088878043286) (lf 878304193998700596) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 12953575611) (lf 8486529186987256873000) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777063) (lf 8117261023746805940236) (lf 131407277777063) (lf 131407277777063)) (node (lf 3244301) (lf 5369266212) (lf 3244301) (lf 3244301))) (node (node (lf 15503515811) (lf 1026938375871692886) (lf 15503515811) (lf 15503515811)) (node (lf 1486246157188972610) (lf 1112511162878771208) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8523735087) (lf 9445732841830971326476) (lf 8523735087) (lf 8523735087)) (node (lf 3211601) (lf 127550328799300) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548871) (lf 3457381) (lf 1071965570347958342) (lf 548871)) (node (lf 128105521225897) (lf 1135032463510175844) (lf 128105521225897) (lf 128105521225897)) (node (lf 5436465223) (lf 1466404) (lf 5436465223) (lf 5436465223)) (node (lf 7315726417) (lf 10737909792) (lf 7315726417) (lf 7315726417))) (node (node (lf 147337511018500) (lf 136349106659448) (lf 147337511018500) (lf 147337511018500)) (node (lf 106114751783085) (lf 1135023663994601556) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846119067) (lf 127555362160708) (lf 16846119067) (lf 16846119067)) (node (lf 9445854497302812360888) (lf 130856648556636) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404368998033204142098) (lf 878297596123529256) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12416524441) (lf 8412553052910864777244) (lf 12416524441) (lf 12416524441)) (node (lf 8657838113) (lf 990866690986704904) (lf 8657838113) (lf 8657838113)) (node (lf 8658083965) (lf 8707655924293503942688) (lf 8658083965) (lf 8658083965))) (node (node (lf 106113677910169) (lf 1035935129162006586) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 8265006135112823734324) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608659657) (lf 76971182948364) (lf 128108608659657) (lf 128108608659657)) (node (lf 3424553) (lf 1153051255569743908) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597587) (lf 3252619) (lf 8560289170271767347292) (lf 1597587)) (node (lf 4094042157) (lf 783712106733486108) (lf 4094042157) (lf 4094042157)) (node (lf 14698569875) (lf 15570722920) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 14898937892) (lf 2056437) (lf 2056437))) (node (node (lf 96766755176584) (lf 1026904287253135384) (lf 96766755176584) (lf 96766755176584)) (node (lf 1482931) (lf 8264916047727113371672) (lf 1482931) (lf 1482931)) (node (lf 139103053717661) (lf 1153057310265835630) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250171) (lf 8117288053041151606810) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477261) (lf 1135014319756378152) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504365) (lf 9371954881531346681884) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772442787) (lf 8560289124092278980616) (lf 15772442787) (lf 15772442787)) (node (lf 70926620958785) (lf 990879885126402080) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8265006124671624773784) (lf 1135014321366990912) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1728707) (lf 9150593972437638709312) (lf 1728707) (lf 1728707)) (node (lf 8255283307) (lf 891789696731414540) (lf 8255283307) (lf 8255283307)) (node (lf 3391803) (lf 1044931877553176624) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 59927477723173) (lf 1026907586123563038) (lf 59927477723173) (lf 59927477723173)) (node (lf 122609976533143) (lf 1112511164489383968) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131061) (lf 13288128572) (lf 8121131061) (lf 8121131061))) (node (node (lf 954848893111255172) (lf 109961632899100) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1515699) (lf 8412426952121298173980) (lf 1515699) (lf 1515699)) (node (lf 140202833862871) (lf 9127297032) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180253) (lf 1062934181703024666) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 95507501207548606221221916) (lf 7084387486198430908456) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 134706081112293) (lf 120955675049996) (lf 134706081112293) (lf 134706081112293)) (node (lf 1157563659344150720) (lf 96761587040292) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 88255274378863047984037892) (lf 1008922874092453972) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 9150621013826612281444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127639725) (lf 8707754992490189996044) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342661) (lf 1044943972181000252) (lf 3342661) (lf 3342661)))) (node (node (node (lf 84122371432581) (lf 107214464483380) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176731410598) (lf 1116987275252531244) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1549304248956272724) (lf 990890336124108848) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16443416757) (lf 13288210502) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 878300893987373086) (lf 1253401) (lf 1253401)) (node (lf 3825639465) (lf 8412490002516081475612) (lf 3825639465) (lf 3825639465)) (node (lf 70925010329693) (lf 8707583853505326350344) (lf 70925010329693) (lf 70925010329693)) (node (lf 115457138711701987074490430) (lf 8707854079378573721626) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 999903581552459926) (lf 963877534721294388) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325103) (lf 9150395803058917769260) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 8781343810401557757964) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162395) (lf 130849266237476) (lf 3162395) (lf 3162395))) (node (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925325) (lf 1112519958971924488) (lf 1925325) (lf 1925325)) (node (lf 1144045712696983726) (lf 8781713105571002810380) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3342673) (lf 1044956066809086020) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 9518817198302440767492) (lf 3424615) (lf 9445795924111591833670) (lf 9518817198302440767492)) (node (lf 1044936280432255142) (lf 1135033563021803622) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7449731143) (lf 16577331248) (lf 7449731143) (lf 7449731143)) (node (lf 8657903697) (lf 120957017227296) (lf 8657903697) (lf 8657903697))) (node (node (lf 112711552868493) (lf 139647641542782) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783057) (lf 1026943870007279712) (lf 106114751783057) (lf 106114751783057)) (node (lf 53332555767837) (lf 135805658841156) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 130856782774366) (lf 2056315) (lf 2056315))) (node (node (lf 6862900449933387776138) (lf 878307491728326696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228358203) (lf 8265006121918684200988) (lf 4228358203) (lf 4228358203)) (node (lf 141302345490593) (lf 999873890375729160) (lf 141302345490593) (lf 141302345490593)) (node (lf 70927023808577) (lf 1044923081459990560) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 88521223381137) (lf 1144021520219095098) (lf 88521223381137) (lf 88521223381137)) (node (lf 141300197695665) (lf 9150593965840568942644) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608430249) (lf 1062926485121433612) (lf 128108608430249) (lf 128108608430249)) (node (lf 3244331) (lf 891809487940780080) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3449251) (lf 9445777921807710224476) (lf 872488965)) (node (lf 3020201997) (lf 109961632940060) (lf 3020201997) (lf 3020201997)) (node (lf 51132995625029) (lf 15838666860) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023651) (lf 17180917796) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1134990678310223896) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 8265006119719660945432) (lf 1482805) (lf 1482805)) (node (lf 9298167940976811278492) (lf 630578718649188360) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889492573) (lf 792718200034066458) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 10478164998020239958042) (lf 878300894926897196) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570860077) (lf 9298275991627431346204) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930430971973) (lf 9445777875628221857800) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304359002305) (lf 1153009474127659040) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1335331) (lf 117661167542358) (lf 1335331) (lf 1335331)) (node (lf 1459212463387459588) (lf 1008923977697722454) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15906726115) (lf 1071933684510588940) (lf 15906726115) (lf 15906726115)) (node (lf 3309885) (lf 8707854091473201627184) (lf 3309885) (lf 3309885)))) (node (node (node (lf 13356032135) (lf 83572548526104) (lf 13356032135) (lf 13356032135)) (node (lf 11812577420) (lf 774711504548495400) (lf 11812577420) (lf 11812577420)) (node (lf 1108007568553853078) (lf 16576446500) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7852564565) (lf 15570108476) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087519273092) (lf 963877533110681628) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 2023609) (lf 6862945485923151052828) (lf 2023609) (lf 2023609)) (node (lf 140202833862815) (lf 120955406614536) (lf 140202833862815) (lf 140202833862815)) (node (lf 139104664527069) (lf 990876586591420442) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 52231030431771) (lf 878307492130979886) (lf 52231030431771) (lf 52231030431771)) (node (lf 1564735) (lf 963880282695057448) (lf 1564735) (lf 1564735)) (node (lf 134156258156770) (lf 130851279847436) (lf 134156258156770) (lf 134156258156770)) (node (lf 3547567) (lf 999895880608120868) (lf 3547567) (lf 3547567))) (node (node (lf 3154452519) (lf 1035944475614822484) (lf 3154452519) (lf 3154452519)) (node (lf 127556839325832) (lf 98415417786376) (lf 127556839325832) (lf 127556839325832)) (node (lf 1067481769849749676) (lf 1071933684510752780) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3342663) (lf 108857020432452) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110512261177481) (lf 107215269789760) (lf 110512261177481) (lf 110512261177481)) (node (lf 130854635823270) (lf 954865385248292922) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241869907) (lf 1153019922709741616) (lf 6241869907) (lf 6241869907)) (node (lf 974935) (lf 129755660517446) (lf 974935) (lf 974935))) (node (node (lf 10805780631) (lf 109964250300446) (lf 10805780631) (lf 10805780631)) (node (lf 4362543129) (lf 7084333436405832597532) (lf 4362543129) (lf 4362543129)) (node (lf 6510338081) (lf 74772159692808) (lf 6510338081) (lf 6510338081)) (node (lf 141304358887647) (lf 792721498568949792) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 53328528793629) (lf 1035935128759353396) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325167) (lf 8265006130714777223212) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 720652910220017676) (lf 1908841) (lf 1908841)) (node (lf 3293467) (lf 1153030364848504868) (lf 3293467) (lf 3293467))) (node (node (lf 57727649128485) (lf 1035951072684589152) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925327) (lf 98415686221836) (lf 1925327) (lf 1925327)) (node (lf 9372022478413690945710) (lf 96767358402586) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3195229) (lf 1044957166320730180) (lf 3195229) (lf 3195229))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 1071977664975962192) (lf 1597573)) (node (lf 1044936280432255112) (lf 1144050657881211000) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 16040845519) (lf 2023492) (lf 16040845519) (lf 16040845519)) (node (lf 13577380159482921549904) (lf 130852622024736) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 7527046286980976582794) (lf 878294296514854936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751733905) (lf 1135032460087623780) (lf 106114751733905) (lf 106114751733905)) (node (lf 12839366271999406669852) (lf 1112516664597741638) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8523833403) (lf 140753058660456) (lf 8523833403) (lf 8523833403))) (node (node (lf 8043618172539877081226) (lf 963877533915988008) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104466155454618) (lf 1135017067730141212) (lf 104466155454618) (lf 104466155454618)) (node (lf 1153045214564941984) (lf 1152996279988027400) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067577) (lf 87966299488288) (lf 8658067577) (lf 8658067577))) (node (node (lf 123705863938193) (lf 1008911878976176192) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027620231119024) (lf 8486457139288823463994) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 136904835670185) (lf 792710504794947596) (lf 136904835670185) (lf 136904835670185)) (node (lf 3375413) (lf 1044931877553078320) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630618117) (lf 3219847) (lf 9445804944504986124382) (lf 4630618117)) (node (lf 7315234829) (lf 1026906486611935260) (lf 7315234829) (lf 7315234829)) (node (lf 14832804051) (lf 16577839214) (lf 14832804051) (lf 14832804051)) (node (lf 1859795) (lf 11811815472) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 878294296783290396) (lf 10403111059) (lf 10403111059)) (node (lf 11363716797751741530148) (lf 8265105198911463276568) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825498701911) (lf 8559919828922833928200) (lf 69825498701911) (lf 69825498701911)) (node (lf 68726792364093) (lf 1062934181702828058) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361549) (lf 109964250415148) (lf 10537361549) (lf 10537361549)) (node (lf 68723839311925) (lf 8265006123018195828766) (lf 68723839311925) (lf 68723839311925)) (node (lf 64328745918501) (lf 84671790792716) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304224751841) (lf 9445723845626832846880) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 811043) (lf 125357748936804) (lf 811043) (lf 811043)) (node (lf 12027736550504854511682) (lf 1144039663100477540) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1941613) (lf 999876089398984716) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 8781695110963702595632) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188972292462395396) (lf 86871083409438) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 15839109260) (lf 109962438246440) (lf 15839109260) (lf 15839109260)) (node (lf 5839167513) (lf 120958292295716) (lf 5839167513) (lf 5839167513)) (node (lf 16712114405) (lf 13288128580) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 1035935127148740636) (lf 10268893331) (lf 10268893331)) (node (lf 1564839) (lf 8412471988117571960860) (lf 1564839) (lf 1564839)) (node (lf 8265145767599913156766) (lf 130851011411976) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1153060609606910172) (lf 990876586591518746) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 122606352326807) (lf 1035935128356700206) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 1117002670025932840) (lf 8523358271) (lf 8523358271)) (node (lf 108203214782563847118798886) (lf 6493947545257412608012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227913) (lf 108856349261860) (lf 3227913) (lf 3227913))) (node (node (lf 11745435815) (lf 1135023667417153620) (lf 11745435815) (lf 11745435815)) (node (lf 876623) (lf 135798813392904) (lf 876623) (lf 876623)) (node (lf 8523735147) (lf 8707854071681992327180) (lf 8523735147) (lf 8523735147)) (node (lf 3260747) (lf 1071965570347876420) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7379454313395251101828) (lf 116561319952468) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622121) (lf 1008911879311720512) (lf 35737416622121) (lf 35737416622121)) (node (lf 14967087323) (lf 129754385449020) (lf 14967087323) (lf 14967087323)) (node (lf 2023639) (lf 14898937936) (lf 2023639) (lf 2023639))) (node (node (lf 12416458905) (lf 1026907585788018718) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 8412499009715336232988) (lf 8120639513) (lf 8120639513)) (node (lf 6510321745) (lf 1152996279987765256) (lf 6510321745) (lf 6510321745)) (node (lf 140204578693311) (lf 999887084515000352) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 35736342732825) (lf 878307492936286266) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567473) (lf 8265096202707324796972) (lf 70922862567473) (lf 70922862567473)) (node (lf 8121032807) (lf 8560009903114404757516) (lf 8121032807) (lf 8121032807)) (node (lf 3211553) (lf 140746078945316) (lf 3211553) (lf 3211553))) (node (node (lf 89464347790445215167578120) (lf 1135030264486920288) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1925339) (lf 1112516660705427468) (lf 1925339) (lf 1925339)) (node (lf 7449976881) (lf 10335420442) (lf 7449976881) (lf 7449976881)) (node (lf 3342685) (lf 1062977062656868420) (lf 3342685) (lf 3342685)))))) (node (node (node (node (node (lf 155653) (lf 3375461) (lf 1153052355081388100) (lf 155653)) (node (lf 128104984289447) (lf 1117018061242564708) (lf 128104984289447) (lf 128104984289447)) (node (lf 14832738445) (lf 12013797408) (lf 14832738445) (lf 14832738445)) (node (lf 8657952817) (lf 130852219371546) (lf 8657952817) (lf 8657952817))) (node (node (lf 1269899) (lf 125353990381668) (lf 1269899) (lf 1269899)) (node (lf 4362477613) (lf 126457260146790) (lf 4362477613) (lf 4362477613)) (node (lf 16846151899) (lf 16576544836) (lf 16846151899) (lf 16846151899)) (node (lf 136905641238713) (lf 122060555403356) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 32437673631771) (lf 1135014319085289502) (lf 32437673631771) (lf 32437673631771)) (node (lf 12953526441) (lf 8412526031313100505116) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313249) (lf 8560081958509419560968) (lf 70925010313249) (lf 70925010313249)) (node (lf 9408965512754617893054) (lf 792721499911225376) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88521357631633) (lf 1008913531397734458) (lf 88521357631633) (lf 88521357631633)) (node (lf 96718788228421268288176160) (lf 9371954891426951331886) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 66527500738601) (lf 76969840771084) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309861) (lf 1071978764487606308) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3391859) (lf 1062977062656868432) (lf 1335435)) (node (lf 1342130966965354530) (lf 1008889889079164952) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14295916691) (lf 14765416540) (lf 14295916691) (lf 14295916691)) (node (lf 1007715) (lf 13288128548) (lf 1007715) (lf 1007715))) (node (node (lf 97317584773257) (lf 954870333587488792) (lf 97317584773257) (lf 97317584773257)) (node (lf 864788446778294416) (lf 8264843990133075312664) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 123709890928797) (lf 1062971565098647603) (lf 123709890928797) (lf 123709890928797)) (node (lf 17114816747) (lf 720660606801412122) (lf 17114816747) (lf 17114816747))) (node (node (lf 33537051025421) (lf 1035935127954047016) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 9371909845535072895004) (lf 35738222026797) (lf 35738222026797)) (node (lf 7181475939) (lf 8707854069482969071624) (lf 7181475939) (lf 7181475939)) (node (lf 70926889394241) (lf 1153009474127560736) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123708011454609) (lf 1116998270033264704) (lf 123708011454609) (lf 123708011454609)) (node (lf 565315) (lf 1117002671636545600) (lf 565315) (lf 565315)) (node (lf 1117020815994978472) (lf 8707655913298387664908) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3359031) (lf 8781541988576371720240) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1105927) (lf 3539325) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 954849992085504030) (lf 59927477755949) (lf 59927477755949)) (node (lf 6376054855) (lf 98417028399136) (lf 6376054855) (lf 6376054855)) (node (lf 8389599349) (lf 130853695766576) (lf 8389599349) (lf 8389599349))) (node (node (lf 14295670937) (lf 837755301926486044) (lf 14295670937) (lf 14295670937)) (node (lf 417831) (lf 900806797361922076) (lf 417831) (lf 417831)) (node (lf 105784551419033653416149022) (lf 87970057289736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792886373586534460) (lf 891797393312808986) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121506840682637) (lf 1035935128222482476) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 7084360464600666636328) (lf 68723570810925) (lf 68723570810925)) (node (lf 107598382910851810972958756) (lf 9395798028) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 1157564759124410560) (lf 9445795903220870905888) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 55528894308389) (lf 138551888470140) (lf 55528894308389) (lf 55528894308389)) (node (lf 8486466157489772093634) (lf 9150593984532266614870) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693613) (lf 891789697402585100) (lf 7315693613) (lf 7315693613)) (node (lf 3227973) (lf 130849266237500) (lf 3227973) (lf 3227973)))) (node (node (node (lf 92919001325703) (lf 107213927612460) (lf 92919001325703) (lf 92919001325703)) (node (lf 131403519221927) (lf 954857688666898476) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510256153) (lf 98418102403120) (lf 6510256153) (lf 6510256153)) (node (lf 16980549813) (lf 15838576708) (lf 16980549813) (lf 16980549813))) (node (node (lf 10671546503) (lf 1144021518205829148) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361316282518) (lf 7084324429206577840156) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1843297) (lf 8707556831907562078216) (lf 1843297) (lf 1843297)) (node (lf 115457138711704186634747998) (lf 1153006175592775706) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8191210140627843104918) (lf 878307492533633076) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 9150611973642008690728) (lf 12953575599) (lf 12953575599)) (node (lf 128108608413863) (lf 8191048000041778364428) (lf 128108608413863) (lf 128108608413863)) (node (lf 3260685) (lf 120952453627940) (lf 3260685) (lf 3260685))) (node (node (lf 11745419399) (lf 1035945575126450262) (lf 11745419399) (lf 11745419399)) (node (lf 1695949) (lf 1044933528968298504) (lf 1695949) (lf 1695949)) (node (lf 69826438291503) (lf 8707908114877520871436) (lf 69826438291503) (lf 69826438291503)) (node (lf 3244369) (lf 129749620490308) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 8707854103567829532742) (lf 286739)) (node (lf 128104984289417) (lf 1144039659006836836) (lf 128104984289417) (lf 128104984289417)) (node (lf 6376005711) (lf 974884) (lf 6376005711) (lf 6376005711)) (node (lf 8657936465) (lf 10737975328) (lf 8657936465) (lf 8657936465))) (node (node (lf 147337511141389) (lf 136352529252472) (lf 147337511141389) (lf 147337511141389)) (node (lf 97318524526737) (lf 1144030863249358932) (lf 97318524526737) (lf 97318524526737)) (node (lf 9224371956933029675162) (lf 135805256138820) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284664) (lf 140752253354076) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404369013426501156891) (lf 878300894658461736) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622825) (lf 9297996768450533867548) (lf 16711622825) (lf 16711622825)) (node (lf 70925010214945) (lf 1071931485487333384) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023841345) (lf 8781442900588476366880) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 123705863954585) (lf 1116999922454822970) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 9150449850652492824628) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108608659625) (lf 990868890009763852) (lf 128108608659625) (lf 128108608659625)) (node (lf 3457321) (lf 1153052355081388068) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3375481) (lf 8707863122861712195676) (lf 1597603)) (node (lf 3288702989) (lf 810733704497758236) (lf 3288702989) (lf 3288702989)) (node (lf 8043744303020015894674) (lf 16577790056) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 15570108452) (lf 2007267) (lf 2007267))) (node (node (lf 96767761850508) (lf 1026927927625547800) (lf 96767761850508) (lf 96767761850508)) (node (lf 1532083) (lf 9150359763266782461976) (lf 1532083) (lf 1532083)) (node (lf 9298167940976811344076) (lf 76974940848136) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16846119099) (lf 8560009910810986151962) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129505521677) (lf 1144021519011135528) (lf 51129505521677) (lf 51129505521677)) (node (lf 33539064504349) (lf 9150611967044938924060) (lf 33539064504349) (lf 33539064504349)) (node (lf 8634112179769926238370) (lf 8781650052977196253192) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 8657838145) (lf 999887084515360800) (lf 8657838145) (lf 8657838145))) (node (node (lf 8265006124671624773776) (lf 1144019867797536832) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1859779) (lf 9298167925027583557696) (lf 1859779) (lf 1859779)) (node (lf 893035) (lf 990868890009960460) (lf 893035) (lf 893035)) (node (lf 3440955) (lf 1071953475720052784) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 1116979578671136798) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108007568553951430) (lf 98418102239268) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389566565) (lf 655420) (lf 8389566565) (lf 8389566565))) (node (node (lf 954862087519273106) (lf 109964250284060) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1564857) (lf 9371657643955939688476) (lf 1564857) (lf 1564857)) (node (lf 123710025162911) (lf 9127362568) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224719085) (lf 1071941381091983386) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 52229017165851) (lf 1144021519279570988) (lf 52229017165851) (lf 52229017165851)) (node (lf 95509714830349899919622172) (lf 900822191330246696) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1099008067021611234) (lf 122055186694156) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3162371) (lf 891809487940616228) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414894044026257412) (lf 1008922877850550356) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 128106595147913) (lf 12013600776) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590573) (lf 9445624755439914237964) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162439) (lf 1044956066809086012) (lf 3162439) (lf 3162439)))) (node (node (node (lf 110510650499205) (lf 102264246198330) (lf 110510650499205) (lf 110510650499205)) (node (lf 130853696299174) (lf 1135001673762045996) (lf 130853696299174) (lf 130853696299174)) (node (lf 1549291054145634328) (lf 999897535378866224) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 991351) (lf 120959567364166) (lf 991351) (lf 991351))) (node (node (lf 31338296188937) (lf 837756401438113822) (lf 31338296188937) (lf 31338296188937)) (node (lf 3825639449) (lf 9150359765465805717532) (lf 3825639449) (lf 3825639449)) (node (lf 53332690051105) (lf 792708304429416456) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358985967) (lf 9445723842328297963546) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1318945) (lf 1008913530995081268) (lf 1318945) (lf 1318945)) (node (lf 12819325087) (lf 8264979109117012951084) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394278) (lf 9445426597056309575692) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3195163) (lf 140746078847012) (lf 3195163) (lf 3195163))) (node (node (lf 1384489) (lf 1144031966183538774) (lf 1384489) (lf 1384489)) (node (lf 1679499) (lf 1153019920025387016) (lf 1679499) (lf 1679499)) (node (lf 1076488969238724782) (lf 9445795892225754628108) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3211609) (lf 1062970465587003460) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 999920069864292432) (lf 1106053)) (node (lf 1044931881915957384) (lf 1144040762276560998) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 7449862223) (lf 1466428) (lf 7449862223) (lf 7449862223)) (node (lf 8657903665) (lf 122056528871456) (lf 8657903665) (lf 8657903665))) (node (node (lf 6346382602072256233604) (lf 139651064135806) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 106114751766697) (lf 1117015862554853472) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057693) (lf 140749501890628) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523849851) (lf 140752387571806) (lf 8523849851) (lf 8523849851))) (node (node (lf 8043492070650799079562) (lf 109964250382376) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124059) (lf 8412580074508629049372) (lf 4094124059) (lf 4094124059)) (node (lf 141302345474209) (lf 1044909887320522760) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658083937) (lf 1062937480237908000) (lf 8658083937) (lf 8658083937))) (node (node (lf 106113677893785) (lf 109964250579008) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695649) (lf 9298167918430513791028) (lf 141300197695649) (lf 141300197695649)) (node (lf 136904835899593) (lf 1071933684510392332) (lf 136904835899593) (lf 136904835899593)) (node (lf 3309867) (lf 96762392510512) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483101701) (lf 3473785) (lf 8781713149551467921500) (lf 2483101701)) (node (lf 7315234853) (lf 954848892573876252) (lf 7315234853) (lf 7315234853)) (node (lf 6241820741) (lf 16577822828) (lf 6241820741) (lf 6241820741)) (node (lf 2056419) (lf 11811651632) (lf 2056419) (lf 2056419))) (node (node (lf 1237139) (lf 1135014318682636312) (lf 1237139) (lf 1237139)) (node (lf 11363464596172608782372) (lf 7896161310237346398232) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9298154428528259072156) (lf 630578719991365640) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889492541) (lf 84666422165530) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805813403) (lf 837764098019508268) (lf 10805813403) (lf 10805813403)) (node (lf 68723570860061) (lf 9372062967922403770396) (lf 68723570860061) (lf 68723570860061)) (node (lf 59930430971941) (lf 8781713103371979554824) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358969569) (lf 8191345248612301635616) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 303139) (lf 123158724870211) (lf 303139) (lf 303139)) (node (lf 1459221259480481796) (lf 1035953272043389028) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16846266603) (lf 891789696731480076) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 8781641067768174051376) (lf 3350935) (lf 3350935)))) (node (node (node (lf 891803995751907463) (lf 107212585435160) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 15839133869) (lf 810740301567524904) (lf 15839133869) (lf 15839133869)) (node (lf 9076798001593970114710) (lf 108863664209956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 15838576700) (lf 7852564533) (lf 7852564533))) (node (node (lf 2080579607) (lf 1008913529384468508) (lf 2080579607) (lf 2080579607)) (node (lf 1564851) (lf 7084306414808068325404) (lf 1564851) (lf 1564851)) (node (lf 140202699612375) (lf 122054918258696) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131228) (lf 1044919782925172762) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521357615255) (lf 109964250431534) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592315) (lf 1008916278968844328) (lf 4362592315) (lf 4362592315)) (node (lf 134156258181349) (lf 140746884644876) (lf 134156258181349) (lf 134156258181349)) (node (lf 3383707) (lf 1062946276330831908) (lf 3383707) (lf 3383707))) (node (node (lf 6912548903) (lf 1117009265149542484) (lf 6912548903) (lf 6912548903)) (node (lf 127556839325832) (lf 135798813130760) (lf 127556839325832) (lf 127556839325832)) (node (lf 1135037413930401964) (lf 1152998479011381260) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3162443) (lf 990900775847247940) (lf 3162443) (lf 3162443)))) (node (node (node (lf 110512261243017) (lf 13422952587) (lf 110512261243017) (lf 110512261243017)) (node (lf 1450033) (lf 1008908580776837178) (lf 1450033) (lf 1450033)) (node (lf 8255152219) (lf 12013043772) (lf 8255152219) (lf 8255152219)) (node (lf 2040055) (lf 130855172161606) (lf 2040055) (lf 2040055))) (node (node (lf 10268893321) (lf 963877533244899358) (lf 10268893321) (lf 10268893321)) (node (lf 8120705081) (lf 7822203199355556839452) (lf 8120705081) (lf 8120705081)) (node (lf 70925010329681) (lf 990866690986508296) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358887615) (lf 87965493919776) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 35736342749209) (lf 1116999922052169780) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325151) (lf 9298023798844391161900) (lf 17114325151) (lf 17114325151)) (node (lf 7047274597) (lf 720652910756888588) (lf 7047274597) (lf 7047274597)) (node (lf 3326235) (lf 120952453726244) (lf 3326235) (lf 3326235))) (node (node (lf 57727112224777) (lf 1117015862219309152) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695883) (lf 806241099718197260) (lf 1695883) (lf 1695883)) (node (lf 7449976937) (lf 10335256602) (lf 7449976937) (lf 7449976937)) (node (lf 3244381) (lf 1062971565098647620) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 1138823) (lf 3375473) (lf 1153042459476590672) (lf 1138823)) (node (lf 3959808045) (lf 1144052856904466556) (lf 3959808045) (lf 3959808045)) (node (lf 184724396580942) (lf 13289021510) (lf 184724396580942) (lf 184724396580942)) (node (lf 13577380159482921549872) (lf 140748226822176) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 7527046286980775231620) (lf 878296495538143256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 864788446912544936) (lf 1117019161089736806) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492374438441861148) (lf 129754385449040) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 130857722298476) (lf 17114833147) (lf 17114833147))) (node (node (lf 1286173) (lf 1008898684836642856) (lf 1286173) (lf 1286173)) (node (lf 137451705688242) (lf 8265096193911231774748) (lf 137451705688242) (lf 137451705688242)) (node (lf 140752589668512) (lf 990866690986868744) (lf 140752589668512) (lf 140752589668512)) (node (lf 70926889590881) (lf 990879885126303776) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 123708011454621) (lf 1008913531800387648) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231119008) (lf 9150539925943575281722) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1117020816129425608) (lf 7305703363693911605260) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391797) (lf 1062946276330995760) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 8781713156148537688168) (lf 4630814725)) (node (lf 33538393350181) (lf 1035913685866692636) (lf 33538393350181) (lf 33538393350181)) (node (lf 16443482325) (lf 17181335680) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 120958090969136) (lf 1859763) (lf 1859763))) (node (node (lf 12147957907) (lf 774704907143184412) (lf 12147957907) (lf 12147957907)) (node (lf 16443187381) (lf 9150548914451132366872) (lf 16443187381) (lf 16443187381)) (node (lf 53332690001951) (lf 8707493781512778776584) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419804) (lf 792718201376342042) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832345243) (lf 954870334929666092) (lf 14832345243) (lf 14832345243)) (node (lf 35738221912093) (lf 9150449838557864919070) (lf 35738221912093) (lf 35738221912093)) (node (lf 59930162274341) (lf 87970325725196) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224751809) (lf 8707863089876363362336) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15235080355) (lf 126457260564582) (lf 15235080355) (lf 15235080355)) (node (lf 12027664488512300269574) (lf 1144050658216755320) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7315742821) (lf 1044912086343778316) (lf 7315742821) (lf 7315742821)) (node (lf 3522881) (lf 108856349327420) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1188972293469052934) (lf 107212988088350) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 129754184654988) (lf 1008898685172187176) (lf 129754184654988) (lf 129754184654988)) (node (lf 8120967255) (lf 127555362160676) (lf 8120967255) (lf 8120967255)) (node (lf 16712114389) (lf 655428) (lf 16712114389) (lf 16712114389))) (node (node (lf 10671562903) (lf 1116978478823964700) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 9371954918371161194654) (lf 140746616209416) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 1139548161054703836) (lf 999883785980477466) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 122608365609119) (lf 1116999921649516590) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341791) (lf 1135017068535447592) (lf 4228341791) (lf 4228341791)) (node (lf 131407277777123) (lf 693631312455745548) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326217) (lf 129749620326436) (lf 3326217) (lf 3326217))) (node (node (lf 11342766215) (lf 1144030866671910996) (lf 11342766215) (lf 11342766215)) (node (lf 745539) (lf 891811141637423112) (lf 745539) (lf 745539)) (node (lf 7449960495) (lf 8781641047976964751372) (lf 7449960495) (lf 7449960495)) (node (lf 3293515) (lf 1153030364848504900) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7379454317793297612932) (lf 117657408987222) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3288719401) (lf 1026926277821235264) (lf 3288719401) (lf 3288719401)) (node (lf 14832853203) (lf 130853897093180) (lf 14832853203) (lf 14832853203)) (node (lf 2039929) (lf 15570108496) (lf 2039929) (lf 2039929))) (node (node (lf 12416393353) (lf 1026927928028200990) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 8486285986010308657180) (lf 12953526453) (lf 12953526453)) (node (lf 8657838173) (lf 792708305771692040) (lf 8657838173) (lf 8657838173)) (node (lf 140203773386943) (lf 1044923081459793952) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53330676293661) (lf 109964250529850) (lf 53330676293661) (lf 53330676293661)) (node (lf 70922862567457) (lf 9150539918246993887276) (lf 70922862567457) (lf 70922862567457)) (node (lf 7047274537) (lf 8707583855704349605900) (lf 7047274537) (lf 7047274537)) (node (lf 3277089) (lf 1062970465587003428) (lf 3277089) (lf 3277089))) (node (node (lf 89464347826474012186542088) (lf 1144037459983581280) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1794187) (lf 1112518859728715788) (lf 1794187) (lf 1794187)) (node (lf 8657952873) (lf 120956614574106) (lf 8657952873) (lf 8657952873)) (node (lf 3162463) (lf 1071984262045827140) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 155655) (lf 3391845) (lf 999907975236288582) (lf 155655)) (node (lf 128104447402121) (lf 1117018065000661092) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906480269) (lf 16577200160) (lf 15906480269) (lf 15906480269)) (node (lf 7449747505) (lf 10737713184) (lf 7449747505) (lf 7449747505))) (node (node (lf 1155085) (lf 125357412974692) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 136352864796792) (lf 4362477609) (lf 4362477609)) (node (lf 14967070875) (lf 122057803939908) (lf 14967070875) (lf 14967070875)) (node (lf 141303956185273) (lf 127558113624156) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50031738707987) (lf 1144001176099864606) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526425) (lf 7084387479601361141788) (lf 12953526425) (lf 12953526425)) (node (lf 8657838161) (lf 8707655911099364409352) (lf 8657838161) (lf 8657838161)) (node (lf 2105473) (lf 792721500716531744) (lf 2105473) (lf 2105473))) (node (node (lf 106113677910173) (lf 1026922978950807610) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268019740704) (lf 8264979113515059462196) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 8121032745) (lf 76970377641996) (lf 8121032745) (lf 8121032745)) (node (lf 3375401) (lf 1153043558988234788) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597579) (lf 3424627) (lf 1071984262045827152) (lf 1597579)) (node (lf 1417261) (lf 756690508969213980) (lf 1417261) (lf 1417261)) (node (lf 14698602707) (lf 16577691740) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 655396) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 792721505079361672) (lf 963877532842246168) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 434227) (lf 8264898033328603856920) (lf 434227) (lf 434227)) (node (lf 139103322218701) (lf 1112519964743286878) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816731) (lf 720660607338283034) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129237069837) (lf 1116985075893731368) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026781) (lf 9150593952646429409308) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504023779) (lf 8781641045777941495816) (lf 15504023779) (lf 15504023779)) (node (lf 8658034785) (lf 8707755003485306273824) (lf 8658034785) (lf 8658034785))) (node (node (lf 7084274890716363292816) (lf 1116999922857476160) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 581699) (lf 8265096213702441074752) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 8781442889593360089100) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 990888681219424304) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 963857191340261406) (lf 59926672416781) (lf 59926672416781)) (node (lf 122609976631495) (lf 98417028595744) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131109) (lf 140749300564016) (lf 8121131109) (lf 8121131109))) (node (node (lf 14295670941) (lf 878304192388087836) (lf 14295670941) (lf 14295670941)) (node (lf 516135) (lf 7895918118056491204636) (lf 516135) (lf 516135)) (node (lf 105785658228184424664121374) (lf 9127100424) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768237) (lf 990876586591354906) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 14832345229) (lf 1116999921515298860) (lf 14832345229) (lf 14832345229)) (node (lf 68723570810909) (lf 900818892795314216) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304034852) (lf 108861046964236) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 1157564759124213952) (lf 9445804910420125663264) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 55528894341157) (lf 139651400097918) (lf 55528894341157) (lf 55528894341157)) (node (lf 7896134315035445444742) (lf 9150621006130030886998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8389500973) (lf 8117459182130410602508) (lf 8389500973) (lf 8389500973)) (node (lf 3260741) (lf 140746078847036) (lf 3260741) (lf 3260741)))) (node (node (node (lf 110511187370119) (lf 107214061830190) (lf 110511187370119) (lf 110511187370119)) (node (lf 131404458762415) (lf 1008900884195442732) (lf 131404458762415) (lf 131404458762415)) (node (lf 8120868889) (lf 135801497747504) (lf 8120868889) (lf 8120868889)) (node (lf 16443547861) (lf 15972810820) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429708439) (lf 878294296917508126) (lf 14429708439) (lf 14429708439)) (node (lf 1515577) (lf 900814493943431196) (lf 1515577) (lf 1515577)) (node (lf 6510338141) (lf 8781343808202534502408) (lf 6510338141) (lf 6510338141)) (node (lf 115457138711704186634747966) (lf 8191345245313766752282) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 999903581619609754) (lf 109964250480692) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12953575583) (lf 9150620980841263448104) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 8559982881516640485388) (lf 131407143526599) (lf 131407143526599)) (node (lf 3293453) (lf 122052099473444) (lf 3293453) (lf 3293453))) (node (node (lf 15503581351) (lf 1117010364661170262) (lf 15503581351) (lf 15503581351)) (node (lf 1679555) (lf 1112516660436992008) (lf 1679555) (lf 1679555)) (node (lf 140203773452463) (lf 8781695091172493295628) (lf 140203773452463) (lf 140203773452463)) (node (lf 3260753) (lf 130849266335812) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 8781650087062056714310) (lf 548883)) (node (lf 128105521160329) (lf 1144039662764933220) (lf 128105521160329) (lf 128105521160329)) (node (lf 7449747535) (lf 2023460) (lf 7449747535) (lf 7449747535)) (node (lf 8657936433) (lf 108862389141536) (lf 8657936433) (lf 8657936433))) (node (node (lf 1206988891270258692) (lf 138548129915004) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751783081) (lf 1008923973939626070) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810525) (lf 129754385449028) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 127558247841886) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404369013426366930962) (lf 837761898996252712) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 16711622809) (lf 9371783744745506291740) (lf 16711622809) (lf 16711622809)) (node (lf 141302345490653) (lf 74772159954952) (lf 141302345490653) (lf 141302345490653)) (node (lf 8658083961) (lf 87965494116384) (lf 8658083961) (lf 8658083961))) (node (node (lf 106113677910161) (lf 1135009370007896122) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197744801) (lf 8265096207105371308084) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835915977) (lf 999876089398722572) (lf 136904835915977) (lf 136904835915977)) (node (lf 3162411) (lf 96761587138608) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3408249) (lf 9445732885811436437596) (lf 7158066364012550996100)) (node (lf 7315267629) (lf 837755302262030364) (lf 7315267629) (lf 7315267629)) (node (lf 1744981) (lf 15838576691) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 15838576676) (lf 2007251) (lf 2007251))) (node (node (lf 96767761850504) (lf 1035935126880305176) (lf 96767761850504) (lf 96767761850504)) (node (lf 1466531) (lf 8264925054926368129048) (lf 1466531) (lf 1466531)) (node (lf 8265136760400524181660) (lf 5682227753418909384712) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9372081034554964132026) (lf 8707583863400931000346) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384602653) (lf 878297596391964716) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723570860085) (lf 9298185919634883772444) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 9445732839631948070920) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 1044923081460154400) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8265006124671624741008) (lf 1144021520621748288) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 55531042021381) (lf 9371954901322555981888) (lf 55531042021381) (lf 55531042021381)) (node (lf 909419) (lf 1044912086343712780) (lf 909419) (lf 909419)) (node (lf 3195197) (lf 8191345257408394657840) (lf 3195197) (lf 3195197)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 59927477723149) (lf 1134993977180651550) (lf 59927477723149) (lf 59927477723149)) (node (lf 1108007568553951382) (lf 12012978212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566549) (lf 14764703804) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250788484) (lf 954848892238331932) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1515687) (lf 6346436651858344083484) (lf 1515687) (lf 1515687)) (node (lf 140202833862863) (lf 108860778528776) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224719069) (lf 891797393312874522) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52229017165847) (lf 878300895061114926) (lf 52229017165847) (lf 52229017165847)) (node (lf 95509714816837451367415836) (lf 7822257249148155150376) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 129757943210210) (lf 127552744914956) (lf 129757943210210) (lf 129757943210210)) (node (lf 3252619) (lf 96762392346660) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414894044227608580) (lf 1026937272601968724) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 15570903238) (lf 16577003528) (lf 15570903238) (lf 15570903238)) (node (lf 1135037413930598604) (lf 990868890010124300) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3211591) (lf 1071977664975962172) (lf 3211591) (lf 3211591)))) (node (node (node (lf 92919001391241) (lf 107214867136570) (lf 92919001391241) (lf 92919001391241)) (node (lf 130854635831471) (lf 864790094165835828) (lf 130854635831471) (lf 130854635831471)) (node (lf 1794139) (lf 1044933531652653104) (lf 1794139) (lf 1794139)) (node (lf 1040503) (lf 122059079008326) (lf 1040503) (lf 1040503))) (node (node (lf 2214797321) (lf 864777999202385950) (lf 2214797321) (lf 2214797321)) (node (lf 8120639541) (lf 9297933718055750565916) (lf 8120639541) (lf 8120639541)) (node (lf 6510338129) (lf 74770817515528) (lf 6510338129) (lf 6510338129)) (node (lf 141304358985951) (lf 8707908122574102265882) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 18144022470681) (lf 1026919680415924276) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325179) (lf 9150422824656682041388) (lf 17114325179) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 720652908609404940) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244315) (lf 108857020432420) (lf 3244315) (lf 3244315))) (node (node (lf 26940786663433) (lf 1026943869671735392) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695939) (lf 12013633548) (lf 1695939) (lf 1695939)) (node (lf 1144045712696787118) (lf 87971265249306) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3227993) (lf 1071977664975962180) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 1044956066809086032) (lf 1138821)) (node (lf 1044936279962468488) (lf 1135043458626453624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14966972615) (lf 557107) (lf 14966972615) (lf 14966972615)) (node (lf 7047094321) (lf 127554087092256) (lf 7047094321) (lf 7047094321))) (node (node (lf 7526974222789667537028) (lf 878287699444989976) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 97318390276241) (lf 1135030261064368224) (lf 97318390276241) (lf 97318390276241)) (node (lf 68725718556701) (lf 140754065293380) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615723) (lf 129757942218856) (lf 8389615723) (lf 8389615723))) (node (node (lf 8043618172539944263818) (lf 954855489308098600) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 94905178124558541550665754) (lf 1026930676673052700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140752589668572) (lf 1062924286098440200) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658083905) (lf 1071944679626866720) (lf 8658083905) (lf 8658083905))) (node (node (lf 123705863938201) (lf 954870336271843392) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197630113) (lf 8265006138411358617658) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835899561) (lf 1152998479011020812) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326251) (lf 990888681219326000) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630585349) (lf 3539321) (lf 9445804943405474496604) (lf 4630585349)) (node (lf 4094009357) (lf 963856091828633628) (lf 4094009357) (lf 4094009357)) (node (lf 7852499029) (lf 15972810803) (lf 7852499029) (lf 7852499029)) (node (lf 2056403) (lf 11811717168) (lf 2056403) (lf 2056403))) (node (node (lf 1269907) (lf 1144021517937393688) (lf 1269907) (lf 1269907)) (node (lf 93091568025198314593337380) (lf 8265096191712208519192) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9298167940976408625308) (lf 8117197971152999383048) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889361469) (lf 84666959036442) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 88521223397517) (lf 878304193461829676) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738221977645) (lf 9372080982320913285148) (lf 35738221977645) (lf 35738221977645)) (node (lf 57731139018789) (lf 9445795890026731372552) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304358969537) (lf 8560280130087163756576) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6644080675) (lf 123158725681248) (lf 6644080675) (lf 6644080675)) (node (lf 11953940565910645915652) (lf 1117018065336205412) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943843) (lf 76971183210508) (lf 16040943843) (lf 16040943843)) (node (lf 3375425) (lf 8560289146082511536176) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 85771571781660) (lf 1122313) (lf 1122313)) (node (lf 129754184654988) (lf 837761899331797032) (lf 129754184654988) (lf 129754184654988)) (node (lf 6510272597) (lf 135802974158884) (lf 6510272597) (lf 6510272597)) (node (lf 7852433461) (lf 15972810812) (lf 7852433461) (lf 7852433461))) (node (node (lf 5838675991) (lf 1026906486276390940) (lf 5838675991) (lf 5838675991)) (node (lf 1466535) (lf 900812294920142876) (lf 1466535) (lf 1466535)) (node (lf 140202699579551) (lf 127552476479496) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609606975724) (lf 1071941381092048922) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 105014166282395) (lf 1026916381881040942) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592303) (lf 1026930677478359080) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 5903651734897633214476) (lf 1892455) (lf 1892455)) (node (lf 3178761) (lf 1071953475719790628) (lf 3178761) (lf 3178761))) (node (node (lf 6912598055) (lf 1117009268907638868) (lf 6912598055) (lf 6912598055)) (node (lf 15570903176) (lf 806241099449761800) (lf 15570903176) (lf 15570903176)) (node (lf 1135037413527748780) (lf 8191345237617185357836) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3195211) (lf 999907975236206660) (lf 3195211) (lf 3195211)))) (node (node (node (lf 6198790635083801870468) (lf 13423370384) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26941189365801) (lf 1116994971833925690) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869851) (lf 16576446524) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 140750776959046) (lf 2089207) (lf 2089207))) (node (node (lf 88520954929289) (lf 1008893187278503966) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825541145) (lf 7895990175650529263644) (lf 3825541145) (lf 3825541145)) (node (lf 53332689952801) (lf 1062924286098178056) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304358756543) (lf 87966299226144) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 53328528793625) (lf 1135014320561684532) (lf 53328528793625) (lf 53328528793625)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 66527500755045) (lf 720652911562194956) (lf 66527500755045) (lf 66527500755045)) (node (lf 3522845) (lf 122052099571748) (lf 3522845) (lf 3522845))) (node (node (lf 57727649128457) (lf 1117015865977405536) (lf 57727649128457) (lf 57727649128457)) (node (lf 1794243) (lf 98415686483980) (lf 1794243) (lf 1794243)) (node (lf 8657952877) (lf 10335322138) (lf 8657952877) (lf 8657952877)) (node (lf 3277149) (lf 1071978764487606340) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1204359) (lf 3441009) (lf 1062971565098647632) (lf 1204359)) (node (lf 1342104577880981538) (lf 702645114417414168) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5839167571) (lf 16577511494) (lf 5839167571) (lf 5839167571)) (node (lf 13577380159482652917808) (lf 11811553316) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 88520417976457) (lf 878300893584719896) (lf 88520417976457) (lf 88520417976457)) (node (lf 797232803100295312) (lf 1135043455203901560) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12839492372788973043740) (lf 1062970465587003443) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 140753327095916) (lf 16980599019) (lf 16980599019))) (node (node (lf 18143888236557) (lf 1008913530189774888) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004372998078618) (lf 8412670146501176623132) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589652128) (lf 1044909887320621064) (lf 140752589652128) (lf 140752589652128)) (node (lf 70926889590849) (lf 1044923081460056096) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 106113677861009) (lf 1026926277485690944) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231053472) (lf 9298167921729048674362) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1117020816129425576) (lf 792710505600253964) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3424565) (lf 1071953475719954480) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 9445795942803289505896) (lf 9463472261)) (node (lf 26941055082509) (lf 1116978479159509020) (lf 26941055082509) (lf 26941055082509)) (node (lf 134155184283858) (lf 17181892736) (lf 134155184283858) (lf 134155184283858)) (node (lf 1728691) (lf 122057602613296) (lf 1728691) (lf 1728691))) (node (node (lf 12147990681) (lf 878296495806578716) (lf 12147990681) (lf 12147990681)) (node (lf 134152768102578) (lf 8412724187497681911832) (lf 134152768102578) (lf 134152768102578)) (node (lf 69825498701855) (lf 8781280757807751200776) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419772) (lf 792718202181648410) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121506572230797) (lf 1008913530458210348) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 9150539910550412492830) (lf 68723839311917) (lf 68723839311917)) (node (lf 64328208785445) (lf 9395535884) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304224555201) (lf 8781650066171335786528) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 124256760676515) (lf 136352864755832) (lf 124256760676515) (lf 124256760676515)) (node (lf 12027736546106338197510) (lf 8265105231896812109908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389501035) (lf 1062926485121695756) (lf 8389501035) (lf 8389501035)) (node (lf 3547567) (lf 120952453627964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469052932) (lf 92368641548328) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1433647) (lf 810742500590780460) (lf 1433647) (lf 1433647)) (node (lf 6510272537) (lf 129754385448996) (lf 6510272537) (lf 6510272537)) (node (lf 16712114357) (lf 14764703812) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429659287) (lf 1116999920441557020) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 9297915703657241051164) (lf 2023615) (lf 2023615)) (node (lf 9371954918371161129118) (lf 693629113969360904) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 1153060609204256988) (lf 1044919782925271066) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 122608365592731) (lf 1135014320159031342) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341871) (lf 1144024267790204968) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643271) (lf 7305604284502109274124) (lf 128108608643271) (lf 128108608643271)) (node (lf 3178765) (lf 130849266171940) (lf 3178765) (lf 3178765))) (node (node (lf 15503532199) (lf 1008923977362178134) (lf 15503532199) (lf 15503532199)) (node (lf 876611) (lf 990890333439754248) (lf 876611) (lf 876611)) (node (lf 8523735143) (lf 9445723834631716569100) (lf 8523735143) (lf 8523735143)) (node (lf 3342667) (lf 120952453726276) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7379454317793767399558) (lf 117660831580246) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4362477615) (lf 1135012668878323776) (lf 4362477615) (lf 4362477615)) (node (lf 16846135515) (lf 108863664209988) (lf 16846135515) (lf 16846135515)) (node (lf 8658034793) (lf 15838576720) (lf 8658034793) (lf 8658034793))) (node (node (lf 101715631349897) (lf 1116979578335592478) (lf 101715631349897) (lf 101715631349897)) (node (lf 12416622761) (lf 9150368772665060474908) (lf 12416622761) (lf 12416622761)) (node (lf 6510321697) (lf 792708306576998408) (lf 6510321697) (lf 6510321697)) (node (lf 9445881521099734106334) (lf 1062937480237711392) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53330676293657) (lf 954865384912748602) (lf 53330676293657) (lf 53330676293657)) (node (lf 70922862469153) (lf 9150593961442522431532) (lf 70922862469153) (lf 70922862469153)) (node (lf 66527500754985) (lf 8781370831999322030092) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326241) (lf 1071977664975962148) (lf 3326241) (lf 3326241))) (node (node (lf 89464347826477860678582280) (lf 1144037463741677664) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1925259) (lf 1153019920293822476) (lf 1925259) (lf 1925259)) (node (lf 7449944145) (lf 122056126218266) (lf 7449944145) (lf 7449944145)) (node (lf 3211615) (lf 1153049056546455620) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 286727) (lf 3424613) (lf 1044943972181082182) (lf 286727)) (node (lf 101716705222793) (lf 1135032459752079460) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695823) (lf 417828) (lf 1695823) (lf 1695823)) (node (lf 8657936489) (lf 96767761055776) (lf 8657936489) (lf 8657936489))) (node (node (lf 147336437276676) (lf 126456924602470) (lf 147336437276676) (lf 147336437276676)) (node (lf 97318524526761) (lf 1008922874427998292) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569883) (lf 135804584968260) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284712) (lf 129757136912476) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10404224882845128286226) (lf 878296496611885096) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 16711688377) (lf 900822190524940316) (lf 16711688377) (lf 16711688377)) (node (lf 6510223393) (lf 74771354583048) (lf 6510223393) (lf 6510223393)) (node (lf 70927023841401) (lf 8117360113933724549152) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357598865) (lf 1026927929907249210) (lf 88521357598865) (lf 88521357598865)) (node (lf 96718788228420168508112928) (lf 9150422829054728552500) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 136904835916005) (lf 891789696731217932) (lf 136904835916005) (lf 136904835916005)) (node (lf 3408169) (lf 1153049056546455588) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335443) (lf 3473779) (lf 1153051255569743952) (lf 1335443)) (node (lf 3288703013) (lf 774704907478728732) (lf 3288703013) (lf 3288703013)) (node (lf 14430134419) (lf 14899634270) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 14764703780) (lf 2023669) (lf 2023669))) (node (node (lf 87970662154376) (lf 1008913529116033048) (lf 87970662154376) (lf 87970662154376)) (node (lf 483379) (lf 7822194189957278826520) (lf 483379) (lf 483379)) (node (lf 139103322218653) (lf 1112519965414375528) (lf 139103322218653) (lf 139103322218653)) (node (lf 17114816699) (lf 720660608143589402) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569883) (lf 1116999921246863400) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723839311931) (lf 9298167905236374257692) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 9445723832432693313544) (lf 15504007331) (lf 15504007331)) (node (lf 8658034753) (lf 9445624766435030515744) (lf 8658034753) (lf 8658034753))) (node (node (lf 8264866511433774596240) (lf 1135012668542779456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1630403) (lf 8265105220901695832128) (lf 1630403) (lf 1630403)) (node (lf 7449976939) (lf 76970377838604) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 999895880608383024) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 33538124849165) (lf 1008893187614048286) (lf 33538124849165) (lf 33538124849165)) (node (lf 118211661586583) (lf 98417028759584) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 557116) (lf 8121131093) (lf 8121131093))) (node (node (lf 810733705035399300) (lf 878307490923020316) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 93696104730989123072213014) (lf 8264852999531353325596) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862875) (lf 96766150443016) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768221) (lf 1044919782925107226) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 990879889489084556) (lf 1135001673426501676) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570745373) (lf 9297969753449839362088) (lf 68723570745373) (lf 68723570745373)) (node (lf 130307766132963) (lf 9395896332) (lf 130307766132963) (lf 130307766132963)) (node (lf 1157564758855778496) (lf 96761050169380) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 88253503491431971867082756) (lf 963886881576763476) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486430125394151096454) (lf 9298194964217533874272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13429788191944845590572) (lf 8560181039900245147660) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293509) (lf 990900775847247932) (lf 3293509) (lf 3293509)))) (node (node (node (lf 110512261111943) (lf 98965711314996) (lf 110512261111943) (lf 110512261111943)) (node (lf 104465417232550) (lf 1026915282704957484) (lf 104465417232550) (lf 104465417232550)) (node (lf 8120967193) (lf 891811144321777712) (lf 8120967193) (lf 8120967193)) (node (lf 16443547829) (lf 17180917828) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 878296495940796446) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 7895981168451274506268) (lf 4362543157) (lf 4362543157)) (node (lf 53332690051153) (lf 8117288043145546956808) (lf 53332690051153) (lf 53332690051153)) (node (lf 115457138711704186634616894) (lf 8560280126788628873242) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 999903581619609750) (lf 954870335466537012) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 17114341567) (lf 8264952087519248678956) (lf 17114341567) (lf 17114341567)) (node (lf 131407143297191) (lf 8707556834106585333772) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326221) (lf 129749620391972) (lf 3326221) (lf 3326221))) (node (node (lf 15503515783) (lf 1117010368419266646) (lf 15503515783) (lf 15503515783)) (node (lf 1794253) (lf 1071955126732570632) (lf 1794253) (lf 1794253)) (node (lf 1144045712696983758) (lf 9445777877827245113356) (lf 1144045712696983758) (lf 1144045712696983758)) (node (lf 3293521) (lf 140746078945348) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 8781713137456840015942) (lf 548899)) (node (lf 828759099802173576) (lf 1117019164512288870) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 6375989319) (lf 12013928496) (lf 6375989319) (lf 6375989319)) (node (lf 7315529777) (lf 10738073632) (lf 7315529777) (lf 7315529777))) (node (node (lf 95118293082253) (lf 138551552508028) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524493969) (lf 1144031962760986710) (lf 97318524493969) (lf 97318524493969)) (node (lf 68725987057749) (lf 130853897093188) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186360) (lf 129757271130206) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 102815008792731) (lf 878304193193394216) (lf 102815008792731) (lf 102815008792731)) (node (lf 1531963) (lf 900825489059872796) (lf 1531963) (lf 1531963)) (node (lf 123710025212065) (lf 990866690986770440) (lf 123710025212065) (lf 123710025212065)) (node (lf 70927023808609) (lf 990879885126238240) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 123705863954577) (lf 1135014320964337722) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115288670369) (lf 8265105214304626065460) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904835915945) (lf 1044912086343516172) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195179) (lf 1062946276330930224) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3424633) (lf 8707908158857985982556) (lf 1089541)) (node (lf 4094009381) (lf 864776900026302492) (lf 4094009381) (lf 4094009381)) (node (lf 5704933445) (lf 15839158380) (lf 5704933445) (lf 5704933445)) (node (lf 2007219) (lf 15972810788) (lf 2007219) (lf 2007219))) (node (node (lf 792721505079361672) (lf 1116999920173121560) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1466515) (lf 8264952076524132401176) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811344028) (lf 5903588682303826657288) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2072701) (lf 8781370839695903424538) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 810742500255236140) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064438813) (lf 9371972895929856196636) (lf 33539064438813) (lf 33539064438813)) (node (lf 64328745951333) (lf 8707908112678497615880) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304359002337) (lf 1062937480238071840) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8265006124671490523280) (lf 116561655914580) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1459221260487139394) (lf 9372062987713613070400) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040960235) (lf 1062926485121630220) (lf 16040960235) (lf 16040960235)) (node (lf 3277117) (lf 8560280138883256778800) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355901063) (lf 3539327) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577741) (lf 1144001176435408926) (lf 130304007577741) (lf 130304007577741)) (node (lf 1108003719927611542) (lf 12013043748) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566517) (lf 14898937916) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087519223940) (lf 954870333855924252) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1515671) (lf 6420223628153316507676) (lf 1515671) (lf 1515671)) (node (lf 123710025097375) (lf 9127460872) (lf 123710025097375) (lf 123710025097375)) (node (lf 141304224653533) (lf 84667764604954) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 52228882915351) (lf 878304193596047406) (lf 52228882915351) (lf 52228882915351)) (node (lf 95509714830349899516968988) (lf 900825489865179176) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 134155989721314) (lf 129751768203276) (lf 134155989721314) (lf 134155989721314)) (node (lf 3318163) (lf 990888681219162148) (lf 3318163) (lf 3318163))) (node (node (lf 1368103) (lf 1026937276360065108) (lf 1368103) (lf 1368103)) (node (lf 13490503816) (lf 806232303356608520) (lf 13490503816) (lf 13490503816)) (node (lf 1135037413930598572) (lf 1044912086343876620) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3227975) (lf 1062977062656868412) (lf 3227975) (lf 3227975)))) (node (node (node (lf 110511187435657) (lf 105562781081664) (lf 110511187435657) (lf 110511187435657)) (node (lf 1071961176731410598) (lf 864793392700719162) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376104027) (lf 1071955129416925232) (lf 6376104027) (lf 6376104027)) (node (lf 974951) (lf 127556637229126) (lf 974951) (lf 974951))) (node (node (lf 3825410057) (lf 878307491057238046) (lf 3825410057) (lf 3825410057)) (node (lf 4362543145) (lf 6862972507520915324956) (lf 4362543145) (lf 4362543145)) (node (lf 8657838175) (lf 74771354386440) (lf 8657838175) (lf 8657838175)) (node (lf 141304358985919) (lf 9445777885523826507802) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 35736342749213) (lf 1026927929504596020) (lf 35736342749213) (lf 35736342749213)) (node (lf 12819226783) (lf 900825490133614636) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 6493974566855176880140) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277083) (lf 990900775847247908) (lf 3277083) (lf 3277083))) (node (node (lf 26940786647049) (lf 1026943873429831776) (lf 26940786647049) (lf 26940786647049)) (node (lf 1794255) (lf 16577036300) (lf 1794255) (lf 1794255)) (node (lf 1144045712428351662) (lf 10335059994) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3178845) (lf 1153042459476590660) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1062970465587003472) (lf 1204357)) (node (lf 8560118009301034123400) (lf 1144050654123114616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16040714439) (lf 1466436) (lf 16040714439) (lf 16040714439)) (node (lf 8657707057) (lf 129753110380576) (lf 8657707057) (lf 8657707057))) (node (node (lf 7527046280383705464964) (lf 878288798956634136) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 1144037460319125600) (lf 106114751766673) (lf 106114751766673)) (node (lf 12839492374438441861204) (lf 1044943977214443590) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8389615675) (lf 130857453863016) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 954870334661230632) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001528610971) (lf 1117002669220626460) (lf 138001528610971) (lf 138001528610971)) (node (lf 123709958095008) (lf 1071931485487398920) (lf 123709958095008) (lf 123709958095008)) (node (lf 70927023611969) (lf 891800691847757856) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 106113677893777) (lf 963877535526600768) (lf 106113677893777) (lf 106113677893777)) (node (lf 869299194036617376) (lf 9150449853951027707962) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108474212521) (lf 792710504258076684) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457327) (lf 999895880608284720) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 9445777922907221852254) (lf 2483134469)) (node (lf 7315365933) (lf 1008892088102420508) (lf 7315365933) (lf 7315365933)) (node (lf 7852433477) (lf 15973376110) (lf 7852433477) (lf 7852433477)) (node (lf 2056371) (lf 108863462883376) (lf 2056371) (lf 2056371))) (node (node (lf 1728659) (lf 756690508633669660) (lf 1728659) (lf 1728659)) (node (lf 11363716799950966136882) (lf 9150539907251877609496) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1826911) (lf 8190984947447971807240) (lf 1826911) (lf 1826911)) (node (lf 68727329366077) (lf 84667764342810) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 121506840682651) (lf 878307491996762156) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977629) (lf 7822176178857304195102) (lf 35738221977629) (lf 35738221977629)) (node (lf 64328745918533) (lf 9445804897225986129928) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358772929) (lf 8707854082677108604960) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 319523) (lf 125357748478052) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1135032463845720164) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 990868890010025996) (lf 16846282987) (lf 16846282987)) (node (lf 3408193) (lf 8781650074967428808752) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188963496369373188) (lf 107212853870620) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 129754184654988) (lf 864783497096069160) (lf 129754184654988) (lf 129754184654988)) (node (lf 8120885333) (lf 12013142052) (lf 8120885333) (lf 8120885333)) (node (lf 16980582645) (lf 17180917820) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838725143) (lf 1026927927893983260) (lf 5838725143) (lf 5838725143)) (node (lf 1466519) (lf 7822176177757792567324) (lf 1466519) (lf 1466519)) (node (lf 9371954918371161194702) (lf 129751499767816) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153060609606975708) (lf 1153006175592677402) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 122606352326811) (lf 1026927929101942830) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592287) (lf 1035937876733116456) (lf 4362592287) (lf 4362592287)) (node (lf 61029942616135) (lf 693631310845132812) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211529) (lf 4563894308) (lf 3211529) (lf 3211529))) (node (node (lf 11342766243) (lf 1135023663659057236) (lf 11342766243) (lf 11342766243)) (node (lf 745551) (lf 98415417982984) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 8560280119092047478796) (lf 1957999) (lf 1957999)) (node (lf 3244363) (lf 1062958370958917700) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7379382255801213173892) (lf 116557897359444) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 35737416622125) (lf 109964048859200) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376087579) (lf 135805256138812) (lf 6376087579) (lf 6376087579)) (node (lf 2023655) (lf 14764703824) (lf 2023655) (lf 2023655))) (node (node (lf 10805780617) (lf 1008913529518686238) (lf 10805780617) (lf 10805780617)) (node (lf 8120639529) (lf 8264925057125391384604) (lf 8120639529) (lf 8120639529)) (node (lf 70925010329633) (lf 1071931485487136776) (lf 70925010329633) (lf 70925010329633)) (node (lf 140204578824415) (lf 990879885126041632) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 53330676293663) (lf 1144021519816441908) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738221944865) (lf 1008916279237279788) (lf 35738221944865) (lf 35738221944865)) (node (lf 57731273498665) (lf 8117288045344570212364) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178785) (lf 129749620490276) (lf 3178785) (lf 3178785))) (node (node (lf 89464347826477860678582308) (lf 1135030260728823904) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1925315) (lf 1112497969007476748) (lf 1925315) (lf 1925315)) (node (lf 7449976913) (lf 108861986488346) (lf 7449976913) (lf 7449976913)) (node (lf 3293533) (lf 1153043558988234820) (lf 3293533) (lf 3293533))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 1071978764487606352) (lf 1597575)) (node (lf 1342130966160048162) (lf 774702708455473176) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14430150867) (lf 1466448) (lf 14430150867) (lf 14430150867)) (node (lf 1007733) (lf 491556) (lf 1007733) (lf 1007733))) (node (node (lf 97316510998665) (lf 878307490654584856) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912544912) (lf 1144050654458658936) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12839492374438441811996) (lf 1062970470351863900) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599003) (lf 140753461313646) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537319477275) (lf 1026913083346157608) (lf 33537319477275) (lf 33537319477275)) (node (lf 137451504287898) (lf 9298113862040845713436) (lf 137451504287898) (lf 137451504287898)) (node (lf 1859683) (lf 8191345235418162102280) (lf 1859683) (lf 1859683)) (node (lf 8658067553) (lf 1062937480237973536) (lf 8658067553) (lf 8658067553))) (node (node (lf 123705863905425) (lf 1026927930309902400) (lf 123705863905425) (lf 123705863905425)) (node (lf 9445602264933327044768) (lf 1008916280579457088) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1049465172316979368) (lf 8117360102938608271372) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473717) (lf 8560181059691454447664) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1122437) (lf 3416479) (lf 9445804952201567518828) (lf 1122437)) (node (lf 59926672416805) (lf 1134992877669023772) (lf 59926672416805) (lf 59926672416805)) (node (lf 1761367) (lf 98416625745946) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 127555160834096) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295474329) (lf 878297595318222876) (lf 14295474329) (lf 14295474329)) (node (lf 516153) (lf 9150593950447406153752) (lf 516153) (lf 516153)) (node (lf 69825364418591) (lf 9445363544462503018504) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672658288700) (lf 8117360110635189665818) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10805813389) (lf 1026915282369413164) (lf 10805813389) (lf 10805813389)) (node (lf 68723839311901) (lf 6862963506918730334248) (lf 68723839311901) (lf 68723839311901)) (node (lf 107598678076773038304280644) (lf 96766418878476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 141303956119745) (lf 8707908125872637149216) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 29140078370853) (lf 136352865214584) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 9150548947436481200212) (lf 127008023060679) (lf 127008023060679)) (node (lf 68726792478821) (lf 1071933684510654476) (lf 68726792478821) (lf 68726792478821)) (node (lf 3178821) (lf 127550328700988) (lf 3178821) (lf 3178821)))) (node (node (node (lf 84122371432583) (lf 107213659177000) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449485359) (lf 837764098355052588) (lf 7449485359) (lf 7449485359)) (node (lf 8120885273) (lf 130853897093156) (lf 8120885273) (lf 8120885273)) (node (lf 16980549861) (lf 14898937924) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671546515) (lf 1134992877333479452) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 9371702679952213475356) (lf 1368215) (lf 1368215)) (node (lf 9371954918370892693662) (lf 693629114774667272) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 2089087) (lf 1062934181703188506) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802187414) (lf 1144021519413788718) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523341855) (lf 9150593959243499175976) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777095) (lf 693631313797922828) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195149) (lf 108856349327396) (lf 3195149) (lf 3195149))) (node (node (lf 11745419427) (lf 1026938372113596502) (lf 11745419427) (lf 11745419427)) (node (lf 876635) (lf 999897532694511624) (lf 876635) (lf 876635)) (node (lf 7449927727) (lf 8707863078881247084556) (lf 7449927727) (lf 7449927727)) (node (lf 3178833) (lf 122052099571780) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7379454317793767399556) (lf 123154967126112) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416605737) (lf 123158725263456) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832853147) (lf 135802974158916) (lf 14832853147) (lf 14832853147)) (node (lf 113643749955258445950943288) (lf 15972810832) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 828750302635278472) (lf 1116999920575774750) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622745) (lf 9297942725255005323292) (lf 12416622745) (lf 12416622745)) (node (lf 70925010313297) (lf 8117360100739585015816) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099734106302) (lf 1071944679626670112) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10625756967207516225564) (lf 954870335869190202) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 96718788228421268288241712) (lf 9371954890327439704108) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 8121032805) (lf 9445453618654073847820) (lf 8121032805) (lf 8121032805)) (node (lf 3195173) (lf 1153042459476590628) (lf 3195173) (lf 3195173))) (node (node (lf 89464347826477860678565896) (lf 1035953267949748324) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8634058124478226382986) (lf 1153057303689166860) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7449944113) (lf 127553684439066) (lf 7449944113) (lf 7449944113)) (node (lf 3244383) (lf 1071986461069115460) (lf 3244383) (lf 3244383)))))))
set_option maxRecDepth 524288 in
private def p33439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfcc26e910b11ea23b438b8904a1a321ec1fd83f321a2137487e50d182d6020c04080ab21fa43442868146a15f42bc15b49c1810202ac87148b19162269a43dc31502d6020443d90530156223439790e0814b223405289c090f705ac04080ab10f543860b580810156438428e50e7861a4192052c08100de0292872c08306ca03940af487ba1ce21ba18ac31502d60204055887f21ca441c43d8850a20f445405f9106a1fb05ac0418161221921ee040816b0156020c0ba90fd06ca057c072845d10f54456040816b01560c5435783fb07d621542588ebe956f0094011801500360fcc06e8ab6a20f0c54040816b015621fc35783fb07d612ac43b848f0a0e3e92872c315010205ac055887f10de1c8c87390e502fa05ec428911510a90c560b58081220e446c18a816b0739442622f887a862b441c0b58081062a446a75fc0830102445c6ac812b1d7d0c5639b8705223a05ac0418081015643f44489109221619b41af86930a1a1b9c424883f0f52051c862885510d60ccc15381030629447e1538314a23b441c0b5808301020584265911d015621ec43783650e7e057c44480db08be214288ec16b220e020487d911b815621ba88cc083221f0b3c165815ea1f7020c87d510782d602048838e450e16443c82980ab1121443e88790fc91d70d4c1ac88eb0f422412883c705221e441c0b58083010202ac87e9053223221440bc814710a9446644886930cda020c0b58161096e020406d815f06a20dac43591150dce0a9c1938855109220fc3d48315222f04740908d9ea22b020c06d815f06a2058425b889110ce19b434986e722271ed4888c8471089443e883837502d6020c04081490156051c8685107a20e14343908e44a20f441c886d10b21fb05ac04090fca21738f4884c083029637c2883c16b0106020482981610a1a02ac722870b112144160cd839ca207065c1ce5101a1da0222433c08301b602f40af886706d60d94435904310dd1f0641c87c0a1ff020405450fd8156216287dc365073e0b3c0af50f9821243de82e875ca1df0e8c01c90ef010d421e2cc9086a1eb0394879c41f089d43c61d1808921df0ec4876c7670f661f22875c081015543a63fd88370fbd1eee3dd87bd1085439e0b58083004a008c00a801b07e643940b084d506e6057c55b887f02fa2142872c85902ee21fa871c85902e621423cec8310f391e9e42387a6916327dc0be88b0a1c3129c868c85521a2216286fc5210a7d437633180cea1b721bc4448711112143660ee856ca1af151c31f50d582ca0ada855c6732155285e50b871313e5431e0ec826693470dc42f549999332268a4fdc725218d26ae06184ac933326644d547a186da27ea3a8c7510f410ade15282b6a1a719d434d86fca1a305bc43750cf894e066c0418081028d4336423882a8f1720843c55053810613440b049fb81060aac82949ab93561ca44fd50cb8f7220be418882ea193197c36b50c78e1a27ea4ccc70f0e222662862c083216b0aac85a50c38d361b52860c78b104220ca0b2c79b105905860b082db02c942fe3af88390ef142961b990a4a17b198c36b50bb8ea21eea85cc367073d42de7738dd7023a3cd285ac3610631429604180e5214942ce339865d06021a22858c5250ad942be3db879b907e1e6a3d1c6a70e011d4e3a987a3058d42b63dc878990621e22406c847101942ae32b8688903f208440f50a98d3618fa853c69b0dad429626a8168a1470aac33a86a70c7d24be49781c1037e25b2497c93f038624ba5a4c2a905792d0e11882331b452aae40688470f0909b634d86fe84d709ac16c826c954f2aac2308aa68dbb11fc08946d98dba18a436c4ad395a62d0c1958b48a1430aac350831ea0c719cc32c8aba924b0aac18c491b8cc21b6a48ac91b124a118448a4ab9870a154e16390630f6915363398ab8874315343158552873b0e84165839ca13f0b2c16c8214a13b19942a5509b96e21c445bf50998e6e0d9c38042178612085a84bc13f212b02040208094a12703fc0ad82e2a1230c140c480fe87230e441c582e2902f205c3e1c8290f85423e16c8398a11b100c02081450129422e183868e8fd71f0441c87ea878f0e9c1e350898ce6421e185868e9347285c4f9871713451e5e314863508790986336835d0dd2098442688210f2d421618480dd01fd086618482af01b2415a109c213059a086255dc30b0d192ade06d80d909b20fec0164ab5956a2adc55d8455157d420e186868e95730c343464ab595662ae422b8ab49567116c2308ab2a1031964343478d906e1e323a6c0890ec21d343e183b2a0ff0bec1cd507d8ec641ee40c87f4a0f30e8c29d83b28f270e8c29d803b07651d3e3a78792a0ef03dc063507580760e8c1d981cb20e71f1c3c1c8010f0541c6240863e8f1f20e43c7506f890a0ffa82dc03720b60222836c03b20d707bc834c04700b1419e2d6825f043d419632b868a8f9720dc3e55063908e1e8a830c78d106e1d7282fc0f505c5417641b8768a0b707243b0878190521e0282cc4190bdd415e33b81dd05c541561b690538d4e0c72828c305033a03fa2f2c6750bca413e0f2856e96cb15cc2c08b64a09b07742b5504b83ba16441df856ca09315cc2908540a08f03742264bc58412080c17146718cde19c45e25045809e0f22821c2e706420dfa820c5210ab1) (ReplayFast.packedGroup 6 0x20fc41e47fb907e20123d4c83f0f511ec640087b08fdb20a43f647cf90521f3a3a5c8370e95004641b80108fb720dc3fd4625904a18923ecc8270c490f863ec83e08faf1f5c1f047d58faa0f823e9c7db07c11d2e3e983e080231d2c008517d810605828bdc135012a0f9c08950e78ce6439a482c35d1209436633b90d884db19d413650b18cee42c284cc67521311b7604186dca10719cc84150818ce64202845c67321152aee3398aba822b020c08a41118106044208bc083022d0466041811887930e9c1e443c3874e0f0a822c3a720891bf633a86fc863f0aac18f47038cea1c0a37fc6750dfd044e041811288570ea421540998102026204dc0810135024e04080928d1b19cc34646898ce61a22343c6730d0d15b633b856ca09f19dc827456f8cee15ba2b4c6770ad1413633b904c8ad719dc2b543c5874e0f12295c3ab0a5506f615681bca09719e482540978102025a04ac0810129411e33c9046889719e422544538cf2114a226c6790899114633c845091d70d5c47550638b2a418a338c66b0ce145e63e08756a2b3105c1ff447d88fa45628bbc47708860f841dd87d510721f328bac3e307de12b28b9c513072a028c8b5c14101ee06ba8b4c0f722d11d3601c824b0a761d32024c04922d545c611c8088a2df0e2413282a0a2db15542cf5167813a459a8b5c04b05c545a68b480c8a1c70204050840321c545a600e807495572aac0fb51678102100c0a1803d01291d6e0a08a3080ff1ecc3ad407d80fa004c03f51658cbe1b528b1c6b9093545860239086a2bf011c6b0515d8cbe1b6a8adc2fd018d456623d863ea2af002c086515580721d32802d005081e104480f5135a252179a106c20d05c53a9e753812922693a9e6ba81231d4d1e963a78770858f0b1c3de87a48ed720e43b55153a2a6049c0968ea6a2a73ca408f8ed8a2a31a043a4514f879e167a751cea31ae2356c0908daa9d473a8c08e812b1d893a8e78781251d4545363ab875f90721d7a82ac3a907fd3f167de86b11f89206615590548feb1fd440c87c49dcb3b946ea81271ac53b96091812f1dc9452e3528700a28700fc03a4ea986ca450c0b3431d85560dac18e4d6181da015a6aacd550252047c0968d609aab3aa409781271aa93aa66bb81231d514526483893704f224b28a3c08f10e14516155831ca2870b3c1cb51418c7e44a41d583fe902320c440848239046189289bd137021944fe0208139227b02d4067513b81b60dbc0af51398562033a89bc00b044544d608f8d5ea21b047c886513389fa1262898c0ed00b51d663f887e080bb20a43ac805b80ba000402d512f886643ba896c2db072d4236040908ca123036c84850f58cf243d23bbc1d904d10c6e155831a8ed31da441b877691fb11e447e477d8f661df2879c67921e544ae49286aca25316dc2da863ea24f0ddc0bf500985f60e5a802d00d2012104c802500d881a102c8065125828212b2816c51120591bee37d84dca2471bc42f651218d420c6a88ec3ab0c7d1eb641c87aca22f0c141cb44e989d2126a409c78d1025445612e821e8f5f20643d7510d86260d2a3b3c7b30ecd1dee40c877a8fe320e43f8444f8cf2113a885d07b093544261ec825d0626088287ec4790de243f2883c47921fb143426e50fb8cc21b52875c12d0935439604180b50db9438e0a18094a1c300c404450db8cf219d427050d18cf219d426b50cf87d20f8c866c55f0bd51a0e341863ea10f00c402c476f90321dba832c4f90a0e3c6a816c6f109b940861f483e30abe179a80dc38d07260b8a809c2af055a00b2799c4f90a0e3cca75fc4f91ba927064e08ebf09da13e48164ebf9382406c2729020938313bc28284fb2025269e0108017080a026a4ccc20d01f601ea499c1d32081137e18480fe89b7137c1f784da8f4719d41b687a28e0319d438042bd85560af2482c6930cda1c242f086e49203020c18cc2ab063123f628784b08fbb1f741f048ed8f821f82461c03911770224458c41b11231d9c3d987e8911b0c04063431986d60c6243dc36707311a2e339868a90df19cc843486790521d62347c6730d1d0d1e1a388c3066222ea1a3c333068e24ca42cc25110c10c5613381e50bcd029618a8867111a02940b5839d10b202940b58731108e43f242cc867062a22344378867014a05ac39e90fb10b121be43380a502d6442c43d886f02e23afc43f850d073921ee8858867014a0c5443d816b108e2234398839c90f7219c0528315219e2232437c85510cf05ac875484787f60fcc26e90e509ad029618a816b108e219c05288b0908b4334422481590722052433c87b02d623b488c884711fa0204055816b01060fec0b083f309ae03940af836b06a212dc43f886f112221ac0bd817d0cda1a6442a88510dce213c85d886691fb1c1447a8998908f05ac04080ab062a223442388ed010605ac0b084cb223221ec47e8e450e722224884885091fb1c1486d88f58ce64192423c87b112223b40b5808301b6057c1b5886b0d3219b418a888d06a20b740b084b711ea3914373850d108a3afc42388550f6a219a47ac70521ce436a476c87b062a434447688f521c2269a47ace45062a05ac1fd83f311ea442c27088fd21d6224247ec16b0e2243ac33c90e31112439c44648f582d62414480871111fa19cc87389c091db4344722887b07f6)) (q (ReplayFast.packedGroup 6 0x77c17150ad83fa1a7e85683848d3b1a7434f83fea5d30c3407f52e786ba0ef2972c25f04414b8e1e5804d107d4b86201814309594b7e3a387450cae2aea8aac3a322a94b7634d872f0da54b6e34c911ea5b30d848a252d78d260ef296ac339056d4b4e385835907014b461ab8380898343a426052cf8b5e174a965c69b0e0113a623784e88133028404c50798ec21d7c3e1907925960eca966c47908320ffa82cc6f120b14a4e0959293253110ae215926e8373169435785d2836f06e40db8786a597011c3ab87cd00ae016415982f5245148862d7922107fd49463c5879ea28749448a1478783ee1e1c2a052c987f21742963c47f09594b1682487878ff61e1a961c3f909594b062e183b2a57f19fc865837ea57b143418e52bb8082051404d52b9890a4ade09c9142a56b141c94b8d60a5674acc4489298a56700c4958c12b010d4a8601892a0a55f102428392ada2be4a5e94b841a863b106418e52ab87c241ec24b52a98266055c8a152a78ce61672952c6cf0a2612c4951c3f90b994a86044929f8ebe4a7c3f0841aa53f011c3ae87610f96219c02b845d07754a761ca82a2a537028484b52998a02106a94bc07f0fd14a3694682b281a3046c068505b83e608c482d52038d9e12aa0e4c1b3039147be2048031240647ba94ac7cf0fc54a4e4488086a3df011c3ab87cd23dd4a4623a87d4a51f1024724528d8aee41a2945c50d09614a262b182e2a50f12140b35185806a4612942c7c107614a0e2d785eca503199c5a4527f87661f1c3e4878300fe07240038058a4fb09742f5525f806a497a82fc43320bd49ee3509144a4f300ec93a5277a0e6072293ac43324e744cc3fa83b0a3e710448f9527180fe016292fd25f20d949be90085d0a4db149431f526b83be06f2934c03b0a760ed2933c475226549963cb831aa4c71f3c3eb526182ba0c6a92fc7570a761f041d9525d8b561f5292dc6f10bcd49662d5821ea437045c90d8112a0bf417c1d85257880604f404a505f8fea417a92ac2ed0cfd494e25884ad0cc21a7431f525186d6045a927c8010d79493604f924b849e025a924d07b07c1491e22a83baa26710cc899524583c2149c0de52438562071a920c0e508a11fae1d887eb08d50836102820ca47f104c3a5523da40a023291dc439240148e60039066884f109c227505f89d6417a91bc13b246b02d408b5233808e466e2078443233548c61ff81170d520c6a917c47907fd48b60a58477021148ae2d6821e8aaf10442ab522983a62aac41452279332138207dc0fb009145368a6915ea4270e9c909522580a20b8a911c083080216bc20c906f24430eac8ee521f88021b4421d84b2a43b16bc837c08320dd486e1b58820a43307cc8345217a40a021a41fc417107d485601e809d0129484e2d79158a4231014050824f0131483e11e8088a3d719748f5520d818e19a4064520b8a2612c2904c039047a481e29a8089240b43b41d952038ebe0222900c5b30b6218fa8ffc0c7019219a45a451fd8d9e174a8fdc443077547e63b387dca3ef11f431f85b307fd47d63ea87fca3e716b43ea51f183d601628f7c2b30af645828f6c5af208547ae180868aa3af08f40f791d722c1034615880cb81a2005c0655087a1c2453484351e98f921d9c8f3c23101114796003905aa3c700c40f991bd22f2421a8f0c23121c1477e243863ea3bb10042e690558da21b2423e90550c7d476e1b48820a3b316b43a551d7a29a43828eac83d00e9474e365863ea3a310048e7c6cf0b99472601b91c8a39b1abc2e651c983664722381c75d01190db61b686a70e05435e2a490d6a39747041d947d98a8220243ec51c9811a471e830821ea38b107c22651c3813a025a8e0c52d0ba146fe2d785d0a0bf11bc24c40fd81fa417a8d1c46f234546f629a83b2a3771f2c15951b981ee01d28dbc6610dad46d63e58754a36700d43e19184a3631f0c1d851af8e9e087a18ec6f109ad038e355831c81bf0b8c06f80e3005946b62af859aa357007403b51a98366087a8d3c55f0785469604e9096a347139424c506f883241ba8d0c0110eaa01628cfd1790765467617f8b48a3371d543e583baa32f465c10f5199809201d28cbc7950fb9465609f8092a3270fe42f3519184b20a8a8c7c395014606b28c6c805101d462e2c08058a313028c10582a0a30f00e48c2c43307612ace0998ab2a307121441851818de21d128bfd05d08ea0434006874a8aaf155c1595143816a044a890c031010d43f607b9142a19b00e41d850938b561d2a821c4172199410612290e0a05b03c407c82e2a01b105c1e250058ac216725a1c7bb0d7d2ace05a80c883d315840f449998d4e0db418d493384ae289a41fc55f078d20f6100820705c520e606d90928e9b0e8c3a64837807e2662418c41920591bee20c86fa905319bc4994827844e2d0a412c46715651ba633790408ab319bc2ac43b187460ec21dac3a307690ebe1d183ae87670e8c1d9467f8cd619fa373c66d0dcd1b9633686e88dc719b437143bd8cda1b921dcc3a507710ace1d283bc854b0a9415942b5854a0ad215cc2a505710eee1d283ba90470d4c821482185564482403d005081240323dec41921f91dd63de87748c4b20c431247b39062201a3cac7b30f291dce3d987728fab20e43ea477f90721dfa404c8211011201641f88229003) (ReplayFast.packedGroup 6 0x2da63a78222821b0c4c093810c96cf100c09e933482a702e40a9811296bf04b48934b3b816603cc0664b1b881a102c7fa4b1387ce4b22163c2a706b60b1a574c0350fc21f7c3f187c10f96219c94683b2957f16bc20092cd22960ffa1f0c5ab046e0c4c1f087d30ede1d3c086800b25e12af609684eb08de458a557c03507612ab6282841a8b53148429885a9231a1ba2554c04705652a9612280888fe70ec43fa84968f471fcc3bcc7c3075d142687b808689df11e42869202809f013c91244a5827a4b1a071c09f079d01a63688663264e038c277862d0cc201a40a080cb01ee142472980f101f2061c0ce80850a0a129423c84ad07c6136467480a90ef2180474d477987c618bc31386fb05c601442b38263078e433c1ea45098da239f2277c6d101c605042778d4e894b198c33086570c5a113458d84a5066e2e445c68457171d13be07186610cc6032c0ce80f100d24c9c368862d25c2028423c844d0a121414277901c8a13198432b8e531c820de4252cba9174a115c5d340e38da24c9c07185090a0a3cba071c6d11ca6195c32f86610da2198c993806901c61b343bc84a50c821e8c5529331175211945d24aa58cae197c33086d10cc64c9c03480e30d9a1de432087a3154a05145d14aa596fa11945bc44a582360dec252814502763c7c6bd8aa5046a2aa2552caa5242d2aa61ba8b6716fa426c190881916d52a9614a8efd154a070c3938b90954b1c9c5af47a3957a2afc55787a30e4e2ac23d1c2ed22064cc4148829904e62aa45568aa5037e07442c18ede8ef31e8c07481451b7a046c7298f1f06f606043bc875f0116091c7b347a381d2394c08d8ae90f4606043bc875f249a2c4a592c08f04ad2c4e0a28d4e95d30dec3d1c145014e01b40378ae881c701a499386630da2198436680cb162612b423c847f1ca6198c32b8629164a038c3d18b3b0e4e2e2499892d916ce0cbc5c24b3b8c520cdc195834116762e548a28b9f05b60b2c03780fe96774cc496c8b6a8f472e4419b834117524cc45be40e38cc6195c314872501c61e8c3958b8a8f474cc496c8b69065e2e1a071c33706560d04071933125b22db2071cb9701c61e8c59d8baf02e212f479d4b25963614242778f3a894b0dec2524b1b8cc2195c3168b251636411c22b8b209e8306fc7b34b138cbe198436886630cae032c2018b13014d3b7e0fb925105712e863f2841a962701bc03685a3260a3a52034c6630cc2129c03480ca894b0de478440d9874e4562034c6570d9a197c3688663264e129c25286af0cc201a40cf80d90a360f3c1ea8415162639f4300859d0abe3a6a587c11d24992c0e20b91a69587047c0a58ac281b3195c366865f0da2198c99384a7094a1abc3308069033e2c0c06c84df1e4a3b7c5878f410252047c5d085a31bc644fc7764f419742168c7e74edf86f63b7a792c305073533a606e844e89bf0b6c16580fe81b3067c35786570d9a197c33086d10cc64c9c25384a500d2137c06c80cf0082029a581c19f1e5e067c6748b03079e0f5428d8415162616742af86011e812c4e2c884df210a4112581c19f01d2138c57481eb00b6219c3f1841b0c2218042048f3f1e8246b47924069833e01b4037806915d3168c9828f3e80d301bc034806d033e03a42718b0316262ba47254edf8b464c147e74b139c9604a408f913d227e3b7a581c06916262c0c094811f1f1e44f689e8d669f1f01a404f8daf84a6026a581cb03023a44f47644b1380de01a4036819f01d2138c5748e52960736bc04f86171f1d2ba61bd81810ef21d7c3d68ad5266e2c0c589933115d206fc99c5337a66e4ce49988b0ea673026c6c8924d1ecd4cde0e081c3069d4cd601e8094a52f4a5c02b5333947a118451b5331852e0e72997c409265b141c20d532b89ea106a994c605207d4c9e36886cd1d39017602e8760a64b091c0465323894219843695321a642388471585311c594c8699085350a763a52990ce630a66398298fc40b263b13b420d531b8abe099c2f553119b2e41ce83993109b2f4c6c11c82371b2d4c6e9898da2a2a31b348a853198366360a5d1c235045e36425d0cba31742160c5a7519f806a467c98bc03500ad4c5601c8088a0e7091498947818ede1f923b6c7810ed9073683981cc88fb151c23e52178072485a5d8c4ed08862ec27a3c56507910936126824b1e8d4c4e7ad8f8f048e3d4a7adc241047a3d6a988d3111b5e08ec6c84d8f9b1e14ec6f1427986aa09e40e890aca623091411f82431b054c3e1fc83e70b9949563249254a61b20bc40e530b8f4e20ea878c03921e14c261fc83ef260f19dc33a85e69787013c1e34bc187ea0fec16b805320252efe2c6868c956b2ad44128bbd977a117422c8bc0977b2efc2318bc2904b1194412845f17794c1698285810b0a2ed2982cb590afe2d52981c7e125314c06237840b0fa912d63b0875f0f861f841d8841b085a138c257c4af07ce12d297fc4f908354bf601c92b0a5f741ec24f4abb807a2aea97cc0fd23a912763fa849ca5ef03e41c781aea5eb0ec43fa8498809303dc01f8389071e47fc02480b323a94bce2029094a3ab028c8ea52f18b56088a977c04707754bb627c8433083623b41d8524d8072021a856c2ef21592aee202924c8bab166455d45cf8b9e0fa42ea50998d36132484c52eb890a04520efc02d2026))) (q (q (ReplayFast.packedGroup 6 0x47ea46ac693267e4b4a454c6970d7d220e32586970b821af2423c653056d1ea604180810f4f355475147a183aa177c374479d87f60fcc423818909b90c56322858304ef0bdc33f426d862a09aa0b4c0e502d106a6136893f03520ff41f5808104ee1e742e88231046637aa3cec27704da24fc0d483fd07d617443ce427784da0ff41f585d104ee280c0d487270e321c94386899d140e27b450590990d36277c9918457139909de136893f03520ff41f591eb0ba209dc50393370cae23d44ce830b123e24bc3ce87152186282a3cec0811f1208e46ca427787d60ff413685d104ee24fc0d4888307e617143ce87a1123e0a64147858f133a25544ff85eb0e42177c81f47a18f3a15c4136893f0b8a06a48f5896d0c9e0d0c1f583fd0ba209dc139888305d224bc15a8f890f3e1c843c5899d03ee0a440e889548f3b09b449f85c507d60ff42e881a923d64224845891f133a24bc3908f8884ef09b41fe83eb0ba209b449f8081262109b6136808104a109b60d48883052e267413b8a07231a26141368321064a25b446a91eb017a03149728a0284db220c14b899d035209b450187271cad09b613b8a0711060a5c4ce828b0352395c38a826d14150e0640f861a854b0bbc2c286490e4e4afa136c1a907fa0fcc32b88f50d0e0b2c13685eb0b1a26da13bc3fd07d61abc2e691b4835302043d4825903522614862899d127e275c4aa827701064284503833d120223ac3d08a0b0e0a0a944b682e706fe1ed48888904854b06a44c28083063e18a449282cb169106a60d4899d0f52220c04082a5052e0952152c1a9133a1ea4441893f01024c44964829112a906a63d487051106020c0408353268224fc19181a912da0b9c152879d11521e9c0b58199031e0e0446a88f90206285c6ad47a792da0b9c49f832306a61c1404087a702e623e48bf90528f3b0a949a081a9127e1ea44418081033e10d43ce892f123e01b4053479d810234f221ac231047238b2152d341127e0c8c0d489ed086a0d4c4b682e70e0a05ac1c087b90f3a0adc15286410c9224bc501891f0baa26da55bc65b0ba9285e3dc879d04620a9221ac1a912da4d0449f87a90e0a1e9c0bb817d11f210d445447a7927e4864907443585ce0c8c1a98883010645f488c84b722764b4406d895500aa01b40af8277123e0dcc41181d124a2282a0d4d341127e0c8c1a987a90e0a220c04190ff123e0bbc13f837f0f6a1edc3d39111100210d44f681a911f2285c8be84b7227a282c852837313be057c22e8ab71151285e0c39162835327b4191835306ea285c0d488d50322458e45487af08ce280a0d4c14913da046c08181a925b6447c50586970186281c4e6872d2405285e4f6817706464a3221ac32306a61c149a1905311f2040c46a8199142e281c34b85c5258e1af421a80c51399414e0c7905322fa458c5055343a5b64d1488f50ffa6824d0c49f888321fe0a3c10d8954a68b282c34b872f140d4d0e4418071136d4d063d491b4a64f190c2c2867ea36b020412c484f8c9e0ada3d4c70511060ff41f580830b9a174485086cf130a4d0450193370e5a1ce44ce8a0b13da0d4c9a2816b264e235419291b51092213c3d490bb25b60e0408182f111f2061c45451b58d320d4c8da83bd12aa175c145826aa64f05ac04190a1130a1a641a988830322060c45488f905e212f4373884f21764c9c1c0534181060ff41f585cd2142261436785d10e0a220c9a0899d268a4d1c46a819903224d0a9a3d34502d60d4c179832507021ee43da879d105e1e9c9a3911f0c3e0adc33f896d0b0a272448f53479106040c47c818f030e4d0a9a2c0830102051c46a83251d454d061fe83eb0b9a17444418081052e1cf405589ed110606749a0534393da4d0623388a8a67f1eec35e533d8c920ad299dc2fb2673198c5a453378e760c1c47a5327864225b43d78a0306420c944b688d5017a0314972c8a908ca2732968d11925a14b66253851ca41f02046b6920f127d4b4606d80fea593086c49f52c78b8a1c84360528d810235c411c8f12a4a31ee43da879d0f12444415b81fd227a19242b887050d1e280a912c0831c120c4c6f65219846202041198d7aa277020c89d520f84723bf2901c461140546d62f087150d324b9a4ebc08313ad46b634986e6a34f0da42f650a78cae429a8c6c0832141455e88883bc8f1b444c96842218f1a4174110821d07be455a8bfc84f015642ec139837ea2c712dc89e5159900220b289ec6990dcd285e0418081227927ee4fd8a16a27b129c0a351038a5a485a4fbc65d13ed43de1b2839a8d3f0bbc34f81f693ef0c0434647af860219745a4434d82460c4c046834d0f5e1d8a4e4c3fd07d6020417e82591692199c33185cc919b23344fb84951391426e01b9085846222ea834d1110f09275e1b48924919b2334248849313ad2336466848f11bd419e1d383a919d14116440887f00593f0639688f49f1f0c1c39a887a9e5f1bd40ad84dc9dbf04ac0454dbd8366419a5d7c037241d2ea63028ffe974f06cc1114ba5827242522f8c3f70be12e8e2d692e4972f219c8984b91809a01e25c7c31304452e3621f83c897170c4c2d6917e970f420c5424b799b7a08d47e04b6d806648625b5c04d078d1dc63f0875f23cd155e7e0822f1ecd0f760239069236a155a1edc3db001a0f7408683130ee2) (ReplayFast.packedGroup 6 0x4c8411c9154888f111c1ca80a3041616e40429190907f105c2af883f17864f7c5e24447888e4fce3a68cc4a7e320844cc874497230f2c5c853efa682346a9f5c03927d54fb607e9198a7d710cc09790eca7d317dc66c53e78bee3a22606cc0d0cbe168a223c239088e1d3487884331c4d4f962198e4ca7c743c49f0c4331d11111e11c8446a50b1f842169284907f105c2af883f0b422f0c028868505c64f7e13286f307e130362d185a10a4a1542223d1550a5a1d3401c80890ec2219c289839522a201542b8827327c24f7c2eb8e251812303483c8e23082e157c9f181eb051e01642f583f1008644a437983c9088e2f129f1d3e30b3d41e601c9078a7c73894878842d0a260f3c9ea8e2902821bc423c902109594f86878874d007202243b08867072a16e404293df232207ac02c916100b6010c711883f0b32119412c8a68a7bf1d3471285f71c5d4f7618792371bf10886189812304421c0a0efc1e303bd05fe08e814b02fd4f6e01c84ab096210b408d90eca6cb04ec9b253d98a1e4f3a02ec1ef00ba2eba9bdc4f126f52e862758ba0a4b3097492c53d7881613b411588c2a7ab102c27688c29e27048c08e8f12a7a7141c20488c2822b04dc08a53d186c220829e7c141095d48b617d8a608a130474284922ca487490c066522d823a48b29e6c65f0aa14f2e42283bca0f3102483c53c985f60b8a9e3c53511a94f1698490daa78710cc24e91848df7143c23c86fa97470c4c5d153c1827e031a9dfd01b035d4e469c88d5aa77b113c2704d058c0a34129ddc46f08160e8c9dcd25d27654ede94a88eaa76b097c2d681b3232d4ece3f08d5aa6a714d41139352a7631ae4093849aa75f11dc92e53ad83b208429d5c36307314ea61879236a74f0ecc40bc8170b8d4e960a490e48ed3047c9a38769224d4e8e332843c8823169c208874aa27302c489c53a1888626c29cfd2370a2d2aae98087e081d715dc0e980eb15554bee97d87c4930b26143c946a98d520c7a9cec14b08ee13129cdc3c50792157c1ea52ad8a0e00d420492aca733159c1e45397823e4d1e1899346a72b1f843e08aaf0fc6219c3ef87cb08124bbc22c9162a7271d5c3aa87c10f96491c55753918fc21f048c2538f806a1024976538d8f9201fc898538581da4e12582c313023e2c12945c47925154e2e2af83c8a713100c0a284b2a46b04e491a4805900a203c2bb4803a0921ba44068802a6d34da43e35267a0f6499a9b6c79326da1f1a939c43308ea04849395387887a033277dc53b0a623bea9c2c4330fd54e0e378850d0e8d4e0615782a901994dfe01d92ec930b1f0c4c240f3807e03cc05980c8a6fb1e4c3e187e3265d4b0600380012582087a9bdc4430985449e0a59126a6f31e4c3e3874f26ef16ac11991a8a6eb18246d092e326dd0f8623a812707c14dce302861520754a261e5883725120f1a9b7c5f71b4937a69b786051bd14dc61b48268a6df183c97186151bc5449e08f9126a6db00ec9b5c53b26d308fc2d5874f0f06072413d91a8a49311d409084988dbb492455e40b981b602e436e417f86fa13dc0bf53678fde2af29b2c47f0965130e0a5847709854d8e08f83e0a6c302d409c80c8822b11fc08a535f86ca0e5a9aec13911f148662019218a6b704a40bf523788fe48da497c92f028d4d661d383d110e94d5e1f383f90ba543b604690ed0761480e01c81230626480c0464f5d846208d47ae438f871e082415153558a6a4d4e0d988d4a6a319dc1e4534f879a01e2915c1b3245547de20091f6a69b10042e683f909552ba60238ae8a697483c6aa5349881611dc3a5523f88de16b491f4edb88ea11bc76d534788ee052c0855345855e0aac08b53438a5a47729a0c43321e1477e24491dea67b102c976532b881a4312993c7950fd14c8e1ea83c6a5d318a4319854ea5cb19e407282e2a54f19dc95352db85f643da969c11d242d4b4632f854ea59304ac90b493f876623b64768d5a91ab00ec49f470b8e1623521a6c23506992e2e0938b8a854b0a1415252c788124a62952c40125494afe01a8d6082cb0bb40b2410d88ea0432466c11b11993cbe2888f2e87b71c64993400f801e0f6a126c24504992096074882497830b545e052bb807646f2954c033237917a61b285e88f4315cc3d04b3b807e2cea7a3c4171e8d2efe32d8bbea3070374974482982ae460a2bbc57710514a8620192baa51b1ce4873527781ba43ca938c5ad0445494641b868aa43311fc06c520f91da0eca901c7650b5a2da28fdc47f026e12c28dac22b21e143a687484c4a367483421e518d807e03dc55949a39346179a0d5c389035545fe292858b209945f628784aca1cb04ec8725163808e4c5a89ec409155144ee29a9216a23b0c34345511984a246fa87fc03f22d1431601c92eca14b10541ff50898866468a82dc23921e1414e05d802c9d4746cc3b04d5b8816139c20d4d5588164caa5d0c46f09352e5e095912e942f06cc29a905a94170ffc503c3a92239280e5cb876093ff00d497649ed87ae106a4efc60f1c95275e32d8686939b102495049b7890a4aa24cec8670fc64bfa4c2c7e3265925b602388ea92ab41ec5d044a58806129249fd277076524be05a8118923f49c43e445ef883e112a2f4c1891e490fc62f783f10bd1059699e816524a92406202809a91f302d408848eb881e)) (q (ReplayFast.packedGroup 6 0x10b46158c29071e02148c293d5150a0f547428e8d1cde100423c841510a23854053940f10e610349108e9690a311e40a0917c89d304ac0978e0885431ad4274421f9cf24d1c6fc40f9880248dc872836b01f106ae7258e091aaa393a0aac113022e055407cc31b104216cc2e640ef9836307431f405781f20e3ca148039011243c43b2876108661d3c433805719a239dc6b0915f281e001c73583d9080e10340d58e8880af00e4a1480890ec21f0c1d9852d10ce1d943a790f1086e021407c816b014e0e3c83c82730802087c6678e4b01da35848af8057008639a455a83a71cfe16bc2af8417237e03bc9cd85cd1346179c8c186cf10a22afa10fc38f0802021407c816b014e50a49ea940f080e1034204821f079e39cc736887510e616bc917421fa85203e4a07840d27aa0e3c200803901121d843e183b30a5a43c4216808502d6029c10f8bcd1796334c66c847915ce16bc8df80ef24260c041868021002a033210fd429281e103420383d90a0e00e4044838f0ec21d8c3bd88670eca1d3c0768d612262001c0f581b7025206041ba9115054106de72a81ab8b5e157c93e821e81f30e3ca14907900720214139808921e21d943b0843708661d3c43387c3076614b407c8c051c1e38440538cc318064f5454284011c2638347048479082a015c0c58e190b5e488c91085cd21424894435418ba40649c49d48dec81f300e4a1480890ec21f0c1d9852d10ce1d743e587650e9e43c42198437085a0e3c83c82730316333c73b840101f2392c02b8ab51cfe16bc8df80ef1cd20f3c02388eb035503be2af84170bd60a1c2ce4057800e06cc02b805901de06da55ad20327ba49c20c5c03901121d843e183b30a5a219c878843327aa062c1e781ab19a239ac542c409253d06ae21680f90b46082455a81ab150a119451040f982824a94200917501f2439c95193fc83174f5401c80890ec2219c8788433031633446118c251d062bac0f5820900b62b9c2318e89081a230a575c18b21e210cc9ea8e83136e37ec20a8c251846334401c80890ec21f0c1d9852d0ebe1f84433842d15d644248b693e515ce3a24206841b08c64c5c003920295cf10542d7855f15ce268ca0351758f5e032a884c59d2212157c2889424a2db00e48788685284a16bc2af93e50bd6097411051098b3a4fec2d14aeb936e37ec20a8c251846334401c80890ec2219c87880e901f203c498b800715ce3a2490193e495cf16bc2af92fd0bd5062e9ea803901121d843e183b30a5a219c878842d080205040c58209156a06ac065933910731734101c3f9096506ae104820303d6050407480f100b62f345e58cd3178a20e428781aa956b050420082951626173c2569339033e032a0c5c03901121d843e183b30a5a050495293d50eca1d3c878842d156a03e45758ae709c6062c28781a1118643947278dfd22120a82573d2a708022b9a55ac141007202243b087c3076614b49ea90f1085a032c3d7859d0b460efc2af8ab509c6143c4619169881a3a42575d2a702824a9420080f9033e2b9e9a69175095a23d41fd83f908f21674613855d23b92b86296916c943f0d84150438f943e50a483c838f1d292b3601f80a322d10e3e87890791cfa2b3404288c31cfa10cc2838e87071e385a566c40d08123a6c9718e70943f41e474a9429007250dc04687610f860ec41d9886720f238b466b8085159a385c0539131038609645138a5d0f5e02f45348465143d2b3683c8039286e02343b087c3010a508c12c90791cfa00e4a1b808d19ae1d843e183b10766219c3ae87cb02822b9456681eb0b32016c2328aea959b14b47168acd03862b843d78aeb0b3a155489e8e71077e115c5735437807241e473e80890236394c0948123025e385c7008e87246e26dc8728e8f06d6102c41084b4a86b1f8499654338d6a127aa14c23528510e3e051838ea207046c8815431816a04cc063442b962610aaa17c3cb07894fde05180f7007e01f49fb8074a85b1b3c72b542b8d8a18fa676c23119d950a61188e1ea84f08c471554259d121804745541fa0f2507aa11ce87230a335aa10c7e31559507e1188e2c81f700fc03c80fb00f9507617192fd0542506e1b385eca8331b1c3a2541784b20a729fac8c30812388a9e9c7af0b394bf613192fc8b4319dc33985a0a0f308e49fa94170e9a389411c874d20f217dc71792e327a6388aa0bc4470e9a381297ec26505c5224644892fca82b4b8c711541383e60722a08cb190b822c529fec8f50d16196c25953c985524f2283cd07904724fd65f29154a7e70c3c0d992f0a5831ce48f55079a7ea4fcc3a692c10ae209cc01c82390bee022483c8e23047200e4044875f0fc217dc3a684471c0a38bc6aa855f1c520fc437893fca81f141c46152c1a7e60974223874d1c0a00e411c915501121d943b085bb0e9e219c3e192c11ac146261ca9188a81b04bc0918ed8a817122c1ff50258c1617d43039024a81314ec9d34f878a7614c47c34be58a7614c47154be397ca2f8c1715407809e11241e451b1a3621e42a02c67507e1111e11c874d088e4ff47125403a1ca3b82a00c43319e545a60a09168871f00fc07b820b00ea00740a091ff04b20e3a9ffc60b1cad4ff63058e310a7645529fdc3bf15694fe633986750e8d4fde02683cca7eb1d347124bc386722972223c5b9088e) (q (ReplayFast.packedGroup 6 0x9cc16982c9044e1dbc0358397080a00f404082ad05520abc609837702ea28ac047887114fa29dc01685cb00ce2f2c53d4a2b8556308c5828c0082eb00f4040809716de24dc030417186ee21c2035c17105920b540028273041e2f3c0358a2b189a07bc1138a5080d700140b88bcf04e60b4c164839705aa083c112806b02ea294c0f7860f18b9294e15582a914a629541908ad280d708940028171179e09cc16982c9072e0b54107862f0c7a10145158c4518e631340f781b311aa295c296837d1cae181463d85af0b9a1b3c0358041087a4e02515c00502e22f3c16482d504e6083c15582a914560ddc62181ef14a60c8452a4a2b800a05c45e7827305a60b241cb82d5041e0aac1548a6d14de295c195831303de30fc5154bcf84e60b4c164839705aa083c31d862f05522f3c5e88bd704760ddc5308bcb14fa29ec613c5cb0aa12ac61bb8936954309f443241758c1e31e20b8c00504e602b20b6c17102ea05b45884171956205c4550476f8ede30ba53ec2ab055229b4537832d14f92d065ed81ef18a52b4e15582a916822b4c0478a569797295c0e18a6c8edf183c00240ef865a4bc2002cc03000a30bc3b78c0901de1f843e08793182d03be31d863d0c5e18dc5e5932f01dd2f2e61785f70c1230dc9718c288edf30bc5e5860918523024019860b0bee30ec61b876f0abe305c29d93792696097482c8c268edf2f2c31d86370c5e18f407792ad182d043604f908c800b300c002810d17da047460480370462021c3b287630ebe1f843a7876f0a0e106c0db83131825404e9548056821b0014607810d1805308e16982d705560abc088928726890436155810d246e3002086c10d179630046118bed01064e6c60d840925321f843af93f71dbd04360868c169627285c02b410d97da015c50b8c08800b300c607824f1576305c5e580052542308a002c00500822402002c501006a1014040811b0272300423a92f5085a01049c08c1301d22c4c80987e10fc61dac433810d000a4c5a809c5010c7618dc317863d258e106c077840d242630da589c3f52026010c8cf852d162530fe09c8c3ea83302243b087c32576015a9fdc401242522c628388b0a7ef08c411a8c4ca4cf499c3b148b1916244829cdc3a7009a4e6a9fac2e7064242bc411406b85920b5c07f406180c201ac80953e58a0e29e2515c2ab055228b45158321145d4f7604780aaa73700fc8094be797aa18145f3534da0ba04328fbc54923ed48be08e8ec0a2a31124222855d0ac645428fcc4fd0a1304b4917400d88ee14242098087001a47e29a3c7490e8a1a1437a82e2a2a30e4428691510c7e1bb4a0c400980124c02992c6670c7d11f62a4847ca5470fbc259514d806245348b8514f8a5a15548a7529f8d5e1d0293ec6af093d49c6367934ca4df14b49a64a85950a02222ecc4f50bb1492e202924aa4c708bc93143dd80660f72931c31315cd0f760f983dca48f0e94237926312d9490e17b81f6a45f1ae424f4fcf9dda0c4c7e75225800223aa3b8c0370ee24c7a903c52d03911b7623785ab0db9480e2fb8fd097172e2c3ef518b8246460a2ecc477029604742098509010e00343ae87db269217642625183806e4c92318c631011145f611982391b0945d649881c31281114606e845095cf06cc93847ff846a08c47ab46318ebe50d2261c6770c4e18c433985510b390426221814b098611dc08f87fd0ffe1dac3e78ae7021145b61d583e507ee174c96885d0a26308bc6d451259b5a047c6bc41cda57614d40e6511581b647fa505c6c90da217245055109872a144c0d74b8f80721f045c75103a5024ce42e7489191224b1a274c4e91c2204a472650f9887202dc0644f1388024492085d18b0765041e332843d0c72153a005c1070216002c1ef82229d933c4c76481291d5933b694381169857015ca0f90790072481c7164c1d8c22395a5e6c5351ef52e3e1d9852d0b9d2bae204841a95cf00144754acd8d9e144c9a64ab5846a33b21a6c2cd0699243620085cf26ae440c258442b846a392a1c7c0cf233a03221a6c2cb04e106ae05a8133022d062e93780b70855015ea14838f00ae062c0d593411d0902c608681b30162490a0d5c38f2852015c0c580391cf639440d58e150252022490b87650eba14b43a7905d01f237fc10fc313281e06de1eb83d9226d06ae7288c2b185200fc01c80a301ee050402481a527ee45ac0a482070a1e47fc74680b1016a37fc091847721f202320c5c18b21e210cc73b81ab1c22503c20384091d124b8c73541aba1e210cc01c80890eba1f2c105803f014603dc5c880751cd6010c20492471185062e01c80890ec21f0c1d9852d21e210b41058acd01f200e4044875f0fc21d7482e818b035606dc094821f156a2b9a0dbce0f27aa384a0c5c401007202243b087c3076614b495387650e9e11e40c581b7156a2b9c60f8e251bf239fc18985af0832173491086af214224340e1834c95cf00e404487650e9e141ca0783d908122bac97193f515ce37da575ce2f1c062b9e0d98b8e956b101c7128df90366480a203c40d281d06de7258e1f281e06cc1ec8407081a10240db8e48831700e4044875f0fc21d943a78e0f1c0a38246f681b3031608841898e1904ba088c2d784190bda0f643788aad1c35015e01c942900ae335473d80890ec21f0c1d9852d21e2) (ReplayFast.packedGroup 6 0x2da62d58b68855b10cc15692ec9573100423c86cf09de12c42168ab8a4630e8c91f52278a261b3c257522187d24b0a90cc30727f9485625386d8a417192492a91f7a49e20b28f9d1f324021b2c2a485cea3e717442e985490a8e50aa852d1f31e9e429467951f3a3e63ebc0f78d20a3e707c40f98cfe8f4b0c4c9cb81b30f4a4bc2084c40f021147161d383d29e3b3d5c1898eb48a6714cc78e4b9397260c845d544cb899649028d5c6390c66122a77dc0332825204e2d581b30b8e204c11147a39df614cc79f449f88661e8c24f510b8f2646843e283df2215468601d9408a32716ac2079246a30318a431985508a5300ac0de86390c6614a4a054f1f8c7218ac21e4b638af62d8a5b0c5850af215fc5b045338a663bf429a8f1e8a6714c42998ef2a2c7163c86c461d8bba18728a5c5d7209d18761de861d2287207c4264eef80aa03fa50fce5706263bba1b4c92506d2287a7c3c1c31c551fe616c82cb041d1dce3b987f8989707cc9aa4ab9823643ba208c46f08224d9a441c04718951eee2ae85b08847108c21081168d871c84193837f0f76220a360d30b223d19be17e93388c3f40f47c38ffc870f1b0430f86c2870719bc17781d315710afe1c382bf070544de0d18396a1ab192486a9254a2470dfc8659254886b394c21a82331b05446e1d28047234141ae019906aa1eb07bc852c1f51c552fae2008beaa0ef183c9b94185830a4d7a5dec083243120964128bbc9b7b0e948f94c718a1e31c26c7c2271b792ec605a91428df719545d8415b82b61bea61bc41927890f6e17b83da884f039461b40e181c2109a623c005188d326e0308c9a8b53105c98d45378a6e16a264bc083246131ee200922098f30fe49294c7188f24b825f3cbe702ae04d424283e3244e4baa637c6f1063a10648c94bf189da2fc2636c01723fd31ae026928888230e942084c698c1e394a633c6091ca1318609c809298bf2d3c72b4c5d8a8e47da62dc3b30fea126a62cc5650b61314e12e85ec989b41b43ab875510ce1f043e587e307624bbc22a841a9897102494b4c459346099a621c5e71346452a61fc37d1cad30de26591c4985f1ac435c8e56802f005c8d54c2996060332533ca6b0b82299a60dd1eb018d305e0979182982709049f54c09886646d2126c24d262506b61b1836f035909be1b7826e9807363c29885351b2130062028be697e711fc09d84ac97e34edc20d4beb8d9e482a5f3c13524292f8e49792ea97bf121404183a721492f4604092a1028a2f425eec7730fb92f6e288918097af120424183f908321bc496785d10bce1b2c93647d9874e1a561e688748b7f0d8c13345238a4616fc34a87d897ab103497f4bd1941612c2277c40109dd149e0f085270ad92f3e11393b497970c1c32c873f0d152ec617582b8900b19bc290880496df2dbc120823d1ead2dbe7c682471e912d6e31e862f087916c62d8852a96a311e418e90f50f79133613f837e898f133426383fe969f100436792ce968b04940434b4188124aca581c65b0d151dce3b98795226d2b4e0028c8094fb0d9c1b086ac94f701840028447182d295e020908d027e295a030c061182d295e317863d05520abc21e80ce94a700fc21e8a568c7700fc83b4061985e018431d8a5327ee4d02529cc2f00c229ec31d800514a6015c29a8c4d18b208d48788611085a2b346304a7b8a5a294e61780610c7600e41d987c90ece4fdc04448478ae2015a3b7c03b26791d6620c91228c7700145f6853d827e4842030cc2f14a618ec31782d50592083c53e87590a7a1dbc030854f07aa1a349828c6c80c30184637476f806a0014206860125da31c463484010d9e144c3b78c6b02824a2a3b7c03525da31a400284ed08364a149e7453d94fa1d6416482d5041e181429e83d500c230da29ec6150c0a185c002863d05ae14f43b78c6118be16bc58184170abe496c226476f8c0a00d40f7876f0a5a0ecc3e4807f00b2001c11388d48edf0aac5a582a9168a18bc16485a30b3e1a2c2af8c7b06420cb45a7873b16b514f631d862f05920aac154854f0d1a316c0f78b45169629645aa8b590a7a0bb433f882d0f36211c190832b169e065c56a475985920b54107863b0c5e18f416b83cf089e1d642a7868d260a31b462d8c9703de10249ca8b5116b2116c20d475985920b5410780050eb22b4c5f98c670ede29ec8b14ad38eb20b2416a820f000a306c3b7906d22c62fc453dc0e915a51dbe01a87570eaa1f043e583b315c244f23acc63d05ae113c01a82c905aa083c3ac8a7b21e21d743b087cb0f860ecc296859f0aaa44f4629876f18ce017422c8b5094fb2f545f386170c2a2fac53e8bdb08122f4401d80050c7a0b5c1e7844f25da2f7420081410d9e144c47e8bb117bd2b4e15482af00824f0253ec2c905ae0b4c16a806117c529ee3ac808894ef07c49a94061882e16bc0304a53807e294a536c5af08024b3252bc0f72701294e002862f0c7a0aa415780f7018e4e040a0843c9457027420290968edf2d046334759845608c462544b58072485c044811b0969019e219924880c30b54169931a800b0014139806704a201820bac75925310186609800500ce300c0ba827305a60b241cb83772236298449b80af00c22dba0bac067000a05d41138bf0855b0f5c97a417584560012035c4790965019e6048c03000a))))) (q (q (q (ReplayFast.packedGroup 6 0x18c154806b072a0e4445b80ff00e601941a38b910b3a33a44f981e115962d9442283fd0b990fce02b8d4c84df014420b939880d717a417f8b490c5a030c99d87af018202f42e781df0716018c45b8b1707e62a6c137838909be01cc5628b9119d21bfc28d806b0a392b167fe80571bcd09be0ef80bd0f5e4cec58b838b07e62a6c2f482ff169218b43139281017603042e780631e4a4f240d080f70dfe419c82990470f3a0f54137859c8dff2b1426d8de100ae3fda1f9c2ff169218a431392810f5e0e2c154836713f61bfc79283f3178a401254dc71915352ece73380571aa52c5e1c588b70f5e02f40ef8a3c91b716741e948cd87ce48d22e7d095052e030404d43479a9a0a7602b8e6083bf173c46d88cd0236018c0ef8a69033a274c4a341df91b623341a3838b00c62d841c4819d018202ec07b91c503be31dc620812317f1077e17f93c918da077c14e4b079aca36b40938dd695ab04a40918ea494d3030404948db91b60bfc9408a688e0f3b243834915824237ca46dc8cd02362d8c06182ff05520a64337820b1692236c0608627095e024c48a8bc494d34f4c466838b13e622dc14e48cd85fe0a4c466928107120e2c17f8b490f5e03dc31383f3279216742b183ce94cf04bc0928df2919b046c5b188cd07ce299c05d811694cf23341f483e507c60a4c14b83470716018c17f82a914ce251c9408b490f5e4a9c315859d16aa4914a0e8845078215ba533c8cd0806100412c49c9a67212ba466c2970236030c46f85cf212a1e9c25983f5052e237c2e78293068e046c03180c305fe0aa4257847911b64cd45b09281254e1ebc28d88cd0b39173e08d8b630176173a466cb5507211ea61f683f520ce0d9c5d9434785fe4ce41f580c302360d1c17f838b0f5227241fe828905fe4a042e68b64868f0fec1f580830102046c0318b630186237c25983470f4e06844668dab00ae3ef246fc2ff26711ea61fd83eb0236067403787a911b612b230fca69065e29d22e7c8f90312237a101c3e904050e2e0318b6301860bfc8ce86410cc6197433380bd071648dc4e98bc90b9e187c14c8293144e28b41988a3e8c3f123456a8b17160e2c64a0883db0e321a5c8ac86ba8b9f2ed42e78e530c3e0a64533461f8b46187c7154a6794ce170c51c4bc9895e06845b085a3041603fa572cea71c95274e846829725410e2e8ce8667017a02ec32e806316c60e2c0ce8299052e168c715861f128e237c47c461f95aa2c540e08ae48717467433380bd0cba189c0318b6305520e2c1c4818911f2263430f8a30931b2f142d1461f9d0a37fc0938e5087173b9c05e80bb01824674333865d0cc6189c0318b6305fe0aa430f838b1d8e03fa30fc5e91e4a23e416c83671e220a4c2d18bc9212a093c1f4894707c650744e9898d0c3e2c22788c093122a28c2773c1a1233a189c17f82a901fe0684763838b0a392f2646f88f917913b1e41e80fa97932d845184bc7952e2a3425f8a46976b0a5c5184bb389c2146a5b0cb61224a35925b0cb611d8e04a47554b61824604747884b298ce619d43a04b27964e3f147294b278d6a1acc7f54a9b96621c3459a49d393a61c7c3848b2893a72cc43928b26928f251c7888ec702423f2a4a3c9471d56049c79a498d943e40947e74947825a047c77348df86ca274a1a3c347128e263419788de9507019446d49fb8cea0d9c9e449f386c619dc0f293c893cb15ec54d49d399da057a48ac365071223e43d348db834203fa45bc06f20a12156296857f17911c1e6b3811f1af510d656a8583162d0fce07b83d480c70bfc94087af086a2d8421a80c32676018c1f580bd07f612cc17f928103520ff41f98b490c521ebc5b18299051a0a4c2f5870710aa06841ca85730dfe27ec3ce8e5713820d1c5e348558f522152383c2990ae2427c0398a82886b030c99d806307d602f41fd84b305fe4a040d483fd07e62d24315862d0f5e15c41548435051a415ca0d904c886b02f406184350f52068448a858313e6274c4de845520a6279221ac8db0b0622da031c2ff169218ac3d792810ae210d40319284842b1c1c72b406385fe2d2431587af250215c414c821500c601cc5418bb50af22eca541c5731505018e17f821500c615b41d3910aa50b2d842b683a7260a0f04885d245108910d606080bd05fe4a043d780bb05522d8c99d8b490c4e10d41378b5516c133b6676811096ab07845aa443585b210d482b883d074e15c41e989b90ae626ea21acb6103ca0fdc1f285cd16ca0a5c04d8bc90afe261c4a08a09066210d25e4c9270b0228125b2d095282d2d8e17f8361250a2d225b0cb6116ca2d8c5e44b57892a124c4e54b5583ce2112591c12d04921ae48854b2196422c8c2bd8bb296472d54590c5730b022d5a565c8d1119e115c46e4ac786c20c6a562cac5158e2c8425f8b28958f12f425d8b22958b2b1c56284b915954a1e05d80c101862114822887920ce115443e52858c520c6a936d15b1f3a17dc7c9515b8c1e17e47f25053877e113a636c2ff05520b8c0ed81d7108b0304829426f83b6211203ec1d904dd005e03e801722b631b2929c0371175493e280812b0559491e367851aa48300e4095905ea10300d490290e08d0f1a1c84086570b9948fe1e6807c908b075c01646e58c8a15fc33f435d8bc21c341ae867f108a1b92351c6a30df9) (ReplayFast.packedGroup 6 0x41d43e3832d16d10ff61189354877f0efc317863d055e050452943bf800a307a1dac0a114ad0abe15482af0c750d6e17690d486a314147224105820a4bc2110c4ff0a063c620fac03922020ed20efc6ad140d076e1f285d30aa1075e1b18291073d017e02f8189845608c47a7414d86ce1cd41cf4093807a024a060c23d27a902ee1158d9680d742dc0358d6502563aaa035d0b7024204946bc405f9b3e089c6c5404f809e0bfc02f82d9072e06840ce806b0186075c0ed80c101761ebc0a6802d208a22242308876829b0094943406b85fe4ce4035413190ca09ec42f410388c2222a035c7af029a01ac17f804f00be0b641cb819d16c629d417f804f00be0b641cb819d03422d8c2308a7280d7053417f804f00be0b641cb81a100d60e643828189033a07d424a864d0666077c421877502d604c40818221148d07d617f804f00be0b641cb819d03422a540a6804f05fe017c16c8397033a173a0a6c2ff009e017c16c8397033a030c54482ff009e017c16c83970326068406184af033a2a1c03582ff009e017c16c8397032606245b180c30926053459e8b9b02060ccc47c8ec4829b01ac24982ff009e017c16c83990e0a0e5c0c48b630186190c0a683510afa0d6c1998e3303ea03dc684435b818625fc4be8b5517310d460ce87050926190c13b882d100229c40efc3331151053659b8b4d06b6040c19986970d8222a2035c7af009e017c17f82d9072e06740c981a10186053451b405f80d615c44fb806b00be02f40ef804f05fe0efc9408350877f15c417f8210871b2324465802c86a30ff421a806f06a10e2e1f685f086a3067405741b18bc24b9a035c2ff267201aa0a6c4db146501ae3d789fb00d6013c0a680f70e820e720a6c0bd0186077c0d882ff01fe41441c684de80d70bfc940838b00be02f40ef81b106ca0d4403589fb009e2d8c06181a1073a1c1439f879d029a2bcc5608b0115fa2be4328851f159e09dc4159111235a4b5c25b84bf0bae177457a8afb208e114431c83bf0b4615aa28fc7f900da28a20a6c2ff01860d44940879d0a3e2c245648b2f163a2cac313814d15b21fe40398b14829b0a9c33581d105ee09dc41591110ea646b496b814d029e097c750451f85fe030c1a892810f3a18d458686930a3d18d632580c305fe1a5c28f8b330c6a2b7c0e882f704ee09ec419878b1dde07f231ac7f900da290228fc5c10c9617844828849109621343fd88011022207c35d87a10c3609ec422851f15ae18d45194845947a2b6c03680ae8a3f115c219853f0a3e02ac51a8a251476412c518479d96162cd457f8b1f165a2cc434c86510bc20ef4425882f04ee2b7407f807316311c6e2e091430c3518d603680fe845b38cc1168e528c4f191c3268b308b07161413b405f83be013c061805f073a06840ce819309bf28cc8f5933289b7118451e405f83be02f426d84df009e030402f806584a6024a02fc1df017a136c26f804f0102017c03280c107ca36ba26fc0c325e61ebc02f862720ce2b2a26dc2ff055206c416e901b01fd10d651c8a3d0b0628921c5c0bd07150ff621a8b1487172d8c0d8836511f1077e0d8836516c6046c47c80c303be013c0d0839d0e7a046c1fe820307d20fdc17f89fb00d618d404081b12502425403281a1073a1cfc541805f0ff20e2a1fec2ff0186013c4fd806b03be06841ce873d0c6a1cfc08d81b107fa4a0431584db1ca6100c26f9335116e01b42d193051e7e047c776462b880a17321fec2ff0186013c4fd806b03be06841ce873d0c6a1c6c08d808105fe2d24060862b0136024c0de83e507fa211238dc04f0e0f16e4129463582361e9c10186ff0bda18d494091d08dff0f8c95146358c6a1bfc383871b0bf235640948ea08e3735a40948eae8e0f047c0918d6f0bf235f237fce330bf23b2c78a811d1b6118d63838e5289b7136c729812d024e3ab2313c08100c916fe2768f3289b7394c79b811f1dd1077e46f804f03be0e744fd87af0e810ff602f80ac87174c142d18946842b277c72941e199c232d40918d0883bf2d8c4fd81b106ca06741c681e123d603dc08d88f90186077c3ce84db20ce0ff410a838b0b7e189c85e86350d3a105422746279512173e2308a9c8b7f16fc1998a7108c229d22dfc4931cae3b1438d810314e908568f58a7315262a5c2df84dd090642f454a8333042916fe20a83cf14fd0ff61f183e709b9077e08d88f903be393c0f392f30db2270453983331529077e0ef90470c5a18d436b83fd14e62a1c5238a95020612541998ec487fb0e2c25e8a9f08c22a2a1c5ca430443118452541df978e077c52784b91489079e7728e4e83c3046c06182ff1391077e25d84bd151d06c617f83fd279101ae02785be80cb0bfc5a488450c5606f2031c2350441013e03583e507d60e2c17f806300ca03fc1c4804f07fa31b2027c38b00c60bfc03280ff072a47ac1c482a925022d2431393c9009e079c46d406385fe2d2403583eb07ca21140d882ff25020e2c45b80bd00c60ac432e81e1080a29a41128293248a167473081df1c55078632e862700d60fac1f2884505fe4a041c585cf01fe0e2463693c903c216741ea45cf85fe01ac1c5865d07d60f94422928100c601cc922859d068d0ff63138b4883bf4c8483a406b85fe2d24316862701864a0499d87af018202f42e781df0716)) (q (ReplayFast.packedGroup 6 0x2b165a18ac516f718545bd8e2a97670a0449b4b7b82ca09cc002860515520e7472b8f0106ee264c43883f707ea0f941d5802507da3e2c5bd8b9b9702023c8ee8a0b0b122cc44cc8a8e96f70fdc1f285d1126e165c1408910968710240b28b4316f62b145c0937f1e712e66434832110d92e060b282730c0a0e7472b861507ee0fd41f6802906ee21c44c9808f118e047c0968eeb206a40c408b921b133218ac2c48a8e96f7183c74e8a4f84e605941fb83e50ba2395c1ce852d0476293c49b4b43958a00ec3028aa902ca00141fb83ab004a0fb48ee852d07661f0c3f183e507da0fd457584e317a12aa61fb83ed16f505961fb83f507ca00941f683a702ca399c5c08e45168602747408c3b1cea30f466d84090c0a183c74f8e9d1c62395c83681ef04761d5c3aa8867146a1f043e587e30a5a2abc5548aeb18f646fc2aa8e8b011e268c2f58491218e22e25a1cb431aa52e065a181650142354a5bfc939046a395a5a1cb811c8a399c1fb83ab004a0fb47408c3b187a38c411e8b7f22aa14b48ee8b42970302147338165074e028c66d8bb31cea38c402391e296872d0c72b4b7f9c8a2b163078e9c82cb399c1f290971aa62e645bf81651c8a2e0456285fd1d3d2e065cc81651c8a30ac9ac83ed07ee0eac00c801f074e4d3c86c8b80973305947228019003e1f645c8c20b23712e062f5828722d92dfe1d38b7f0d2b15c434a4b7f96fa374c0b280571c892df61f2909682cb0f9484b81651aa515061d380550a812dee9838ca882cb05943ecc3a70a830f3c43a416582ca1f6407b88751fce006400f807510a616642a08f7882cb1f6400c801f074e21d45bd816501ee01d442985991ee21506445823d08ca43c20b2cb7b0fb221d41fb83e508121504039885f02ca222c8f5859321ce21a444285cd0386183c7c4416590ea1f645bd84090a8201cc42f83a9074e33a443e80f50ae22dfc5be824104fe0594438804f10d12dfe11e8b7d88ae43c22a0c8750ae2006400f807510a6165c2cc8591110a222c443860f0a42191417c867f106620242a0823d08ce230a5bdc7d910ea006400f83a71fb6102407b807510a616647b5888b006e08f423388ba96d30e9c1e64b65935225d4190898e96c726d422a846316ab26c483388a0969b117422d88ae93ab272c4ea8b4787520e9c233845b114633a44e34103820641125a1cc131d152cf659b89e708b222ba59bc45708ca2292599c01f00321f5c01480f723fd2cc64638979066626a2597c70913512cb601f809f18c12cae026942e963f020c23f93fa963b143c8b54b198f861f8c5754b1789fe50ca58ac4f102112c3625580c509612c2e09682a0961300d449f41b983721f82226c44d17be113a580c6111c892bfe0f290b10bcd2be657c8b7f0e1a2df257ece570482391257dc29d1c7d2be6389872517012bd616c856d13451ba63d780cc8c4b443c87b42c38a42204431282c30dd12bce1778b4315912b7e34d86570e5a1b52565c71f15952b6e1b1829115b3067488b4ad78d421b6a553caa708c6119c5bd47d785960b3416482d1059e4be23bcc7790fad236e17b82ed168d0a3614688da8c4f118c87842b5856a189c8244acf8f360ae2565c48f070d2b26390828506fd13168fa84c486d7172c8ae410f821e0dac93d4017807e005a560c193222d2ae62bf81c502c92a7e1aa837e91ff16140df81648dcb0bcc1c290cb0dc9213e0e981fc85d70bac427489791e623fc22f889691af22e446081c311ad0b1e183868a81a7034c1634a9d805200640634a9b85f60e62078c0f1009d2a56887935e83cb179c0f285ec952700dc12380888a4f149c2b683ab00592a3e2d785e6951710e421d91408a8b1b142e645438a8618842a248278076072205dc0bb104e364245bc8b704052a26276925295072a0c5f54a87881a380a541c47d254929ee3008e4494eb0224539c75f0fc24c7a0fac42d03e90f0e33c8677078529c6307806094d31f841128b8e87f70b3c165816687df11ec1fd83ef18b9295e23c850d16a212aa529c61100ad293e0d9828511a9292e3078e06948b486c8504a438c123852520c3e507ee174251ec661087928ee36286cb140d28e64378992946f0fdc1f285d2946b00d493f4a33880a010409c8ba5139202b2514c69d21f528962e985d10d5e14b462d49fb8a6a07224f9c1d104f6490a4f6c1d50bc61ba23eac7c50f8641ec3f189ed092d06e63f887d50372126a4e4c24f12012706201929a92ff00cc957497da0f61f946ad4947827611fc8728bb102cd23e602683cb00f508fe11f8e3289a71094269848a899b0bbc26648db8606076410748c98fc6138c57548b787f2487c91d48a98a1a2ae2291c64b0a45159e0288567078d22263028803227921de35c918508664bea422c52d23a11e7e27c88ba8f3b093c95047759812381a3a9c039024a1b0623a92f48c7b183c70b436f860e1cfc58140df86de037a31dc65b223918e639883988633043c18c46358e760e62313c8090f3d17c635190d30ba5173e1178ae68afb082c5c8456b881a35421dacc0f08a232041da8a7b17e90ed61da8c0e8a3f0e545ed450380c232020fac52d03e9137e251843c89b7128421e445188a2018460f445188a2392c2288c57092b08dc21a4451981e00142238bed181e0ed40024435836614ec2d587932342) (ReplayFast.packedGroup 6 0x2ac40b283f500320ea400f83ed074e1a2c1058a4511ae146c5cd829700ea33a479285e90df21382345c165003200a45c885930f5e1a2c18686e9018e128c5994a7d87ee0fd41838a7d07352e460538afc9563059400c83a90052147421e88d7223a1ba2522c59324a1235e5ff89f50e3227e210ec3f707ca059400c801f17fa173410e88d701462e4246bc8d7148a2ac42c987af12f6270c19689649563091c01b8bff18821ad455889f898830e9c7ee8fd31827102445d4a45828229125ffc71f0e4a2852599c9b50e3e270a522c02b0032007c01483a7079e0e3246bc247006e0fd41f28029074e046c0978123022e3b447678ecd096210241a4c4e3117508760b28999043a046c1d38b33079e271438489c2843b08743d88765230508760b2899911ae0c3c123834b06921ad410e81651332235c1fa83e5028212c4522921915610876123803707ee0fb404681b30eca1d3c2e7821d18a63fb25fec3ed07ca09cc5fc83ab07ee009482a83f500522ffc3508bfd063d2ffe1238037112202343b1907b0eca1ec45ff8c13118a0c4c6fa4c138d5e059400c8029074e304c61d8c3d06960c4c7678ed1162e10b406680f7032a0f3c5b14c3d82ca0c8438a87271322429c4c54c3b8d5e05941a787150e4e25dc85389729827059485e933b181f1ebc34d8bde97ff0fd40148bfd8266486a4b5c96b0e2e25da5fcc3b515a52fd64a5870d12892f7e5ef8bed8e2a1c9c50c48d78e2a1c8450d429387ea00a408c892f118a231c78e829311ad2f7e4d6870d13492e6e5bf89a90e3226925bfc7270e4228525a0c72713e92bf64458719111d2b561fa80290236045c56a4ab195621c6439088dd03362692558c8e1142a066c39389a891230fd4014811b1122486c7de81251d8122461fa8029023604bc091921b1da10da60b283f5129622f449b870d125e43dc183894482cb0fdc1f283ab004a0fb40b2836911222e6c5f68bdf1562324c7918c951b82346480085d320aa3fbc5a08fe695632e6c5ef8ab117da05945fa4ab1956200e444883f707ca1744296920515622bf4558884716fd2ac65bf857117be2fb45cd889106d205941fb83e507560ea401283ed1afe2ff45ff8cbf1bd600d42e885d30a5a435c82a8d950d221a8434d8e571bba0ecc11787c3156224e449a894b0fc609cc2c48311258e18744a14b7f86d22dfc5ef8deb112245b257ecafd26292fd68138d35255a3d0a5bfcbf511222dfa5fac3a717360f4a5efcbf517da2e6c0b28bdf1e46453468c4bdf97ea41e45ef4bf586d237045fa853b1b292fd61b48dc1173632fc01a83b30f9201fc1b48dc117da2e6c65f803502ca457c6bf4bdf86d22f7c5f68e45173632fc6e0925f1b292f7e722824511222e6c1b4816517bd2fb61d383691b963f6c01c889107ee0f945f68e4517ea4c543b087c320f20ecc8e0901097eb0e9c1b48dcb1ee2091c72b4bed874e0da46e58bed047a3dc25f6c16506d209cc5cd889117bf02bc4314bd18626002a558ce45112205945588e56973722441d38b9b1cce2f4472280570ae20f345bf4bd19cce2e6c4488019005208ac49c886321e201bc216889b019a11948f5894495630e745584bc9937e116c4d84bc79142119c4df4bb587520e9c445846708b6214c674887c97370da46a94b818af215ec4934b7b83ba15ba554c8870bba224a448c3a71cea2e045548b7b1c8a395c73383691552354c0b2800507ee0eac01283ed0252224461592171d1630f49a14b81844a0da46e98fe70072395c0b28f31025202343b087c316f6391402b83b30a6a3de25bdce5706d205941398377073a02ac438436986d23a02598d14712f2231c598832b0cde258a522c3f50052231c1a28a451351282e4b1832d12f110d6490858514090da67338a0b1c8a0da41278abb074e2aa473a8cdb006a10d43e187e3258e4a847454435941639141b4824f07ee0f948e543699cae0da411782371f110da61d38a0b1c8a0da404f8435079e24e221ac2251cae399c71884351d390ca65a189370652258a5a1c323064224c2335c331125a241c49888e703a21ebc05e89450cd6226a562c625126225d419889608c4b189449a8343131d1896194832d12910da60b283e50032025472b836906322d0c436887125b618944349257065a1b64447436982ca282c7228aa907ca006404b8e5716f6219404a885b06d221b45c088710526217c0e88b9b10d20cb45624b9b8f5e02f499d888b10a6223c335c66b05ee0f6c0698834970305cc1908b9a86d3216c0b28a0b1c8a2aa41f280191cae2dec04a836910e205cc5c08b9b90a602f4434436987ca006404b89991126219472b83f707da0a4c1b085ed06d220842f09257111e40d435c903e9703216c0158019003e00a40bb8339208a4b644474b7b87ca006404b8095051221c45a1885b02e6214c05e886906420ce443691db111d2d0e1f28019012a0c6443683270642223c43486d9267204f48874ac5911e051436c4aa982ca386a527c9a5113e117c4cb4a0b8c0a2aa4307861504e6059400283f707ea0f941d5802507da282c7918ffd200640045bd8e57073a08ec1bb893710e22e6c4c94a0b8c0a2aa4307827302ca00141fb83f507ca0eac01283ed074e2b14793901116f6395c1ce8a4f04760ddc5c0887123ba282c04781b30a5a26a4463834520e9))) (q (q (ReplayFast.packedGroup 6 0xf9400c82c109f6053416882c9069e0e7456a809b032e025a0a6c15506d205340b2828104f6251449688630e4a075c0d1893c89f70b040aa830706d2053410e828104f64eac49642c182aa4cdc10e815518a605340f585cb181e16e40b283ab07da0e9c2ce82c10ade4a0c1b193ab15360b9427d85e9141a1c3450245e98386194c2a1880b0ea20ae227dc9730e1a25da160c14d03d6172c9538155043a0fdc1f283ab003200941f6802906ce1a6c54d839905920c1482a91b7019905561b48155043a0b0449b822918810b0610e825106d205540a6816507ee0f941d5827b12a221c404782c112c613ec2e68b9b0cb206542a744fb87ea00a42e591db2436267c4bc81c31e390b060b283f7075600941f682a90f5e2e6c5ef85cb0bd219d48ee41ff9c960c4c76741f983fe0b040fc4379a2ea06fc0e0896e86d3087471a41959326164c5cd4155981e08740b2837502aa06547cc837902aa0da21bccb9b0b261c844e14195850a05320c1c019005203320aac21d02ca05540c182a90cc60654503869b17d90656632837918e9060e0a6821d02ca060c0ca82851f1906560aa821d02ca0fdc1f283ab004a0fb45fa837918ca41547ca83a909f628f400c83a900520e9c06680cf19d206544fa89d50717115c4ee418398c60de4639414d830605340aac6570ce60fdc1f283ab00320ea401283ed005223d48f590e7059241549c3414d90f6060c0aa838b181e16e40b283ab074e253c0a685e50b3a476c3378727140a283c4c589730a420b9c19086530d1105360b2814d17bd253e0a6816517be060c1c585b9075219d434d850321ad21ee0a689110306059443d8bff17bd21ee0a68183122205540b28371259621ec5ff89a490f70ea4392899b0992265c22b899509b7198426d4183829a0e2c0b28183029a304c0b24155829a05940aa891115ea059410e814d02aa244443d86731212195c38a827d1256318c5c8487b92221c9c4934155829a0e2c0b2815503072e6c1fb83e50b2a17320aac165029a0554155899910421a8416e8a070cae2f7a0aac66f02ca08741c5814d10f60f9400c894f02aa025c04d818316623e346208f0d06fa24da598c32917ea25e20aac21d02ca0fdc1f283ab004a0fb42e58c5716622fd41bc8c6318ca41547ca872b07ea0f940148b7d011e063c0aa88d3024e3aea62bc1651f1a185c7254bff861623d24a7c66f17fe391c1f6802907ea04641fb8b3106f2315c75d858f062617ac4c4894f0bbe399262bc3791d760c4c393898a97ff2ffc620832912f20cd44b04c419f1a089c7ab4bff926a0ca4723487b84a22b5443d89370e4e25125fac37906f63c0a1b4c3f707ca17320a6c14d06060e2c10e8369073121ee1fb83e50b2a1742380d105018d0da60b2821d06060b641b3839d06d20f9410791a504a10da61fb83e50ba216545fa83e50032083c8e18ad4829b0da4495814d02ca1c3499b892686d30da410e887a86d305341c5821d02ca006400f83a705a20b241838305124e0e743868725125624741b481a30b4601d41e7414d843a05340b245e388be22620a6c9290e321c2438f89271256247418385e302990e2e0b2838b0e022ffc183830318ae24a25ffc16517362ffc609c91115eb1c84494470187163104607821d1f323224645816507ee0f941d58019004a0fb401490551f7e0de43018ffb0bce1a6c85e91b70e02244418480cc8e030064014830501991a2629f880b0ea20ada1c5cc4107160594607821d1f3232246458fbf06f20fb41f283ab07ee009482a90ab0d1226943018bdf0e4a3fec34d899b15ea1c048db84c9132a115c4cb4689981e08747cc816507ee0fb49d585eb0c063fea1c5cc41043a059434488d71736304c16c82110715304e10e801900520e7c54d819b1825178e0d1885e8717248c1b18367121224ac1c585e31cc9315e38c892698831554607821d1f32059462b8fbf06f2310262bc3ab074e15b4629c2cd211d31061d583a7134243644884c3d8992112a61dca0f0afe280257ac3f707560fb41d38af4982706840634c0f82ca087430986111f252ffe185868897fb19d45c8c69b140d2dbe24788d296670e9c03883d095ab2dbc6d38d9904763612558c6590a9d291610d895a91231c944d2421d843a1be637c8e608d130fdc1f290ab0d1219642e646f982ca184472d468b852e2bf21b4c3f707ca0eac01283ed20aa1a6c8644293a60e324210ec16507ee0fb410e8c83260e1804648421d84e62fe41fb83e502ca08741b48f611c9636d412785d10526174a1b4c21d02ca0da41278d428bd3059460790bc86d309cc5fc8e4707ee0f942e983a90ba2435c34d801907da18041b485ed151e161c1a78bdf0522025c1178d8486d30fdc1f285d30ba23da4149c22f069e164c49c421d9c8e38840b2821d07da0f941398bf907560fdc01285e920aa08841238037074e0da41a7829306f61a2a1a7c3f707ca0ea42e88bf50d36435a149c0890ec61dec3b287b10d5e02142e58891069e0d2c37c82b1061e0524149436982ca08741f683e504e62fe41d583f7004a17a482a8221048e00dc04287af0cae281c350869b15aa02343b287630f621dec61d8c3d06d2172c14981490df108861108fdd0a163c6a37cc3a726b61a2e78b8c131e3117a610e808504e62fe41fb83e50752174c2e6854921ae) (ReplayFast.packedGroup 6 0x170417481c30569067e18281f7033e258c327816513262da443785930ae21634488899f13420ba40e181d30b8214843c386031005067e8f58304832707dc0c98165033e1c7c4cd419f832607dc31d830d0bd226b43478997033e265422c889e832718ec18387af058e064c21a42c78c761ebc163463b8c761c640b246f983aa2192345c68b0336068c42b468b8056006400f802911a6065c822463b83ee26940b2868b11ad17a60b285e90c751a2e0d1888a8d13119445941df87ee0fd416e836103bd18ee3868709142917a60b285e90c760c3434591eb0df225d432a908b17961a244e146f98e120592344c86f0b1a1a22345c70913b11a260b28709141225d44948a1105d2070c2ee8577159e203a31dc7090e2627e22f4c1f7165e05920fbc37502ca07dc5cd44a3a146263a0fbc68903ee270c2c98b6883ef1a240b28a090df20c344ec865113862da443785710b1a24a48f58a1105de0a140e989750a42070c0fb87870d161e12186c019005218ec581888d032b0ea425185e8829b082418640f1829a03c40ca811b003200a4067863b018d1be6390872b13f105368f580f182ca03c45cd814d0df203c40b282a90cc62ff45ef419f833e21c237cc195023603c40b2801900520e9c06780c724ee1be42508727132e116c4cd46f9832a046c00c8029019e18de3308607875210f20a6c195023603c40b2801900522694303814d0942033c0b2819501e2269430384a10236006401488df019105361d48a3d029a05940ca80f1134a181c08d801900522f7c86e92dc8c0f1cac4fa430597360592104c72b0e2a27f20cac6070f5e181c0ca8305041203c40a68165173605942538663218618da303c0f102ca181c5cd8607032a0c141048165094e1b4e3958b408c6f18dc4fe871113e918de39487171431181e303863704120c14253819502ca2ffc395891c8c6f181c32b8209060a129c3698195029a059437c86370da91be632b8673140e2b7c350896b03863d5c19089830e2e2642303c6d30df225d44e1860710de24a2303c19505ce05340b281c31ece181c715858d14220a142fa92288c0f181c0b246f98d120652369c195060a08240a681650da60eac25386f9279a27bc3948a048df30da439589ee8da706540b286d30e422822369c165029a06541b48b7e832b03c40a6816507561b4c2a883a10cbe0652369c0f10da6267a374c465113d1b4e182820901e205340b286d313522e6c2e08f670dd224440e187af12c51ba60788a388da7129c4cd87130e4a26b456f89a4861b1c4c4d64305861a03c4369830513511b4e0b2814d164d0c36344830c8d1f0ea41d38c3c8d131c840b2430d860a0c345bf81648967199c2a8430d860a1ebc4ba82e7096625d40a683691412194c0b2892903863d9c344830d0d1e270c15c858d0f322844345c80d0bea15da344c3a90a3a17a632d843c8a3b006401486e886d30eac1b444b390de270a1b4c6590aa10c160a686d8841303c40a68165118e082418288dd06d21c8c38b88e111c6195c34d86d286d30c1446e836923d623021b4c8d3003200a415880c7060a237407888c702ca4a3439088e0860b082407888c7029a059438e87290e22238446988e325ba19844678465112a1474469819f10ad082607888c702ca082439388dc841303c4463816504121cac469420981e2231c104928d112a128446783f507ca0ea41d393fd059e113c22c88d0841305941fa83e5003200a447084b30e3a237431d8c1a81e30824078819b07ca00640d18095029a087412c886281e303c41b48305029a059436c8b2713f21c4c50d40f1841205040784369841203c40cb8193029a059446b86d909520da44fa88a708ca272a1b4c72511150c16104814d15be0c1c1f280f1032e05941fa8b0309562c9c44740f1860a0bec014820901e200648ff430582ca05341f2868906d2082484b80190052031c06782c7060a18ec33086d50d3617a2344c209003200a40ce80c7241a0aa40b286890d1619d4503869b0f5e235a345c2fb23d605340b283690bd305340b284fb0bd20e62344c209029a05940508a9b09f60da22f4c3ed07ee17b4144821d15f10b1e0b280190052031c06781a10c76235a110d1650b3908260a6816506d213ec1048307073508260b2814d06d213ec1f683f7260e2b4c110839d0df2006400f83a707363c941678209058e0a5c14480750bda1a6c36a865f079e2632163c6f9073a05940a6836909f60e6c1048f25044241fc1f28019074e303454e9215058e08740718096858f24f43928944844305340b2822105f60da427d839a84430594163860b04420e7472586b312ea28543868a1b15fa0a5c4cc8624858f0594110839d0d1605940a682210aae0b1a27dc3f707da0d8ca0d4109874e3f647908ff51f86042476a422184420c1c21ac019005230a21b4c3690c1617d47f243699fc618047ff42218c760c1c1fa83e5044212ac1cd90f70f5108861838220869f17044a0422182ca0e6c1b382210a3a27e438489fc858f2524160c719128908768be8b7883af215421a414d981e05341b481650c2e3f820aac019003e0e9c9a79358829b05541fb83e5029a17342a482c707ee0f940a685cd0a92055410e82c102ca235c1ce8b490342075a160c155043a0c1417d81d782ca235c00c80290e0105360aa821d02ca)) (q (ReplayFast.packedGroup 6 0x21b4199869710ae1a2c06281851582066c43c885b00ea214c255848f05ea348c35d8ca103da034c421415587ca00644928257026a025203cc88f03261c1403c81550ae2222c434835b0e3e01cc259813106c621a4447854107ee0fb4196886d133209b238fc079058b01cc42f82c5111d055603981548ddf00e491e454d9702248c2c28a0e812f1c7c5b2407980e6025c37786590032007c03c80750b261532377c09726b2164c43a44dd911a070c2e08974812f025c1fb83e50b9a150426e86ef1ea522362e0892889bb01cc42a409780e600641fb83e50b9a150425983071f1e17a439f809704ae02540c284dd10ab217c43481c3110913761fb83e50b9a1374377c7a9111d13761fa83ed09ba007c015801900523e04449904504ab12f442d409780320fdc1f285cd0a82025c1a782548d2b0fdc00c8025003e0fb401483a703ca149c2f344b390be0a144384077a1b21652039c07700e6223c37781dd0f510a361d584b280e701cc447819300ee0fdc1f2828d0b9a077434a480f87560ea415493248f7324dc19c8930851b1504129828c8e3f1c7c505428d87ca006404b82558176218a03bc07303b215041818211051a0fdc1f282550b9a174c2cb83630032007c03b888d04a109560ec830304220a341b183e50032007c12a8095111a046c1cb80770d1616645da425584aa2152379c6730cea1d0a377c88f032601cc34ac1d90a821d0c1b882668b672814455845f13c1165661d85918ae615e450243858d320abe9e59254834312fc0f3407387da0fdc03985ed041a1504447889310ca221c0c98709120a212c408882f0f4222140ee87430e82222c32185790cfe495417c886910a60aa433381a103be40220eec595055d01ce039836703ee1bd41c28733111e077443843858cea01cc16983ab07520d9c0fb86ef0c7e1bcc447838510c901ce447819300e61cdc39a887a8adb097c71c420d87560e9c5bd4073911e064c2a083f70056006400f83ed005221c4432827d041a01cc0ee82b50e6617ac44390450bbe3eac27a8fb683bb219413e835503261c141fb83ab07da0e9c445864305e616cc2f581dd0ada15c42c8858b0cfe4c3440745b385e6190c0c9870506da21b419386c306fe22143dc917f105e221c2bc867e80e71504438827d086a064c33a83ab00320ea400f86f10dda18fc1c2873309a21324445885b10fa01cc3ec816f00ee215c05f845710f108362a0886510e209f421a888f032608340398874870b21c413e81930a820fd41f2802b0032007c0148749208a0ad432d8887095621e42ef848f1f650836432887104fa0d540c983ed0a820fdc1068749056a17ac1b6886d064e38ca106c1930e0a0e9c399888b0c860bcc1c287b9105e1a5433f40738cea007c01483a7079a0f3c2d9820d00e6134426480e6914f07742c8856c8b670e9c3a485990799118e4ea85b308ca118c4fa45b3914e16cc45748c1931a229446088a2931b2634460845d139526364ee8463138d25ae4ac88d392d6234c4ee846713cd25ae45388af08b622924acc3f507520fb41d3844b089e039426e494f8c4a24c249ec3a9074e039422948d78c9e190c4b948d388be11744fa48c188b21154453488d87ca0064560809490df00ac00c801f005221ba43dc02b0032007c014881c90df21c4822817d10a521569888862903b2ed482241f783ee064c4d445e9832617a450d434f903a0d3c4a4481d8b8a170c504480b8bbe40ea2a0c5411016082c3ec480f8ae2064c38283ab074e22142cd85c10ade175c30d480b874e0eac2a090d9110e202c2bc857311160abc442480b8a820e9c1d590d9111e0fdc1f2801910160a1c43180970ba617147fc80571bc5202e44383f700320fb443285eb0bbe3fec02b8de524960e8481d87a98b8222122a0c27310be223c40582c591160f6c2c2882b22220b142a08720858b064c38283ab074e0b140e881d30f5221944438893209e175c96b480b84e60554401c7d90ae2217c00c801f00aa01e42c9858d110a221c32585c11006070c3d7886890074b140fc47a987560e9c0e881d310ca1794443479983261c144df897b12ca0cb41ad472185ee1c823c2c5df14251ca62ee89588e47207440d882f22220f6c4ad890514311c7e19c832712c11c76177871d0f721c6c38f898b0e4307f486083da8e370bbc38d471f85de0b140e98ac9064e262238ec82f0f120f6c0fe81d3141d1c6e1a9832715911c662b881930e0a0eac1d3904f0b0e175c4dc871b07791c5e1a9832706fd0abe1d58ab080930abc02442e985ae0ba20efc36703bd0536271814c8b6711845a345458b661512388c2291745195632a82b68e0316144f9463986ce18e231ac3010c69103e207937a8c7700e41d9456780824d8203ec28f00f914de2288bf889f7105c2b3443588a2318a0c9c6af03250de69fc93468663169c29b430587ce2f5a0e6c03b03990ba61679406858f0fa463c42c18a1a2d4215ac3ab074e458a0cfc98b148a25120c9c1650e32064c15a888b02ca0ad42f482c7033e0fdc1f282970582174c2e282e88327067c0c9839c85d32664729833113150b1e38c8a18856b067c1838673032617a41d583a714fa0e6c16982d906ce0d8427d8a0723d625dc4c8856f0c82196419689c510de0ad20e2c3791242242c0e28906856b24ac5098a0d12ee) (q (ReplayFast.packedGroup 6 0xaa4331863e81a7069c06988870cee08241168453012a01cc397870507560ea4449886910be0d6492a82a510662e643c582ab0d42476c31f88650cbe2154380422d841208b4229809500e61cbc38283f707da08342c585ed050e21a44428863066a2ae2143c45300e6476c1438b991c6508b6229809500e61cbc38281030966083431c889310d2175c1a9838484130254039872f08a619dc33183ab07520aa431f86a107161a4438283a7041220ac888889303620ef48a58864841301cc33b866307560ea4154863f0d8e114c17987050cfe191c3cb887881a70254039872f01a5069e04a80730e5e15c4069c68b110d02560818871012a01cc0158019003e00a4822822d02ca1b3c04a8073041212a443c83ab0752059436686c701a621a40d3832110da0aac31f86790ce61e1443e41a780e6025436386cd034d082604a807307ea0f9442b84ad0cc208240b286c70d9e034c4348337034f069c6398e5313be114221ac3351269034e03980950d8e1b341d583a9055218fc33c867311a60fd41f280bd135502ee4ac86371181025605d8607005600a400c801f208a040c43883e5012a01cc395816527f2034c43480bd0cde01d43ec40d3820621c4395816500e6034c5da86570869034e03986390642034a21ac10310e201cc1d583a9086a38cc31f83210d4221b2303c10310e201cc00c80bb04e6492c43d87af0db22b7c32b88690e0a224c56b86db06b221b434881708177040c03983ab075202ec139887110f619cc32b820902ca1cb4449853706b218fc51d86910d4221b40b8886906022d222bac28d11090afe1d583a703620ef44a685d70bba413c4b8410f9c96043c15f41718642208c725810f9ca61ed42fb91568177040c4388103041205949fc8073017638cc069ce4b0c1e394c0308a3a817701cc06980bb020608240b293f902e205ac2ba8607147618e4039886d0d42043c56b836b10b6195c44283570dca222a31cc07310da476c5504607855621b22bac103041205949fc8073064215d451d82a910d115d612d80bb820608240b293f900e6181c21a8a3b0176198c56b85748c6b0c4c75e40bb8c0e040c104816527f201cc21a8e33147605c40b580d3168618d432b836915ae02ec49a46358c0e040c0b293f900e610d47198b4314761d1c5fe865f0c6a02ec4a0863906ae1b9205dc335017619162e1896e8c7324d408788e68c6b25cc19a89448a832644191894a87170d641a9899085eb1b4c448899a82e305c4104c22d110105360a68209133505c617a838b00e60eac1d4817105561a84447863e82e305c42a084530aea181e14188628aeb38cc431832310d905c60818435000a311c0b88e4a8a83040c0b293f900e628ec12b42f58716040c039867b05ea05942a08c4717fa1d1a17ac67b0e4a0bd22a0c0d3020621bc05f888108c221e20d0c46313aa419c0d0438b80e6198c32b8661003200a406689d520ce06844fa845513cd0686230838a81a701cc0d080d30cc2195c23140d38a82040c0d0886f035e311c03983f507da2ff44408857112615d406990d1189115d61d583a90f4e18fa2a0c881045a0592229c10310e10bd60818b411335095632285750cfd08b6081872b10e1069e01580290032007c822807307ea0eac1d483ed17fa18fc44990d101a6393a0d0c0730056006400f8029208a419c31b887d08aa21e2081c255020601cc43c822d01860bec31c8853034218d41cc888b0e7a117c4ac887c83430954039822d05f618e4449810310f2030c17a880310ae0f9400c809507ea0ea41f683a705b60d945d893bd034e216c22984a1034221f2116c073020621e4330880310ae09541f28019012a0fdc1d5802b004a007c1f6802910d2181c25090450a821c3c16e82d306c241544368257065608b4431470f80e6040c43c866104aa05941cc82c9060e2ff4445870f11250bd6039810310f21984401885704aa0f9400c809505e9150603980190056007c014854085eb0eac1d4839d0f4e15dc31f82c905e915de16882dd072d09561f2801910060254081807307ee0fd41d5802b0752007c1f6802904e615dc398873d072a14dc43c90451126215c33080d30f4e18fc33b930721a209523d3c3f500521a8436381170f4d15de139807301e2114443a866117fa15da491c7130e1a27d226dc3a909b5223e339888a90eb040c43c481d8cc22ff2401c07302060ea443c8661095210f23d4c3ab075215340eb86770d16197c854471f8e1a1c944fe468b87560e9c34a8568820701cc1d5802b00320ea400f80290206059434586750d360d9c3d490450e3e1c9431f865711151ea6039868b213221f41b381030d3619d41d583a90e3e18fc32b878588ae222a38fc0f10592114413983988d17040c2bbc16500e6224c38693371115040e039802b0032007c014873d0e76040a12acaa91949034e06982548a831cf439d881c891f17843c24333846a38ca17ac2d3072d0b1625b84bd0972240c49e89e881a712dc25c893d10f901ce03982c480f320342ee857680e701e44fb80d300e6200c44742c581a60b12136c3a90cd210f20cdc5c113b1055650289e10b66115c06189ce82630fdc1f292810b99034e039885f111e064c382807900e612cc17d854107ee0fd41f28019003e04c4140836310c6402494085cd0f5222140aa8e530c96) (ReplayFast.packedGroup 6 0xa2c4a985eb101506c603b89c30b82040c03c804f136a264c39581650e9201cc15a89bb0ae6390414789530f42177c406881b0c35040e03b80dd00f2013c4da89930e5605943a493f907560ea4139828504fa244c4a983710eee1bac31f865b16c626ba06ec079009e26d44c9872b02ca1d244e183e507ee1144142891303ba26e42e685c1193501de03b845104e6037203bc0791326013c4da872b02ca1cb44df93f917fa28ec331807712ca0dfc92a883521760c8410a882281bb013c4da807913261cac0b2872d07560e9c16482d50c5e1144142827d0506244c4a989390bca0844613859a80f3013c4da8079020606c41b3873101ba0b241cc41b180f2271402789b50e26059439d89bf07ee0fb410b821b12a617b42f0827b1226083c106866f137625940ea92551056203488885590c4606c210dc079009e086c4da421780f2271402789b50436085a12ac3ab074e175c2ee904f1375086e38981650e7601cc56d8bc6842f27141f6810307ee254c2f685e11c85040e03c807305220a5c4a9893927a2086c4bd40dd8e622ff40b286570e4a26fa03cc07300f2040c14880dc8207270c0c980790e6a0d9c02789b500e62b645e340dd92a601cc14b893904360dfa03cc04f07ea0fb44ac84d7136201e44dd89c5136a12e403983f707da179c2ee901f08ba141c450819d1e7901e64e289b512b226c425c83f507da135c4e1807307ee0f9403c868b0b0e26e42e685c1203a117428388a1033a3cea03ccbc9136901b64ac8bc8809f01e408189bf00da085c17982f905da264c45089650186013c4d780dd08ae26c210bc9bf138a1c340b2820f00e6085c4c9829903461cf418189c30c8619fc4159111120a254c1b18396842f26fc4e2870d02ca083c1d583a906ea1d0c12a882b105a20343cd8217045a25ec15586a1054a2594331863f05ba2082152c22d12f61a844e283f70056006400f83ed00520cdc19a838d1272129c8ed836b0bda254c4dc820d13da26ea116c3210cde259210bc66f12ca192415b406d80f2040c4df820f045a1c1439787371386264c32182f30cfe20b441a879b2176085c03682fd06122594450833905d5085e0398273052a0a3c49c8953067a2a7a107c3ab074e15c42bc90d9137501b603c8103137e08b439b899300e60fdc1d583ed074e0c2c036820f21b2085c4dd81d90af217ac4a9827d0bbe3ee2107c07900e60c2c0368103137e08b439b899305e61cbc4e186430e0a0eac1d485710cfe20d485d82a5061a152410790a303b225ec4a9827d0e2d0c3603c8103137e08b439789c30e6e264c32182f30e0a15c433f882d0f360a9414692d512c90a964df864305e615c433f8833103e0a92185c103137e01e4116873713260bcc39789c30c861c1418589af061a15c433f8833103e0e7c152c9b90b820a921cfc103137e01e4116872f1386190c39b899305e61c142b8867f105a20041d583a90cca428c4bd8697064e1af42dc828d0f310c364e1864307560e9c86c89bb0af219fc415880d061a26e4332854e861b0e9c1d590d913761e849d689528617228423289be854b0eac1d385710b36179410689530bae09f430d422d80e6059439389930532068c18190b88207040c4e28733032608b44e1410380f20c2c08189c30e7223d2081c079056a26ec2ee84e303261c2434981dd0e7e26e44c985c10c9615cc1ac92d7109221343fd8801103e412435e86bb0c3200ec19f82ac80f3244c08189c300f226fc0c9873f13261ccc4e28359054a1ebc4b242a585de193c19c90af1591040e03c89bf003200a49468739061a4b040664079922601cc33d85850206168c4dc82a5138601e40b287270e1a264c4e281a306ce41fc1c2cf8712c901e6382872f062a2714345882b00f226ea152c9b90b0a0fdc1f286af03260f6c2e085cd106a42ec152873713261c6c1bfc99912f50a964e2868b0d2a26ec2ee903a8207040c039816503261c9c38689c31326271432f81a306ce2ff4164845104e60e7a081c9130206264c39e8737138627141ed882b222224141528952855f0d7c25f91ac854b0d8c039829100e6068c00c801f15b201ec05641038e0a244c17b858507560ea414284510206270c32f872f138a0d6412a883521760dfc1578a3b0c7e1b1c152828d12c90abe1fb83ed0cee4c1c2d08ca70bba26ea152c65f06420cd44bd89390b962b5a12ac67f0c8e136c4d7410386ea0bdc33d83ab07521abc1ed86f30e8620b441a879b21761c6c4bd86a72146203c3328965135e0ce432a40d38752199426f409588ae11945aa40778ae20eac1d3862f0cbe01dc3d44073812a0594081807310e2034c393888b045b195c5fe82c91f8108261d583a7114d034e04a8165020621c438a8892812b025403983ab07521c14397845301a6155410482f3045a0aa4331889315520d641438a3b0c7e1a441de884b105e09542ba428785a24ce2116c09500e61cbc449820901a61554229809500e61cbc3828359045a18e434c8869155215e4157422d8412034c382822d10d20a1c425882f0af24952143c45306b208240698555012a01cc3978705155221b42bc83bd24aa188c415880d0ab2476c37c422d88a60d6410480d30aaa025403987390e0a21a417983ab0642448c2b892d10b29082604a80730e72222a069c09500e61ce4069888a834f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273a0cec5c11155026e0ce809b00ee077c0fe81db0325077e17e802a833b026c0ce81de841b01dc0fec3371429077e1b383070e6a0e6a0edc73708c5067e1d0820c827b04f44ec88e1092227e209ecb5716de233a071c07307ee0f9414b85d281370e9c01583cd04ea01cc03b85e90e7e00ac17e81a3061a038c055809b027a023c13e413d85fa17a439f8364813709d401580730346038c17e809b06c6039e00c80290531026e03b85e904ea1cfc01580730346038c056807101560c342b887050136023c45c88e311c222fc0fe8314813701dc13a802b00e60b9c0d180e3015a01c4055857107ca006404d80e70a2e17a417a84b707ee0fb42f680730e7e068c1d583a70422394c2b78355072e0b3c17282fb042a0c640ed8625033e190419e897681cf0f9400c809b0bd20fdc1f685ed00e6326c17e873f03460eac1d483a70a1a04f4754844b0aee0844729856f06aa039c1b081df0c4a199c4ba866b12c1039e014801f01ce24949e48625113a259c22c896881c70b9c13a807300ee17a439f802b05fa0a5c0718365817a0cdc2e2893b08ca226a19bc68913b1038e01583a700e6038c2b880571a9d0c5639185e10c350c3601582fd003200a408d80c885eb0b6c1b2821485cf09d4039807700560bf40d183f707ca006401485cd0ba6152414b821b053340240664283860600aa13ac02b00e60bd413a427d91ba225423288ce84eb14742314271859e44b20cec073003200a40ce81970191085e1d583a70b2a43640eb416587520e9c0d089d508c627d422a8ce913cd05561428382829b266c142891c828f164c01540bba29209d4141891080ef0b9c03b8147017605340b240bb80ee0b9c0158073060601bc0aa86cf017507561d585930a95055603b82e7028e06c40ae802b00e60c0c0388155066a1ebc0ea81c5042d07560ea8072842f01cc70f832903ab023c12c415d85561a8419b4147828e05540398197005601c414c80ac828f01cc0aa8197028e09cc1ce873b00ee0b9c01580ad00e601bc4b5414782aa01cc0cb8451028e0e742bb8a3b0156023c0ae8e1c828f01dc173814702ca4cdc0ea414780e6114401583a701c6051a0bdc6451261051e1f682e700ee0fd40bd814682bb0cd499d81c4828f1cec03993d102aa065c03b802b07ea00a4053806f028e046449e88d2828f01cc037873b032e051c36386cd02ba281a0fec8b904f622fa0e7c2c908a209cc1cb415580560064014815505fa073c33980c702061b1c8f541cf80ee00ac17e82e712d5057633c88d282ab00ac03983a705e601dc17380ba80ef00ac00c802905fa136c0648155061a01dc1548073011e0574168827c82bb4ce41864155861a00ac960807709b60bf41738073003200a40b280c903324cc45ef4077805201dc01582fd0032136c0644077861a00ac17e80c500ee1cf439c836b00ee1ce439e8705061a198c06284a700e6066401582fd05ce0ea41d3837515ae1b6c34883cd079e145c2b8807102aa02ac0ae844f059e2d220aec3f507da138499c8139221d055625b8055071601cc0cc83f5074e09cc04f829b028e24bc080815d0996055442587ab0dce26442a0911e82ab20bc3c4837f05de07f40e7828d04e2175c10b831502a90dfe4938b37122d0dd615483f707ca28ec2e882d1250109d613f827512a10dc614d91db06510c3618684a700560bf400c80290c6e03321b5c9950dd226921aac073074e0f341e780710b390cf61ae894c866f19cc32b8a0680ef01dc0394329865225e421a8960866b0eac9e6430d80560c2e00c802906130bf406342e780560e9c173881d05ae0b2487982fd1f822d6c25088d286070e9c1e742fd80e60bd61d382f285cf00ac03983a705ce0bce03783ce85cf19d434d810303050b665b4802a854b0fd41f686ed09ad0a3e4d48285125109f651d825880fb09f44d4807d12c509f613e8975066a252213ec33d0f7109568a98e4a845b0a145d9421b85a6077a10bca19134a25144c5838b06460ef488984cc842b0fd41d483ed074e4ef2108c2cd05b244da05ec0bd142908360e28e2a83ab248c38f8a1883630bd43a38164834f069c47b84b911e5069e25e84bf13b905f6493835b121505ee4ac84d682e3168c106859a821f2234490410387560ea40d340dd87524e8a05ec5c5128901f615883430f7101e632182f323ee19fa03bc19925b1013e32f8bfc805701e44c9804f136a01cc1fb83ed0e56059403b8745138a1d1c1ac802b050a09f44898953056a09548ed866f0bce25ec4b2807d0d3208b417388f1077a05dc3c6402b809e26d403c89930e56059403b87450e8e195c4e2835927f20eac01580190752007c0148451147618fc34886a10d8e25ec0b8896501ba043c192838d017a02ea06ec02b0032007c014817b02fa0e3405e88a080ef01e402789b513261cac0b293f907ee0f941d5802b00320ea400f802900ee270c3a480dd020606c42dc85cd03ba196448990a30c7e0bbc4bd8691064e1c5c3db88010d7a2b2c1c3864f135e124c4b280c5071906c603c804f136a264c395816500ee1d241b4810300ee01e402789b513261cac0b2874913860eac1d483a71372170432581b112260bbc2c08e4103aa26ec2f2895306aa1b0c4bd90a30cba1a041c241d59372244c2c0807307ee0fb42aa852103a6167c3c381c11272) (ReplayFast.packedGroup 6 0x74c0b990ac8233084408c814f80ee026c0fb81470e6607441f283f701aa17341d483a70866053c225850d1d0d053e21b842f086607440a382d90ae2035403b809b03ee1c144f489e113d619b4349802b0d76163442089e30bba0b0a08cc211085a05240e882d900ee026c0fb81470d020f941fb80d50b9a1bcc38283f507560ea401483a700561d14255858d214604642198c9f193a3ba450386ed089640ac4cb891913c6053c0a5815102a90846219841d085a05240e882d900ee026c0fb81470d020f941fb80d50b9a1bcc1f682110e6600ac2c682fd0bce326c503869108b210dc44c88ad116a22ac10ac5dd186a2012108c43f03a201dc1f283f701aa17341fa83ed074e12ac26c900b088640aa0e8c1df0422035403b834f05b2026c0fb81470d0215c4379807307ee0fd41d483ed074e0744225844f05ae0b7c0728a070dda441c356843d00560c0c2c680550bce07ec10a9079013e352410d84330335086e06a8077013607dc382899f1156255c47d817304f1085603980d500ee0d3c1d483a705b2026c0fb814703a2113c34086f305ae281c22586ed07da1d14015830301ca441c21e85110156023c07941fb85164dc20e8c1d103f6035404d85c1133d07ee0e8821100ee026c0fb82d9028e1a0406a83ab075207ec1ac83530b82283485189868423035403b810e83f703540e8819d050a0b6403b809b03ee051c34085710de6035438283f707520fb41d38451140e1a442e089e108ba116401589ef139e0ebc2c68733087a1f0c50085e7141a14343f1861d100e106a0e8c0d500ee026c0fb82d9028e1a042b88705135224a414788b3141227a40e881fb0a76117422c869f13f227640bc819511c107ee1d583a906b20d4c2518a1a83a301dc494814705b2074c508858d0055051e06a8077013607dc01587490e860bf434785b3028e17040158077013607dc3a487430d1e0bf427181d103f6084457587e10f822cf41d8421180ee0f941fb80d50b9a39f20fdc2d903a203542ce855500ee026c0fb874909c60f941fb85cd000200ec7bb840915d64a5415941d180ee0f941fb80d50b9a0e9c738414780ee026c0fb874300561d2434782fd042103561d580d50cca0ea40a390a305b215c403b809b03ee0e9c01582fd079e165c2c9858900aa1d2434781d1042a08340fd8926842b026c527420d850a1c720e8c0770421051e16c8077013607dc0a38742839f0a144ca40d580ee026c0fb86f305b20eac1d4802b0b2e164c2c487490e860bf43478671039e199c40790a30d221bb410681d1134a249c45789e71316283c17780d5054e1c6c1a981d30aa5074614685b905b201dc01585970ae2026c0fb870503a22444487832700f10746321828d0b7201dc01582fd05b215c404d81f70e0a01cc00c802904ee20b440086bb091a03240cc8516839f00a401582fd0032033204bc09b00ee025a0d1c40d1ca9064e6ad92310fbd026e03b81a30056026c00c802903a20c241f283f700ee026c0e786650b9a068c0e882150326086c3a08271069e394c4cc8ac484e301cc14b8b24839f01dc04d81a3042a064c10d874106ce19d403983f507ca0ea41d3843d0962065c05f81cf140e1bb422588d2843708540c981a3013601dc03983f707ea0f941d486730cb61cd410d843d096204ec0cb81cf2256281a10ac1a3013601dc1fb83f507da27e410a8a150cb60c1c0158b03177e2adc39a868d03a2284449489591436135c2f3859312ea0b142ee8a0903863e0a10ac077034627e41d483a704e227a4674821484e3068c03b845b13f1085623388b283a30fd41f281b5818a12c413641a3813601dc1d483a706de00ac17e81d104da068c50a88b308be27a4347844b0a1a17a20d1c09b06de00ac0e8826d091a01dc334821b074e01cc1e683cf00e215c40d181930e6e06d450c892704e22124425880110220854310864b140a162450785dd03a6156210ac1930e6e0bec1549281042909c613a8072836b026c01583a9074e074413681930a1a112c03983cf00e20bf40da81fb8bc624620dac64301360dbc01583a9074e074413681930a1a112c39b8705091a19a415882a900ee01cc1e683cf00aa01c42b882fd03460bdc1ed882b106620b440691110f16200410a852d0b1206d422f88b5115a0abc427889704e63aa20dac9eb13c617740e9884f03f6156414081b520e9074603b809b06de00ac1d38073079e01c417e827d0326235c382873703a225dc44e890b12e61a4c2c1845f105625a48888427057e0d7c47441d180ee026c1b7802b074e01cc1e683cf00aa01c413e81930e6e15c414c834304e209cc1488297125a251448381d10e410a660c9870511ae0bf414c8a19115e1a4c175875110861af435f85c1091a0374502429983261c141d383cd0ae20d6a138c07701360dbc01583a700e60f341e7807104fa064c38288d70ae20bf40d18345068609c487982b905da0a6215cc07311ba4f744a242998cfe20b43cd82b905b6117c44a829911310b6e48c88d10533070c06985b284fb0e9c03983cd079e01c42b882fd06de068c1d48a15116625d446d845f0c9227a4347844f0896286c16782db096e0d744ae8291072d09d6482895b0522402210ac21b05f617a43828073254e281c34886bb069e0a5c89b421193d2285422f88b283fb1bb486b41db8336)) (q (ReplayFast.packedGroup 6 0x89404d833523020a3405e807d158e2b1205ec119044a00ac05e8f4112e5046601580f10e0a23fc4ba85c51cc5026e03680730136165c599409b8232026c01580f10e0a051c146817c828f0cd44948343051a242a08cc09b044a01b401580f107ee0f942e981190b2e32246458a3a82330fdc1f282250ba6035c06e8555005603c41fb83ed009e28ec2f3811912550376015822f189d035e01580f118e631d451d409b844a026c06ac57122d9026e2b883a0812f06442584095891e1ca44af406d80da26bc04a806d135e2d8c01580f10e0a1cfc3998739132627144e18359012e418c4898285013626ec2ee857b25ae213406e83808137161c3454097805603c439c89c30e662714349873f13260d641fb83e507da17344dc85c1012e3fe404d82b512260a1438c89530bda17847ff409b938a00ac1fb83ed1376179c2ee8ffe812f15c42b9868b1375025604a89be80f71b1c503406d81ae026c0a68097091a00ac078870507ea0f9400c801f028e01b406a8a0720c61a44363807b1226270c06180bf12ca12c4465864f06de1ccc1a28993138a0d6457940d78136025c01580f107ee0e9c8e8814701ae03545038fd702e226c42218ff30a1a0a920b8c02b01e20ea41f683a70896113c07286ed220d053e0ce88b2829b053404dc6650cb6026a0a6c097028e035401580f107ee0ea41d38a07029a1bb422589b1029e474406b81519fae110c7f9414f812e0eac1d4814d214625ec01580f1028e035450386c713861c141fa83e500da1cd40ee87331326244c586828512ca193c9fa414d828e035450389c5029a1a2c2b8814f0b0e01b20a7c097005603c436389c30d22051c246870500e60fdc8e8809b1372035c68a82b50c96244c35d884110761ecc8888543120a07040f7895312720a2c7cd414d812e27140a3802b01e20fdc1f689bb0bce177468b814d23a2035c7ff414d8bba00ac0788097028e035450386c713861c1403983f707ca01b40ee89130af603747ff85d31ed207bc30d8f9d10360a2c888890512a503762dc836880db051c04b80d5140e01b406e414780560fdc1f686770cea4c1c4dd89c50233177464840dd937e123401580f10e0a1a4436389c30c861aec420882f07b6244c107867f24aa0be44b280c3114101b604b80d501ba128440e806d136903764df83ab0b7242742b88665012e00ac07887051386037406988cb051a25941a2835a81ab00ac06a40dd805603c41fa83e507560ea44e18741161a428c3cc409b812e00ac04d80dd042e322c06b40dd8136025c2cd867701af00ac07889b90b82270c33086c7140e03566408ad314e20ed204dc097005603c41fb91d107520e9c7eb89bf137215fc7fc81710582112c9d08ff2812f00ac078870507ee0f941d4863701ba10f413685cd0cb6270c4df89b912ca15fc1ad834506720d0c465899304e224e203bca110bbe2572015c07700e60a0c038802a80ef077c04d807703ee035c3a281d105b2051c34083e507ee03542e686f307520e9c64d8a070dda112c46083ab00ee026c0fb82d9028e1a041d480d70e8a428c0e883e507ee03542e683f5087a2c3404b8e5281af074416c8077013607dc0a386810cf60f941fb80d50b9a0ea41f683a709c61ccc06b842d087a1434015858d0bce201c73e841b0fc61fb42348e7108863a3a06bc1df00ee026c0fb81470e66035c16c83f701aa0fb408c88a1116622d445588a30b1a1a4c326842f0bce0854456411980ee026c0fb81470e66074416c83e507ee03542e683ed0232276c015858d0bce27442ee8e9a823311640a740d781ae0e9c4728119099624640a6891700560bf422c8898829b01dc04d81f7028e0464399892b12520354490864b122207440ef8195113222e41788179067e1c2a08cc0771252035404d891103a20b640fb81470d020f941fb85cd07560ea43a290a30299035e0e882d900ee026c0fb81470d020f941fb80d50b9a0eac1d481510e8a428c08c80d71252053648783271ca5046610d81510136266c0ef845d113d035e10d821102a204640e882d900ee026c0fb81470d020f941fb80d50b9a0fd41d480d704fe073c0a690f1087a12ec25881451bbd035e177821b01ae08441d58077013607dc16c81470d020ea40a88745214600ac2c681d10de61c142288a070d2209d41538279064e09dc38b864b267d09de1ab80d500ee026c0fb870513de09dc500427986ae01dc04d81f70e0a28444fc827782ee0e0a13ac35701ae0f941fb80d500ee173404d81f70e0a260c4c481770976328c1c1421b85b201dc04d81f7028e0ea41d3821108960eac34081510e8a428c06a899713d224644f08981050a0d5c17786c28423026c03b81f702a21d140a482d9028e1a0437983f507520fb41d384d902ab1bb422782d7140d054608c81d105b201dc04d81f7028e1a042b883e507ee03542e686f30e0a0ea41d387330056163417e83031936015450381550d220d7c0a8844b096e1434373843d1096245c0e7899513a21e24177884e82a301dc04d81f7028e1ccc16c82110056163417e830300aa05541af85710e0a265c48c89e302a22292108c077013607dc0a3873307ea0fb40a4843f09c2074416c83e507ee03542e6802b0606163417e805502aa12fc747415585b215c403b809b03ee1c144d6892b142622d41ab8151850a) (ReplayFast.packedGroup 6 0xb546478095189e07dc0e24079803e01b401580f10e721cb44ac867300e60e9c03d82f3118101de01580f1003e1ce439689590cae19cc03b868d11820b2403d407780da01cc03783d4809f007c32b815d0ce601b401580f103aa1b1406b85cb02060ca2012c9f90b8227ba00fc06d07ee0f941d38077004a007c2e685890799007e012801f005603c43a4804f00da0bf44568a0f003e009401580f10e861a3c22f89e2804b007c03b804f01ae00944d0807905520aac4b88321131101e6027802500f227c403b802b01e21b2c1fa83ed14762ff433c90d11426278c25c8c8680f3013c0128a0f00ee00ac07885b909b6140c4e88a3b0cf2115c4f1402580ee00ac07885b90cee140c51d401f80ee00ac078801f0e7a1b3c012867700f1009601580f1003e1cc403b86cf0e7a01cc0128291012a05c40a68a3a804b00ac078801f0e62013c50980770d9e1cf4012807982e228ea012c02b00e60fd41f6867921a215dc643818d034d007e03b806d00e60fdc1f280e300f2173403e808b0136007c0df854c803f01e41f283f700ee00ac07885cd00fa022c1b3867501c60eac00c8025003e00a41d385690a4e1bac16a8a07033a06c405d8072813701e41f283f700ee00ac07885cd00fa022c1b387370cea038c03983f507560e9c644809b0ad21bac503819d09563fa409e80bb832e2b04073409b80ee01e403e836701c6013c03983ab075228444b8809b068a0cb456c88d91312065c851819d01cd026e0278a0f005603c4382807700fa25c492a882d0f360bb45088643056d022e03b85b9009e01b401580f10e0a0eac1d485710a9216248518a0f142225c44c48697065a482a03cc06d05fa01dc03c807d85f604c203cc077005603c41fb83e5003200a40c185cd0e82034c0634077809e01b403c807700fa165c10489431402170c06e407d80ee01e4027806d00fa16244a181d10b8a0cd4508407d80f200ac03e834f1cc501f60158e6300f201f4331933b1692032417f84db017a226c49d8465128901f603c8077254e167403e8571005603c43828073074e07140bd8f5f0136313c0458a070d221a8436383291ec602f44a2894b126a49541958311105622f488881970dce0ef42088ef2811701e40e2809b02f601dc2b8866101160dc403c802b01e21cf405e81a11289022e01580f10e0a01cc7a48119128a241c49d925504f608b4416892d15b61e6c37d889a80fb00ac07883ab074e1a6c39885e5020602ec14d81c51e9101de03c802b01e20eac1d3817d0742075c03b807d1916067c1a785690d161bac081407d809e01e44a1821700f901e603683a7079e03340398079011e00ac1128d43023601b4039806f00560e9c045875d0ebe1f2c3f08e59009e10241dc8b4d083501e6036807300de2a7403c80cd8056396a064c2a9005603c40c8874880f30744146806d00e60e9c1aa83cf0cee01e404f802b015f183c71a407980560e9c72c8225009e102405782b30f9e1f8c20d84e300f102be0008409005601e427188bb1a8501e615483f507ca059403d81b480ef00ac10b8ff8809f07740e083f707ca174c03981c1005603c4066813105f61d241f283f70b9a073c40787430dd60e9c376880709c61a4406a804f019201dc7258f5700f2023c9298da680ef032406683e507ee07042e681cf101e00ac078813105f61d0c37683ab0cce0ea485180730e9208340cc939f00e6070401580f1019a04c417d874907560f941fb85cd0cce0ea43a190a3019208340cc808f039e203c37686eb00da138c17f82cb059e153c2cb80d5074e058c057828b079e042402a8076815f070401580f10e921d0c3478073015e01540a38a4f038200ac0ef832711660a3c0b98f02841b231c462832711c1032606683e507ee07042e681cf101e00ac078813105f61d0c37686eb0756199c1d490a300da01cc3a484e305fe0b2c166854f0b2e03541fa801900520e9c08d8117019209b41e78beb00aa042403b81f7851609a20efc1c10aaa263c106890e80ef177c0e08555121201dc1068950828f07042aa890311de083447240798382051c01580f10e0a2374463807911c1073e168813083830334154802b01e207041438a3a838303340a38555005607047fc828d0cde1672066c1dd039e03340d88555005603c403983f707da1b3c365817114762ff49838c9127f2077c04a40cd80da006401484db0199077e0cb82910aed073e0d881cf03ba01b400c8029019a0f941fb85cd01a601cc047802b01e21d24071825083bb051c0e8c02b1cc5073e0a3804f005603c43828945126225243248a37038249541ad88330f72253c40481cf21be25020e7d181158d07062b883a10b2103562b8806d00e603545c08295037f01c410941b1861601b20cec3f707ca198433285cc832b0e9c1e6806c828f051c2dc806d075600640148551051a1994066c2fd0199051e2aa81468323198c5fe81b082fb01b4599807280f700ac07883a90cc201ec21e417196b605920a6c02b07ee0fb4149414786aa01b208cc02b02323d241218f568233092411f40dd8056155a027c04f044a29040158557017b08dc119809b80563d5a03ec02b1ff23efc1248e2a809f08941fb83e500fa174c03e809b01ae00ac07886c5044a0fdc1d483ed22da037486b804f05a24c1c6488c51267206fc2ee897680fb))) (q (q (ReplayFast.packedGroup 6 0x57627688ba8033006451440df8032037a0aac0192439054600c84c6829f0064536414d803231720a3c019157d04f600c869c8263006496641198032325a089c01920dd040e00c83fe805b0064016401f803e040c08990791c15044e525801e821f4aec3e4876704624c52084c231235104162048105044a43c446184b5085a138c9374105971e1f8457584e31219025621983ae803f382c04a801f02063814615805725761f243b38a93262a17f478a82250c22317a081c0971a75025604a8e0a817715548dd4095803e025405d8e0481ff14d4077c2470ddd02ee02b853509d2485a04ac0971ada03c46bb401f812e094404a80ef017608bc07f810308fe02d409d92371762289c90d831b003e29ac3148a5d067e48b45a441039bda0c4c52f831f214224941b0862914d60b2c5308b49178502ee2048d711c66394c78680390c2e317c05d40ef812e094404a8e11012e03bc117840901e235cc01b9065117503fe04b80aa81e310249bf40ef9ae23c3c3ba8f0c812b3bc46b68efd1de6185c04a8f01169e1dd477b40e7893a0eba008c2330021025e04b908d01cd025e077809f012e330a077ce071c1a039c0778e0b0c7a381400c85af180a100c00286150076385430b8e1b169e1b3c8e8808f0a5a0fbc1d984b10f862322077c6051c31039e7068e110812382c9bf8e0481c71aac18f40dd88de139c24d40db801e0f8206bc43309f24bd206ac6091c55025e70280971c12125470540d38cee501203ec2330066011c20483a50fc21f7c3f1925d00fa1f2c433847108e614e489e880500b1031601980c4819b08c48f74097812e381470680331a7603161188a84812f031470b879d012d03263788afe818b382c706803508124bb470840c3806a01543f087df0f821f2c1d9914f2279025e70380970c7902fe23c92bc813702b484640979c0e3814706809b20d6219c3f187570f821dfc0f780330812106c30b80bf012e3c8c2d78b4f23a2089490340bf89c60ecc1d8852d085a49c470d40bb8c2e181405d8d7d1e8a01dc1158348817b07b444440bb8c0a3c8204dce0d013600cc20480bd01764bb478140bb813602f420480ba817b00cc2048f1b189a3c1a05dc99d20d5026e77b938f1de5025e79086051e05025677f86051de1022e219823121e101f62d581b3102a1dfc3c785c701de072a03dc62d091501e636291d280ef1b3c200890d044a4f6c25a83f9108901ce0b6817702e605bc5514071828a11fc01540118b5606cc3c987c70f7e1d3c3a58105002101b6382851a809f0dec08f8b10805702d4020923502262ec40b383fb01b6483415e80c68053006409d847f016a486c5d890e5211a100c0208c970962133c0c783fb222a059a012c5fd00ad007e1a2834114d50066027807300321904036801f00e216e40ea802b01e21c141fb83f507ca0ea41f68025156e043c21e80771412286c01485390a5e0c0406180c5161a2efc0a788e10e7e179c508915b1352074c1ac81790d3d01de00c864100da007c03885b903aa0094039802b07ee0fb4325864f0d6e28344b78301177e179c50085dd1f8501ce00c864100da007c03885b903aa00ac07883f507ca0ea4399872d004a10f458680290c96193c4b7402580320094504865113b1009600c864d004900a600c8a090ca625d2012c64b139d006600f806d005603c41fb83e507520fb41d3804f00321ccc1e685930b1a17342f38029096e112c0128fd71ffe110c4f185dd13d50096014802b01e2007c00c83f70e660fb403683a7079a16342f380250886480c7ec4029805603c400f801907ee1ccc1f6806d074e0f342c685e70d020ea40388029087a14347fa85f71fbd00a6014801f00da0e9c1e68593009e0bf4038814f08b2076a038c02b003e0fdc03683a7079a0f9402785930b9a398a014c01f07ee01b41d383cd07ca013c2c985cd03a2009601580f1003e00641fb873307da01b41d38073079a16342f386810b26013c33983f507520d3c012844f05ae0b7c50386ad03f602547324025803e01b41d383cd0b26013c014401980e2013c00f806d005603c41fb83e5032a164c34085cd00f201dc03e801901163fcc014804f004a117422a814f0186066c03d408b87ca0fdc00f806d032a013c2c985cd005601cc1fa83a70116110c7eb802508ba1394278814f1fa6025c78b408b805603c400f81950d0219cc036859300f201dc03e8a070d2216342b8804f0e0a27a44ee89e113c613942e085210d7614fc3d9884080fb01c401583a7055231f46428c4f0886022a03bc079003e19cc01580f107ea0c741528a0700ee323a03cc01f0ce600ac07883a9074e112c0aa895880e3007c0368073074e01c42cc83d28033013c00f867300da00ac07883f707ca0e9c2c986810b9a281c15280191ece3d7c7b28443005327a42e089e0803300ac078801f0ce61a0450382a5003201b42c983e507ee013c2e683a900520714045807d087a01e4063814504b1022e4b489e10386246203ec3e507ee013c2e6802b074e01ec26e815080f727bc22a89ce80f3013c1fa83e5075210f405f84b080ef013c00f806d00560fdc1f282a905ae0b24317868d0baa164c2e68c4f191a137401285f913c211741da83bf01fe053a027c01f00da00ac078807307ee0fb4396873b0cae013c2ea80770b1a179c03c82a905a6) (ReplayFast.packedGroup 6 0x10241d281ed0c0a38ec97f85ad0fc24c049488e3d136e37c20f6ce431c5e102483588670fc64bfc74441df86e64a0a033c40925321f843f8850100cd077624185b70205076e2fb8dda83ab17dc6a841998c0a34fa0c6d22525d902be01a934a80b3183c7ce4005803e016402780af000a350a0afc2e105ba057c86d41758c1632fa002d32f0fc21f040c6932f0fc21f043ef87db0f5a001469e803b039e0ec4296842d1a9e06640ba8d4b081e34e20cccd4f17de10042d7922309de46fc2e68d391aa608943578d4106f64432057c01f009e02bc2fb8dbf265e065e3f087c1031b1e4c69e4175880205d2057c01f00b2013c0574175a6ca491c5f940af9a8634f499781cf0fc214b43c78d4f1aa203e46a092631a71013e02c804f02e901be3078e3e809f01bc027801f1c8e01c40cc406f809e007c0378e21015e25fc204850708361f843c78ccb036608cc978809f1c8e0c4c5b38df4815f01bc02780ae80df013c040814f1cc5002e3b5878f0015013e027801f26fa01ba0bcc41908f243442018081026216dc0a28a8b244101be00f818d211a027c9568cc4809f007c0ea81db255a065c038803b211a051495080ad02c2013c27a8d5526961f7c29687db02f216bc8e8806e82f3103c70040738b5e473a037c51b03224cc459c8b9f00de01ca027c145211a100c7478dfd0a0e073c2d7852d1c9e47440bc851b009e3a4a0edc01f03b64ab40cbc041211a051404f819683b702040a781d784a64a820eac0811c5a053c7148d550fbe01c43ed840f1bdd074e04f9334837f12547274197815a272466b417582ea17dc00f8e650bee4df4717417580b205d40df81971d36335c846809f0387181472041bf9c5a05d60df81752542093c0e1801f0076073c997852d0fc21f041d8842d0d9e100c0a2883883a313d43b441cf8076483c9974175a542093c0ba81c28397146c0e54191832239141bd8e32838738d40cec6051cc905d6127839d0806007c01d81c302ea146c0ce81cb011e4cbc3f087c1076210b4256846d1b79072e0e58e451c66142c1bd8a78839706449f2419d873a067457587e10f82390c1d8842d094a06445cf8a7900de023c0398161167105d623c824f039600ec014932f0fc21e3c3d687c1076210b49c486af1b1e05d472241cb9c86071630b8e9e8387093c04d41bfa542093c71786051c39069e2e488b6833b142c27a903882eb38cc6f8837b045e44320b2c60f26dd01660d3817502ca016400f8d3d033a350a0d3c16500b235220bac1651a9e01660df801f034e05d402c41c1838a0f9c5d241758812183c0e0819d0386391c0ba8abc838707040e1819d1c6a397c04f84851c8e1ae409681c5827202d490d8a3e8387067420483a51bea11d49b18e46833b14ec0ce41c18a02388496387e10fe2387c2198508837f069c71680f11cc506d63028e9a8363183c7d741a7803e389c743937d1cb9065e4bf801e831f2f941d083d1150105c6236925c80b3007c0b88059034e063c00f8409198a065c98141a18d7243aa0cbc78f08120e940d982330b564974978929108da0c3c91a8cc0831f007c02c81a719ad046609c80b5176204620c6c60f1c39060e20c930921a1016600f8183031e10249bf805881d70f3c0bb4059a58e1f8c43387df0f961f843e0850104e6065c2eb8cc5008e00d4441913d00b203ac1d94183803e06340c1932e831f063c28092c70fc21f7c3f187cb10ce03c43e08409074a38746628e2d1816301c023803511062abc89e8059076603a4216843103da0cc42b392911bdd065e71785f71c59060e3f087c1255a060a0c7d2ad031e183c69141838f26348a0b2c1650306068455d8d43157610240cb41a18306007c0d08e2b01e225fc68941a1803e068466581a792fe38820d0c409003e4b1c0cfc3cf02ee4dfc66241778fc6219c023803523e205da0ced2c70076483a0cdca331981060e0b28171157635220bbc7e10fbe1f043e583b315c20aca0b8ce5d003e4ab46684167883204f40c1416582ca059c0b881771a8506062aa8a8e82ef007c7308e3508124a643f4877d0fc21fc428080051c8e04b41bb8b5f0302052407481770332397c8d1842d0acd06666fa8b151cbd05de20280810b5e10640aa8c370206120c240817721ae47320b8c1651cb9059e0b28167003e05c471a840925321f843c78d8f1cc905c60be8f4882cf3fb43028f9482cb10240b2816702e2065e9768195807634f20b8c405003e4b1c3ef87cb0fc21f043f885010b5e10249768433000200ec1d7924911d605c40968e4f02aa3aca0b3c16502ce35220b7c55b0b61059e00f932f1c4e38ec2d787e10f8200ec1d9852d0c561abc20291bf044a0ec421687ad02da39340b78dfa82cb102400f816502ce4dfc6c986051b01059e96387e10f821fc4204816726fe38cc09684050a0210cc8449133075e492458b8f5108da14b47588e45256e48d42a2926082cf10249bf816682cb007c71d8165265e1f843c78d8f1d11030e3f18867008e00d48f880c283230ddc61f418fa55a33fa0c6d2ad19e5060e20c930720e2040a0bec6051ed105ee30b903082f34cc48df417782e6126c2368475020610645d08dfc82e704b448a41718a5a0eb493e862a82df0ddc886416d8ace237c89f41678c0a38ba0b2cf7d0c0a3d3a00fc01f1c19058e11884090f3d)) (q (ReplayFast.packedGroup 6 0x74871804f012e37c42d5860b1c8a144c0858e3d02f207de2fb8e428217011c20483a522ed013e04b804f03ee398c0238055009e0074950908d010a0edc0568035052a00142b883d107422c842aa913d0f9a1f443e0807f021507de061804f003a01048718e40812f025c0fb8085076e08363048004812f030c027801d211a025c04f8e4083ef030c00e804122ce438c66340c38c1e030c0278e62818700740fb908d009e09cc02a80ad0c1e01840618e8f0a1e05e40da40c38c2a3a5402a80c309da2baa0fbc20d076e00748b3808503ed0836307809799ae013e04b804f003a051402089c91c6907de30a8004809f025c02781b18c2a3982078c6151a25025e00e8145076e02140788005003e01044e48615012e3872078c04f003a051402089c9254208948b380bb01e206c20dcc5fd1c7d06c61068e3e81e3185487a8e2b146a14b430b92a51d3102ee66380678c2a3352027c01d028a01044e480671c6a00740a2804113920edc0428571009e459c03380bb033a02040a78e2120d648cc72f40bb8b72018467d8bd91506185c68c406781e2019c00e8041028a0edc0428571009e459c2dc8061139202ec57584e3031a0d42078c067003a05141db80850ae2013c8b385b900c20204302861701762bac27180f1031a3e2c0a784ed1f0906363678b29150503c60238409272641b2033c041003a05141db80850ae2013c8b389c903ee010400e8145076e02142b8804f22ce2724663801d028a0edc0428571009e459c2dc806100ce2f4c541861719f1019e00e8145076e02142b8804f22ce16e4030806717d22a0c30b8d3680cf0074040814f007605141db80850ae2013c8b386170b7201840338aeb09da2f845418d2c80cf1f843e083b30a5a4a9466d401d80ce03c400e8e5d031a066e3048e62831b010420483a5076e10144e4824f2536046c09c801f031a37d20c7c22f1df50636280929908ea06e2078c01d00ce025630a8e34803b019c00e8e6080cf007404a80671d0e18247424067812a019c04283b7080a2aec8d280050193185471d40978a6a073a04ac067003a025404b809f076e0e8499083cd1501025e04b80950319025e00e80f11c5502560338405234a0edc0428005076e10148d2809708124a643f087c12576185455d8e1c80cf02141db80c9000a182404a80671d0d025604283b70192001400f806708124a643f087c1012a02141db8005003e102494c8ae919ad0326033801d076e0f44064819b036202841d0818f179a2a020d8c6150c123ec20cdc0c900ce00741db902f033602840c7419b803a032403381b1205d032609f8067003a0edc1e884090192066c05083a1031e28c47298a81024e14d475c8cf5136e2ba46ad8f8083370324033818d8c2a182472040eb8c1e335a04ac53101290326033801d076e0324050818f1d290326033801d081227fc681860f1a5d019e00e808508120edc202818d003e001403380eb049e334457485fd0c2235547448e8b1d0616bc8df8419019103ae1db83d101d5019e04283b7031a001400f840925322ba4033819a831b101400e8041027e4a6c4808225041a0634742420d841a18546258e1c841b331c53b8cc4831b10244ff8cd481d702b410990a514b1012e67f8a7719e5007604283b70ae2001402591a5080a00747318085076e15c4002804b234a101400e8409074a3a1c0758e8f136e380423a84f908361f843ef87f10f824a443e58c31185a15c4204843325da0ebc24b800100760eec220852281d7356c3ef87cb08120632025c085076e15c4002801d009604fc9088e63010a0edc2b88005003a012c09f9211081203ac01a819fa5da3a1a075c085076e15c4002801d009604fc9088cd6817710241db80ea809702ec204819f25fe007404283b70ae2001409f80411d0e334471d804b120200d43ab8e27044a1dfc3e081ef03662abc88d81c7085a44e20cfc0bb0fc6219c0258409076e067a061c3b70186335a05dc40901764bfc72e40bb8fc6219c71a8ccb20d63882049ce4119ae41ac716407d8832070c0b386d70ab6496a025ccd11c7641ac713401d809602141db8571000a04fc02084090b7201f48d280f7013a0f8c1f4809304164c1c87e90ff009200740218f1f035e4834063855109c61ebc20d859d01761f7a049c085076e15c4002813f00fa0274383809280fb012c04283b70ae201f40024209933248d203ec1dd00fa07ee66581ed998a1254664407da71e01f20dfc1bf1c5101f62eb8409074a388460a8e4700fa0f843058d5b1bea399c4148e5e83bb389c72684951cb9070e20c81dc809702141db8571000a082402581c3234a101474d41c3809608240f681fb1a65012e10481ed010a0edc2b88005027e01040e192110142335c07b820b21fa43fc00e804b1e3e4834063856f0aa24f4a0e1c085076e15c4002820d0412469420281c2841b08240f681fb1a0908261048085076e15c400285f703da10241d2820d041e085210dccf7092a342a10ac041027e4a6c1f38d17042a03dc5598217a46a2ec493242098bee0822108c49519e507b60f685f7042108567e183e11da90846732820f9caa1254717420d9fda3df424a8fcc8413183c72141ed83da398c9c78e8683f7010404283b70ae2001409f89c903da33640fbc605198d07b60208085076e15c4002813f1392) (q (ReplayFast.packedGroup 6 0x31142f542ab800239f415582b3080a16bc12785d10a5a2aec157407b827a01ec36b42ab8002396c73d82ab1c710ae62758768856b16144f242b185620ad468e42b79b3a184c6e942b5856233f40f88cf0856700046a342b1a1ea3ea40f98f4c855f000473d8e5b199e389402381f3006a247c1d942ab94ee3892154c5fd0c2234da153c5f71fd90a9667f86171a4d0a6e72f851300390a4e3048346851b182471f42838bfa0d1a13fc0a301ee48fa13dc6111ccd09e630a8e9682c704bc726812502c5060607b818084ef08ac9f142758c2e3a62136c6151601092e30a8e42839f17dc6df40cd887648ea039c9b71ad500760ad839527f202fc3de938302b21a1497e92e50ac24162008c0cd1a99001623a93b0800300740008d3d002200142048b6d0eaa1f2c977843f10ce1f8c000801d00e625b497f86111a96352405f8d5280e7001400883dd000200746a8401180020074002801109f201cc6a140118022000413f407396324aea008c0110002001400e83b70496352420085fd0c2235446a986cf00e6295c2968d4b09da110c136801f039e350a136c401014609ea125c001000a0074066c6151a7d0046000801d1a9e182400240018002004420484f908361f843e091871c41030e051824a8003004400283b71c4e000471486091c5a10040668e2f0c2209d471840018022030c000826d048708d470f40cd8bfa0012008c005019a00420b1ce4f136e37ca008c163002108fe3088278818b4b7c94e4011806e001406286110022090c0bb8e5d006e0edc11f801f04ee09e6112824718bd08fe2b883b7079a08fc683814101ee028c00b423f8ae20edc1e680370812091c54988bb0ebe138c3f0931f047e0a0c051827922d6046c02442839a323444367851e84f3028c3ad42438bfa00dc7328177a3d24aea062c005006e18248f387610f864aec731405f8a5a18ea008c0050462185401b80890ec21f0c95d8e34800b0014062801d1a99001600280c50505001613c83b7018a001402f80330526090c008801d0812025c02a801d08120edc1e7828d02ee0a6a14cc42d1e250a36287828c80230a640198047003a10241d28011272a0a6e5568d52802335444148d4f002234e214cc01d0bee353a14bc46f27710a4e0628279008e00740618d4a84f3031400e82791a790a3613983b5050f05040c6427980be090c13c801d07e509e612180c504f209fe00e8caa84f30edc062800500be00742048279050e028c01d8273076a025c6a7850f051a09fc6a8850510fe053a146cd410076025c117828d051f18046a9428d80764624277825d085a46c491542878146082c00e8d4b0186010c87e42798076007420487930bee182c3e187e315d6138c2768d4b012e11e4051820b04e60ed46a88d5322de0e548c488312706067c18e42438486031602f8057018a3882125c14100922c720b1c03702c503160628409006e397427c824b1175031611880c5076e09e400f417d9d32180474b40c59cc2017c062817d19962734125c2471c8d05f660c8273076a00dc2048e47048e22ec2828e671506462409b825d00c637d2062c05f018a332c10580a304e60ed401b8e6302fa092c305916f04da399c72f8395231202fc9c187bd033f098c34292e482fb3994082c5f71cc5017e02f8105003a34fa082c10500be3872082c19f00be05f401c8409020a4bb471d4285886638ea082c409020a1b3c7198e45048e1414461419f82fa1d34720805f80be067c141c01d1a79067e0be860f076e017c002801d033e353430b860f00c200ec00e827f003a102404b427f97de354c134c1411505067e00e8d4e830302fc3de814121f2056422740bda5da376a04bd2ed1a91024e3678513279d017e0be840900724bb40be80970126060402f90f128024c543b088670eba1f2c87891550ca2183c05e9160830305f42048039012e024c97691d719a1024e0c0809702fa183c04982410c2e38b4a1681048127102430788c3262a138c3b0861710ce024c03b8e308303025c204817d0c1e475c5d7823d0ec2230c43384e30c2e024c03b8cda812f06040be8097081200e413f418182fa181404b819f0c1e185c71693150eba1f2c878840900724f840c092ed1efd067e01c860f047a2ebc30b819f0eba1f2c878840900724f840c092ed1d1506068788409118610cc9ea84551d060ee420c86f10301067e204819e812f05f41418269020a1b3c04b42838c0a10240be801d076e08f446191550c2e0a0c00e817d0a5a100420488c309c601dc88c8e9e850743c421682830a0e007a141c25b028203dc06587af154d09fe976805f803a017a0b2c1651b4509e601b8277881218c20bece350c0a09e40be8baf0ebe1f8411e803704ee10241db827f04da2ab430788bb1fea400c7ff850708f2007c140c14117d509fe13c817d047a00dc13b84090f3e3fb213ec6c50e8505f613b817c84f309dc00e827884f7144c3678a8d0bde112c23d84aa84f318146df42779c6a090c20483b71c4200dc11e860f117609b4731861709f2397c7338e5d058213ba13ac6cf14ad09c62d791d084db10240ae42698c1e38b2121c01d1a8508fe0c18c86845b16bc3ac4215a33641aa106c5fd1c85042e29a934a812f185c718404f8a02007a00ec01d005202141db804f012e0832061c40917e1025e06183b50082) (ReplayFast.packedGroup 6 0xe740e5408b8056022c2b882f51a89022e0158e69011600ac1724095812a3d2c1148f58812b08bc1138e32811700ac55d82f31a89009e0db88ba804300846c382351eb100861189130802328ac00840158586122c212826e80230054045801125c600841778027012a38947258e7b0a6a091c8aa4021802a022c13985370041025615b8dce8117004400a92e31c96351c7128e7b1cee396c03ac2470571009e7f082cb1f25004600a801125c6009c177826d04ea38fa013c0150b7201840088021882e16bc98380a3009a00fc07b814121fa1f5c10091ff0042009c05980de80bf185470e401180220054971805f012a01d40b1808b268101d602b80751c4e37ec72685350163048c077407594ce00e402b913b00ea37ba04ac0150022017c9718e211cc202547238df51cba0134051918b0ec641ec3ae905d0eca1e0c123803708ea049427c8499085a00fc07b90fd03d602c2045c2311c3e090470e405f802a004404592e300be03d40b1ce3b1c4e482474240f5a31a10b486687c30fc643bc6ad816281170054971805f005b06c471a4011805a00549718010805b350c016801480e7147c6a9402d882e16bc98385b900c24b8c02680f5005a4b8c026805f039a028c0f390fd03d601cc6d68d8326324f1a039c25502ce13e4045847500e635920f3c0a3072a144437892df21f907360f3821480e7184403940f5882e16bc98385b900c24b8c02680f5005b089402f802d039a08bc0b38d8a805b028c14f85af253a0804103883d220600fc59d80b3020e3c7c2e881bd07d600b202fc04d00bd073660e8dac81eb028c02f81cd1b5a360c98c80f5278d073605190fd03d60954273846f0116059e0018d56811700ec21980d70fe62c1c1a281cc80bf00fc07b87d705cd0056045802b002a351472c802b00be08c47a582411eb1017e20093150ec21f0c128805f237d03ee1d9852d2231022e0158e230056351472c802b011639aa00ac02b04e614dc07d81670ae20bdc05185af080200542b882e11a8a015c7af87ff15123f520b3c02b02ce3db46e190071fa20b5c13f416781f600ac0b38e2301460ad4118803728310ad6118803701121d7c3f0802b079a21cc98f814f1fa9059e6d98dc71b0e36a429a81b3045e23540f5827e81f7028c015816701f619dc3398bf718aa31fc64c82b507f9059e015857102ce0bde6e180571fa1059e2b8816705eb015c72c41679b6637146d481671aba000e093800282cf028c0b340fb84e614dc01583cd01f60bce7118037046202243b087c31cde46f472c40fb814636cc6e38d871b5214d40d9822f11aa07ac8b780fa85cb38dc30a8e6e85c3102c736421983e6086214fc26507120a7a16cc271169e14b411286ee800711d421984f901ae000c24c42d19f2636747a683fd1f510ae609781e8856716bc20c830502050aae097918320fa468a0efc9b71bf1037e07b803f0092069406f81df23a909566d58dd71b1636dc10cc22f26a908566dc8d8d1d7e37546b1843300761b020f4c5350ddd03f66558057199503d60f590fc80eb11d406b4015841645bc20c8131260e006c00a80230fae01d407a80fd25fa07a20b3c0b50266082c01f80f7231a45bc9068797087a0c6c211402b80560854127816725420aaa0b3c0011c4a00ac1398537042a000412a8e0f1cb600ec202824f259e02048df865f0b5e151c0b38e791c96086473b812d09d611bc5124255805614f410a4219842a1e7401542158432085415542198002351c10c8001042a095423f811b01f248dc5d892e90635095616c8e7a8433000410a8df90002392c6a38e7b02460b6210ac02b000215c46a380cf80ae396a001c7ef00064d32023c1271abd00ae0008e39042a0acc01582e105560edc02380cf000216bc202811304aa020417240cf880a16bc04084190206120498381c3008204fc5e090d70c5601f433186610cae0f3c06580cf0b36168c3fc8218808f00ac00080471c4900ae10a82e105a200042d7802b1b3a3d347c98081080a00ec8d28e4b1e0a04b427e843320be4bd47d3846d0832040a015c215055616bc1598405234a0ae409c8155184600ac24484872612435c3158a3d02d90ae610a82b3080a469404082e1000216bc12a82b905cb1064081846d1c1e389493c8e5a8573000410a82b3080a469412a82e11db60ae47ba8f2b24f23f7a15cc0011c960b9415c8df885cb000470742b385a20aca10ac2d10002100410a81551c72389402384011a8e05541728070842b000471c80011c4a16bc20082d105e60acc0408131008f00046678e79008e0852179c40105a200042d782b30102459c0988e4b1c1e37e473c84f10ed107d620085cd03ea12aa178c52d04e10bb673d867d1d010b4616880011cb50b4616882ec85df09445a742d185a20b4c5d787610f8600e41d9852d0802021488c42ed80023892168c00105a238e2175c9b71d790b9e05a813323fd0b966008d4685c3000473b42ab80020aac73b42dd8ebe478216dc0571fc10aae0008e7b0b720aac0008e4b025e0b660008e5b2276389216bc1eb07f90b4e0008e3885a3000473b8c091cb50b3e9f78d0c859b396c9048e248597184c7f342c99cee396c9648e0e858b4ba415f42c3891614a4214802c857f46ac245862d0a9d02de05b80b50915020e04180b500590af639792ca855f))))) (q (q (q (ReplayFast.packedGroup 6 0x2a407780fd02ce05be118885882cf053c7f840ef8022058c07792091c79058e0a783d510e503f611881f302c614b4138826c81df3ed411e90810a5a09c430b903680d701ac03ac40b006603ba035c0110b720184035814f0036008c04380fd0a5a16e4030806b029e006c0118087006601d40f9823102c7479484340c181fa053c00d8479082e16bc9838401250617ac37b856501821b4433283d50956132480640fd829e008c00d84170b5e4c1c20085cd0da21b2462c80c18c7e11141ea900c810f105c2d7930723da157c1328a8f05d20f2437b8bc525fa111486b859d02de1a0a03acb1f284e43843b2875d0ebe1d3c82e87e11bfe39440918063062609740db822d155a3a62035ce5f00ae07cc29a823f1469009e0138e27004e34f4013806b1c41017e02f8e2a80d7009c1219340804f00440358075004e021c687810f01fa347c6878057018233fa07ec4171a42157c5478d0f0de2015c152408780ea1dc404340ef89da4212064c40b21d2106a043c075004e03bc06480271cba01ac03a802701de021c07e8e3a821305ec7d740fd847a189c02e408781de105c0438e3b1d0a157c54786f10c2e3a2a043c087205103be0778a171cb903be02b8e5c8117018c68340278116009c03a8011199600dc00880ef0166334a077c011006e46f43e487672562330c5a289b71981022e01380750022022c663823d2682332a045c01101fa009e00880ef004e02a40088571042607cc52c857107a9009e03a80370116102c013408b81de01d408484f902c607cc00885711cbe0f54045827a82c7382c0f9803714064ac2084c0ef142e01d2077c0ef09f2004408480a900ea01ac0b1808704263a3471f81ef14b6144413a4163821201d40b18e0b01da017471a4163a25e04ac3ba410989f2042208ec44521ad04260358075053a021e04391ec81df139c205909b00e90366260841a810f097401b81b30462438445d80870ec901d603a8d48810f0f648d7407580d6105c03a8d43010e03646a58d4d0abe2a3c8c284f908661bc43ea8d530d6a350206cc1f3255214d43e387831a8208bc413408b8de214441ca92df16a5021e03a8d4300664cf203ac011195501ae015806b1a8a39ac11e9341005901ae0158e6b005635140358075005901ae035802b005a14d490b812f024a3b0a03ac0571c6d01ae015802d00d638dc0158e6b0056015c29a92170256184400f8e6d105239d2035c02b1c6e00ac73580370166015a016c02b1cb1009e27390848023009c712802701164b8c73d808b004e00b458f806b002202040a780751bf200ec7258abb0a6a39e471c823b03e207243b693968023022c01680270022021c58f8ae4810f01d4045802725c638946a3842b03d239ea035c0270022383a016c0271cee009c712802d004e01ac725812d080a022c2d7808101b211b493c807480d701d4016802701164b8c043806b1ee6373480a8ed90a6a4b4a035c08700ea00b4013808b25c600440778e2b1b9e3b74035803b24ce4ac2077c08700ea00b401380ef007204ac08e81091d6d0476095913a821311d493a40ef810e01d401680271b12357c01d9272810f01d4013808b25c6021c7b98dcd021e4052043c075005a009c04592e3010e2e5c6e7408780ea00b401380ef010e44bc6c440ef804e04b4725408780ea14d490b80750a6a021c045802d004e013427e849f02c6392c0458027082e1ad46e986f1248a2a3a043c075005a009c0438d8924823dd2043c075004e004429a82c91a8d01d60138e5a805b009c04592e300223cb477a8f19005a2aec53b8f04805b022c01380111e324b8c7968ef51aea3ca403a8e4a804f022c9718011004e020455d802d01de2c7c0a78087021638fc6ff8e5103a23a32077c02d0116009c9718011021203bc74292e31c5600ec2d78405010203642368e51025a035a077c01101164b8c013802d02122aec08e86151c3a38ec6f8803b01dd047655d840502aa042e30a8e1d021638f2084cabb010f385430a8e06805b022c0138abb25c600b2013c08b00220424013808725c62c7c0bb811d1c5637fc7288b61161e091c3b2875d0e9e417410f411d823a37bc0b38df2823b047490b82d90a6a072e3088e3082ef00e47028e151bda46f43e4876723163822043c0270116042458f92e30022353469d8d3d1a724aec3e387bf0f861d3c82e87e30a0e350408f822f062606dc20d4027811604246a18b1f0022382c7108df51c8e021c3ff8037023a1d943ae850706261d3c82e8026810f00dc549922f010d042604592e30212072c0e6803903ce389c0bb8e8483cf00e492741cd8396042469e8d4900761404156812d1a81072e045810925c600447028d3b021e38520d8c03b0165042672e808b25c639840e58d430362388401b92b125261d941ec874f0c22399c116825d0211072e0088e0a836300446a18e0b1c42397472f803708164a4a0b3c12901fd042e01d810a82c700fc0414113807e491404140f5848e22ea059c8ed2379022e0158e69002200ac04580b3003e388c72c803b080a02042d7814f022639ac6fb80ef8a02048415640b38056022c00880b281bf185c73a40b3803e39b455d8e371c9207446fb802905c2388c72c803b25da39aa045c02b0022008404580ab04a221840598d451cb24d0473540b3803e16bc20091fd029e) (ReplayFast.packedGroup 6 0x3649ae81872366159a035ce2b021601ac715405b81021014909824f237e02c41624027882e16bc2af8c42802b0054008802b199a00842dc806100b6021c20285af010210640818481038600540158027260e435c315807d0d96037c71b4027804200ac00a805b0b72018404380271cb238dc737853503de08ec51a4087880a16bc04084190206070c1279307010d016e00a802b1c9202ec735802b004216bc0198e591c6e39b458481ef0476356c29687e10fc618ac3f8877f0f82219c3578aaf00b606cc06e842d01d203440e340bb805600547358021080a093c96786af0056005472480bb2536007a05dc2e1025a140405d8e6c81cb0084067c24f016102ee4aa8ba0811f049c06b404b95a229540478b3e804f38cc30a8fc8802b00440138021080a012c0aa80148097004401380210096005602880150175014604084052426105c2d780508097009c01085b900c2012c060c081080a484c2438489082e16bc2af93071886435c060862a809700540138011019e00841ea804b01e2185c07240f1882e0f0c27d8081080a484c2dc80610b5e0abc2b291df0d964c3c0838667227d033e0678cfe81df145c2df8a7e81cb346469881b11a5903664cc91a70635030636580c123bd012e687804b1a41033e67d8d0303623402045c3131695021e15980ce802b009c0438015004202042029213082e16e403080110b5e038c05b805104260f54072868716b22d2c136808b143e13fc3868b5302a22d7205bc4170b5e4c1c0408405242612040e1822d0de2179c0f2856504ce18fc1b186cb0e8619643154015810e009c0108081080a484c20b80110b5e010400a80ad027e01ec3158051058901ee09e807b091602dc3658421071d005604084052426105c2d7801500a347b42af80d903c60aba00ac081080a484c20b85af04260b14315813d002a014415783c114b2039687a81f31c7d005620b801481b3105c2af8a8f07921a9426940cf8ba243249ab40b1808204e44804087882e16bc9838021010210149098487004e16e403080b1019e159404340cf882e0abc16f844d04dd02c601084170b5e4c1c04084052426009c2dc80610c56030405891de8183105c2b2852b03760aba058c66102d9022e1368108810f477c3338665227d009e0108011004e16e40308013023602042029213199611b401d80d719a1009e01085b900c2004c08d80268027020420b85af260e1014127921326ae04f42e8865f0dae0acc90889c9134e004c043848b057e10949c540878cbe105c98391df0a4a3d1c4d1882119da039408840278042020420292130b72018420b85af260e093c9ab813d0ba2197c36b82b30d5e009c72e8e5f12fa0372013c5b900c2020420b85af260e1014127921326ae04f42e8865f0dae0acc2968027057e122c8f6855f107e10942108265151e164c1e482bd008620948cf4027880a16bc12785d10a5a00cc1d987c70f0616e40308081082e4c1c9099357027a11b424390d7004e3a140c78e4c804f1abc073842d02d9008601380211c49009e010802b004e39a203ac02b1cd1009e01080271a8d018e02183c8804f009c20b85af0abe268c547801100c601d4054816f04a22d3c0a34075882e157c5478b1f103216bc4d191ed0ae20084139853702ee01d4145886b00ae07fa031c0211c96091c01384170b5e157c8f6801100c602a454987610f86022c04381ef059d021e123808681173e9467e91851f25021e12882af03b22942031c027004215c4067402d8aca179a013c0211cb6008400880271966373c10c8e4a804f00440168021004e347429a8b1f19be02c4725402d942e008473d40278042351c01380110042043c68e402780222c4c01082b1004e4aa43e48767175e0b42013d0151f5208f475190e0804300ac0108e23004234f401080270b720184008802d0ae201d40318cef00ae0942031c5b900c2009c0168075004200c4031825080eb157c20b8a8f0b5e268c0bb801b07924c1c2008b4f237e4b3c364811d2595018e8f6825d0ae22c7c02b8f5700c63ad2035c6151e9100b601380211c4238ac58f8def1c3e048c16c81ca80430044010802b199a00840088cab082e008401385b900c200442d78037005a157c54789a302ee01ac054816e80d747b412e8571163e015c035402d804e0084008802d015201d40788cfa80eb021c0b18074810f102c11888c309c601dc1368cd480eb34049048d28805b00dc0138b1f004216e40308011005a01d455a8a7519a501d658f80c104ba01ae0458cdc805b00dc02b91bd198233243e4876723150086010802d00563512016c021004e16e403080110b5e105c01691ed0abe2a3c4d1817700d616bc05482af03b221740f78d3e80d7157c20b85b900c22a3c2d789a302ee006c1e4843f00461b7c58f80871a96102c69c847709da0362016c02d0042350a016c021006635340f992a90f8e1e0c6a0822f13f50086015802700d6008472c85710066100402b80fa804301ac015802d081600cc010815c805b01d4035802c80eb01ac0138011005601d405480ee80eb008487087610f86404a035c075004e01ac00880a9082e16e403085af01fa47b42af8a8f1346059c0bb826703b221740f78e3482ef16bc98384010206051c23e827082cf00cc20080fb846243843b087c301f503f6013806b0022)) (q (ReplayFast.packedGroup 6 0x37471c8e350bee18247218e3f25c605520a5c07501fa391407d81511c6a38e40a7815d1c72102c98e840b07461f843e08aaf085a38ec289814a82bb13b4205841b0fc21f043c98cea82ab102c4ff8cc682a301d407e80fb1c72459c71d814f9c6a11bc20583a30866053c70e4017813a04fc07b8016829f49a484987be827b4dd46cd41098c123e7a07dc0fd00ea042409e8e391b3233ec11c80fa829b000471b413d9c7200047c886091f324b8c936410980ea03f471c8d3f04724f5207ec0fd0212398a085d08d1a9d03f607e813d00ea042c0eb8d4f1eb64f5207cc0011ce2185407c8e94829705c497041478002351209ec60f01fb03f473e411d89e2449a08bc53b26d249a2085c1090216398a088cfd7021f18547fc92e31751042e0848e8700ea042c084876f1c59042e73e81098c1e03f472d4107886649a43fa80f481fb4db471240fb94e6438207cd2e3036903d623784e50d72125a071c5f91cfd03463f985bd0ef101d671e8e8f0c1e39e2036c23517a1002e005801101a239e2005c0e301ea03ec083806d0052392c27b80112542089403a86e10826180c75e8635023e052c9ce800b0ff901d67d587691dc101b607c810701f603d427b80e300421c1408486e101fa392c1ce819100ea180c6ce82250e0a06441ce847f00da004408b407588021c1400885f116ea180c03a40fd81c6008407a80fb020e03e408485ad08261b841d184f701fa180c75e410989ee1c140088fab1ba20df40858ee1021e04240884117975a1a8c86981f48223100400885f11c960e741208b74821f00447d5810b1dc20df427b810f0213089498a87630ef60424725410f86fa1c14725839d025209045b88ae3094e1c245b9410b82fe42fc587410781f61e740834109a74a4d6a083c01101c603d407d80f91c96041c2fd80571a8d041e1bd84f71ba204a492687630ef64d6c0a4814b280503f623b814b098903ee07a84f701c6008438280110a32392c1bd80fb073a03f435a8bab21a62eb43708e7e81fb40643018fa481f703e407a80e300421c1428c80fb1cee093c3828011080a17c41d18e4b06f613dc237812d05421fbc07386e108262eb43a585db17060a4454b40fb81f203d407180e71a8e00e473b8e25246204ac118870281f3038c72d40f58042038c70740e58d461bf4352810281c7185c07a80e500221804721879d01c503d601080110c023864300840b09e6106c3f087f11d122c2c72a40f180223992072c601002239945298e42804303c4301802101ca38e2078c0e701cb180401080110c2e390a010c53d0042351c01080e38022038a06fc0f91a710086072884701be039c2fd802081cf004473f40e59cb6037e06f857100ae397c0088b1b09e60394300803701ea3f0a072c6011ed1038e3008d5081a3180474840c18182034473d40df802218443008de500ae3fea06ec2d31c6d03663028e9e81a317ec3098faa8183185c13686011f7102ee20482e0816f08cc40940958f4614ca045c4f90559021e11987a480fb397c705814b1be901ee03d807d06760cbc537407d94be0c94530407b945a289c1918a2e80eb08d46ce4067807243b202fc67926a1016e05a91df022d014613e91d30e85012e0258b931739012e0258339065a2e52025cb85064e2e22023d2e502d213540f2402b83ca099c2f640279c9650340238dcc80430b6c6e740158de214443a3401393321d0c28a40118022005403a4011804202042d784170026009c008855f151e268c02581768023005400880210026009c2d78bbd0102101490980e31c960ac410983d5011637e2013c2730a6e016a009c02101021014909802708da0054008805104e6093c8df92cf005614dc29686af1a363434009811b0866039a028c051082e16bc2af89a301021014909848500f6012e16a85a8805700540108081080a484c2368273049e4b3c29b86af0026046c72d93c31ced009e00a802700be3d347b98e4b00220ac4109802101021014909802b1d6e049c75b8e4b01c608a4189804a80bf0054013805f1cb500ae015807d0041017e73d8a771c7100ae0088a330041009e01082730a6e02042028417049e4b3c09e91bf2426021c07282be802b00ac0138e23004e00440158ccd002a0084013802b0f3a02543ce8e3703de396406f82f11469009e0108081002a053c2dc8061080a16bc20b921308f6017c0139307029a09c202fc021002a16e4030805b00ce017a035cd550f024e5a033c0b7002201ac03340b78042005400885b900c2016c663806b80d6008400a85b900c2016c30a8e33043238d2035ce610042005405b81ef002216e4030805b042616bc5de8081080a484c0718227146a14b413883d503de01ac5a540b78b72018402d8e3e80d7185c50f405b810210149098417029e16bc12792cf260e2d3c82a85651885005601580151c4616e40308021080a016c0aa808700a20054010805b0b7201840438e2b0b72018405b826c80b700840408405242611b420b80150b7201842d7805b0abe009c9838a8f00f6093c00991bf259e20fc08d86af0e62165c15180a100d6389a03dc0c100a101ae035849b20f638143f28d551c5101ae27385011df1016e010801500b602042029213082e01040358e05027e01f4162807b261d01f620290970102484c2d780b5090e122409f8041082e) (q (ReplayFast.packedGroup 6 0x461403987d4817b08c40d991c7262902ce0888007036e02f402b8e891c5e00d429a80b3242e3a44092812b02e226dc0a540bd836e001c01a856b017906de0038025000e352409ec40d13fd044600390790ad600d42fb80bc8013100c04081310b6a105c0a18c710a1e23f41638019088a02fa003ce351996058c08880111cc6027400385370012044472e801101a7157c2018417010242340a292a1052a0a2c82180d307e20fe42db8a8b0406488456f872f0441044600380090222397402081451392398a088c2a708064a6c0148e651c42382c7238df5081a498c993932c820b01040509194800f000408280111cc6396408881051a860274018855f1c16141c11c917111761d943b0874f10ce3584305800724b204f2088c009020a350c72e80110a6e04440088e63006245c43af87e10c164c7c14d8e66836b18246eb41b182f6353a082c1051cca10346a18e0b1c8e04a445841059cca04146a185fd15f5041629b80091cca39746a181051c42100420680310362399c3678513031a47ec08d8df52242391c8309262836314143ff88ba808b011413041158b9e498c1878d3902ae04520bec17d034317f40cec6111d3d012e1ca85130e8a1d241b687af009505be74485fd1d0904860908475046e05ba004c0091c69066e0fb8e408323182c03a400f824a11d4007418f890a106408c418980023332007c5ad046a0c4c0078bdc830f004466b41818c1232e20bfc4e71ab626cc55540738d5e1ac4039416f82de06820bdc6091a9905de711840901b6387a0b8ce03002238020b6ca331d35055673980111ce1052e70b80111c3100ce2428118801300240a581550065057623a85ad24c608bc3a7800f0fa505562fb853d1cc500ce0a58009006610346fa8e4717164bfa019c5f71466398a004cccb1cca05540a580091c4202740198e5f02ba464c72c415d9cbe102c0ae8df5029e391a0aed29b07ce082481040338b5608cc27c89b71bea11d4723812702e100260ae8e6502963884705816d1cbe102c01985ab25fe4ad400487e082db382c280816d1bea11d409085ab0466391c0b8c00502df0c4c3b9416d8002396420b8033090a02742af85ab036608cc0209235061e088c3c8874f10ce1f9c6b092ff0c16010c09e8e6701061bc493585b50bcd05a60a78ecc82c7000472c415d9cca05560088e62829f08dc06d414b9a86332c0a58e2117aa0b743f0414b80023964078821d0222398c71090e10ebe1f843b2874f0c164ddc12e8e650abe4bfc09ec40b1cce416472f411784ba4162089c6091b7504460cd8e6081f711bc84940e7882a0f2c5b5804d022503762428be2818310347214065881645a2013c0011fa5008606e80e700ca0044013802101f6459c2878e390e0a09440608601079636947ae850516ed03ee0328a2b01f6019401380dd0022180472140fb81ba36740328027004203747d2815d225e3e4a073c0dd00ca004401380e7000218047d140e79c7203760138617004e019430180e681b3102c6a5406581b23904032860b004d03660328617004d02763048e60811b4b8c0a340659c7239f43068027804e28ac032802680f318543078e94804f009c04e8079002203647224079811a009c04e85b900c2004406e814d00f2053c07d88a9029503ee721840d0bfa3e648628fae80f3013420a805f0a2201e2046c0fb009a037420a805f004e02742dc8061002200fc07b810f07962cac47c883716d611242228205011a415a087c60504f103ee013809d002200043028e72813b0274720809d004e000409e8e3501e71d3470e409d81e6009c04e80012022185481e92e3265103ce0138c6901e6009c6348027013a000407d8de91b9103ee000824126820442079c0270002037404e8c9b01f637a4120800101f6043c026841500be144407b811708f2050479790f1085a4f3c06580f30f5e4cec635801520ed045e7bd92090c0a40bc971903281f7402c0aa8605201d02763078027804e28ac04e40e38076045a04ec02700cb027401e813f00c9009e0138e3880f30f2c595807916d502362ae858f02c5009e6a380e301ba023408d802708f2392c5f580fa804f023401380dc811b038c06e808d1d02059e23c828080f31124222855d0ac6406c03c8378811b037472580e31cb609040ef8039011a1d943a780110e224d0480c4163a0361bd4028415d824a0baa071ce3901c6351a013c9b7004d03ee09189b71dc5038e7408e7d01c6037407d815d202e055497190231fc648247bb415d81ba03ec0b192e3048a20a47258df91cf6048c0ae8e5a82c7055473b415d8a621bba0aac03f030103ee06e8e7d048a20a46fc81251cb610cc033402ba25200aa06ec0751456037469f80dd00ea03ec06e8d46829f36842fe8da481f700443028d5081bb01d42dc80dd00c2053c07d8e450a260a1c008814b00220554205807682ab45a403b41518a2601da0a7c0dd00ea004407d814f1f6e3e5c9958fac829f38d401c840b25da06249ea414b9f3217f47ce40fb81ba01d400880fb0c0a3a4207dc0dd00ea00440ce93d701bb01d47408e3901ba03ec28986cf1652307c13440fb81ce39e42098e5b074639dc2378bcf1c4903761668e7a80eb01d407e8e4080eb03f471a807501fa03ec0a580dd1c72381c71d83a3081635543f08071275e37c206ec07501fa) (ReplayFast.packedGroup 6 0x7942f381bd00a5037e1d180df1a3e3384691840b08ee0c4c11b85ab0fba1e5411181b319e504564db801900f6001c06f81098422348a06fc1ed0006338a057c0070032011c03d8c2b195501ee023853d000e0064023807b002226dc0578cb5197a064c65b40d3801632fa057c01100ae02bc2fe8d25025e342a057d24d004a1d7c69293b31a5501ee0238019000e004403d8cad004a339203dc011015e034c65e803900f5034e0128caa815f078409281271961020e02b8cb880f7022c692406b886613e423a83a30d72049c95585bb093d011e663801980d600640238e450c163902023c0af0032011c056908d003201ac38280750032001c035807b085a34fc82d8e4080f702bc04187bd08f2143420c90d10de202fc00c806b0002034c03d84450a6e00b606f86cd0d8e00b206fc4af0e821d14183818481a711e4286841921a21bc405f87bd0a6e034c36680991c6d034e25787410e8a1a140c24083803201ac0cd4047803201ac05781d7008d01ee00081091f41011e382801900d601d40358019015e14dc03d819b005702fc20f84790a26106486886f10f7a056c02386cd0055011e20f88290de210645ed87410726196c894804680f7006405780a90a6e020c03d4099883211142af913481071ef40ac851303061bc40ad841910a205041f481e5205a4efa03dc019015e01ac9ec80a902ca1b1c71984790a2621440a089b707c63cbc8a2825b049a01ec5318a65144e1cec230861e80d700640698099003202bc035809b002214dc0a18513031a083471f406b803200440698083015e001c69f806b0131034e0698007003202bc06f809a822305140d392a081bf11e4008814318e22fac21680c11c8a2abc3e1942081a7004400c8e43015e00640038d3f115229ea057c019015e38ea059ce3d0326390a057c019000e02bc01a89ff07ae390414284f90fe61ae471940af80220064003803501824bb204cc00b1c89020e206840b1f6d01de097808a80d71b3c03b84e3083629a44614045846a101a00cc04501061e7400c8083008a001c29b80df013202bc9908099000204440b5807101a602cc2fb8e5300d6380206fc9c101bd02660df8e8e80d3100c0a1809880330114041879d000e01140418019044a01a2088c18b1ce101a629b89c101be04440408403016604c42d281c3138200040648479211a05e4014850d02be2a2c9c486af0daa01a40c586092342034c7154111881a4cb401487e10f1e17dc7168e0124c6394a06fce171c12125470240c988321054739401981064a8402240098806050c47e8c710a1e11e4040841921a2006400482c08167083c74d4083808a001c04180b31856015c00880c901be009470c8d550fc21d7c92681291ca9037e00885fd1d210326615801100ca015c2b8815102f902ce0418045000e352c0598d3b015e14b40648d4f01b3352c6a0806b01bd03266a58d3b015e14ec69e40b38166353c025c0111a96002c6a986cf09da012c6a040b39a960364276808f832e106a041c045000e020c6158057002222a40d04083810601140038d4f011e34ec008856b1aa200d499687e10f820ec421684ef051d023e6a78d410022354401a8d3d022a1e443e183b107661804216852d159a354a041c00720f205ec0039079010600046a285f71aa234ec05380450a6e157c28380ed0c16354c28687bd0de2023c51190910e8d023e3de80bf20b24f7c0cf4083808a17dc00390790a6e05ec83c8d510a1e00743058d52805b18fc894802c80e716ac090406388ea023a029c55f00a6020a022c0b300c6001c29b813d008a01ca03fd33d1d1d01ce00880731d2a01fc70b8035264238b41d981f3271901fe0828225189638b2039c01127223a3c00085d702aa157c20b803509f2022c021811b0296028494d810507d2268c0b94045827a02cc0318007074614dc039804500fe14c40888e8c80ff00d449f86091d19011600385370192035400380112642182c1d084b70bae290c3048e990de24de4003803507661f2403f83d5257e01145dc407380020e8c03981171cda02ec14b411780e6032401a84170abe16fc021933d1c2501ce0398001031501ce20c80c90abe01cc7028501008746148bc804280e710643c987c900fe182c08b8501008701cc02192be822f386c08b93788193028494d8105027e18240648e2b092a3942064c00103160fa41f193070abe433c4d185e704c60a240b986df205a06fc27c81a508de0524064418b9c461254724417387d20f8c983855f219e179c1318289205a06bc26881a482db2f941d083d5150104f609e80b28087010c5c6413d8022077474340b38166018c0038035027a083c74d853d1c3205b40b9808a82df00d404540b38166018c00383a31d123a0c0b78e111aaa1f7c9f38e870b5a4d245198dfa82df17dc0d840b3800e018c0b781b70a6e4f9c00080b3006a3a246128e111cd63a1c20a8405049e180474591f30a0e18b4222841b256a1f8402187c107920f141d88589085a062a0dbd3e7036314f474340b3881a3a22031c0070166004461580628223102c14b4073806a4e12031c007022201cc00380b3002235240d880111a9e00046a28419006a157c69d80970a0210cc07683d70fe61fac2e0843f00c6467a039c00700e604466a480d913fd01ce6a480b3000e00446a784f90866)))) (q (q (ReplayFast.packedGroup 6 0x1c0108f08803710541e391510789005673180098c1e002400a907901e500560008e59000e027497185f71cc9002600480150321005ea0a8e2e802b002400a80170036001c04f803d0afa02ec013802b003e0e8c020804507461e4c3df849501f63932022ce270dba387a020c009002a005c00d8007013e00f42be80270056007c5b380011c92388c0438df68057001c04f803d0afa459c0008e491c46041c7354027800e027c01e857d02c5006e0df8e5e803309748cb4017802a001c2fb808d1aa100560138009002a044c0c880170032145c003809f0b7e0e849908a908033001c00b803d009a1f5c003803d003618247158fbf1fd2092406d80191da5006e2058e5e802f0644201800722ce027c0e98b670742058403e8a49012a141c52384a70b82293200ac0090226064400a8007013e0f340778007079a005a00ac10d000d00263078009002a001c0a692e303350056004860900dd00260038009013e00f4020857d041615c400a802b0036007c0ee804f008a001c3c987c70f8a1d3c83d8b23086649246f98485165a48d411293f2808b387c0038273096e015435c812d008a121405a8139246a2ec490d899906362b7459a86910bee182c0fc90690dc501167118def081201aa00dc0070012027c01e80410afa005402280530076006c94792ec8037014c35c82490035014e003803d013e15f40298105044a05dc6f74053813e00f40ab8be701c245ea022c007001200f404f80410afa005401580011f8e12547b74041802a009e633849501a9006e8d083d907be006a00ac009013a009c003809f007a15f40008015003e3eec00080070082027c35c812d038205a200ac007013e00f41df804527fe17dc00a8fc2808b001c04f803d0afa0104105860b0986001c04f80f7027e01240d78511029e26dc76b4027800e002404f803d013a15f401580268083102472c4025886611aa004c041004a00ac149800900a6001c02292e30ad6023a022c0010089014e0008052808300040038db302264b8c0e740259a8600ac0128001000e014c02092e3008b01149bf8d8680a7001c6e292e303b5009600380a31a86300c1d0802b036a010401286d9185e2a62022c4091a89010e07b81ad233101062b585f71b62364c35c824900360f7c8d0402b8082010c3078001000e00ac71b4043800e04340038041028e4b8c14940418082010c2fb80590c1e3c2c7aa80c11309010e003810d03a9010600380210082013420a805f01850106003802122ce00045fb80c2802b082c8b78395231214449fc801504c61a149f6402ba5c60a32012c259072a1bc428880c4803303dc173400989f2141c6bb4007803200243078006803300247318009008a03c2004c041003203ac00440198032183c0128041003209cc015814b015a010c08580ed00ba38b2021ce9b000205540a580431d0d011e89381708087140420b80430abe01e2015c02b0c1e0062015c041003200ac016c27301f900ae0208019004a00040aa8e9b008e3a1c28784171866326c13986171d3a00ac3de80bf0de211140164047806a011c4db807e808f3a6c0008155006a05c403f8475006a30cc64d861700f23a742af86f10a2231bc04c843309f21a0494f87f2804b17dc020802519ad0106008804500823362022c605001101060208045003209cc04d8041008a050c01280190022185c74f85b900c20044289818d021d0106012804100223542022c011004a3a24020801904e6004402280ad1aa2101484a811b02dd011600889ff034601940b78127136e2a1a020c019008208ac30280110b7243843af87e1008a052c6aa8e9111520712022d0f1085a1814200801127aa21447484041803218140088276804b181400c401b89f210cc1d1803b0a760342004c019008e002400d8041028a27240fd8cd6804711e400ec1110205006e00d8047003201dc003401b800e0064023801b1955002600c8cd10032001c00e8009030e4eec6694009803200240128023003a330c66480b5090a04e490d8419023204b40c386b9147e024411b8aec803b006400e80250046033c02340238012011c00c800700a632d402280110045011665a8d0919ce01146924053808e0064003805300ef32ac039c0111855014e00480470032001c029801b1961014e00380191956014c096912e80a732bc01c8076804b00646688019001200940088cc319ae014c660850100e5014e00c8cc8804b0064660801919923364206815d1989008e83c8d22803b4fa466b401b804a3362004c0470032001c0298009003600a400e8c2b197605d409b83950a2611fc91b8bb127e1007623f813717d6007400882a8803b015c069401b80a6011c4e080191992011c00c80071956006c0918cc0803730ac02b801101fe009467b400980a600640038537003616e400e80090bee086a00ec007008e006c02980190a6e111c0c0850f0bee32f400e81748037014c02389c100a6011c00c80070a6e006c6158cba80371004287847902823c4c90f88fd0d9233140c48439080211e420a90d1019a18fc01181030a8e149400d93228047105486881030c7e008c0d487bb0a6a020a029c019199202bc03d80470032001c08a80df0212335c35c8135253602d41f183e707d2486c0d58bb102a6266418d8633230217dc020821b00a62f941ea8bb680a7) (ReplayFast.packedGroup 6 0x9c092912f005500ce00d8065001e00940368023008e009c01e803904d600ca023c02b004a01b400d802309fa10cc92487f70e9e003c023802480db00ac007801b0042005c8c287bf00de01b4013406f936e48c400f406d8056006c8c287c70e9e011a032c01b00ca00aa035cb97004501962198009236a003a031c313016d01861bb86b9069501462d5805080bf11d409393c280bb0204201813080b7183403a404f88fe02d45d8804e80b310cc071404984e6012202ac39d152a1ef2024c25700922982029c403031e01c2028c2370d664e9a019c4fd027200a42028037025a2bdc28b92b9099e00ca027d1172012031a026c53b24d2092440b40038146000a025c12300d901168418044809309cc83940478e2200da022d0b313ae032a003c0070035010624a8036800f008c00380090286100c94d8041003200bc0078a830087180c009404188064a6c007803d8bf20052000c00105d900e6000856c806f0004725402f80023082015c0011cb5009e0008df8804b000473f40238002383a00fc0011cf100760008e248037000473b40198002307a00bc001199d00560008e7c80270004740400f800238e2003c001000e373480a8f29001e004c2ff8fa48027000429e80a1202e05b47ee400f8002001c7948dcd007a0084051924b1c96405c7ee84951ee5001e0008e0f00120004201929b000e39ea004c0011a8d001e2ff8e388007050401340018002002400180111cca00e40078e89000e0054010924f0ee900060078009002600ac0018011000e399474480011caa04b4045803b002d004e0048003002216e40038d511456052a007c00f0026000c0088009000e00042dc8155005609cc0428021015638bc11e83cb1cca0064283940f14fe019428681c48033003c009800704e600840048003002208ac790801f0c2e3d12009c009000600446a88009000600440038e55001e09cc01085b90296141c00980651d22106c3f4877d0052011a009c0030b7200240088001010230e420080610192008a007c00f000600240088013002a390a009c009000600440038d511576390a007c0450013004c00780090049004e004801c801f004c00380090042382c027825f0b5a02f47024009802600ac2b88057000e00ac009800f096e000c0058e67001239742d68019000239641e5851702fd006601580072312391c3ff825d1c4204bc8e4400980260054001800f096e002c0098e671c4200dc11880091c1617640448df50eca1d3c9d48ae6801f006c00c800f004b004c20686050081006e0078013002a012a00cc00f00260056423802a801f397c0008e59003a006c72e80190056000c00383cb009a10541e385630aba0f1422284491832004c20685b900c200541c886f500a21a04900863f0d8a120c72386ad001e0c5c6fa401d8c0a38d200dc0070056000472c83cb009a306400185b900c2006c00cc6011ccd004e2068043003a004c00c8605000600440598e3a8033000c0038abb032a025a009c01d0086004c20686051c764bb401d8e1c802700740098507008610340158003000e2aec1058d4900024a6404b8d450fc600bc20a88f90fda2cac074843f0049004e0258013003a010c1d1840d0056000c0038abb1a76352c6a4800b08de354c6a08d3d231216b40d9822f0031004e025802b0006001c55d8d3b0c02004c6a9401d8086012400e805300aa001c0158059079618140b58e3d1c6601c40a28df102c22b0a02cc0010c0a38da02ac049008600740cc80538006001c55d8d4b1a7a00ec9a5852d01b1007602480530002181423c8003080216e40308d3f1822029400e8e3680a70124206802b0006001c55d8d3d0a0e000420d8d450fc21e3c6a0926301ce34e2024c0490097181402740498006001c55d8d3b0092012a027c0070042381a024c003000e2aec5f780c31a75010e30280428057000c008802b1d2e01240158003002216e47328039009e3a24029924f0295014e01580030022013c74480491c5e000c0088e65007246f43e2907b09f210cc3a98e03136e3a448d1812f1ca9013e0018011005601242dc804f029638bc00180111cca00e429a934b1d2222a40ce404f8012000c008817c809300ac0018011000e354455d824a808b03c400140438006001c71a8abb1a8500ae302802a80830ccca07402b8372000c0038abb0505009e024916a803b105400e401f800600449ea88a91e790056003820b0796013400185b900c2105459583c7089211142ae839105c61a142d181fd00a1004e00380210416000c00883950a2246249fc834d000e008405180030b72018401f80428013001c8b980208007000c00480f9000d000e0048e41002a30ac0048e410012394c0018007002a0024009812d086638b46a7803b0762018c06b87c71c020f7c236874f246a2cb41878225174d004e00380091a9e04347434003802a007c615801f0026002470b8007013e000a009c007001235ec05180128007002472980150026009c94d83e70056000c01d80631c01000e00a800900063ae2015c13f000e459c10b918c804f002400391671d0d004e0048e53002a01840038bfb1b2200ec0138dd9007e03dc0318d67136e04cc8c682e72862012478f879712364bdc3d782bb0026016a013c00917f6001c07b8141221201246f586111bc6082c8c8401f8012)) (q (ReplayFast.packedGroup 5 0x22003c005002201ac00a4001804a00ec0238025000a001c0048033007e006c01d8033004615c400b80ed00560f544548a2100022e1a01dc005004a001c004803b00ae00aa01dc017004a001400380090066008c00d800f005600ec00a9041048a1d943b0874f10ce48e495f403b8056003c4548042806700ec019848d007900ee02080398056028401c8015003a00dc29d803a8083003c0198039009500ce00d80410092003c0198c2b005500ce00d8479006613bc5f5842d023600dc11a80670055012602480150006091404282730152006c01b89b70282009c09189328093006c0b38033803600cc020c00908f2143c970842d00820894201814309621abc01c80150b560074026802a808300e403480150056003c071801c806700cc00a8041136e009a020c02b006e08d4287847902460a640334033806617d40094033802600cc00a802b088e1834007403f8006029a01cc02f00670044012402f8bae0014003c02f002a006c3ce801b010a001c001809a805f0074014c0410055008609684fd10ed005e0018016800b1234019400380060084014802f0046006c27e80330022006c0048023001e00541228edf0ec641ec3bd87650f6204ac01b8b5f00c2001402d8149061e0374013402f8006008401480ab0012008c007803706ee04a40178027007e04ec0278a2e805f000c01080230052002401b8129001e0ddc0558101005649343b1877b023a007c01c8015005e009402a8048807300dc0078023025249343b2874f00221c44012402980a2006c01c8029004d01662dc805b001d00e601b80510036000c0108023023e003c1bb810106260514950825300220094135803915e242d45774051891a00cc0088003001e012e00a801d00b200aa017c0030bf2003a001c02f001200ac02b802b003a00bc004800325761f243b380370252460a017c01d1576005401b809f005e00ee846801b0d72018c05b8027061e23345d2402f8a7600aa001c01d0046000c009803b002a017c005802f018500ee0098037005600ec29d80508007008c01780030036012c2888033003e004400a8065006d01ae223802a80cb041c015404b805e000c00d80f7072a028c8c781af006e052409f81330012009c60b87650eba1d3c82e804a8007144c001405f802200ca026c53b102e49a2003c16b000d00ce01e80250066006c0158433006e017c00b8abb002a169c35c804d0039017e21991850f8a41ec03280150d7203d402f801f004e26dc8fc802280cb10cc127853d0162008c01384fd2491011e2f98014807b00f400d802b001201ac00d802b086626dc00f801d055600da01ec0090036) (q (ReplayFast.packedGroup 3 0x5c0038025005e0024018801f0826001400d814100560e8c1d887bf00162fac23691d8801700a400580128043001400d8029080200340038025005e002400f8003005a0504015922700ae004c2b8867d0dc201141ea89bd00422eea016c029001a001400d8093001e001c0218024805300340038025005e002400a802b088e00b4007402181ca434c37f400d806e001c012801f005e00240108027004604a400b80310b5a0032010c0050036008c0038025005e0024094803f002e251c09d80b901da2872003c01d002200a400a4005800a004400a8037002e001c01180210055001e0028011002a00cc02c80070072) (ReplayFast.packedGroup 2 0xac00b8003000e00040088015006a0014004800b001e2a943b2936b0039001600380330046000c00080050036006402e908d00a605e43548037015a1434006837b002500360038033006e001401180030002006c0a289d300a62c14013400b8006001c0398000800f00842168029001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33439 : (runProg 6 (evenMask 217) (s33439,get4 s33439 0) p33439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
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
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h36 h38 h44 h56 h71 h74 h82 h85 h94 h98 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s33439 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R Z7767 u98 98),(R u1 Z3 1)⟩,⟨Z1021,Z4676,Z1021,Z1021⟩,⟨(R u101 Z1939 101),(R (R Z6106 u7 7) u71 71),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u56 Z2867 56),(R (R Z7065 u7 7) u71 71),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R Z4024 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u56 Z1214 56),(R (R Z4862 u8 8) u36 36),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z2313 101),(R (R Z6538 u98 98) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3089,(R (R (R Z7151 u7 7) u71 71) u104 104),Z3089,Z3089⟩⟩,⟨⟨Z618,Z4246,Z618,Z618⟩,⟨(R u91 Z1424 91),Z5114,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2450,Z6824,Z2450,Z2450⟩,⟨Z3260,(R Z7410 u82 82),Z3260,Z3260⟩⟩,⟨⟨(R Z803 u8 8),Z4484,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1629,Z5507,Z1629,Z1629⟩,⟨(R u56 Z2660 56),(R Z6947 u82 82),(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3491,(R Z7558 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3830,(R Z7811 u104 104),(R u65 Z28 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4741 u8 8) u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2096 121),(R (R (R Z6140 u7 7) u71 71) u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2916 57),(R (R (R (R Z7085 u7 7) u71 71) u82 82) u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z393,(R Z4084 u36 36),Z393,Z393⟩,⟨(R Z1252 u120 120),Z4910,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2367,Z6663,Z2367,Z2367⟩,⟨(R u121 Z3138 121),Z7295,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z675,Z4292,Z675,Z675⟩,⟨Z1501,Z5165,Z1501,Z1501⟩,⟨(R u57 Z2490 57),Z6870,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u56 Z3279 56),(R Z7451 u98 98),(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z822,Z4536,Z822,Z822⟩,⟨(R Z1658 u94 94),(R Z5711 u36 36),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2698 u120 120),Z6978,(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3570,Z7657,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3876,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1109,(R Z4767 u8 8),Z1109,Z1109⟩,⟨(R u44 Z2172 44),Z6280,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2946,(R (R Z7115 u7 7) u71 71),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z499 74),Z4140,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u27 Z1364 27),Z5059,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2403,(R (R Z6732 u7 7) u71 71),Z2403,Z2403⟩,⟨Z3182,(R (R Z7343 u94 94) u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u74 Z710 74),Z4348,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1517,Z5316,Z1517,Z1517⟩,⟨Z2563,(R (R (R Z6890 u7 7) u71 71) u94 94),Z2563,Z2563⟩,⟨(R Z3311 u120 120),Z7486,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z896,(R Z4582 u36 36),Z896,Z896⟩,⟨Z1801,Z5799,Z1801,Z1801⟩,⟨(R u56 Z2764 56),(R Z7000 u98 98),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3633,(R (R Z7694 u94 94) u98 98),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z174,(R Z3990 u8 8),Z174,Z174⟩,⟨(R Z1173 u7 7),(R Z4802 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2235 44),(R Z6398 u82 82),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2978 121),(R (R (R Z7133 u7 7) u71 71) u98 98),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4184,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1392 91),Z5089,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2434,Z6773,Z2434,Z2434⟩,⟨Z3219,(R Z7375 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R Z772 u71 71),Z4424,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u91 Z1580 91),Z5403,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2627,Z6926,Z2627,Z2627⟩,⟨Z3375,(R (R (R Z7523 u82 82) u98 98) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u91 Z977 91),Z4628,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6012,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2815 56),Z7030,(R u56 Z2815 56),(R u56 Z2815 56)⟩,⟨Z3690,(R (R Z7744 u98 98) u104 104),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R Z7774 u104 104),(R u1 Z11 1)⟩,⟨Z1033,Z4688,Z1033,Z1033⟩,⟨(R u37 Z1959 37),(R (R (R Z6114 u7 7) u71 71) u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2871 56),(R (R (R Z7071 u7 7) u71 71) u94 94),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4038 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1229,(R Z4874 u8 8),Z1229,Z1229⟩,⟨(R u101 Z2322 101),(R Z6554 u98 98),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3100,(R (R Z7161 u7 7) u71 71),Z3100,Z3100⟩⟩,⟨⟨(R Z640 u5 5),Z4260,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1428 91),Z5132,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2454 44),(R Z6833 u94 94),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨(R u56 Z3266 56),Z7431,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z809,Z4496,Z809,Z809⟩,⟨Z1640,Z5601,Z1640,Z1640⟩,⟨Z2676,(R (R Z6951 u82 82) u104 104),Z2676,Z2676⟩,⟨Z3510,(R Z7565 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7833,(R u65 Z32 65)⟩,⟨(R u21 Z1097 21),(R Z4754 u8 8),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u121 Z2109 121),(R (R Z6154 u7 7) u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2931 121),(R (R (R Z7090 u7 7) u71 71) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z4098,(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4959,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2374,Z6712,Z2374,Z2374⟩,⟨(R u121 Z3149 121),Z7301,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z685,Z4308,Z685,Z685⟩,⟨Z1505,Z5177,Z1505,Z1505⟩,⟨(R u121 Z2532 121),Z6874,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3283,(R Z7462 u104 104),Z3283,Z3283⟩⟩,⟨⟨Z826,Z4548,Z826,Z826⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5735,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2708 37),(R Z6983 u94 94),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3591,(R Z7663 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1113,(R Z4778 u8 8),Z1113,Z1113⟩,⟨Z2214,Z6332,Z2214,Z2214⟩,⟨(R u57 Z2950 57),(R (R (R Z7119 u7 7) u71 71) u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4150 u36 36),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1378 91),Z5067,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2414,(R (R (R Z6737 u7 7) u71 71) u94 94),Z2414,Z2414⟩,⟨Z3192,(R Z7350 u94 94),Z3192,Z3192⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨Z1521,Z5352,Z1521,Z1521⟩,⟨Z2578,(R (R Z6895 u7 7) u71 71),Z2578,Z2578⟩,⟨(R Z3316 u120 120),(R (R Z7502 u82 82) u98 98),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z906,Z4594,Z906,Z906⟩,⟨Z1817,Z5854,Z1817,Z1817⟩,⟨Z2788,Z7006,Z2788,Z2788⟩,⟨Z3641,(R Z7701 u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z178,(R Z4000 u8 8),Z178,Z178⟩,⟨(R Z1196 u85 85),(R Z4810 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6470,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u121 Z2982 121),(R (R (R Z7137 u7 7) u71 71) u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,Z4204,Z565,Z565⟩,⟨(R u27 Z1396 27),Z5096,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2438,Z6790,Z2438,Z2438⟩,⟨Z3236,Z7385,Z3236,Z3236⟩⟩,⟨⟨(R Z776 u71 71),Z4440,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1590 91),Z5440,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2641,Z6930,Z2641,Z2641⟩,⟨Z3441,(R (R Z7529 u82 82) u98 98),Z3441,Z3441⟩⟩,⟨⟨Z985,Z4644,Z985,Z985⟩,⟨(R u101 Z1892 101),Z6024,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2854 u120 120),Z7034,(R Z2854 u120 120),(R Z2854 u120 120)⟩,⟨Z3696,(R Z7755 u98 98),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3787,Z7795,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1037 u82 82),Z4704,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u37 Z1970 37),(R (R Z6124 u7 7) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u56 Z2876 56),(R (R Z7076 u7 7) u71 71),(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨Z289,(R Z4046 u8 8),Z289,Z289⟩,⟨Z1235,(R Z4883 u8 8),Z1235,Z1235⟩,⟨Z2342,(R Z6564 u98 98),Z2342,Z2342⟩,⟨Z3105,(R (R Z7165 u7 7) u71 71),Z3105,Z3105⟩⟩,⟨⟨Z665,Z4272,Z665,Z665⟩,⟨(R u21 Z1449 21),Z5141,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2471,(R Z6843 u98 98),Z2471,Z2471⟩,⟨Z3271,(R Z7440 u94 94),Z3271,Z3271⟩⟩,⟨⟨Z814,Z4512,Z814,Z814⟩,⟨Z1650,Z5635,Z1650,Z1650⟩,⟨Z2683,(R Z6956 u82 82),Z2683,Z2683⟩,⟨Z3521,(R Z7643 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z7839,(R u1 Z36 1)⟩,⟨(R u21 Z1101 21),(R (R Z4758 u8 8) u36 36),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2122,(R (R Z6159 u7 7) u71 71),Z2122,Z2122⟩,⟨(R u121 Z2936 121),(R (R (R Z7094 u7 7) u71 71) u82 82),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z406,Z4114,Z406,Z406⟩,⟨Z1307,Z5005,Z1307,Z1307⟩,⟨Z2379,(R Z6720 u94 94),Z2379,Z2379⟩,⟨Z3172,(R Z7308 u82 82),Z3172,Z3172⟩⟩,⟨⟨(R Z694 u10 10),Z4320,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1509,Z5190,Z1509,Z1509⟩,⟨Z2553,Z6880,Z2553,Z2553⟩,⟨Z3294,(R Z7467 u104 104),Z3294,Z3294⟩⟩,⟨⟨Z830,(R Z4560 u36 36),Z830,Z830⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5761 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u101 Z2732 101),(R Z6990 u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3603,Z7675,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3974 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1142 u82 82) u85 85) u94 94),(R Z4784 u8 8),(R (R (R Z1142 u82 82) u85 85) u94 94),(R (R (R Z1142 u82 82) u85 85) u94 94)⟩,⟨(R Z2221 u108 108),(R (R Z6364 u82 82) u98 98),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2954 57),(R (R (R Z7124 u7 7) u71 71) u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u74 Z511 74),Z4160,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1382 91),Z5076,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2418,(R (R Z6742 u7 7) u71 71),Z2418,Z2418⟩,⟨Z3201,(R Z7356 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z740,Z4380,Z740,Z740⟩,⟨Z1553,(R Z5374 u36 36),Z1553,Z1553⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z6899 u7 7) u71 71),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3339,(R Z7507 u82 82),Z3339,Z3339⟩⟩,⟨⟨(R u27 Z941 27),Z4604,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5974 u82 82),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R Z2802 u120 120),(R Z7014 u104 104),(R Z2802 u120 120),(R Z2802 u120 120)⟩,⟨Z3651,(R (R Z7733 u98 98) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z186,(R Z4008 u8 8),Z186,Z186⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4840 u8 8),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2281 37),Z6490,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7142 u7 7) u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4216 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1400 27),Z5104,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u44 Z2442 44),(R (R Z6798 u82 82) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3245,(R Z7399 u82 82),Z3245,Z3245⟩⟩,⟨⟨Z781,Z4452,Z781,Z781⟩,⟨(R u91 Z1597 91),Z5457,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,(R Z6935 u94 94),Z2647,Z2647⟩,⟨Z3447,(R Z7538 u82 82),Z3447,Z3447⟩⟩,⟨⟨Z1002,Z4656,Z1002,Z1002⟩,⟨(R u101 Z1896 101),(R Z6046 u82 82),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2858,(R (R Z7056 u7 7) u71 71),Z2858,Z2858⟩,⟨Z3743,(R Z7759 u98 98),Z3743,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,(R Z7806 u104 104),(R u65 Z23 65)⟩,⟨(R Z1041 u82 82),Z4728,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1998 101),(R (R (R Z6132 u7 7) u71 71) u98 98),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u56 Z2880 56),(R (R Z7080 u7 7) u71 71),(R u56 Z2880 56),(R u56 Z2880 56)⟩⟩,⟨⟨Z297,Z4060,Z297,Z297⟩,⟨Z1244,(R Z4892 u8 8),Z1244,Z1244⟩,⟨(R Z2351 u38 38),Z6588,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3118 57),(R (R Z7169 u7 7) u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z670,Z4284,Z670,Z670⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5155 u36 36),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2485 u104 104),(R Z6847 u98 98),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨(R u56 Z3275 56),(R (R Z7445 u98 98) u104 104),(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨Z818,Z4526,Z818,Z818⟩,⟨(R Z1654 u94 94),Z5675,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2693,(R Z6972 u98 98),Z2693,Z2693⟩,⟨Z3563,(R Z7648 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3868,Z7848,(R u1 Z42 1)⟩,⟨(R u21 Z1105 21),(R Z4762 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u74 Z2150 74),(R (R Z6164 u7 7) u71 71),(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2942 121),(R (R (R Z7110 u7 7) u71 71) u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4128,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1331 u10 10),Z5029,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2388,Z6727,Z2388,Z2388⟩,⟨Z3178,(R Z7317 u82 82),Z3178,Z3178⟩⟩,⟨⟨(R u74 Z702 74),(R Z4332 u36 36),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1513,Z5261,Z1513,Z1513⟩,⟨Z2559,(R (R Z6885 u7 7) u71 71),Z2559,Z2559⟩,⟨Z3302,Z7478,Z3302,Z3302⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4568 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1786 u36 36),(R Z5778 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2753,(R Z6996 u98 98),Z2753,Z2753⟩,⟨Z3616,Z7683,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z3982 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R (R (R Z1146 u82 82) u85 85) u94 94),(R (R Z4789 u8 8) u36 36),(R (R (R Z1146 u82 82) u85 85) u94 94),(R (R (R Z1146 u82 82) u85 85) u94 94)⟩,⟨(R u44 Z2227 44),(R Z6378 u82 82),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2974 121),(R (R (R Z7128 u7 7) u71 71) u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4172,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1387 91),Z5082,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2430,(R (R Z6746 u7 7) u71 71),Z2430,Z2430⟩,⟨(R Z3208 u94 94),(R Z7371 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z757,Z4404,Z757,Z757⟩,⟨(R u27 Z1560 27),(R Z5379 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2616,Z6920,Z2616,Z2616⟩,⟨Z3353,(R (R Z7513 u82 82) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z967 91),Z4616,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1880 37),(R Z5992 u98 98),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2808 56),Z7024,(R u56 Z2808 56),(R u56 Z2808 56)⟩,⟨Z3666,(R Z7739 u98 98),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z190,(R Z4016 u8 8),Z190,Z190⟩,⟨Z1206,(R Z4852 u8 8),Z1206,Z1206⟩,⟨(R u101 Z2304 101),(R Z6522 u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7147 u7 7) u71 71) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4230,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u27 Z1404 27),Z5109,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u44 Z2446 44),(R Z6805 u82 82),(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3253,(R Z7406 u82 82),Z3253,Z3253⟩⟩,⟨⟨Z789,Z4472,Z789,Z789⟩,⟨Z1621,Z5474,Z1621,Z1621⟩,⟨(R u56 Z2652 56),Z6942,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3470,(R (R Z7545 u82 82) u104 104),Z3470,Z3470⟩⟩,⟨⟨Z1012,Z4668,Z1012,Z1012⟩,⟨(R u101 Z1901 101),Z6088,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2863 56),(R (R (R Z7060 u7 7) u71 71) u104 104),(R u56 Z2863 56),(R u56 Z2863 56)⟩,⟨Z3749,(R Z7763 u98 98),Z3749,Z3749⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3775,(R Z7768 u98 98),(R u1 Z5 1)⟩,⟨Z1022,Z4682,Z1022,Z1022⟩,⟨(R u101 Z1940 101),(R (R Z6110 u7 7) u71 71),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u56 Z2868 56),(R (R Z7066 u7 7) u71 71),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4026 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u56 Z1216 56),(R (R Z4863 u8 8) u36 36),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z2316 101),(R (R Z6540 u98 98) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3093,(R (R Z7158 u7 7) u71 71),Z3093,Z3093⟩⟩,⟨⟨Z621,Z4248,Z621,Z621⟩,⟨(R u91 Z1425 91),Z5121,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2451,Z6825,Z2451,Z2451⟩,⟨Z3263,(R Z7424 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z805,Z4488,Z805,Z805⟩,⟨Z1630,Z5571,Z1630,Z1630⟩,⟨Z2662,(R (R Z6948 u82 82) u94 94),Z2662,Z2662⟩,⟨Z3495,(R Z7559 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3835,(R Z7812 u104 104),(R u65 Z29 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4744 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2100 121),(R (R Z6146 u7 7) u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2923 57),(R (R (R Z7086 u7 7) u71 71) u82 82),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z396,Z4088,Z396,Z396⟩,⟨(R Z1253 u120 120),Z4914,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2368,Z6677,Z2368,Z2368⟩,⟨(R u121 Z3142 121),(R Z7296 u94 94),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z679,Z4296,Z679,Z679⟩,⟨Z1502,Z5171,Z1502,Z1502⟩,⟨(R u57 Z2493 57),Z6871,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3280,(R Z7452 u98 98),Z3280,Z3280⟩⟩,⟨⟨Z823,Z4542,Z823,Z823⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5714 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2699 u120 120),Z6979,(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3572,Z7658,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z88,Z88⟩,⟨Z1110,(R Z4775 u8 8),Z1110,Z1110⟩,⟨(R u44 Z2175 44),(R Z6294 u82 82),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 Z2947 57),(R (R Z7116 u7 7) u71 71),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4142,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1368 27),(R Z5063 u36 36),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2404,(R (R Z6733 u7 7) u71 71),Z2404,Z2404⟩,⟨Z3184,(R Z7344 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z712,Z4352,Z712,Z712⟩,⟨Z1518,Z5341,Z1518,Z1518⟩,⟨Z2564,(R (R (R Z6891 u7 7) u71 71) u98 98),Z2564,Z2564⟩,⟨(R Z3312 u120 120),Z7487,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z898,(R Z4584 u36 36),Z898,Z898⟩,⟨Z1812,Z5820,Z1812,Z1812⟩,⟨(R u56 Z2766 56),(R Z7001 u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩,⟨Z3635,(R (R Z7695 u94 94) u98 98),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z175,(R Z3992 u8 8),Z175,Z175⟩,⟨Z1181,(R Z4804 u8 8),Z1181,Z1181⟩,⟨(R u44 Z2236 44),(R Z6454 u98 98),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2979 121),(R (R (R Z7134 u7 7) u71 71) u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4188,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1393 91),Z5091,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2435,Z6776,Z2435,Z2435⟩,⟨Z3232,(R Z7376 u104 104),Z3232,Z3232⟩⟩,⟨⟨Z773,Z4428,Z773,Z773⟩,⟨(R u91 Z1584 91),Z5405,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2630,Z6927,Z2630,Z2630⟩,⟨Z3376,(R (R Z7525 u82 82) u98 98),Z3376,Z3376⟩⟩,⟨⟨(R u91 Z979 91),Z4632,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1889 101),Z6014,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2824,Z7031,Z2824,Z2824⟩,⟨Z3691,(R (R Z7745 u98 98) u104 104),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,Z7784,(R u1 Z15 1)⟩,⟨Z1034,Z4690,Z1034,Z1034⟩,⟨(R u37 Z1960 37),(R (R (R Z6115 u7 7) u71 71) u82 82),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2873 56),(R (R (R Z7072 u7 7) u71 71) u98 98),(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4040 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1230,(R Z4875 u8 8),Z1230,Z1230⟩,⟨Z2325,(R Z6556 u98 98),Z2325,Z2325⟩,⟨(R Z3101 u108 108),(R (R Z7162 u7 7) u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z642 u5 5),Z4264,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1429 91),Z5136,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2455,(R Z6837 u94 94),Z2455,Z2455⟩,⟨Z3268,Z7432,Z3268,Z3268⟩⟩,⟨⟨Z810,Z4504,Z810,Z810⟩,⟨Z1641,Z5605,Z1641,Z1641⟩,⟨Z2677,(R Z6953 u82 82),Z2677,Z2677⟩,⟨Z3512,(R Z7566 u82 82),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3858,Z7834,(R u65 Z33 65)⟩,⟨(R u21 Z1098 21),(R Z4755 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2112,(R (R Z6156 u7 7) u71 71),Z2112,Z2112⟩,⟨(R u121 Z2932 121),(R (R (R Z7091 u7 7) u71 71) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z4100,(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4963,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2376,(R (R Z6713 u7 7) u71 71),Z2376,Z2376⟩,⟨(R u121 Z3150 121),Z7303,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z686,Z4312,Z686,Z686⟩,⟨Z1506,Z5180,Z1506,Z1506⟩,⟨Z2537,Z6876,Z2537,Z2537⟩,⟨(R u56 Z3284 56),(R Z7463 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨Z827,Z4550,Z827,Z827⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5736,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6986 u94 94),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3593,(R Z7665 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,(R Z4781 u8 8),Z1114,Z1114⟩,⟨(R Z2217 u108 108),(R Z6354 u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7120 u7 7) u71 71) u94 94) u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4152 u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u91 Z1379 91),Z5072,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2415,(R (R (R Z6738 u7 7) u71 71) u98 98),Z2415,Z2415⟩,⟨Z3195,(R Z7351 u94 94),Z3195,Z3195⟩⟩,⟨⟨Z728,Z4368,Z728,Z728⟩,⟨Z1524,(R Z5353 u36 36),Z1524,Z1524⟩,⟨(R Z2588 u98 98),(R (R Z6896 u7 7) u71 71),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3317,(R Z7503 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z908,Z4596,Z908,Z908⟩,⟨Z1854,(R (R Z5958 u7 7) u71 71),Z1854,Z1854⟩,⟨Z2797,Z7008,Z2797,Z2797⟩,⟨Z3642,(R Z7719 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z180,(R Z4002 u8 8),Z180,Z180⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4811 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6474,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7139 u7 7) u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z582,Z4206,Z582,Z582⟩,⟨(R u27 Z1397 27),Z5099,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2439,(R Z6794 u82 82),Z2439,Z2439⟩,⟨Z3239,Z7387,Z3239,Z3239⟩⟩,⟨⟨Z777,Z4444,Z777,Z777⟩,⟨(R u91 Z1591 91),Z5447,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2642,Z6931,Z2642,Z2642⟩,⟨Z3443,(R (R Z7530 u82 82) u98 98),Z3443,Z3443⟩⟩,⟨⟨Z989,Z4648,Z989,Z989⟩,⟨(R u101 Z1893 101),Z6026,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2855 u120 120),Z7035,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3726,(R Z7756 u98 98),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7803 u104 104),(R u65 Z19 65)⟩,⟨(R Z1038 u82 82),Z4708,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u37 Z1972 37),(R (R (R Z6126 u7 7) u71 71) u94 94),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2877 56),(R (R Z7077 u7 7) u71 71),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨Z294,(R Z4048 u8 8),Z294,Z294⟩,⟨Z1238,(R Z4886 u8 8),Z1238,Z1238⟩,⟨Z2345,(R Z6566 u98 98),Z2345,Z2345⟩,⟨(R u57 Z3106 57),(R (R Z7166 u7 7) u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z666,(R Z4276 u36 36),Z666,Z666⟩,⟨(R u21 Z1455 21),Z5142,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2477,(R Z6844 u98 98),Z2477,Z2477⟩,⟨(R u56 Z3272 56),(R Z7441 u94 94),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z815,(R Z4516 u36 36),Z815,Z815⟩,⟨Z1651,Z5636,Z1651,Z1651⟩,⟨Z2687,(R Z6957 u82 82),Z2687,Z2687⟩,⟨Z3524,(R (R Z7644 u98 98) u104 104),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3862,Z7840,(R u1 Z38 1)⟩,⟨(R u21 Z1102 21),(R Z4759 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u44 Z2128 44),(R (R Z6160 u7 7) u71 71),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u121 Z2939 121),(R (R (R Z7107 u7 7) u71 71) u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4116,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1328 u10 10),Z5021,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2380,(R Z6723 u104 104),Z2380,Z2380⟩,⟨Z3173,(R (R Z7309 u82 82) u94 94),Z3173,Z3173⟩⟩,⟨⟨(R u74 Z698 74),Z4322,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1510,Z5191,Z1510,Z1510⟩,⟨Z2554,Z6881,Z2554,Z2554⟩,⟨Z3296,Z7474,Z3296,Z3296⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4563 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5774 u36 36),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u101 Z2734 101),(R Z6992 u98 98),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3613,Z7676,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3976 u8 8),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R (R (R Z1143 u82 82) u85 85) u94 94),(R Z4786 u8 8),(R (R (R Z1143 u82 82) u85 85) u94 94),(R (R (R Z1143 u82 82) u85 85) u94 94)⟩,⟨Z2222,(R Z6366 u82 82),Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R (R (R Z7125 u7 7) u71 71) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4164,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1383 91),Z5077,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2420,(R (R Z6743 u7 7) u71 71),Z2420,Z2420⟩,⟨Z3205,(R Z7358 u98 98),Z3205,Z3205⟩⟩,⟨⟨Z751,(R Z4384 u36 36),Z751,Z751⟩,⟨(R u27 Z1554 27),(R Z5375 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z6900 u7 7) u71 71),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3341,(R Z7509 u82 82),Z3341,Z3341⟩⟩,⟨⟨(R u27 Z945 27),Z4610,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5976 u82 82),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2803 u120 120),(R Z7015 u104 104),(R Z2803 u120 120),(R Z2803 u120 120)⟩,⟨Z3661,(R Z7735 u98 98),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4010 u8 8) u36 36),Z187,Z187⟩,⟨Z1201,(R Z4842 u8 8),Z1201,Z1201⟩,⟨(R u37 Z2284 37),(R (R Z6494 u94 94) u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7143 u7 7) u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4224,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1401 27),Z5106,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2443,(R Z6800 u82 82),Z2443,Z2443⟩,⟨Z3246,(R (R Z7401 u82 82) u98 98),Z3246,Z3246⟩⟩,⟨⟨Z783,Z4460,Z783,Z783⟩,⟨(R u91 Z1598 91),Z5462,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u56 Z2648 56),(R Z6936 u98 98),(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3449,(R (R Z7540 u82 82) u104 104),Z3449,Z3449⟩⟩,⟨⟨Z1005,Z4662,Z1005,Z1005⟩,⟨(R u101 Z1897 101),Z6054,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2860 56),(R (R (R Z7057 u7 7) u71 71) u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3745,(R Z7760 u98 98),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3826,(R Z7807 u104 104),(R u65 Z24 65)⟩,⟨(R u21 Z1044 21),Z4732,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6134 u7 7) u71 71),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u56 Z2881 56),(R (R Z7081 u7 7) u71 71),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z298,Z4064,Z298,Z298⟩,⟨(R Z1249 u120 120),(R Z4895 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z2353 u38 38),(R Z6618 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),(R (R Z7170 u7 7) u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z671,Z4286,Z671,Z671⟩,⟨(R (R Z1495 u85 85) u94 94),Z5158,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6857 u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3276,(R Z7447 u98 98),Z3276,Z3276⟩⟩,⟨⟨Z819,Z4528,Z819,Z819⟩,⟨(R Z1655 u94 94),Z5677,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2694 u120 120),Z6973,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3564,(R Z7649 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,Z7849,(R u1 Z45 1)⟩,⟨Z1106,(R Z4763 u8 8),Z1106,Z1106⟩,⟨(R u74 Z2162 74),(R (R Z6166 u7 7) u71 71),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2943 121),(R (R Z7112 u7 7) u71 71),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4130,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1349 74),Z5033,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2389,Z6728,Z2389,Z2389⟩,⟨Z3179,(R Z7333 u98 98),Z3179,Z3179⟩⟩,⟨⟨(R u74 Z704 74),Z4336,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1514,Z5265,Z1514,Z1514⟩,⟨Z2560,(R (R Z6886 u7 7) u71 71),Z2560,Z2560⟩,⟨Z3303,Z7480,Z3303,Z3303⟩⟩,⟨⟨(R u65 Z872 65),(R Z4572 u36 36),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1787 u36 36),(R Z5787 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u56 Z2754 56),(R Z6997 u98 98),(R u56 Z2754 56),(R u56 Z2754 56)⟩,⟨Z3619,(R (R Z7688 u94 94) u98 98),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z3984 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1147 u82 82) u94 94),(R Z4792 u8 8),(R (R Z1147 u82 82) u94 94),(R (R Z1147 u82 82) u94 94)⟩,⟨(R u44 Z2229 44),(R Z6386 u82 82),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z2975 121),(R (R (R (R Z7129 u7 7) u71 71) u98 98) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4178,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),Z5085,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2431,(R (R Z6747 u7 7) u71 71),Z2431,Z2431⟩,⟨(R Z3209 u94 94),(R Z7372 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z760,Z4412,Z760,Z760⟩,⟨(R u27 Z1565 27),(R Z5380 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2621,(R Z6921 u94 94),Z2621,Z2621⟩,⟨Z3359,(R (R Z7519 u82 82) u94 94),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z970 91),Z4620,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1882 37),Z5994,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u56 Z2810 56),Z7025,(R u56 Z2810 56),(R u56 Z2810 56)⟩,⟨Z3668,(R Z7740 u98 98),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z191,(R Z4018 u8 8),Z191,Z191⟩,⟨(R u56 Z1208 56),(R Z4853 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z2307 101),(R Z6526 u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3052,(R (R (R Z7148 u7 7) u71 71) u104 104),Z3052,Z3052⟩⟩,⟨⟨(R u74 Z605 74),Z4232,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1421 91),Z5110,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u44 Z2447 44),(R Z6819 u98 98),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3257,(R Z7407 u82 82),Z3257,Z3257⟩⟩,⟨⟨Z793,(R Z4476 u36 36),Z793,Z793⟩,⟨Z1622,Z5478,Z1622,Z1622⟩,⟨(R u56 Z2654 56),Z6943,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3472,(R Z7554 u82 82),Z3472,Z3472⟩⟩,⟨⟨Z1013,Z4670,Z1013,Z1013⟩,⟨(R u101 Z1902 101),Z6092,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 Z2864 56),(R (R Z7062 u7 7) u71 71),(R u56 Z2864 56),(R u56 Z2864 56)⟩,⟨Z3750,(R Z7764 u98 98),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3776,(R Z7771 u104 104),(R u1 Z9 1)⟩,⟨Z1025,Z4684,Z1025,Z1025⟩,⟨(R u101 Z1941 101),(R (R Z6112 u7 7) u71 71),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u56 Z2869 56),(R (R (R Z7068 u7 7) u71 71) u82 82),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z247,(R Z4028 u8 8),Z247,Z247⟩,⟨(R u56 Z1219 56),(R (R Z4865 u8 8) u36 36),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 Z2317 101),(R Z6550 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3096,(R (R Z7159 u7 7) u71 71),Z3096,Z3096⟩⟩,⟨⟨Z637,Z4250,Z637,Z637⟩,⟨(R u91 Z1426 91),Z5127,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u44 Z2452 44),Z6826,(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3264,(R Z7426 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z806,Z4490,Z806,Z806⟩,⟨Z1631,Z5591,Z1631,Z1631⟩,⟨(R u56 Z2665 56),(R (R Z6949 u82 82) u98 98),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3508,(R Z7560 u82 82),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z7813 u104 104),(R u65 Z30 65)⟩,⟨Z1095,(R Z4752 u8 8),Z1095,Z1095⟩,⟨(R u121 Z2102 121),(R (R Z6148 u7 7) u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2929 57),(R (R (R (R Z7087 u7 7) u71 71) u82 82) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z400 u71 71),Z4092,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4945,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2369,Z6684,Z2369,Z2369⟩,⟨(R u121 Z3143 121),(R Z7297 u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z680,Z4302,Z680,Z680⟩,⟨Z1503,Z5175,Z1503,Z1503⟩,⟨(R u121 Z2516 121),Z6872,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u56 Z3281 56),Z7458,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z824,Z4544,Z824,Z824⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5718,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2700,Z6980,Z2700,Z2700⟩,⟨Z3579,(R Z7661 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R Z4776 u8 8),Z1111,Z1111⟩,⟨Z2207,(R Z6306 u94 94),Z2207,Z2207⟩,⟨(R u57 Z2948 57),(R (R Z7117 u7 7) u71 71),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4144,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u27 Z1371 27),Z5065,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2406,(R (R (R Z6734 u7 7) u71 71) u82 82),Z2406,Z2406⟩,⟨Z3186,(R Z7347 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u74 Z715 74),Z4360,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1519,(R Z5342 u36 36),Z1519,Z1519⟩,⟨Z2567,(R (R Z6892 u7 7) u71 71),Z2567,Z2567⟩,⟨(R Z3314 u120 120),Z7488,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z901,(R Z4588 u36 36),Z901,Z901⟩,⟨Z1813,Z5829,Z1813,Z1813⟩,⟨(R u56 Z2768 56),Z7003,(R u56 Z2768 56),(R u56 Z2768 56)⟩,⟨Z3637,(R (R Z7696 u94 94) u98 98),Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z176,(R Z3996 u8 8),Z176,Z176⟩,⟨Z1183,(R Z4806 u8 8),Z1183,Z1183⟩,⟨(R u44 Z2239 44),(R Z6456 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2980 121),(R (R (R Z7135 u7 7) u71 71) u98 98),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4192,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1394,(R Z5092 u36 36),Z1394,Z1394⟩,⟨(R u44 Z2436 44),Z6777,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3233,Z7383,Z3233,Z3233⟩⟩,⟨⟨(R Z774 u71 71),(R Z4432 u36 36),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1585 91),Z5409,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,Z6928,Z2632,Z2632⟩,⟨Z3378,(R (R Z7526 u82 82) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u91 Z980 91),Z4638,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1890 101),Z6016,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2850,Z7032,Z2850,Z2850⟩,⟨Z3692,(R (R Z7746 u98 98) u104 104),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,Z7789,(R u1 Z16 1)⟩,⟨Z1035,Z4692,Z1035,Z1035⟩,⟨(R u37 Z1961 37),(R (R (R Z6116 u7 7) u71 71) u82 82),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2874 56),(R (R Z7073 u7 7) u71 71),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z4042 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1232,(R Z4876 u8 8),Z1232,Z1232⟩,⟨Z2329,(R Z6558 u98 98),Z2329,Z2329⟩,⟨(R Z3102 u108 108),(R (R Z7163 u7 7) u71 71),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z643 u5 5),Z4266,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1430 91),Z5137,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2464,(R (R Z6840 u98 98) u104 104),Z2464,Z2464⟩,⟨(R u56 Z3269 56),(R (R Z7434 u94 94) u98 98),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨Z811,Z4506,Z811,Z811⟩,⟨Z1642,Z5618,Z1642,Z1642⟩,⟨Z2681,(R Z6954 u82 82),Z2681,Z2681⟩,⟨Z3517,(R (R Z7633 u94 94) u98 98),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3859,Z7836,(R u65 Z34 65)⟩,⟨(R u21 Z1099 21),(R Z4756 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2117,(R (R Z6157 u7 7) u71 71),Z2117,Z2117⟩,⟨(R u121 Z2933 121),(R (R (R Z7092 u7 7) u71 71) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z4104,(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4972,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2377,Z6715,Z2377,Z2377⟩,⟨Z3155,Z7304,Z3155,Z3155⟩⟩,⟨⟨Z687,Z4316,Z687,Z687⟩,⟨Z1507,Z5181,Z1507,Z1507⟩,⟨Z2541,Z6877,Z2541,Z2541⟩,⟨Z3291,(R Z7464 u104 104),Z3291,Z3291⟩⟩,⟨⟨Z828,Z4552,Z828,Z828⟩,⟨Z1732,Z5737,Z1732,Z1732⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6988 u94 94),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3599,Z7673,Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1115,(R Z4782 u8 8),Z1115,Z1115⟩,⟨(R Z2219 u108 108),(R (R Z6358 u82 82) u94 94),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2952 57),(R (R (R Z7122 u7 7) u71 71) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z509 74),Z4154,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1380 91),Z5073,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2416,(R (R Z6739 u7 7) u71 71),Z2416,Z2416⟩,⟨Z3196,(R Z7353 u98 98),Z3196,Z3196⟩⟩,⟨⟨Z731,Z4372,Z731,Z731⟩,⟨Z1525,Z5354,Z1525,Z1525⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z6897 u7 7) u71 71),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3322,(R (R Z7504 u82 82) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z909,Z4598,Z909,Z909⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5960 u7 7) u71 71),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R Z2800 u120 120),(R Z7010 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3644,(R Z7721 u94 94),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z184,(R Z4004 u8 8),Z184,Z184⟩,⟨(R (R Z1198 u71 71) u85 85),(R Z4827 u8 8),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2276,Z6478,Z2276,Z2276⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7140 u7 7) u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4210,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1398 27),Z5100,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u44 Z2440 44),(R (R Z6795 u82 82) u94 94),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3240,Z7392,Z3240,Z3240⟩⟩,⟨⟨Z778,Z4446,Z778,Z778⟩,⟨(R u91 Z1592 91),Z5451,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2644,(R Z6932 u82 82),Z2644,Z2644⟩,⟨Z3445,(R (R Z7531 u82 82) u104 104),Z3445,Z3445⟩⟩,⟨⟨Z995,Z4650,Z995,Z995⟩,⟨(R u101 Z1894 101),(R (R Z6030 u7 7) u71 71),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2856 u120 120),(R (R Z7053 u7 7) u71 71),(R Z2856 u120 120),(R Z2856 u120 120)⟩,⟨Z3727,(R Z7757 u98 98),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R Z7804 u104 104),(R u65 Z20 65)⟩,⟨(R Z1039 u82 82),Z4724,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1995 101),(R (R (R Z6129 u7 7) u71 71) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2878 56),(R (R Z7078 u7 7) u71 71),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨Z295,Z4052,Z295,Z295⟩,⟨Z1239,(R Z4887 u8 8),Z1239,Z1239⟩,⟨Z2348,(R Z6568 u98 98),Z2348,Z2348⟩,⟨(R u57 Z3110 57),(R (R Z7167 u7 7) u71 71),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z668,Z4278,Z668,Z668⟩,⟨Z1470,(R Z5151 u36 36),Z1470,Z1470⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6845 u98 98),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u56 Z3273 56),(R Z7442 u94 94),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z816,Z4520,Z816,Z816⟩,⟨Z1652,Z5656,Z1652,Z1652⟩,⟨Z2688,(R Z6958 u82 82),Z2688,Z2688⟩,⟨Z3525,(R Z7646 u98 98),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3864,Z7842,(R u1 Z39 1)⟩,⟨(R u21 Z1103 21),(R Z4760 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u44 Z2129 44),(R (R Z6161 u7 7) u71 71),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u121 Z2940 121),(R (R (R Z7108 u7 7) u71 71) u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4120,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1329,Z5022,Z1329,Z1329⟩,⟨Z2381,Z6725,Z2381,Z2381⟩,⟨Z3174,(R (R Z7310 u82 82) u98 98),Z3174,Z3174⟩⟩,⟨⟨Z699,Z4324,Z699,Z699⟩,⟨Z1511,Z5192,Z1511,Z1511⟩,⟨Z2557,Z6882,Z2557,Z2557⟩,⟨Z3297,Z7475,Z3297,Z3297⟩⟩,⟨⟨(R u1 Z840 1),(R Z4564 u36 36),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1737 u38 38),(R Z5776 u36 36),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z6993 u98 98) u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3614,Z7678,Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,(R Z3978 u8 8),Z141,Z141⟩,⟨(R (R Z1144 u82 82) u85 85),(R Z4787 u8 8),(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u44 Z2224 44),(R Z6368 u82 82),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2956 57),(R (R (R Z7126 u7 7) u71 71) u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4166,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1384 91),(R Z5078 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2427,(R (R Z6744 u7 7) u71 71),Z2427,Z2427⟩,⟨(R Z3206 u94 94),(R Z7360 u98 98),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z753,Z4398,Z753,Z753⟩,⟨(R u27 Z1558 27),(R Z5376 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,Z6917,Z2594,Z2594⟩,⟨Z3351,(R Z7510 u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u27 Z954 27),Z4612,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z5982,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R Z2805 u120 120),Z7022,(R Z2805 u120 120),(R Z2805 u120 120)⟩,⟨Z3663,(R Z7736 u98 98),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z188,(R (R Z4012 u8 8) u36 36),Z188,Z188⟩,⟨Z1202,(R Z4846 u8 8),Z1202,Z1202⟩,⟨(R u37 Z2285 37),(R (R Z6496 u94 94) u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7144 u7 7) u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z596,Z4226,Z596,Z596⟩,⟨(R u27 Z1402 27),Z5107,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2444,(R Z6803 u82 82),Z2444,Z2444⟩,⟨Z3247,(R (R Z7403 u82 82) u104 104),Z3247,Z3247⟩⟩,⟨⟨Z784,Z4464,Z784,Z784⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨Z2649,(R Z6938 u104 104),Z2649,Z2649⟩,⟨Z3458,(R (R Z7541 u82 82) u104 104),Z3458,Z3458⟩⟩,⟨⟨Z1008,Z4664,Z1008,Z1008⟩,⟨(R u101 Z1898 101),(R Z6062 u98 98),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u56 Z2861 56),(R (R (R Z7058 u7 7) u71 71) u98 98),(R u56 Z2861 56),(R u56 Z2861 56)⟩,⟨Z3746,(R Z7761 u98 98),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3828,(R Z7809 u104 104),(R u65 Z25 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R Z4733 u8 8),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u57 Z2067 57),(R (R Z6136 u7 7) u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2884 56),(R (R (R Z7083 u7 7) u71 71) u82 82),(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨Z390,Z4072,Z390,Z390⟩,⟨(R Z1250 u120 120),(R Z4901 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z2354 u38 38),Z6661,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3136 121),(R (R Z7171 u7 7) u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z673,Z4288,Z673,Z673⟩,⟨(R Z1496 u94 94),Z5159,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2487 u104 104) u108 108),(R Z6859 u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3277,(R Z7449 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z820,Z4530,Z820,Z820⟩,⟨(R Z1656 u94 94),Z5691,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2695 u120 120),(R Z6974 u104 104),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3566,(R Z7650 u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,Z7850,(R u65 Z62 65)⟩,⟨Z1107,(R Z4765 u8 8),Z1107,Z1107⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6168 u7 7) u71 71),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2944 121),(R (R Z7113 u7 7) u71 71),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4132,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R Z1355 u82 82) u94 94),Z5036,(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2392,Z6729,Z2392,Z2392⟩,⟨Z3180,(R Z7335 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z706,Z4344,Z706,Z706⟩,⟨Z1515,Z5282,Z1515,Z1515⟩,⟨Z2561,(R (R (R Z6887 u7 7) u71 71) u82 82),Z2561,Z2561⟩,⟨Z3306,Z7481,Z3306,Z3306⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),(R Z4578 u36 36),(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R Z1788 u36 36),Z5789,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2755 56),(R Z6998 u98 98),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3620,(R (R Z7691 u94 94) u98 98),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z3986 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1148,(R Z4800 u8 8),Z1148,Z1148⟩,⟨(R u44 Z2230 44),(R Z6390 u82 82),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z2976 121),(R (R (R Z7131 u7 7) u71 71) u98 98),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4180,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),Z5086,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2432,(R Z6769 u98 98),Z2432,Z2432⟩,⟨(R Z3210 u94 94),(R Z7373 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z766,Z4416,Z766,Z766⟩,⟨(R u27 Z1571 27),(R Z5381 u36 36),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,Z6923,Z2623,Z2623⟩,⟨Z3372,(R (R Z7520 u82 82) u94 94),Z3372,Z3372⟩⟩,⟨⟨(R u91 Z971 91),Z4624,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1883 37),Z6006,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u56 Z2811 56),Z7026,(R u56 Z2811 56),(R u56 Z2811 56)⟩,⟨Z3670,(R (R Z7742 u98 98) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z192,(R Z4020 u8 8),Z192,Z192⟩,⟨(R u56 Z1210 56),(R Z4857 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z2310 101),(R Z6534 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u44 Z3069 44),(R (R (R Z7149 u7 7) u71 71) u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z608,Z4242,Z608,Z608⟩,⟨(R u91 Z1422 91),Z5112,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u44 Z2448 44),(R Z6821 u104 104),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3258,(R Z7408 u82 82),Z3258,Z3258⟩⟩,⟨⟨Z796,Z4478,Z796,Z796⟩,⟨Z1626,Z5491,Z1626,Z1626⟩,⟨Z2656,Z6944,Z2656,Z2656⟩,⟨Z3475,(R Z7555 u82 82),Z3475,Z3475⟩⟩,⟨⟨Z1014,Z4672,Z1014,Z1014⟩,⟨(R u101 Z1903 101),Z6098,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2865 56),(R (R Z7063 u7 7) u71 71),(R u56 Z2865 56),(R u56 Z2865 56)⟩,⟨Z3752,(R Z7765 u98 98),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3778,(R Z7772 u104 104),(R u1 Z10 1)⟩,⟨Z1032,Z4686,Z1032,Z1032⟩,⟨Z1958,(R (R (R Z6113 u7 7) u71 71) u82 82),Z1958,Z1958⟩,⟨(R u56 Z2870 56),(R (R Z7070 u7 7) u71 71),(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4032 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1228,(R Z4869 u8 8),Z1228,Z1228⟩,⟨(R u101 Z2320 101),(R Z6552 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3099 u108 108),(R (R Z7160 u7 7) u71 71),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z639 u5 5),Z4256,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1427 91),(R Z5128 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2453 44),(R (R Z6829 u94 94) u98 98),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3265,Z7428,Z3265,Z3265⟩⟩,⟨⟨Z808,Z4492,Z808,Z808⟩,⟨Z1632,Z5595,Z1632,Z1632⟩,⟨Z2675,(R Z6950 u82 82),Z2675,Z2675⟩,⟨Z3509,(R Z7563 u82 82),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R Z7816 u104 104),(R u65 Z31 65)⟩,⟨(R u21 Z1096 21),(R Z4753 u8 8),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2106 121),(R (R Z6150 u7 7) u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2930 121),(R (R (R Z7089 u7 7) u71 71) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z4096,(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4957,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2371,Z6696,Z2371,Z2371⟩,⟨(R u121 Z3144 121),(R Z7299 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z681,Z4304,Z681,Z681⟩,⟨Z1504,Z5176,Z1504,Z1504⟩,⟨(R u121 Z2529 121),Z6873,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R u56 Z3282 56),Z7460,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z825,Z4546,Z825,Z825⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5725,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2703 37),(R (R Z6982 u94 94) u98 98),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3589,(R Z7662 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1112,(R Z4777 u8 8),Z1112,Z1112⟩,⟨Z2211,(R Z6318 u104 104),Z2211,Z2211⟩,⟨(R u57 Z2949 57),(R (R (R (R Z7118 u7 7) u71 71) u94 94) u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4148,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u27 Z1377 27),Z5066,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2411,(R (R Z6736 u7 7) u71 71),Z2411,Z2411⟩,⟨Z3187,(R Z7349 u94 94),Z3187,Z3187⟩⟩,⟨⟨(R Z721 u94 94),Z4362,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1520,Z5350,Z1520,Z1520⟩,⟨Z2568,(R (R (R Z6893 u7 7) u71 71) u104 104),Z2568,Z2568⟩,⟨(R Z3315 u120 120),(R (R Z7501 u82 82) u94 94),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z904,Z4592,Z904,Z904⟩,⟨Z1814,Z5845,Z1814,Z1814⟩,⟨(R Z2778 u38 38),Z7005,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3639,(R Z7699 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z177,(R Z3998 u8 8),Z177,Z177⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4807 u8 8),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 Z2242 44),Z6458,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2981 121),(R (R (R Z7136 u7 7) u71 71) u98 98),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,Z4196,Z560,Z560⟩,⟨(R u27 Z1395 27),Z5094,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2437,Z6787,Z2437,Z2437⟩,⟨Z3234,Z7384,Z3234,Z3234⟩⟩,⟨⟨(R Z775 u71 71),Z4436,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1586 91),Z5436,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2639,Z6929,Z2639,Z2639⟩,⟨Z3380,(R (R Z7528 u82 82) u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u91 Z982 91),Z4640,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1891 101),Z6022,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2853 u120 120),Z7033,(R Z2853 u120 120),(R Z2853 u120 120)⟩,⟨Z3694,(R (R Z7747 u98 98) u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,Z7794,(R u1 Z17 1)⟩,⟨(R Z1036 u82 82),Z4700,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1969 37),(R (R Z6122 u7 7) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2875 56),(R (R (R Z7074 u7 7) u71 71) u104 104),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z287,(R Z4044 u8 8),Z287,Z287⟩,⟨Z1233,(R Z4882 u8 8),Z1233,Z1233⟩,⟨Z2341,(R Z6562 u98 98),Z2341,Z2341⟩,⟨(R Z3103 u108 108),(R (R Z7164 u7 7) u71 71),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z647,Z4268,Z647,Z647⟩,⟨Z1447,(R Z5138 u36 36),Z1447,Z1447⟩,⟨Z2465,(R Z6842 u98 98),Z2465,Z2465⟩,⟨Z3270,(R Z7438 u94 94),Z3270,Z3270⟩⟩,⟨⟨Z812,Z4508,Z812,Z812⟩,⟨Z1649,Z5625,Z1649,Z1649⟩,⟨Z2682,(R Z6955 u82 82),Z2682,Z2682⟩,⟨Z3519,(R Z7640 u94 94),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3860,Z7837,Z35⟩,⟨(R u21 Z1100 21),(R Z4757 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u44 Z2119 44),(R (R Z6158 u7 7) u71 71),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u121 Z2934 121),(R (R (R Z7093 u7 7) u71 71) u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z405 u104 104),Z4112,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4984,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2378,Z6716,Z2378,Z2378⟩,⟨Z3158,Z7305,Z3158,Z3158⟩⟩,⟨⟨Z691,Z4318,Z691,Z691⟩,⟨Z1508,Z5182,Z1508,Z1508⟩,⟨Z2552,Z6878,Z2552,Z2552⟩,⟨Z3293,(R Z7465 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z829,(R Z4556 u36 36),Z829,Z829⟩,⟨(R (R Z1733 u36 36) u38 38),Z5751,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u101 Z2729 101),(R Z6989 u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3602,Z7674,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3886,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1137,(R Z4783 u8 8),Z1137,Z1137⟩,⟨(R Z2220 u108 108),(R (R Z6362 u82 82) u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2953 57),(R (R (R Z7123 u7 7) u71 71) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z510 74),Z4156,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1381 91),Z5074,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2417,(R (R (R Z6740 u7 7) u71 71) u104 104),Z2417,Z2417⟩,⟨Z3198,(R (R Z7354 u98 98) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z737,Z4376,Z737,Z737⟩,⟨Z1526,(R Z5363 u36 36),Z1526,Z1526⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z6898 u7 7) u71 71),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3326,(R Z7506 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z936,Z4600,Z936,Z936⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5970,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R Z2801 u120 120),(R Z7012 u104 104),(R Z2801 u120 120),(R Z2801 u120 120)⟩,⟨Z3645,(R Z7727 u94 94),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z185,(R Z4006 u8 8),Z185,Z185⟩,⟨(R Z1199 u71 71),(R Z4838 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z2278 37),Z6486,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7141 u7 7) u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u44 Z585 44),Z4212,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1399 27),Z5103,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u44 Z2441 44),(R (R Z6796 u82 82) u98 98),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3241,Z7394,Z3241,Z3241⟩⟩,⟨⟨Z780,Z4448,Z780,Z780⟩,⟨(R u91 Z1596 91),(R Z5454 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z6934,Z2646,Z2646⟩,⟨Z3446,(R Z7533 u82 82),Z3446,Z3446⟩⟩,⟨⟨Z1001,Z4652,Z1001,Z1001⟩,⟨(R u101 Z1895 101),(R (R Z6032 u7 7) u71 71),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2857 u120 120),(R (R (R Z7054 u7 7) u71 71) u82 82),(R Z2857 u120 120),(R Z2857 u120 120)⟩,⟨Z3742,(R Z7758 u98 98),Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7805 u104 104),(R u65 Z21 65)⟩,⟨Z1040,Z4726,Z1040,Z1040⟩,⟨(R u101 Z1996 101),(R (R (R Z6130 u7 7) u71 71) u98 98),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2879 56),(R (R Z7079 u7 7) u71 71),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z296,Z4056,Z296,Z296⟩,⟨Z1241,(R Z4888 u8 8),Z1241,Z1241⟩,⟨(R Z2350 u38 38),Z6586,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3112 57),(R (R Z7168 u7 7) u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z669,Z4280,Z669,Z669⟩,⟨Z1489,(R Z5154 u36 36),Z1489,Z1489⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z6846 u98 98),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3274,(R Z7444 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z817,Z4524,Z817,Z817⟩,⟨(R Z1653 u94 94),Z5660,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2689,(R Z6971 u94 94),Z2689,Z2689⟩,⟨Z3540,(R Z7647 u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z7845,(R u1 Z41 1)⟩,⟨(R u21 Z1104 21),(R Z4761 u8 8),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u44 Z2131 44),(R (R Z6162 u7 7) u71 71),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u121 Z2941 121),(R (R Z7109 u7 7) u71 71),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4126,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1330 u10 10),Z5026,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2382,Z6726,Z2382,Z2382⟩,⟨Z3176,(R (R Z7312 u82 82) u104 104),Z3176,Z3176⟩⟩,⟨⟨Z701,Z4328,Z701,Z701⟩,⟨Z1512,Z5199,Z1512,Z1512⟩,⟨Z2558,Z6883,Z2558,Z2558⟩,⟨Z3300,Z7476,Z3300,Z3300⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4566 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1765,(R Z5777 u36 36),Z1765,Z1765⟩,⟨(R u101 Z2740 101),(R Z6995 u98 98),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3615,Z7680,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z3980 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z4788 u8 8),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u44 Z2226 44),(R (R Z6370 u82 82) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u121 Z2973 121),(R (R (R Z7127 u7 7) u71 71) u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4168,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1385 91),Z5079,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2429,(R (R Z6745 u7 7) u71 71),Z2429,Z2429⟩,⟨(R Z3207 u94 94),(R Z7361 u98 98),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z754,Z4400,Z754,Z754⟩,⟨(R u27 Z1559 27),(R Z5377 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2600,(R Z6918 u82 82),Z2600,Z2600⟩,⟨Z3352,(R (R (R Z7512 u82 82) u94 94) u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z964 91),Z4614,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1879 37),(R Z5986 u94 94),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z7023,Z2806,Z2806⟩,⟨Z3665,(R Z7738 u98 98),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z189,(R Z4014 u8 8),Z189,Z189⟩,⟨Z1203,(R (R Z4849 u8 8) u36 36),Z1203,Z1203⟩,⟨(R u37 Z2291 37),(R Z6520 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7146 u7 7) u71 71) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4228,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u27 Z1403 27),Z5108,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2445,(R Z6804 u82 82),Z2445,Z2445⟩,⟨Z3251,(R Z7405 u82 82),Z3251,Z3251⟩⟩,⟨⟨Z787,Z4468,Z787,Z787⟩,⟨Z1620,(R Z5466 u36 36),Z1620,Z1620⟩,⟨Z2651,Z6940,Z2651,Z2651⟩,⟨Z3469,(R (R Z7543 u82 82) u104 104),Z3469,Z3469⟩⟩,⟨⟨Z1011,Z4666,Z1011,Z1011⟩,⟨(R u101 Z1899 101),Z6068,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u56 Z2862 56),(R (R Z7059 u7 7) u71 71),(R u56 Z2862 56),(R u56 Z2862 56)⟩,⟨Z3747,(R Z7762 u98 98),Z3747,Z3747⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R Z7810 u104 104),(R u65 Z27 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4736 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2093 121),(R (R (R Z6138 u7 7) u71 71) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2915 57),(R (R (R (R Z7084 u7 7) u71 71) u82 82) u94 94),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z391,Z4080,Z391,Z391⟩,⟨(R Z1251 u120 120),(R Z4902 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2355 u38 38),Z6662,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3137 121),(R (R Z7172 u7 7) u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z674,Z4290,Z674,Z674⟩,⟨(R (R Z1498 u85 85) u94 94),Z5163,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2488,Z6869,Z2488,Z2488⟩,⟨(R u56 Z3278 56),(R Z7450 u98 98),(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z821,Z4532,Z821,Z821⟩,⟨Z1657,(R Z5710 u36 36),Z1657,Z1657⟩,⟨(R Z2696 u120 120),Z6976,(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3568,Z7656,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3875,Z7852,(R u74 (R u65 Z63 65) 74)⟩,⟨Z1108,(R Z4766 u8 8),Z1108,Z1108⟩,⟨Z2170,(R Z6238 u82 82),Z2170,Z2170⟩,⟨(R u121 Z2945 121),(R (R Z7114 u7 7) u71 71),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4136,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1363 27),Z5039,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2401,Z6730,Z2401,Z2401⟩,⟨Z3181,Z7337,Z3181,Z3181⟩⟩,⟨⟨(R u74 Z708 74),Z4346,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1516,Z5315,Z1516,Z1516⟩,⟨Z2562,(R (R Z6889 u7 7) u71 71),Z2562,Z2562⟩,⟨Z3309,Z7483,Z3309,Z3309⟩⟩,⟨⟨Z894,(R Z4580 u36 36),Z894,Z894⟩,⟨Z1799,Z5793,Z1799,Z1799⟩,⟨Z2758,(R Z6999 u98 98),Z2758,Z2758⟩,⟨Z3632,(R (R Z7693 u94 94) u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z172,(R Z3988 u8 8),Z172,Z172⟩,⟨(R u21 Z1152 21),(R Z4801 u8 8),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2233 44),(R Z6394 u82 82),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2977 121),(R (R (R Z7132 u7 7) u71 71) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4182,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),Z5087,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2433,(R Z6771 u104 104),Z2433,Z2433⟩,⟨Z3211,(R Z7374 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z771 u71 71),Z4420,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1572 27),Z5400,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2626,(R Z6924 u104 104),Z2626,Z2626⟩,⟨Z3373,(R (R Z7522 u82 82) u98 98),Z3373,Z3373⟩⟩,⟨⟨(R u91 Z973 91),Z4626,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1885 37),Z6010,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2813 56),Z7028,(R u56 Z2813 56),(R u56 Z2813 56)⟩,⟨Z3689,(R (R Z7743 u98 98) u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z193,(R Z4022 u8 8),Z193,Z193⟩,⟨Z1212,(R (R Z4861 u8 8) u36 36),Z1212,Z1212⟩,⟨(R u101 Z2311 101),(R Z6536 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3074,(R (R (R Z7150 u7 7) u71 71) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R Z616 u108 108),Z4244,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1423 91),Z5113,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2449,Z6823,Z2449,Z2449⟩,⟨Z3259,(R Z7409 u82 82),Z3259,Z3259⟩⟩,⟨⟨(R Z801 u8 8),Z4480,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1628,Z5493,Z1628,Z1628⟩,⟨(R u56 Z2658 56),Z6945,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3489,(R Z7556 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z1015,Z4674,Z1015,Z1015⟩,⟨(R u101 Z1904 101),Z6100,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 Z2866 56),(R (R Z7064 u7 7) u71 71),(R u56 Z2866 56),(R u56 Z2866 56)⟩,⟨Z3753,(R Z7766 u98 98),Z3753,Z3753⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33439 ok33439)
