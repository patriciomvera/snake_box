import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s10788 : Store4 := (node (node (node (node (node (lf 57349) (lf 16510541974) (lf 140754065293392) (lf 57349)) (node (lf 954848893111255172) (lf 9150666052579048063176) (lf 882793494203629600) (lf 954848893111255172)) (node (lf 6912548903) (lf 115457138711704186634616894) (lf 120953661784144) (lf 6912548903)) (node (lf 1515671) (lf 3359079) (lf 1515671) (lf 1515671))) (node (node (lf 1155205) (lf 14832795804) (lf 8560009903114404757516) (lf 1155205)) (node (lf 10404369013426366930962) (lf 138554371768492) (lf 12617039932) (lf 10404369013426366930962)) (node (lf 1044936280432255112) (lf 3383707) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 139101174472861) (lf 3375485) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 7379454313395251101828) (lf 8657805393) (lf 1152998479011381260) (lf 7379454313395251101828)) (node (lf 121506840682651) (lf 16712114405) (lf 15570108496) (lf 121506840682651)) (node (lf 130304812916909) (lf 3375401) (lf 130304812916909) (lf 130304812916909)) (node (lf 7121298999747529801888) (lf 963880281889751068) (lf 7121298999747529801888) (lf 7121298999747529801888))) (node (node (lf 11879456909) (lf 1099005867797004484) (lf 990876586725834778) (lf 11879456909)) (node (lf 52229017165851) (lf 8389615707) (lf 96763332050992) (lf 52229017165851)) (node (lf 132503030849709) (lf 3211591) (lf 132503030849709) (lf 132503030849709)) (node (lf 15570903176) (lf 135799082041356) (lf 15570903176) (lf 15570903176)))) (node (node (node (lf 286739) (lf 991319) (lf 87970057289736) (lf 286739)) (node (lf 954862087519273092) (lf 7449976939) (lf 990879885126402080) (lf 954862087519273092)) (node (lf 1384489) (lf 2105473) (lf 7382745168) (lf 1384489)) (node (lf 3825541145) (lf 3244397) (lf 3825541145) (lf 3825541145))) (node (node (lf 4764803079) (lf 778333) (lf 9395896332) (lf 4764803079)) (node (lf 18143888236557) (lf 141303419314353) (lf 129754989428796) (lf 18143888236557)) (node (lf 1417261) (lf 3178765) (lf 1417261) (lf 1417261)) (node (lf 12819325087) (lf 131952939237420) (lf 12819325087) (lf 12819325087))) (node (node (lf 147337511141389) (lf 1056801) (lf 7231844337501482516506) (lf 147337511141389)) (node (lf 121508719730843) (lf 16443547829) (lf 14764720220) (lf 121508719730843)) (node (lf 129754989985965) (lf 3326251) (lf 129754989985965) (lf 129754989985965)) (node (lf 1613893) (lf 8486457142587358347328) (lf 1613893) (lf 1613893))) (node (node (lf 88520417976457) (lf 108203214782563847118798886) (lf 107762877497376) (lf 88520417976457)) (node (lf 10671579287) (lf 17114816699) (lf 96764405989424) (lf 10671579287)) (node (lf 8855234388183685070992) (lf 3195211) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 2752593) (lf 16577200160) (lf 2752593) (lf 2752593)))) (node (node (node (lf 1204359) (lf 696345) (lf 9127575560) (lf 1204359)) (node (lf 1253401) (lf 1639370194860933164) (lf 990879885260718112) (lf 1253401)) (node (lf 97318121824393) (lf 8658034753) (lf 120953661800540) (lf 97318121824393)) (node (lf 16711622825) (lf 3244399) (lf 16711622825) (lf 16711622825))) (node (node (lf 1237127) (lf 1056863) (lf 9396142092) (lf 1237127)) (node (lf 51131384569883) (lf 2023669) (lf 13154107460) (lf 51131384569883)) (node (lf 4094009357) (lf 3293453) (lf 4094009357) (lf 4094009357)) (node (lf 70922862567473) (lf 16107765904) (lf 70922862567473) (lf 70922862567473))) (node (node (lf 94567664820356) (lf 1876069) (lf 10335420442) (lf 94567664820356)) (node (lf 103914654638221) (lf 2089207) (lf 15838576734) (lf 103914654638221)) (node (lf 4228259887) (lf 3350935) (lf 4228259887) (lf 4228259887)) (node (lf 125357748953220) (lf 1035945575461994582) (lf 125357748953220) (lf 125357748953220))) (node (node (lf 1237139) (lf 135255434215590) (lf 10738188320) (lf 1237139)) (node (lf 10625612834976808796184) (lf 139105067180253) (lf 107759522267204) (lf 10625612834976808796184)) (node (lf 483379) (lf 3342667) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 974928) (lf 1744981) (lf 1744981)))) (node (node (node (lf 4630618117) (lf 6376087635) (lf 74772159971336) (lf 4630618117)) (node (lf 12416393353) (lf 138554573168868) (lf 120958090969136) (lf 12416393353)) (node (lf 128105521225897) (lf 1157563659344281792) (lf 128105521225897) (lf 128105521225897)) (node (lf 1126004373065261234) (lf 3539315) (lf 1126004373065261234) (lf 1126004373065261234))) (node (node (lf 110511187435657) (lf 8657821729) (lf 76972122832908) (lf 110511187435657)) (node (lf 10478164998020239958042) (lf 1728691) (lf 15838576710) (lf 10478164998020239958042)) (node (lf 59927477755949) (lf 3293467) (lf 59927477755949) (lf 59927477755949)) (node (lf 106115557171377) (lf 7896161310237346398232) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 1433759) (lf 13134604257418583777378) (lf 882790195668746266) (lf 1433759)) (node (lf 14832345229) (lf 1153058410315284712) (lf 15838593132) (lf 14832345229)) (node (lf 1450033) (lf 3227973) (lf 1450033) (lf 1450033)) (node (lf 1468229558381068294) (lf 1117024664419237990) (lf 1468229558381068294) (lf 1468229558381068294))) (node (node (lf 10537345171) (lf 132506789388457) (lf 140748226822176) (lf 10537345171)) (node (lf 864779649745649808) (lf 141304224522429) (lf 120952588042310) (lf 864779649745649808)) (node (lf 1466531) (lf 3293521) (lf 1466531) (lf 1466531)) (node (lf 16443482325) (lf 2023518) (lf 16443482325) (lf 16443482325))))) (node (node (node (node (lf 286725) (lf 712789) (lf 120952588042291) (lf 286725)) (node (lf 954862087519273106) (lf 9150666052579048063144) (lf 87966299504672) (lf 954862087519273106)) (node (lf 15503532199) (lf 140754603163894) (lf 1153042459476590672) (lf 15503532199)) (node (lf 2023609) (lf 3178857) (lf 2023609) (lf 2023609))) (node (node (lf 13221601413) (lf 138553297895580) (lf 96766418878476) (lf 13221601413)) (node (lf 86871888846994) (lf 1648378493627318318) (lf 12617121852) (lf 86871888846994)) (node (lf 1342130966160048162) (lf 3211529) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 8523358271) (lf 3416479) (lf 8523358271) (lf 8523358271))) (node (node (lf 1155085) (lf 6241787937) (lf 990868890144440332) (lf 1155085)) (node (lf 10537361549) (lf 16712114389) (lf 15838576720) (lf 10537361549)) (node (lf 130304007577741) (lf 3408169) (lf 130304007577741) (lf 130304007577741)) (node (lf 9445602264933595545760) (lf 1080958479843557416) (lf 9445602264933595545760) (lf 9445602264933595545760))) (node (node (lf 10805715081) (lf 1099008066820260036) (lf 990876587799576602) (lf 10805715081)) (node (lf 10805829787) (lf 8389615675) (lf 990888681219424304) (lf 10805829787)) (node (lf 106114751783081) (lf 3227975) (lf 106114751783081) (lf 106114751783081)) (node (lf 745539) (lf 990876588403556378) (lf 745539) (lf 745539)))) (node (node (node (lf 548883) (lf 712729) (lf 7231844327605877866504) (lf 548883)) (node (lf 10671562903) (lf 893035) (lf 87967239110688) (lf 10671562903)) (node (lf 57727649128457) (lf 70927023841345) (lf 140746079060048) (lf 57727649128457)) (node (lf 12953526453) (lf 3309933) (lf 12953526453) (lf 12953526453))) (node (node (lf 1122439) (lf 6376104017) (lf 120955675049996) (lf 1122439)) (node (lf 33537319477275) (lf 132506990739632) (lf 13153910852) (lf 33537319477275)) (node (lf 4094042157) (lf 3195149) (lf 4094042157) (lf 4094042157)) (node (lf 17114325179) (lf 954868683783176256) (lf 17114325179) (lf 17114325179))) (node (node (lf 1206988891270258692) (lf 6913040483) (lf 720660608143589402) (lf 1206988891270258692)) (node (lf 10805813389) (lf 1040503) (lf 129757136912476) (lf 10805813389)) (node (lf 129754184654988) (lf 3211569) (lf 129754184654988) (lf 129754184654988)) (node (lf 1459212463387459588) (lf 8486466149786613104704) (lf 1459212463387459588) (lf 1459212463387459588))) (node (node (lf 97316510998665) (lf 135255501365474) (lf 10737991712) (lf 97316510998665)) (node (lf 12819095707) (lf 2072701) (lf 103360401817660) (lf 12819095707)) (node (lf 8855301943827497320592) (lf 3244363) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6107603027) (lf 13154803780) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 89070240841860) (lf 991257) (lf 129751499767816) (lf 89070240841860)) (node (lf 2214797321) (lf 1639378441399517228) (lf 103365904662576) (lf 2214797321)) (node (lf 128104984289447) (lf 141304224751809) (lf 1153042459476607068) (lf 128104984289447)) (node (lf 1531963) (lf 3285391) (lf 1531963) (lf 1531963))) (node (node (lf 1122313) (lf 778273) (lf 792710506539778060) (lf 1122313)) (node (lf 33537319477261) (lf 2007251) (lf 13154238532) (lf 33537319477261)) (node (lf 7315365933) (lf 3326221) (lf 7315365933) (lf 7315365933)) (node (lf 70922862469153) (lf 1035945571703898198) (lf 70922862469153) (lf 70922862469153))) (node (node (lf 94568470151309) (lf 59930162520133) (lf 10335535130) (lf 94568470151309)) (node (lf 121506840682637) (lf 2023655) (lf 901214) (lf 121506840682637)) (node (lf 7449485359) (lf 3522881) (lf 7449485359) (lf 7449485359)) (node (lf 125358554259588) (lf 9150548947436481200212) (lf 125358554259588) (lf 125358554259588))) (node (node (lf 1269907) (lf 1908841) (lf 127554087092256) (lf 1269907)) (node (lf 88521357631641) (lf 141304224719085) (lf 120952453726278) (lf 88521357631641)) (node (lf 417827) (lf 3178833) (lf 417827) (lf 417827)) (node (lf 6241820741) (lf 2023504) (lf 6241820741) (lf 6241820741)))) (node (node (node (lf 9463472261) (lf 6376087579) (lf 990866691121184776) (lf 9463472261)) (node (lf 50031738724379) (lf 1135039063399366828) (lf 11811930160) (lf 50031738724379)) (node (lf 128104984289417) (lf 3252619) (lf 128104984289417) (lf 128104984289417)) (node (lf 1548349) (lf 3252619) (lf 1548349) (lf 1548349))) (node (node (lf 110512261243017) (lf 761937) (lf 1044912086343876620) (lf 110512261243017)) (node (lf 10805813403) (lf 9224480056518695862450) (lf 901190) (lf 10805813403)) (node (lf 59926672416781) (lf 3326235) (lf 59926672416781) (lf 59926672416781)) (node (lf 106115557105825) (lf 9150539907251877609496) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 95668115996806) (lf 130307497681093) (lf 990876586591436826) (lf 95668115996806)) (node (lf 14832607389) (lf 1153058410315284664) (lf 140753327095916) (lf 14832607389)) (node (lf 1369121227842879528) (lf 3293509) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 128106595131529) (lf 1144050660901109880) (lf 128106595131529) (lf 128106595131529))) (node (node (lf 14295441555) (lf 136904835899593) (lf 7231916398394055458848) (lf 14295441555)) (node (lf 864779649611399312) (lf 139104664527069) (lf 129749620604998) (lf 864779649611399312)) (node (lf 1466515) (lf 3342673) (lf 1466515) (lf 1466515)) (node (lf 1098999269653364932) (lf 15839158380) (lf 1098999269653364932) (lf 1098999269653364932))))) (node (node (node (node (lf 548869) (lf 8120885333) (lf 120954265780316) (lf 548869)) (node (lf 954862087250788484) (lf 9150666052579047833768) (lf 990879885126320160) (lf 954862087250788484)) (node (lf 11745419427) (lf 140754603131070) (lf 127550328914000) (lf 11745419427)) (node (lf 9076653869361316282518) (lf 3309929) (lf 9076653869361316282518) (lf 9076653869361316282518))) (node (node (lf 1613957) (lf 16913244316) (lf 107761535320076) (lf 1613957)) (node (lf 102265051635858) (lf 1648386740300103726) (lf 120958896275516) (lf 102265051635858)) (node (lf 1342130966965370924) (lf 3227913) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 12953575599) (lf 3359103) (lf 12953575599) (lf 12953575599))) (node (node (lf 147336437276676) (lf 1056849) (lf 76973196689420) (lf 147336437276676)) (node (lf 14832345243) (lf 16980549861) (lf 901200) (lf 14832345243)) (node (lf 130304812884109) (lf 3195179) (lf 130304812884109) (lf 130304812884109)) (node (lf 565315) (lf 131954818514988) (lf 565315) (lf 565315))) (node (node (lf 11879456905) (lf 61029942616135) (lf 96767761055776) (lf 11879456905)) (node (lf 10805829783) (lf 17114833147) (lf 96763332132912) (lf 10805829783)) (node (lf 132503030849705) (lf 3342663) (lf 132503030849705) (lf 132503030849705)) (node (lf 876611) (lf 10737836064) (lf 876611) (lf 876611)))) (node (node (node (lf 548899) (lf 8120885273) (lf 8707583853505326350344) (lf 548899)) (node (lf 10671546503) (lf 909419) (lf 1062937480238071840) (lf 10671546503)) (node (lf 10920940896786848227366) (lf 8658083961) (lf 140746079191120) (lf 10920940896786848227366)) (node (lf 12953526425) (lf 3342701) (lf 12953526425) (lf 12953526425))) (node (node (lf 10134560903) (lf 6376103969) (lf 9396011020) (lf 10134560903)) (node (lf 33537051025421) (lf 140753663492272) (lf 13153992772) (lf 33537051025421)) (node (lf 3288702989) (lf 3244301) (lf 3288702989) (lf 3288702989)) (node (lf 17114325167) (lf 963875883037933632) (lf 17114325167) (lf 17114325167))) (node (node (lf 774704907479523460) (lf 15504023779) (lf 96767358402586) (lf 774704907479523460)) (node (lf 12684894365) (lf 974951) (lf 14764851292) (lf 12684894365)) (node (lf 129754989961356) (lf 3309873) (lf 129754989961356) (lf 129754989961356)) (node (lf 1459221259480481796) (lf 1117024661869101120) (lf 1459221259480481796) (lf 1459221259480481796))) (node (node (lf 97317584773261) (lf 1108013067185963174) (lf 10738073632) (lf 97317584773261)) (node (lf 855771900802187414) (lf 114852675792889672658288700) (lf 107758448410692) (lf 855771900802187414)) (node (lf 8855301943827497287824) (lf 3260747) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430150867) (lf 655411) (lf 14430150867) (lf 14430150867)))) (node (node (node (lf 872488965) (lf 6376104027) (lf 9127706632) (lf 872488965)) (node (lf 10268893321) (lf 132507057823917) (lf 11811733552) (lf 10268893321)) (node (lf 128104447402121) (lf 141304224686273) (lf 128104447402121) (lf 128104447402121)) (node (lf 4094124059) (lf 3309935) (lf 4094124059) (lf 4094124059))) (node (node (lf 1188963496369373188) (lf 8657821777) (lf 76971183226892) (lf 1188963496369373188)) (node (lf 51129505521677) (lf 2023651) (lf 655430) (lf 51129505521677)) (node (lf 7315234829) (lf 3162395) (lf 7315234829) (lf 7315234829)) (node (lf 96718788228421268288241696) (lf 136355549151352) (lf 96718788228421268288241696) (lf 96718788228421268288241696))) (node (node (lf 94568470126724) (lf 59930430971973) (lf 792718203121172506) (lf 94568470126724)) (node (lf 121508719763613) (lf 2023639) (lf 17180917854) (lf 121508719763613)) (node (lf 11879702695) (lf 3178821) (lf 11879702695) (lf 11879702695)) (node (lf 1468229559387742274) (lf 1080990368634028116) (lf 1468229559387742274) (lf 1468229559387742274))) (node (node (lf 1728659) (lf 57731273498665) (lf 129753110380576) (lf 1728659)) (node (lf 106113677910169) (lf 141304224653533) (lf 6308888646) (lf 106113677910169)) (node (lf 1482931) (lf 3211601) (lf 1482931) (lf 1482931)) (node (lf 14832804051) (lf 16577691740) (lf 14832804051) (lf 14832804051)))) (node (node (node (lf 1122437) (lf 68725718605853) (lf 87970325725196) (lf 1122437)) (node (lf 10404368998033204142098) (lf 131957302001836) (lf 129754184122416) (lf 10404368998033204142098)) (node (lf 128105521160329) (lf 3318163) (lf 128105521160329) (lf 128105521160329)) (node (lf 68723839311931) (lf 3187075) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 6198790635083801870468) (lf 1056861) (lf 1062926485121794060) (lf 6198790635083801870468)) (node (lf 88521223397517) (lf 7852564565) (lf 14764703824) (lf 88521223397517)) (node (lf 59927477723149) (lf 3375389) (lf 59927477723149) (lf 59927477723149)) (node (lf 141300197728417) (lf 9150548914451132366872) (lf 141300197728417) (lf 141300197728417))) (node (node (lf 9731940489) (lf 130307766132933) (lf 84668704145434) (lf 9731940489)) (node (lf 121508719730829) (lf 1121531563521933496) (lf 8117450194722365145136) (lf 121508719730829)) (node (lf 1369129474381430828) (lf 3342661) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15570903236) (lf 1112477078286237708) (lf 15570903236) (lf 15570903236))) (node (node (lf 10537345157) (lf 128108474212521) (lf 8117360113933724549152) (lf 10537345157)) (node (lf 15235080355) (lf 139104664527037) (lf 120952588042320) (lf 15235080355)) (node (lf 1098981675520925874) (lf 3318163) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 6376054855) (lf 16577822828) (lf 6376054855) (lf 6376054855))))) (node (node (node (node (lf 286727) (lf 5839167513) (lf 76974940848136) (lf 286727)) (node (lf 954862087519223940) (lf 9150666052578913616040) (lf 87967239028768) (lf 954862087519223940)) (node (lf 15503581351) (lf 140204511772862) (lf 129749620605008) (lf 15503581351)) (node (lf 4362543145) (lf 3195245) (lf 4362543145) (lf 4362543145))) (node (node (lf 1105927) (lf 138553297895580) (lf 9395814412) (lf 1105927)) (node (lf 1286173) (lf 132507057856689) (lf 12617236540) (lf 1286173)) (node (lf 1342130966965354530) (lf 3326217) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 12953575583) (lf 3383707) (lf 12953575583) (lf 12953575583))) (node (node (lf 147337511018500) (lf 663585) (lf 1152998479011495948) (lf 147337511018500)) (node (lf 121506572230797) (lf 16980549813) (lf 17180917840) (lf 121506572230797)) (node (lf 103365905588364) (lf 3309867) (lf 103365905588364) (lf 103365905588364)) (node (lf 581699) (lf 1080981569856520236) (lf 581699) (lf 581699))) (node (node (lf 11879587985) (lf 61029808136231) (lf 103364830920736) (lf 11879587985)) (node (lf 12819112095) (lf 16980598971) (lf 990888681353740336) (lf 12819112095)) (node (lf 7084346957107568115856) (lf 3162443) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 181426532859970) (lf 10738393120) (lf 181426532859970) (lf 181426532859970)))) (node (node (node (lf 1204357) (lf 991317) (lf 9127460872) (lf 1204357)) (node (lf 7895918115861830975622) (lf 1941613) (lf 1153009474127659040) (lf 7895918115861830975622)) (node (lf 10920940896786378440712) (lf 8658083905) (lf 1062970465587019868) (lf 10920940896786378440712)) (node (lf 16711688377) (lf 3211631) (lf 16711688377) (lf 16711688377))) (node (node (lf 11208302727) (lf 778321) (lf 127552744914956) (lf 11208302727)) (node (lf 51129237069837) (lf 111830139851395718072385586) (lf 120959433146436) (lf 51129237069837)) (node (lf 7315267629) (lf 3260685) (lf 7315267629) (lf 7315267629)) (node (lf 35738221944865) (lf 1116998270368809024) (lf 35738221944865) (lf 35738221944865))) (node (node (lf 85771571798148) (lf 15369789603) (lf 10335338522) (lf 85771571798148)) (node (lf 14832378013) (lf 2040055) (lf 15570108510) (lf 14832378013)) (node (lf 1433647) (lf 3359035) (lf 1433647) (lf 1433647)) (node (lf 116561655931012) (lf 1144046259633373248) (lf 116561655931012) (lf 116561655931012))) (node (node (lf 792721505079361672) (lf 135255501365414) (lf 120957017227296) (lf 792721505079361672)) (node (lf 1318945) (lf 141304224768237) (lf 990899676470018116) (lf 1318945)) (node (lf 8855301943827363070096) (lf 3293515) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 117661972979858) (lf 1466448) (lf 117661972979858) (lf 117661972979858)))) (node (node (node (lf 4630585349) (lf 6241869851) (lf 882780300064096264) (lf 4630585349)) (node (lf 10805780617) (lf 139104127590573) (lf 11811815472) (lf 10805780617)) (node (lf 101716705222793) (lf 1157564759124410608) (lf 101716705222793) (lf 101716705222793)) (node (lf 94905178124558541550665754) (lf 3359091) (lf 94905178124558541550665754) (lf 94905178124558541550665754))) (node (node (lf 1188972292462395396) (lf 6376005665) (lf 76972122750988) (lf 1188972292462395396)) (node (lf 51131384569869) (lf 2023603) (lf 770118) (lf 51131384569869)) (node (lf 33538393350157) (lf 3277083) (lf 33538393350157) (lf 33538393350157)) (node (lf 106115691323553) (lf 139654084034686) (lf 106115691323553) (lf 106115691323553))) (node (node (lf 1302673) (lf 64328745918533) (lf 846761398649716762) (lf 1302673)) (node (lf 12684861581) (lf 141303956185273) (lf 15570157672) (lf 12684861581)) (node (lf 12819243183) (lf 3195205) (lf 12819243183) (lf 12819243183)) (node (lf 1468220762288046086) (lf 1080990368768245846) (lf 1468220762288046086) (lf 1468220762288046086))) (node (node (lf 10403111059) (lf 1621353597059760168) (lf 10738319392) (lf 10403111059)) (node (lf 7084274890716363292816) (lf 141304224653501) (lf 140746078945350) (lf 7084274890716363292816)) (node (lf 1532083) (lf 3244369) (lf 1532083) (lf 1532083)) (node (lf 14832804037) (lf 1466462) (lf 14832804037) (lf 14832804037)))) (node (node (node (lf 13221568645) (lf 16913244372) (lf 7231844329804901122060) (lf 13221568645)) (node (lf 10404369013426501156891) (lf 138554573168812) (lf 140749300564016) (lf 10404369013426501156891)) (node (lf 1044931881915957384) (lf 3547567) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 139101174472885) (lf 3219847) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 7379382255801213173892) (lf 761889) (lf 76973196574732) (lf 7379382255801213173892)) (node (lf 103914654638235) (lf 16980582645) (lf 770128) (lf 103914654638235)) (node (lf 103915728511117) (lf 3277089) (lf 103915728511117) (lf 103915728511117)) (node (lf 141300197630113) (lf 1080990364607496216) (lf 141300197630113) (lf 141300197630113))) (node (node (lf 10805715085) (lf 134706081079493) (lf 84668704227354) (lf 10805715085)) (node (lf 1302559) (lf 8523849851) (lf 882802290296651824) (lf 1302559)) (node (lf 97318524526761) (lf 3162439) (lf 97318524526761) (lf 97318524526761)) (node (lf 13490487432) (lf 135799081926668) (lf 13490487432) (lf 13490487432))) (node (node (lf 14295441541) (lf 132506789159081) (lf 7231970441589584003104) (lf 14295441541)) (node (lf 124256760676515) (lf 139104127525053) (lf 1044956066809086032) (lf 124256760676515)) (node (lf 1515687) (lf 3391845) (lf 1515687) (lf 1515687)) (node (lf 16510542034) (lf 107764152909892) (lf 16510542034) (lf 16510542034))))))
set_option maxRecDepth 524288 in
private def p10788 : Prog := (q (q (ReplayFast.packedGroup 6 0xc841d082ec85870b0c16a432b83d20cac1ba433780520e6a189c02906520d7c1cd430b83da07fa16fc215060903d607a818c8317062c163c2c702f90afe189818f057d065e1718196835b06b413541d986160b7c0ec4315874a0d0213fc2ff053d061e0ad818702b900fe01f827f00790c1e0f4838f06e909361ba81e8824b0a340924037805200dc0f440fb862a03ea0f2c30f054905e61268178806f0dec01b41e3819a03ea050c1e300160794050819506720d1c09340a1832a02c4050427580e2025404241e7802e0dd41b9837706ae0d7c1928275039900261458133032a079c1838337068e0284004855680a7051402945618166012a2afc017039512a60ed81d083af00a40eb449d8276011a0dbc0a7036d0cd619a804487a7008c0e9418d831a070a03fc01f03a501ee03f807b002500d600b8034877b035417c8222867b127409b84a8841f0cf40f4420b80320ef2104c20f0412082c10883d28abb0a24182455b82760a4a046c23708e5022e046808b007d01ae00d806a8ab3030405145578516049a0ccc0290331155619e81ca8a37006402241058026148c0828184824b054c0924287838a0a1a0dac30b034606d2109c32d0a7e0d6410981cc86d7071c28d436380520d0e18e825986c607a2109c02906460d8401a803703ae0624109410d821a09641b583428aa7008406c80548a63018413740d3802a02d4022406d81a601b20c9c3450a7e0a2c09a80470006064c052409b868a14fc145813506ce0124023809b0a61154616782828a9f0bd4112451b863a0a241b4437b864e0dea13ac27503ad0d8e1b18376877700541d3427584ea146a18fc017063d015e02b83ba85930b240be436986c60da22a6c28b06cd0e8e0ed83a282470a2c0914177814a05dc0514541818e013a035c06b0287050c028411d830a026429d4115822a04721c0c21b06090a4609a8333008d03ae09a8290813b038410d809c81d303ac07441a980e606a41dd421382020e04109453d8a820c6a28ec09503090bee144829083f30bec0fc82268353089c0528177835205da044c08905750f46010805480db01b40a18052874709740e841d583fa07521cfc1fd04ca0f420eac26503a90e76023830303990e6e0fe819887230974180408980ea07ba041c089001e020a1c7c53f05d304b402342d1825a1492003c2a3071e0e441a2836305b6001c0eb40f380c600ac07980e701ca044401e41ab83560ba41684399854e07721cac19903960d7c1aa437f80be09ba1adc06906b50df602f835a86df000c0e5436d86da048a017c02f00790db61a4834e86a3006418fc1f303950abe18f82ae863b09940eb41938326049a180c02503ee074a166c01903950b2e09d85248223044408b818484d3071418e4213859a09a2104c2130411072e0e281ca839b07140e641d985960c020eac1c703a9075e0e381d88333071c0eb40bb817614f20bbc17703310d261a8834886770d4419d4367873e0d9a1b5c3a306fd0d8e1cd8362860b0e7418242af87320aba0f3c36d03cd0da61b581e686cf0da40f3430786de079a182c36703cd074600f81d084db0b4c13642dd859e1472081c2d302050b46168830685b30b3c16e42d5859e0b62135c2d1060905e6169826a81ff05e407f41ff85aa07fa100c2d5040106de0f882208063019c04b853b022e044428f803101ed058e1be83948063147c03381b702c60614018805a86570e7c195854a805f00b4017454b826a011a2a4c0690a9100be017818487030e04086438987120a422a4c0d30a8f006c02745438032150a2a2c0150a850c9e1a883268a870dc4022431b8052024a074c0e903090a1e00c831a823b04740c24285868e0ce2138c287050a09341384541864614fe1cf832a8a7300a429c453d81c60eea29dc02b003a00f229cc0150127024c01a4537835e057229ac149024114ce0508009024d14c600181268a5f076c290439783e60e5a296c05d04dd0b9e097829283330b9c0cc452b817a013a294c18d03810e4e04b803e86670d44199433f87260cfa1a5c34b02b9149e02f80d3009d149600a8046863b0c740e6433787260cda291c17b02f2004a248c23b048e1242289c23b0885140e1758292869b0df41a6423d847a140c117823b0a25140e11e85030452142a11ec231048a08f427e4521804a07dc0e7451f81ca039c0c24269820209a21c5c37d07150e9e023837186660d441bd81e8869f0dc40f3433d86ae0dd205cc34f074e0cf405c432587360c921c3c39f070d0afe16782be832f05c40cb43a5874e0e921abc39f06ad0cd619a8328872f071400c839700890ef60e28047072f072c181c33306a20d7214ac29502990b9616882e506050d4e233813108390c7e18f835286430c841cb82ae84db0934136417d82ea05f21c0c381074e0d020c8c2cf03220b0c16e43bb80e6028a1dcc0d3070b008c027435b81960084027431d86b609dc18e838487130e241acc39b06b109be01080d9009d048601180508207040c137411f823e05fc090420f84120eec10183bc8413082410783b88a3b0b0416c431b808e0cb418d835903990d1e18e8346868b0e7c1a2451b805200da16dc28d02a6048a15fc2bf05b5146608d804086bf0e741af4335873a0cd228bc38b06fa0cc203ec07900fa004a28ac2d302060612134c24b04d1) (q (ReplayFast.packedGroup 6 0xac02d839302c2040c00e808b0402130426284b5073e12fa0b0c393029b07240554081826a130a03ac1f500ea0202089c1cd04a20a82083c13109450256056804a81130504089408783f2089c1788088805f0074107829b05fa05c415f81a10506041c04381fb057200ba043c01d012a021c0bd8184824f050414e4119854e0e82089c2ff0541037e06d8220815701941d24047816a012a008c01103da103a008c1ed002204d400c8047065a0c9418d84b480ef07b425f82330021010e1af8328802307b423681270022019c0d440118086004409a818a808709cc008813502b2006420a804701be12ea008c12700ce01dc09a81b3051e010c0e4816102e606fc0b5816d022604640a681df0416016c0088347071e02ac207420b851e072410882b70416147a108c0e701ca147c28a82b1056a0b3c13182808417082c1fb4173836608420b0c2a9042101de093817302be05840ab8155026a06cc10881ed07de0fcc207821300ee0612109c3f303920b5c0ef827084230e3c2634173826a06cc0e481f30552077c1e24077871e05cc05584bd00ee0dba105c22f07dd07ce26a822f098d06ce0d9812783da04d4093418b8032062c24c41e783ce07a20f6c019065506ce03381a9026a067c1c7840f017602aa0d4c11b0a31067e12284c48157067c0e280ab055e0cdc2288361043606d20cfc4bf055e12da055c4b7096a113c10d80aa8317095426b40ab815607a20c3c251073905ce1448019038a07cc0e5835505be12fa0a7c55503d1037e00c821281bb006410f822503e2029c181406f818a06a200dc06f00360336117849a817b02ec226406f892e006e00d8173098500ce047802783fe0acc0f68095034603340be401b804e006c0b98019093a0ca40e284bf01760372013c1730986006c00c8173006612741968359064a0cc41c5813b030e010c037840f098a0c6c105831f051207c425e855b004e0bac25180db0445009e24e832f067e0cb41928331069a02cc29b80bd029e037c02d80270831061e0b9846c806705cc00d8033030e130a078c0db012900ce0b984c3003605cc23682550066131205ec1af042203c2019c3f107da00cc0a980bd0969061e09d828682e7006c00c815b003605cc11d838f067a132c0f4837506ae0b340f883bd048a136a0b9c01b003215a40adc371093904be0678222817b04ec00c849d06620e2c17d825304ae0a242ad81c506521574170834d036602f429b82df0431049e087828681bb131406e8450813b02a419a809c821f095426040bd803212741988163069a0e2c09d8289054a156c0c3815d0546056c0c58267062a043a04ec0a90139013606a82228037049c026801b017a1144051c0a3033d049e05e8021003602f40268527024e12f410b8497038a131414481f30aba04bc0a9836c824f013426140dd85120e0205ec429009b006c1b3841b0042149c23e80210476049c05e8527024e005c02f80ef038a032c0268129099a0a240f4817306ea0de41b9825704a60e1c1a28357069a058c2af8403080a0372093c021045e149c11d850e817b005c0f4837506ae0734129855f057a0dcc1bc8163069a03bc0e2819f0a4e08ac1a28387017a0a241c083e3024d02f61f284628147003c07180bd0145126614581728837006c1b380210476149c24c822f0835140e11784e6893308ec1178549099111f611d8498870700ac0ee827484ef0e0c13b436b80020daa1f3c23b08550f9610d854c86df038c2ac4367845e10b200dc01b05cf0b9c236407180e2004a173c233097d08fe11f84bc836b0a241b34125869a049200dc01b036a159a171c23b08f906d60da8569048e07141f383e5002e11dc0f4837506ae0734129855f06f2058c1b98387068a0d3412b80dc855f07a40ccc37506ae157c1bb832506e60d7c0cc4127825e049c06e41998332081c01a429381b208820cec553033a04a428141eb85160b9a0dac2470811067606c8226824b054c095815c81bb0a240978153024a0c14149815d030e0a94171819d03d60abc0da401b80360372004c21b0011037606e842886db0db41aa836e81bb159406e805d0a8f09bc028c23b08dd006e00d805d00a105d612a847281bb017406e852a810b05ec0ba808480a301441a0814881bb006c2a3805101ba05222b5c0d70099025600e809500e2020229bc1390a6d023e04a8071011d15a612384748acf091c2324565848e10722b1c217016200222b0c2170aa114ae11b8490850b0a3429540ab8aba0dca04fc12b015606540928285013d154605580088a57054c151430380960c0c0e5451d80ce055c073805a8a33025c29d43a5805600740ee80408743050413f41e78052079a1cdc07302ed0e5e10a828d06090386014831c813f086c070809e872700ac032801d0a310e3e00c83a687130bfc112437b83e6082a169c02b04eb018c19c420f85a61542017c51d005d028604a853a8127005c049400d801a02820ecc0150ac103d60d380f48347007413a419f80be14aa0c5c1a303b105ce1c481cc82e3067c0c5412782e205cc1468126836706cc0ae40c985fe03220dbc20f0399015616681b70a35008e0118054806b00a401a40c98192089a1a3c0bf01450d0606b8546867300741c9432181ce0452134c26504d10bb600f81db0a31009e013809285ab02d41cb42198432) (ReplayFast.packedGroup 6 0xf2410183ca811b035c046408f8216026a008c0ef002100b6016808e81430874144855a8137130411784ce8133017c1dc409387a6008c14b8226811b05141e840458032071410b830506520112042c0cb00d20e12013c02704010116057804481030cec1a4853280f709640eb40058a7e152c002809a80e3000c16d404d85fe0132029c0d100a50196000801a80b30bdc0a3404b821600da021c13f0aa5009601281f7010900ce28b82fa805f091c0328429005e005411f803305220e32019c30104a20a24075402f80ee12b2010c021005e00440308546805f00040088409002200bc010836308e500be010801100a200cc008802f023211d2017c02100220d4c0174033804200440178135083900be1dd841c804311b4008c24700ca010c0108061028600bc0088247094600cc13781c70986012c25e401180860184137801100b2090c2574059802212b2021c247002201c4256842900b201ec03c84c1008612f203dc07b00b30054251810700b101ee12e82a7024d01e606d82ff03ee089a038c4290986005429e854a802301c4008806100e700840174011848e004202ac0db07110046214801105aa12f2008c071085200440a082ff008e0d840708119098100460e4800100aa0044261405580aa10f2038c24700e201840108143039201542614071848e00a425184290166146c035c32d064a024a032c001081d010e070804301a5016629e81d880ab12b4236807708520184137823e809715842284031838e0854009c369066d00260398192800300041fc822f07e60006009802b000200c400483fe8067030c1c240318002134c0198031000208dc23b4033898a0006009802b00020fac004c01f0a4500060098065003a00c4000826f00d600bc00484ab070a048406181290066012c24384f909f611742758217001a1542025c23704561212019c48309ea08b42794009800201ac032826f006200cc1c28341014e030c004822f092100260e384a30012122c283845f0ac213f2004c4a3038e08cc2258009091900ce0188070800300c400084b700620004019823708d500ce0188001096900c600e802b00ca147428c80310222045c07980328003012c216804b08e201e4032802b00e20bb402584cf00aa07a41ba83730a7e0d7c18e8001008a02a405a80b308c2020422b4055897e012e038808d0466012c11781c709120754146821506d1012e0388079011a0994032802b05da07dc18081790096045c04082c90346080402a404b860200ac03280a10102016402d815502ae012a02cc06501da069c02c807b052a059a046c06500560bb41198472810307dc06f407980e2020403c84710a5612fa040c079046608bc114848880f307dc06f806e80e3004c23484ad046e12c202ac1fd0765013e1d38001068500be09f856a8027004c1ad802f00ca09bc262847704861332017c055002600bc027806504de053408481c5021e130425e84b5097e09941cb827680ab004c017804f0392019413780ab0212015403c824308d611c4038821506d501e604684ce80ab11bc11b84c8809f0194009826f009e0fcc1f4824307e9013e032811b0a760264050801304de0074015804f018601e402a805b01da01ec1548081011712fc25e822d08d90206295824508f100be032801304de00bc26584750486130a02ac1570209004e02a80130852004c2b2407182ea11ac1348472805f00ac03881c900ca00bc19c4071810200ac00e852300d6004c0e4806502aa055c038808b009501c600e8523022e046c0af816500e1022e1ee83df046e0f82040c06b0026022c040842b085a08b420e408b8056019402d801d00d6004c0e480ab03ba022c2188201020607240ee8013085e109c1cf842c810300ac032805b02360a9c29d80a100f60e840b680ed01ea03142a7407d831e082203dc02b00ca055c02d81a702d9004e009805580ca14640e4816b02c100be0b58518802700bc009815702aa058403b81c900ca07741fe83fb0236012e050811c808f00641ab8112807b091c11f402f810205840e4802f03ba0a9c1d0852b047d00be01781290102004c0ab8161039200ac0328107003a077408d82a7007a05bc0c6807d0a5500be017816103920772017c2a702360204009815700320724032804b028205bc12381b900aa00bc12881cd06ba0ccc02384bc80970a9c08d80810026055c0aa802b00ca012c00e80a10a76026403d816f031a01f617a829e8097006429584a30166012c196835906a212f203dc523030a0ad410780ff052e01f403d8226810305840e4816b010101c614e829f058a098415a824f00e20612040c01300ca028429d809902ae055400e802b0a460fa40c2405585fe0372009c0a5002601dc23a8077010207a42a18375016a14fc1ab8055099502960b081c902d6004c094806502c207241cc8168802707240b0816b00ee029400982470466141a052c07708ea004e032853b013200ac0e480ab0142080400e852300b6058400c82a702d205b40a081a7038603b4039801301d20d7419980a5009503a60e681cb04a207c414c820f03de0bcc17780e901fa0aea052c073014e0e6c0528299035609ec18b416b823607720b0c02b04ea01940b5816102ca0ec20b5c16b048e00ac032805b072605840818477003a022c100847308d60e7c238416b80ca))) (q (q (ReplayFast.packedGroup 6 0x260168009000500b601a802d008d00d6261802d805a01a401d8035019900ee24b803580a60d9c025402d805a0914001402d8006019411884ec804f025c0f1400386b6000a012c07b045e1152001c0250006009c0028436804f08bc0124003804a000c24a8005004b008c01680270602025c0fb8025019e097c01a808303060b3c200808b02f9009e011802d0746025c01380590a1213d4282826500c60b4c29d810300760f5a02cc023005a025c01383a300b2018c29d8103045213fc279826503fa0f5a02cc2290a0100b602c8023005a01c411780a080e301642168059016200b202cc023005a016424f807109be08ac04984dc80e311f42a780d5020a01c202cc02d01020064183802d80460e0c02c802b00c6007404b853b019e01d429181ff0a9e100407280f7005a032c08a40598706008c11e8063012e0b4c29d827d053a016414c407185ea0372011c02300bf01b41178496804700c4011801b0959011e00284b88047008c018c22f00d9008e26180990062047c02382e700e2008c1e1805f029101c60188099008e047c043807081330b9c04282e7009701b404380270095022e17c81088097052c04d83c68063028c045806d05ce103c04c84b5006212f2011c1290272012c01140a3811601b420784b508520c4c165409b83fa12d2013c2010302009a045c08b03b6018c1d8408b8a5e022a047c22900d9021e09d8428807700ec1df8207041a0f540c883d880e3052c1e140538276014a036c4bf000a12da029c06302960ea2028c153025a01c41a54045808a002412282490915011611c8009046a11b2004c231097e02ec118804500a2002425381b10136129c07a81e8801308c4022800906fa10ca004c23100120114036842c80a3014c2164045846201142538051026e0e3c0434051894e0144253845909be02b40008545082d01160048231008a03a4043c0d709e1011600483a1046203a426f4009846212fc02282310012028c0434009846212c40048051094d002611880450962023c11d800909cd023e05f80e300ce06ec07c4045846212fc1188045011e09041be844281370df4222408f894e014412084ee808b08c40298045010f09042214009803204b41748331069a058c043828d02a60022043c37b0a2101160cf8231051a12c422980450991016e031826b035a039c02d407780ee0c4418783da80ef0f3c18683cc80bb0ed418683b680a3006406d404f8616089a01ac01f012e033c03a81f7060207fc01a404b81a2128a023c40f011e125a002c047000a0174218826506c607a4203837902c600041428422808f012c0028363008d012e027822f0095013e066800383d204b41d3837500060d1416d8047845e134a01ac25b010d001602e8367008e00140ac8077009e006401a404f800a000402780210829013e04d8005008e000403b8413054e072403380c2801f003c0bb404b80021042023c04b0136011c117823b0991011e117852f08220eec09a839109a1001602e80510846029c028804f08fa011c2498543016602b405e800480a3014402e8366816308ac21540a78036013a050c4470127033c2a7405181de013e0668051009e020606b84b2809f014406b809b01021364076804e8103020420a81db0a4208ec266405180a2017404d84250142024c20340a1803e00ac0ed806303a201041d8409383d20dcc1af805d066e10b2040c01502b5001e132800680d301a402f853480f702c403d405d86fa01461238004809f026c25983a30829012e11784b0800b0014235400983ca0572002c09308ca0174004804f00ba012c002840903b611dc290812d03d201241ba846f070e028407e404f80ba0014025840908ca11d41d18009825a11dc027809a800b012c028805d000a01dc000840a800b014402e800903da11ec096819b038e07a41d3804906ea000c1a2838703d600142a681230aae08740a880b8801307b423f813d03d201241ba80a7001202d2028c04b01a60324234805d01020144023c2ff008d034e23a808100ba034c17f8469008f011c094838e81a7034c117848081af07a41ba80718a7e0d1403840d380320c1c17140078256054c14680068193000420640818102024e02580010811017602e841c81030174232841d08d20e3c0958466801b00342b1405d8a8e012c02e840880f70a3410b81950102035a025c04b006f11ac0108476806b06dc0a781e903ce01ec01b824b057a0ddc0808325021a062401a404b88ca03b420e805108d6012c085847708ea07a41448375070e07dc0ce404b88ca024c069846b00a2024c064804b060e0e4421040c9819207a41838199083d024e028846b021607dc06c8092821707a40cc846881a7005420e40c9802a005c20f405f80be034a02bc0c500ae09ba037c0c900dd04260de83188123024401a41058262124a06bc1c701ad03fe00c81cc81fb071c0da40f5824a0de2079c181058d03be096838e81db0054183404986e2012205cc0b9032d011e023824c81d70b7416181d281cb0394190404184f20102029c05f00a503a600c82ff04fe0a64094818681c3128c298823b0949036e09883a680e304b403882e881af0a341a7403380661492069c0d10709032e0d381a500b5030e0ef83b080b700ac02d40b5816602b422440af83ee0a4a055c2f5044500c61458030814b) (ReplayFast.packedGroup 5 0x14003809300750016006806c8003001401d800103c2007a002c009008200d4000800f000e0014036803b002a0cdc1b0853f06ae03fc128808900ea00c404a400d846600da003c06d006a00340038070801b0024020400784360004003800e800b004400980710a6201840048041004e001400640118032004a004c0bb001208c400840098012014c010802c801300cc004803d008e08a402d4009806600dc0198009018a153c119802f00d100ce03380e3037e00ec06080f8801301840218008804704ec0194017802e0e52001c0010005006600c803b04de018402f401986fa007401180410032009404f806c8047015c01d4019811a01d2005c00f0016006403a802303ee00ea011c02b00ca015401d401f8a4200aa00cc00f007a14b4000805f035e004c000805f00a20092005c01f004600ec0378039003e0004001801d00560094040851b065200641468041001601b201cc0130a5a00ea011c0650055007e01d801f01e2007c0c0807f0592068a00fc01f039e076c000803900460bd410f4039803e073c0ed80eb00020ab401f8201000601ec1048039019601dc02e8048807f00d410080df0002000c01f801d00ea00040d78233009500fe0008003003a007c0e781db00fe0004001807d046600fc04582c105b205fc13680a504ca0162045c2090072022a03ec52900fa070202ec23300b9022e1d583af040a0eb2017c05b005e0162011c2ab004500ee04780268023016c02c80110075021e09b81d8801702740058380810b14841c881e0810302a4020407b85ca087a018c031020d01d601884a280e700c422040718062130a034c0310a0d018e018843880bb00c4285405b8062122a02cc0310a11014e018850c809700c427240498062123a023c031091101060188450807f00c4282403b806213d201ac031096900b601884f6805700c42564027806212f2012c03109890076018846c802700c4214400f8062103a006c07301c100260638541001e0892003c1c70516004a002c1330019000e0168003000a0ab40de8063004d001600e801f0006018c015800503b601042544005803a00140318003055a025c06780fb006900160018009003a001401d8503010a02ec2498047026208ac274802509c1001600e8085000e00fc00284a0807f02ec01f83e6808f08ac289403f826e001402480b7015a116a003c4a3008e00fc21f843b000e10d201fc4a3026e00fa023c4f309fe001c280403f8176128c11484f50a1201ec22f403b89c608a4272403583ee04ba016c009000500760018383001300ac031801d012e00fa001c02d00120e8c00f8003061203ac031805b00b9)) (q (ReplayFast.packedGroup 3 0x26001801d0a72002a003c00b005201ac168800a8007000c007803b019e001c015806d066e07f41b28327001200340f8809101050036001800f0052005a004c007005601b40fe8003001e00a400481f1002d0026003802b000200ec026803b019e002410080f3009d002603a803b000e00ac00080cf0156000c0ef837f0176002403681fd008202b41e0400980c608c40394007800e00ec180825106fe000c00780050026008c01240078076000c04280708003000400d400580be0006003803b00020a9c00282f50012001c01d8391000100160038001054e001412e8298800b00140038001054e002602281f2800b) (ReplayFast.packedGroup 1 0xd401d8003002602bc01580010022000e01d8003003a0014003802b00160024191853f010e0b2c03a807900e1))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10788 : (runProg 5 (evenMask 217) (s10788,get4 s10788 0) p10788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6271 := (m.poolC false [12, 45] [58] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h36 h38 h44 h48 h56 h71 h74 h82 h85 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have u99 := (R u103 (R u101 (R u71 Z1997 71) 101) 103)
  have u111 := (R u103 (R u101 (R u71 Z1999 71) 101) 103)
  have u119 := (R u103 (R u101 (R u71 Z2000 71) 101) 103)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s10788 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z2221 u99 99) u108 108) u111 111),(R Z6628 u104 104),(R u1 Z3 1)⟩,⟨(R u74 Z507 74),Z2694,(R Z7448 u111 111),(R u74 Z507 74)⟩,⟨(R u27 Z945 27),Z3234,(R (R Z7806 u104 104) u119 119),(R u27 Z945 27)⟩,⟨(R u91 Z1381 91),Z3784,(R u91 Z1381 91),(R u91 Z1381 91)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z2377 u102 102) u109 109) u112 112),Z6942,(R u74 (R u65 Z66 65) 74)⟩,⟨(R Z643 u5 5),(R (R Z2804 u102 102) u117 117),(R (R (R Z7513 u18 18) u82 82) u99 99),(R Z643 u5 5)⟩,⟨(R Z1041 u82 82),Z3341,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1542,Z3873,Z1542,Z1542⟩⟩,⟨⟨Z190,(R u48 Z2449 48),(R Z7015 u104 104),Z190⟩,⟨Z701,(R u121 Z2974 121),(R (R (R Z7542 u18 18) u82 82) u104 104),Z701⟩,⟨Z1136,Z3508,Z1136,Z1136⟩,⟨Z1653,(R Z5149 u36 36),Z1653,Z1653⟩⟩,⟨⟨(R u71 Z382 71),(R Z2591 u82 82),(R Z7383 u111 111),(R u71 Z382 71)⟩,⟨Z728,(R u57 Z3111 57),(R (R Z7655 u99 99) u111 111),Z728⟩,⟨Z1231,Z3644,Z1231,Z1231⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),(R Z6084 u111 111),(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u48 (R u44 Z2229 44) 48),(R (R Z6779 u18 18) u82 82),(R u1 Z15 1)⟩,⟨(R u74 Z511 74),(R u37 Z2703 37),(R Z7462 u104 104),(R u74 Z511 74)⟩,⟨Z989,Z3264,(R (R (R Z7810 u104 104) u111 111) u119 119),Z989⟩,⟨(R u27 Z1402 27),Z3813,(R u27 Z1402 27),(R u27 Z1402 27)⟩⟩,⟨⟨(R u1 Z92 1),(R u48 (R u44 Z2436 44) 48),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u1 Z92 1)⟩,⟨Z673,Z2903,(R (R Z7519 u18 18) u82 82),Z673⟩,⟨Z1095,Z3372,Z1095,Z1095⟩,⟨(R u91 Z1591 91),(R (R Z4809 u8 8) u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R u48 (R u44 Z2454 44) 48),Z7297,(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z707,(R u121 Z2981 121),(R (R (R Z7552 u18 18) u82 82) u111 111),Z707⟩,⟨(R (R Z1143 u82 82) u85 85),Z3525,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z1712,Z5720,Z1712,Z1712⟩⟩,⟨⟨Z390,Z2616,(R (R Z7401 u18 18) u82 82),Z390⟩,⟨(R u71 Z761 71),(R u121 Z3144 121),(R (R Z7680 u111 111) u119 119),(R u71 Z761 71)⟩,⟨Z1250,Z3663,Z1250,Z1250⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R Z6296 u18 18) u82 82),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u48 (R u44 Z2236 44) 48),(R (R (R Z6801 u18 18) u82 82) u111 111),(R u65 Z25 65)⟩,⟨Z565,(R (R Z2776 u38 38) u56 56),(R Z7474 u111 111),Z565⟩,⟨Z1021,(R u48 Z3283 48),(R (R Z7835 u111 111) u119 119),Z1021⟩,⟨(R u91 Z1429 91),Z3821,(R u91 Z1429 91),(R u91 Z1429 91)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u48 (R u44 Z2441 44) 48),(R (R (R Z6957 u18 18) u82 82) u119 119),(R u71 (R u65 Z125 65) 71)⟩,⟨Z681,(R u121 Z2930 121),(R (R (R Z7526 u18 18) u82 82) u111 111),Z681⟩,⟨(R u21 Z1103 21),Z3378,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1621,(R (R (R Z4864 u8 8) u36 36) u56 56),Z1621,Z1621⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z2541,(R (R (R Z7312 u18 18) u82 82) u104 104),(R (R Z296 u69 69) u102 102)⟩,⟨Z711,(R u121 (R u91 Z3038 91) 121),(R (R (R Z7558 u18 18) u82 82) u111 111),Z711⟩,⟨(R u21 Z1150 21),Z3613,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R (R Z1761 u97 97) u102 102),(R Z5763 u36 36),(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R Z2646 u99 99) u119 119),(R (R (R Z7406 u18 18) u82 82) u111 111),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z798 u8 8),Z3192,(R (R Z7761 u111 111) u119 119),(R Z798 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3670,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R (R (R Z6371 u18 18) u82 82) u104 104),Z2117,Z2117⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u37 Z2287 37),(R (R Z6848 u99 99) u104 104),(R u1 Z42 1)⟩,⟨(R u74 Z605 74),(R (R Z2800 u102 102) u117 117),(R (R Z7506 u18 18) u82 82),(R u74 Z605 74)⟩,⟨Z1033,(R Z3316 u112 112),Z1033,Z1033⟩,⟨(R Z1495 u85 85),Z3841,(R Z1495 u85 85),(R Z1495 u85 85)⟩⟩,⟨⟨Z185,(R u48 Z2445 48),(R (R Z7011 u104 104) u111 111),Z185⟩,⟨(R Z694 u10 10),(R u121 Z2944 121),(R (R (R Z7536 u18 18) u82 82) u99 99),(R Z694 u10 10)⟩,⟨Z1110,Z3447,Z1110,Z1110⟩,⟨Z1643,Z5021,Z1643,Z1643⟩⟩,⟨⟨(R u103 (R u71 Z346 71) 103),(R Z2563 u18 18),(R Z7357 u111 111),(R u103 (R u71 Z346 71) 103)⟩,⟨(R u74 Z715 74),(R Z3099 u108 108),(R (R (R Z7564 u18 18) u82 82) u119 119),(R u74 Z715 74)⟩,⟨Z1201,Z3635,Z1201,Z1201⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5863 u56 56),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩⟩,⟨⟨(R u74 Z486 74),Z2686,(R (R Z7410 u18 18) u82 82),(R u74 Z486 74)⟩,⟨(R Z827 u112 112),Z3200,(R (R Z7782 u99 99) u111 111),(R Z827 u112 112)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3694,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u74 Z2162 74),(R (R (R Z6384 u18 18) u82 82) u111 111),(R u74 Z2162 74),(R u74 Z2162 74)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u48 (R u44 Z2224 44) 48),(R Z6653 u111 111),(R u1 Z6 1)⟩,⟨(R u74 Z508 74),Z2695,(R (R Z7453 u99 99) u104 104),(R u74 Z508 74)⟩,⟨(R u91 Z971 91),(R (R Z3258 u111 111) u119 119),(R Z7807 u104 104),(R u91 Z971 91)⟩,⟨(R u91 Z1382 91),Z3793,(R u91 Z1382 91),(R u91 Z1382 91)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z2378 u109 109) u112 112),(R (R Z6947 u18 18) u82 82),(R u65 Z68 65)⟩,⟨(R (R Z666 u69 69) u109 109),(R (R Z2829 u39 39) u56 56),(R (R (R Z7514 u18 18) u82 82) u104 104),(R (R Z666 u69 69) u109 109)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z3352,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u27 Z1560 27),Z3875,(R u27 Z1560 27),(R u27 Z1560 27)⟩⟩,⟨⟨Z247,(R u48 Z2450 48),(R Z7022 u111 111),Z247⟩,⟨(R u74 Z702 74),(R u121 Z2975 121),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u74 Z702 74)⟩,⟨Z1137,Z3509,Z1137,Z1137⟩,⟨Z1655,(R Z5323 u56 56),Z1655,Z1655⟩⟩,⟨⟨(R u71 Z384 71),(R Z2592 u82 82),(R Z7386 u119 119),(R u71 Z384 71)⟩,⟨(R u71 Z752 71),(R u57 Z3112 57),(R Z7661 u104 104),(R u71 Z752 71)⟩,⟨Z1232,Z3645,Z1232,Z1232⟩,⟨(R u37 Z1882 37),Z6271,(R u37 Z1882 37),(R u37 Z1882 37)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u48 (R u44 Z2230 44) 48),Z6783,(R u1 Z16 1)⟩,⟨(R u91 Z544 91),(R u37 (R u21 Z2710 21) 37),(R (R Z7463 u104 104) u111 111),(R u91 Z544 91)⟩,⟨Z1008,Z3268,(R (R Z7811 u104 104) u111 111),Z1008⟩,⟨(R u91 Z1421 91),Z3816,(R u91 Z1421 91),(R u91 Z1421 91)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u48 Z2437 48),(R (R Z6953 u18 18) u82 82),(R u71 (R u65 Z115 65) 71)⟩,⟨Z674,(R (R Z2908 u104 104) u119 119),(R (R (R Z7522 u18 18) u82 82) u99 99),Z674⟩,⟨(R u21 Z1097 21),Z3373,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u91 Z1592 91),(R Z4850 u8 8),(R u91 Z1592 91),(R u91 Z1592 91)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R u57 Z2490 57),(R Z7299 u104 104),(R (R Z272 u5 5) u38 38)⟩,⟨(R u74 Z708 74),(R u57 (R u27 Z3012 27) 57),(R (R Z7554 u18 18) u82 82),(R u74 Z708 74)⟩,⟨(R (R Z1144 u82 82) u85 85),Z3546,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5727,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩⟩,⟨⟨Z391,(R (R Z2641 u99 99) u119 119),(R (R (R Z7402 u18 18) u82 82) u99 99),Z391⟩,⟨(R u71 Z764 71),Z3158,(R (R Z7700 u99 99) u111 111),(R u71 Z764 71)⟩,⟨Z1251,Z3665,Z1251,Z1251⟩,⟨(R u57 Z2070 57),(R (R Z6362 u18 18) u82 82),(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u48 (R u44 Z2242 44) 48),(R (R Z6803 u18 18) u82 82),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u44 Z583 44),(R (R Z2777 u38 38) u56 56),(R (R Z7501 u18 18) u82 82),(R u44 Z583 44)⟩,⟨Z1022,Z3303,(R Z7836 u111 111),Z1022⟩,⟨Z1447,Z3823,Z1447,Z1447⟩⟩,⟨⟨Z141,(R u48 (R u44 Z2442 44) 48),(R Z6977 u111 111),Z141⟩,⟨Z685,(R u121 Z2933 121),(R (R (R Z7529 u18 18) u82 82) u119 119),Z685⟩,⟨(R u21 Z1104 21),Z3380,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1626,(R Z4878 u8 8),Z1626,Z1626⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z2547,(R (R (R Z7315 u18 18) u82 82) u111 111),(R (R Z297 u69 69) u102 102)⟩,⟨Z712,(R u121 (R u91 Z3040 91) 121),(R (R (R (R Z7559 u18 18) u82 82) u111 111) u119 119),Z712⟩,⟨(R u21 Z1152 21),Z3619,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R (R Z1763 u97 97) u102 102),Z5793,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z2647,(R (R Z7407 u18 18) u82 82),(R u74 (R u65 Z437 65) 74)⟩,⟨Z804,Z3195,(R (R Z7770 u99 99) u104 104),Z804⟩,⟨(R u57 (R u27 Z1269 27) 57),Z3689,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2128 44),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u37 Z2291 37),(R Z6869 u111 111),(R u65 Z62 65)⟩,⟨Z628,(R Z2801 u117 117),(R (R (R Z7507 u18 18) u82 82) u111 111),Z628⟩,⟨Z1034,Z3322,Z1034,Z1034⟩,⟨Z1500,Z3854,Z1500,Z1500⟩⟩,⟨⟨Z187,(R u48 (R u44 Z2446 44) 48),(R Z7012 u104 104),Z187⟩,⟨(R u74 Z698 74),(R u121 Z2945 121),(R (R (R (R Z7537 u18 18) u82 82) u99 99) u119 119),(R u74 Z698 74)⟩,⟨Z1111,Z3449,Z1111,Z1111⟩,⟨Z1646,Z5026,Z1646,Z1646⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z2573,(R Z7364 u99 99),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u74 Z716 74),(R Z3101 u108 108),(R (R Z7565 u18 18) u82 82),(R u74 Z716 74)⟩,⟨(R (R Z1224 u8 8) u56 56),Z3639,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z1860,(R Z5870 u56 56),Z1860,Z1860⟩⟩,⟨⟨(R u74 Z489 74),Z2687,Z7424,(R u74 Z489 74)⟩,⟨(R Z829 u112 112),Z3201,(R (R Z7788 u99 99) u111 111),(R Z829 u112 112)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3696,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2164 u108 108),(R (R Z6390 u18 18) u82 82),(R Z2164 u108 108),(R Z2164 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u44 Z2226 44),(R Z6655 u111 111),(R u1 Z7 1)⟩,⟨(R u74 Z509 74),Z2698,(R Z7455 u99 99),(R u74 Z509 74)⟩,⟨(R u91 Z973 91),(R (R Z3262 u111 111) u119 119),(R (R Z7808 u104 104) u111 111),(R u91 Z973 91)⟩,⟨(R u91 Z1393 91),Z3799,(R u91 Z1393 91),(R u91 Z1393 91)⟩⟩,⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z2379 u102 102) u109 109) u112 112),(R (R Z6949 u18 18) u82 82),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R Z669 u69 69) u109 109),(R (R Z2830 u39 39) u56 56),(R (R Z7516 u18 18) u82 82),(R (R Z669 u69 69) u109 109)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z3353,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u91 Z1584 91),Z3880,(R u91 Z1584 91),(R u91 Z1584 91)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R u48 (R u44 Z2452 44) 48),(R (R Z7029 u111 111) u119 119),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u74 Z704 74),(R u121 Z2977 121),(R (R (R (R Z7544 u18 18) u82 82) u104 104) u119 119),(R u74 Z704 74)⟩,⟨Z1141,Z3519,Z1141,Z1141⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z5469 u36 36) u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 Z385 71),Z2600,(R (R Z7399 u18 18) u82 82),(R u71 Z385 71)⟩,⟨(R u71 Z755 71),(R u121 Z3132 121),(R (R Z7662 u104 104) u111 111),(R u71 Z755 71)⟩,⟨Z1234,Z3651,Z1234,Z1234⟩,⟨(R u37 Z1883 37),(R (R Z6293 u18 18) u82 82),(R u37 Z1883 37),(R u37 Z1883 37)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u44 Z2233 44),Z6790,(R u1 Z17 1)⟩,⟨(R u91 Z555 91),(R u37 (R u21 Z2716 21) 37),(R Z7465 u104 104),(R u91 Z555 91)⟩,⟨(R Z1011 u18 18),(R u48 Z3270 48),(R (R Z7817 u104 104) u119 119),(R Z1011 u18 18)⟩,⟨(R u91 Z1426 91),Z3817,(R u91 Z1426 91),(R u91 Z1426 91)⟩⟩,⟨⟨(R u65 Z116 65),(R u48 Z2439 48),(R (R (R Z6954 u18 18) u82 82) u111 111),(R u65 Z116 65)⟩,⟨Z679,(R (R Z2910 u104 104) u119 119),(R (R (R Z7523 u18 18) u82 82) u104 104),Z679⟩,⟨(R u21 Z1098 21),Z3375,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u91 Z1597 91),(R Z4851 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩⟩,⟨⟨(R Z294 u69 69),(R u121 Z2516 121),(R (R Z7308 u18 18) u82 82),(R Z294 u69 69)⟩,⟨(R u74 Z709 74),(R u57 (R u27 Z3014 27) 57),(R (R (R Z7555 u18 18) u82 82) u119 119),(R u74 Z709 74)⟩,⟨(R (R Z1146 u82 82) u85 85),Z3550,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5747 u56 56),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩⟩,⟨⟨Z393,(R Z2644 u99 99),(R (R (R Z7403 u18 18) u82 82) u104 104),Z393⟩,⟨(R Z773 u111 111),Z3181,(R (R Z7743 u104 104) u111 111),(R Z773 u111 111)⟩,⟨Z1252,Z3666,Z1252,Z1252⟩,⟨(R u121 Z2093 121),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u37 Z2278 37),(R (R (R Z6804 u18 18) u82 82) u119 119),(R u1 Z36 1)⟩,⟨(R u74 Z593 74),Z2792,(R (R (R Z7503 u18 18) u82 82) u99 99),(R u74 Z593 74)⟩,⟨Z1025,Z3305,Z1025,Z1025⟩,⟨(R u21 Z1455 21),Z3824,(R u21 Z1455 21),(R u21 Z1455 21)⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),(R u48 Z2443 48),(R (R Z7001 u99 99) u104 104),(R (R Z163 u8 8) u36 36)⟩,⟨Z686,(R u121 Z2936 121),(R (R (R (R Z7531 u18 18) u82 82) u99 99) u104 104),Z686⟩,⟨(R u21 Z1105 21),Z3441,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1629,(R (R Z4898 u8 8) u56 56),Z1629,Z1629⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z2553,(R Z7338 u111 111),(R (R Z298 u69 69) u102 102)⟩,⟨Z713,(R u121 (R u91 Z3041 91) 121),(R (R (R Z7560 u18 18) u82 82) u111 111),Z713⟩,⟨(R u71 Z1180 71),Z3632,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R (R Z1786 u36 36) u39 39),(R Z5807 u56 56),(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z2651,(R (R Z7408 u18 18) u82 82),(R u74 (R u65 Z441 65) 74)⟩,⟨Z809,Z3198,(R (R (R Z7771 u99 99) u104 104) u111 111),Z809⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3690,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u74 Z2150 74),(R (R Z6380 u18 18) u82 82),(R u74 Z2150 74),(R u74 Z2150 74)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z2339,(R (R Z6932 u18 18) u82 82),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z640 u5 5),(R (R Z2802 u102 102) u117 117),(R (R Z7509 u18 18) u82 82),(R Z640 u5 5)⟩,⟨Z1035,Z3326,Z1035,Z1035⟩,⟨Z1504,Z3866,Z1504,Z1504⟩⟩,⟨⟨Z188,(R u48 (R u44 Z2447 44) 48),(R Z7013 u104 104),Z188⟩,⟨Z699,(R u57 Z2954 57),(R (R (R Z7540 u18 18) u82 82) u104 104),Z699⟩,⟨Z1115,Z3451,Z1115,Z1115⟩,⟨Z1648,Z5033,Z1648,Z1648⟩⟩,⟨⟨(R u71 Z380 71),Z2579,(R (R Z7365 u99 99) u111 111),(R u71 Z380 71)⟩,⟨Z717,(R Z3102 u108 108),Z7646,Z717⟩,⟨(R (R Z1225 u8 8) u56 56),Z3641,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z6044,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩⟩,⟨⟨(R u74 Z496 74),Z2689,Z7428,(R u74 Z496 74)⟩,⟨(R u65 Z872 65),Z3202,(R (R Z7803 u104 104) u111 111),(R u65 Z872 65)⟩,⟨(R Z1355 u82 82),Z3756,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u44 Z2175 44),(R (R Z6392 u18 18) u82 82),(R u44 Z2175 44),(R u44 Z2175 44)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u44 Z2227 44),(R (R Z6717 u18 18) u82 82),(R u1 Z10 1)⟩,⟨(R u74 Z510 74),Z2699,(R (R Z7456 u99 99) u111 111),(R u74 Z510 74)⟩,⟨(R u91 Z980 91),(R (R Z3263 u111 111) u119 119),(R (R Z7809 u104 104) u111 111),(R u91 Z980 91)⟩,⟨(R u27 Z1399 27),Z3811,(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩,⟨⟨Z88,(R (R Z2380 u102 102) u109 109),(R (R (R Z6950 u18 18) u82 82) u99 99),Z88⟩,⟨Z671,Z2898,(R (R (R Z7517 u18 18) u82 82) u111 111),Z671⟩,⟨(R u21 (R Z1067 u5 5) 21),Z3359,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u91 Z1585 91),Z3881,(R u91 Z1585 91),(R u91 Z1585 91)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R u48 (R u44 Z2453 44) 48),(R Z7030 u111 111),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z706,(R u121 Z2979 121),(R (R (R Z7545 u18 18) u82 82) u104 104),Z706⟩,⟨(R (R Z1142 u82 82) u85 85),Z3524,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5484 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 Z387 71),Z2613,(R (R Z7400 u18 18) u82 82),(R u71 Z387 71)⟩,⟨(R u71 Z758 71),(R u121 Z3138 121),(R Z7673 u111 111),(R u71 Z758 71)⟩,⟨Z1248,Z3661,Z1248,Z1248⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R Z6295 u18 18) u82 82),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u48 (R u44 Z2235 44) 48),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u65 Z21 65)⟩,⟨Z560,Z2753,(R Z7467 u104 104),Z560⟩,⟨(R Z1013 u18 18),(R u48 Z3274 48),(R Z7834 u111 111),(R Z1013 u18 18)⟩,⟨(R u91 Z1427 91),Z3820,(R u91 Z1427 91),(R u91 Z1427 91)⟩⟩,⟨⟨(R u65 Z117 65),(R u48 (R u44 Z2440 44) 48),(R (R Z6955 u18 18) u82 82),(R u65 Z117 65)⟩,⟨Z680,(R u57 Z2929 57),(R (R Z7525 u18 18) u82 82),Z680⟩,⟨(R u21 Z1099 21),Z3376,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1620,(R Z4856 u8 8),Z1620,Z1620⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R u121 Z2523 121),(R (R (R Z7311 u18 18) u82 82) u99 99),(R (R Z295 u69 69) u102 102)⟩,⟨(R u74 Z710 74),(R u121 (R u91 Z3029 91) 121),(R (R (R Z7557 u18 18) u82 82) u111 111),(R u74 Z710 74)⟩,⟨Z1148,Z3589,Z1148,Z1148⟩,⟨(R (R Z1760 u97 97) u102 102),(R Z5749 u56 56),(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z2645 u99 99) u119 119),(R (R Z7405 u18 18) u82 82),(R Z405 u104 104)⟩,⟨Z777,Z3186,(R Z7754 u111 111),Z777⟩,⟨Z1253,Z3668,Z1253,Z1253⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R Z6370 u18 18) u82 82) u104 104),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z2285 37),(R Z6843 u111 111),(R u1 Z39 1)⟩,⟨(R u74 Z602 74),Z2797,(R (R (R Z7504 u18 18) u82 82) u104 104),(R u74 Z602 74)⟩,⟨Z1032,(R Z3311 u112 112),Z1032,Z1032⟩,⟨Z1470,Z3833,Z1470,Z1470⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),(R u48 Z2444 48),(R (R Z7004 u99 99) u111 111),(R (R Z164 u8 8) u36 36)⟩,⟨Z691,(R u121 Z2938 121),(R (R (R (R Z7534 u18 18) u82 82) u99 99) u111 111),Z691⟩,⟨Z1109,Z3446,Z1109,Z1109⟩,⟨Z1640,(R (R Z4900 u8 8) u56 56),Z1640,Z1640⟩⟩,⟨⟨(R u103 (R u71 Z335 71) 103),Z2558,(R Z7348 u111 111),(R u103 (R u71 Z335 71) 103)⟩,⟨(R u74 Z714 74),Z3096,(R (R (R Z7562 u18 18) u82 82) u119 119),(R u74 Z714 74)⟩,⟨(R u71 Z1182 71),Z3633,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R Z1787 u36 36) u39 39),(R Z5828 u56 56),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z2670 u36 36) u56 56),(R (R (R Z7409 u18 18) u82 82) u119 119),(R u65 Z443 65)⟩,⟨Z824,Z3199,(R (R Z7775 u99 99) u104 104),Z824⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3691,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u74 Z2161 74),(R (R (R Z6382 u18 18) u82 82) u111 111),(R u74 Z2161 74),(R u74 Z2161 74)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z2376 u102 102) u109 109) u112 112),Z6936,(R u65 Z65 65)⟩,⟨(R Z642 u5 5),(R (R Z2803 u102 102) u117 117),(R (R Z7511 u18 18) u82 82),(R Z642 u5 5)⟩,⟨(R Z1038 u82 82),Z3339,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1539,Z3868,Z1539,Z1539⟩⟩,⟨⟨Z189,(R u48 (R u44 Z2448 44) 48),(R (R Z7014 u104 104) u119 119),Z189⟩,⟨Z700,(R u121 Z2973 121),(R (R (R (R Z7541 u18 18) u82 82) u104 104) u111 111),Z700⟩,⟨Z1135,Z3472,Z1135,Z1135⟩,⟨Z1652,(R Z5047 u56 56),Z1652,Z1652⟩⟩,⟨⟨(R u71 Z381 71),Z2584,(R (R Z7372 u104 104) u111 111),(R u71 Z381 71)⟩,⟨Z724,(R u57 Z3106 57),(R Z7647 u111 111),Z724⟩,⟨Z1228,Z3642,Z1228,Z1228⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z6072 u104 104),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩⟩,⟨⟨(R u74 Z500 74),Z2692,Z7434,(R u74 Z500 74)⟩,⟨(R (R Z878 u82 82) u85 85),Z3204,(R Z7804 u104 104),(R (R Z878 u82 82) u85 85)⟩,⟨(R u91 Z1380 91),Z3776,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R (R Z2217 u99 99) u108 108) u111 111),(R Z6562 u119 119),(R (R (R Z2217 u99 99) u108 108) u111 111),(R (R (R Z2217 u99 99) u108 108) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10788 ok10788)
