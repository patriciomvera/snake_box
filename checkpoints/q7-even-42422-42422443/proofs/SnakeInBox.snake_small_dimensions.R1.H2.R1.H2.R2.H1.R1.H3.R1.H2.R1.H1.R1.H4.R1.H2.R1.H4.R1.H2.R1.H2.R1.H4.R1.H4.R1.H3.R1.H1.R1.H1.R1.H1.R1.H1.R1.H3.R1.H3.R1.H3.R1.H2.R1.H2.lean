import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s39113 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304358904001) (lf 129751768203276) (lf 155655)) (node (lf 10625756967207516225564) (lf 1008913529518686238) (lf 9445723872015111913552) (lf 10625756967207516225564)) (node (lf 96718788228421268288241712) (lf 9371954879332323426328) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 66527500755045) (lf 846775145632071692) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3326241) (lf 8707863079980758712334) (lf 1171471)) (node (lf 103915728511117) (lf 1135009370007896122) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027432077) (lf 7822176178857304195102) (lf 14027432077) (lf 14027432077)) (node (lf 7584145455) (lf 891816085010481203) (lf 7584145455) (lf 7584145455))) (node (node (lf 18143619751945) (lf 3178845) (lf 7674638252865355120666) (lf 18143619751945)) (node (lf 1482805) (lf 98966247473176) (lf 1482805) (lf 1482805)) (node (lf 16846135515) (lf 1026919682630516788) (lf 16846135515) (lf 16846135515)) (node (lf 8121131061) (lf 7674485120582419595272) (lf 8121131061) (lf 8121131061))) (node (node (lf 86322065875085) (lf 1597612) (lf 9445732852826087604256) (lf 86322065875085)) (node (lf 35738222026781) (lf 126455514972206) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 8855392024062220468288) (lf 1843297) (lf 1843297)) (node (lf 114852565098911132447113276) (lf 8560289124092278980616) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1597603) (lf 9482770504547611443392) (lf 8191020979543525720078) (lf 1597603)) (node (lf 1008911880453079196) (lf 1116999921246863400) (lf 8560289170271767347292) (lf 1008911880453079196)) (node (lf 141300197728417) (lf 9150341751067296202780) (lf 141300197728417) (lf 141300197728417)) (node (lf 66528037642281) (lf 936847138313863182) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 3211569) (lf 8117288049742616723476) (lf 10403094675)) (node (lf 3288719375) (lf 963886881576763476) (lf 3288719375) (lf 3288719375)) (node (lf 6510223439) (lf 783720904437121064) (lf 6510223439) (lf 6510223439)) (node (lf 7584161841) (lf 1062958375723958342) (lf 7584161841) (lf 7584161841))) (node (node (lf 828750302635278484) (lf 3359079) (lf 8191291202118238208026) (lf 828750302635278484)) (node (lf 1515687) (lf 125354795368476) (lf 1515687) (lf 1515687)) (node (lf 68725987057693) (lf 1026937274816561236) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443416757) (lf 6493947543058389352456) (lf 16443416757) (lf 16443416757))) (node (node (lf 6936696433977169445004) (lf 15302418532) (lf 129754184122416) (lf 6936696433977169445004)) (node (lf 139101174472891) (lf 138550948364346) (lf 139101174472891) (lf 139101174472891)) (node (lf 141302345490641) (lf 9372081013107238862932) (lf 141302345490641) (lf 141302345490641)) (node (lf 139104127525053) (lf 81373255860236) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13355786375) (lf 3260685) (lf 8191075022739054264334) (lf 13355786375)) (node (lf 11342766215) (lf 136350985707640) (lf 11342766215) (lf 11342766215)) (node (lf 1630279) (lf 7084360458003596869660) (lf 1630279) (lf 1630279)) (node (lf 1117020816129425576) (lf 12013699092) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 99516071190675) (lf 3178813) (lf 8560181044298291658772) (lf 99516071190675)) (node (lf 62125695688745) (lf 1026943873429831776) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698569875) (lf 8264952085320225423400) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 16577708126) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 120409073901723) (lf 3391859) (lf 9445777885523826507802) (lf 120409073901723)) (node (lf 4362543145) (lf 136350046027806) (lf 4362543145) (lf 4362543145)) (node (lf 139103053652125) (lf 1117019162968784998) (lf 139103053652125) (lf 139103053652125)) (node (lf 141303956283625) (lf 9445453616455050592264) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 88521357615255) (lf 878307490654584856) (lf 8191345264005464424508) (lf 88521357615255)) (node (lf 7084401006900703232156) (lf 139652339056726) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 9298276037806919712880) (lf 15369789603) (lf 15369789603)) (node (lf 1148555360443547838) (lf 7305631306099873546252) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 92369178402950) (lf 3408153) (lf 114358739402766) (lf 92369178402950)) (node (lf 128104447402121) (lf 954870335466537012) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047094281) (lf 9371909845535072895004) (lf 7047094281) (lf 7047094281)) (node (lf 139104127639781) (lf 1153057304628690970) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1677910035) (lf 3342661) (lf 8707854076080038838292) (lf 1677910035)) (node (lf 132504104607917) (lf 1117024658312331376) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976631495) (lf 9150611973642008690728) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007219) (lf 1153057309192093790) (lf 2007219) (lf 2007219))) (node (node (lf 51131384569883) (lf 3539325) (lf 9445624766435030515744) (lf 51131384569883)) (node (lf 9150449853405299277976) (lf 12081004596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825364418591) (lf 9371981913024715604014) (lf 69825364418591) (lf 69825364418591)) (node (lf 17114816747) (lf 8707754990291166740488) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140627843104918) (lf 954848892238331932) (lf 8707854103567829532742) (lf 8191210140627843104918)) (node (lf 12953575599) (lf 138555109113976) (lf 12953575599) (lf 12953575599)) (node (lf 129757943210210) (lf 9127223304) (lf 129757943210210) (lf 129757943210210)) (node (lf 70926889525313) (lf 7674737324360576057356) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1204357) (lf 141304224751809) (lf 8707854071681992327180) (lf 1204357)) (node (lf 106113677910173) (lf 1116999920575774750) (lf 9445777915210640457808) (lf 106113677910173)) (node (lf 96718788228420168508112928) (lf 8264852999531353325596) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 7584161895) (lf 9395658764) (lf 7584161895) (lf 7584161895))) (node (node (lf 1216014783430770703) (lf 3309861) (lf 5903651739295679725588) (lf 1216014783430770703)) (node (lf 103365905588364) (lf 1008911878976176192) (lf 103365905588364) (lf 103365905588364)) (node (lf 1062970472298815628) (lf 1008900885134966814) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 8523669551) (lf 990895284127760444) (lf 8523669551) (lf 8523669551))) (node (node (lf 10330428896601853558792) (lf 3293533) (lf 7305757414586021543962) (lf 10330428896601853558792)) (node (lf 134702859493557) (lf 136349643374616) (lf 134702859493557) (lf 134702859493557)) (node (lf 14967070875) (lf 954865387127341114) (lf 14967070875) (lf 14967070875)) (node (lf 7852564565) (lf 8559928836122088685576) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506572230797) (lf 13087703092) (lf 7674737344151785357360) (lf 121506572230797)) (node (lf 68723570860061) (lf 105565196386356) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329681) (lf 9150593972437638709312) (lf 70925010329681) (lf 70925010329681)) (node (lf 139105067180253) (lf 9445777875628221857800) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10000375941) (lf 3227907) (lf 6493947546356924235790) (lf 10000375941)) (node (lf 124256760676515) (lf 107214062059566) (lf 9445777921807710224476) (lf 124256760676515)) (node (lf 141300197630113) (lf 837764099160358940) (lf 141300197630113) (lf 141300197630113)) (node (lf 136904835916005) (lf 9530433550) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 7748434236364146507923) (lf 3391797) (lf 7674638249566820237332) (lf 7748434236364146507923)) (node (lf 516143) (lf 1035944475614822484) (lf 516143) (lf 516143)) (node (lf 132506252353741) (lf 954857690277511208) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084186217) (lf 13959618640) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1269787) (lf 3195245) (lf 120956614574106) (lf 1269787)) (node (lf 1466535) (lf 139648446742556) (lf 1466535) (lf 1466535)) (node (lf 12839492374438441861148) (lf 1135023665873649748) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 974951) (lf 84671522357256) (lf 974951) (lf 974951))) (node (node (lf 8117414155484147122316) (lf 16107724912) (lf 7674737350748855124028) (lf 8117414155484147122316)) (node (lf 139100906021037) (lf 125357211287616) (lf 139100906021037) (lf 139100906021037)) (node (lf 123709890896033) (lf 9150666047623862812768) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445872513899808129212) (lf 5903651734897633214476) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13355901063) (lf 3211535) (lf 7674638246268285353998) (lf 13355901063)) (node (lf 11745419399) (lf 139649520590974) (lf 11745419399) (lf 11745419399)) (node (lf 126458200121538) (lf 8412553052910864777244) (lf 126458200121538) (lf 126458200121538)) (node (lf 16846266603) (lf 1112492472388780058) (lf 16846266603) (lf 16846266603))) (node (node (lf 117108525703317) (lf 3326269) (lf 8117504222524730900500) (lf 117108525703317)) (node (lf 11216124835161333678120) (lf 1117015865977405536) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12544308438262509879316) (lf 7084387486198430908456) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303419117745) (lf 15839158380) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 8043618171440365453450) (lf 3408249) (lf 7305757417884556427296) (lf 8043618171440365453450)) (node (lf 8120639529) (lf 95668786282536) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811278492) (lf 1144050656337707128) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153058410315284664) (lf 8191147077034557440008) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357582479) (lf 1080971123154092056) (lf 8117504250012521594950) (lf 88521357582479)) (node (lf 9298010295745849426076) (lf 136354475212896) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 806221308240166920) (lf 1876069) (lf 1876069)) (node (lf 70927023841377) (lf 8191075021639542636556) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1269899) (lf 3162395) (lf 8707800029585975410702) (lf 1269899)) (node (lf 128105521160329) (lf 1035935128759353396) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679555) (lf 9298167905236374257692) (lf 1679555) (lf 1679555)) (node (lf 132507057823917) (lf 1112518861070893088) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10268893331) (lf 3244363) (lf 9445732846229017837588) (lf 10268893331)) (node (lf 1080961229026328744) (lf 1144046259834699888) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1108003719927611542) (lf 9298194933431208296488) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023603) (lf 5239505895649074839560) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477261) (lf 3441023) (lf 8707800039481580060704) (lf 33537319477261)) (node (lf 8254873627) (lf 14362706006) (lf 8254873627) (lf 8254873627)) (node (lf 140202833862875) (lf 7822284277342989189172) (lf 140202833862875) (lf 140202833862875)) (node (lf 16846119099) (lf 8191291192222633558024) (lf 16846119099) (lf 16846119099))) (node (node (lf 1318945) (lf 1008913529384468508) (lf 9445732873716808532038) (lf 1318945)) (node (lf 12819325087) (lf 7084252369413516525592) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 1112511162878771208) (lf 1892455) (lf 1892455)) (node (lf 70926620958785) (lf 8560181039900245147660) (lf 70926620958785) (lf 70926620958785))))) (node (node (node (node (lf 1204359) (lf 141303956250849) (lf 9445795892225754628108) (lf 1204359)) (node (lf 123708011454623) (lf 1144021518340046878) (lf 129757136912476) (lf 123708011454623)) (node (lf 106115691323553) (lf 9371657643955939688476) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274537) (lf 1112510063635562508) (lf 7047274537) (lf 7047274537))) (node (node (lf 95667109314694) (lf 3522857) (lf 84672327663636) (lf 95667109314694)) (node (lf 129754989961356) (lf 1080969473014235200) (lf 129754989961356) (lf 129754989961356)) (node (lf 5436465167) (lf 8855301933377975222302) (lf 5436465167) (lf 5436465167)) (node (lf 13503584177087937364014) (lf 1112503470458011718) (lf 13503584177087937364014) (lf 13503584177087937364014))) (node (node (lf 84122774184073) (lf 3277151) (lf 8707709964190497603610) (lf 84122774184073)) (node (lf 9002857885867424759956) (lf 92369446043676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810525) (lf 1008911881190768704) (lf 1810525) (lf 1810525)) (node (lf 16712114405) (lf 6936642379230459625480) (lf 16712114405) (lf 16712114405))) (node (node (lf 121506840682645) (lf 13087801408) (lf 8707755012281399296048) (lf 121506840682645)) (node (lf 68723570810909) (lf 131953475846196) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555735073) (lf 9298239982621621616704) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224719069) (lf 7674485122781442850828) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 84671925010446) (lf 1543577607)) (node (lf 19596607540) (lf 116559776407636) (lf 9445795942803289505896) (lf 19596607540)) (node (lf 9445602264933595480224) (lf 1026915283510263836) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835915945) (lf 999897533097164814) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 46731190542357) (lf 3424567) (lf 7305757411287486660628) (lf 46731190542357)) (node (lf 855780697969049742) (lf 1135023667417153620) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 131956429430988) (lf 1116987276863143976) (lf 131956429430988) (lf 131956429430988)) (node (lf 70926084186161) (lf 1062963873282097232) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10404224882845128286226) (lf 3342701) (lf 140747824168986) (lf 10404224882845128286226)) (node (lf 2023615) (lf 98966650126366) (lf 2023615) (lf 2023615)) (node (lf 139103322218715) (lf 1080987067414872160) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023655) (lf 8707556831907562078216) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165851) (lf 16913031292) (lf 8560181066288524214332) (lf 52229017165851)) (node (lf 139101174472885) (lf 139650862661696) (lf 139101174472885) (lf 139101174472885)) (node (lf 1013431976714698912) (lf 9372063005305799114848) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 8658083935) (lf 7674539165976971395084) (lf 8658083935) (lf 8658083935)))) (node (node (node (lf 2751668233) (lf 3326223) (lf 8560081961807954444302) (lf 2751668233)) (node (lf 1384489) (lf 1008913530592428078) (lf 1384489) (lf 1384489)) (node (lf 663623) (lf 8265006121918684200988) (lf 663623) (lf 663623)) (node (lf 1639378441600868452) (lf 10335182874) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 117110136348821) (lf 3440961) (lf 9445669795834234535956) (lf 117110136348821)) (node (lf 1369155863667154984) (lf 1035953271707844708) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 120960574963860) (lf 9371783751342576058408) (lf 120960574963860) (lf 120960574963860)) (node (lf 1153054011597390000) (lf 999920075568562268) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 18143888236557) (lf 3506553) (lf 8560136014899087638560) (lf 18143888236557)) (node (lf 12416622745) (lf 123156577386536) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701915) (lf 8855301942174068244526) (lf 69825498701915) (lf 69825498701915)) (node (lf 8523849851) (lf 8117414143935113560072) (lf 8523849851) (lf 8523849851))) (node (node (lf 87421577519247) (lf 878288799225069596) (lf 9445669823322025230406) (lf 87421577519247)) (node (lf 4362592303) (lf 131956697071716) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 720650710592782344) (lf 7315726437) (lf 7315726437)) (node (lf 70927023808577) (lf 7674638245168773726220) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 17985404941) (lf 3293467) (lf 127552879132686) (lf 17985404941)) (node (lf 1044936279962468488) (lf 954865384912748602) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1794243) (lf 8855473069064303984668) (lf 1794243) (lf 1794243)) (node (lf 130307497500845) (lf 936847140595564592) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671546515) (lf 3178833) (lf 6936696432321592819738) (lf 10671546515)) (node (lf 1466419) (lf 1144050657881211000) (lf 1466419) (lf 1466419)) (node (lf 6376104027) (lf 9372080988917983051816) (lf 6376104027) (lf 6376104027)) (node (lf 1859795) (lf 76974940848136) (lf 1859795) (lf 1859795))) (node (node (lf 51129237020685) (lf 13087473688) (lf 127554087092256) (lf 51129237020685)) (node (lf 138001528610971) (lf 16644407416) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202833862815) (lf 9372026952319524274228) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889492573) (lf 120955406614536) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53328528793625) (lf 1116999920441557020) (lf 120960238452816) (lf 53328528793625)) (node (lf 17114325151) (lf 7822131139562495524888) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 1153019920025387016) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304359002361) (lf 8117504218126684389388) (lf 141304359002361) (lf 141304359002361))))) (node (node (node (node (lf 1335435) (lf 9482770506747171700960) (lf 6936642382528994508814) (lf 1335435)) (node (lf 123708011454617) (lf 954870334661230632) (lf 140752387571806) (lf 123708011454617)) (node (lf 106115557171361) (lf 7084306414808068325404) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032805) (lf 1044933529236733964) (lf 8121032805) (lf 8121032805))) (node (node (lf 1812111379) (lf 3260715) (lf 6493974571253223391252) (lf 1812111379)) (node (lf 3288719375) (lf 1135012668542779456) (lf 3288719375) (lf 3288719375)) (node (lf 778319) (lf 9298194927933650157598) (lf 778319) (lf 778319)) (node (lf 7584194641) (lf 990900781685899334) (lf 7584194641) (lf 7584194641))) (node (node (lf 101715094446217) (lf 3440993) (lf 8191246166121964421146) (lf 101715094446217)) (node (lf 466967) (lf 102265050841116) (lf 466967) (lf 466967)) (node (lf 51133398294557) (lf 1135012670757371968) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980549845) (lf 8117233999950018412552) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386137229) (lf 14362894422) (lf 8560226095687728234544) (lf 103914386137229)) (node (lf 11658900736126696718364) (lf 123157785346106) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 12987084341976316379168) (lf 9371954912317672259668) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 141304224522429) (lf 5903624713299868942348) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4764852231) (lf 3227913) (lf 6936696425724523053070) (lf 4764852231)) (node (lf 6912548903) (lf 123158389948512) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 1135001674567352348) (lf 1728707) (lf 1728707)) (node (lf 136905372803241) (lf 806229005626982420) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10182981046451145187346) (lf 3391803) (lf 7674737328758622568468) (lf 10182981046451145187346)) (node (lf 855780697969049742) (lf 1080981571400237142) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14698586323) (lf 9297942731852075089960) (lf 14698586323) (lf 14698586323)) (node (lf 132507057856721) (lf 16577691740) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87421711769747) (lf 3285391) (lf 9445723842328297963546) (lf 87421711769747)) (node (lf 9076653869361316282518) (lf 117658348077086) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 139103322218701) (lf 1035953270164340836) (lf 139103322218701) (lf 139103322218701)) (node (lf 113643749955258445950943288) (lf 7674566185375712411656) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 34636696870927) (lf 711652313336627224) (lf 122058407919676) (lf 34636696870927)) (node (lf 103915996946589) (lf 131955623329876) (lf 103915996946589) (lf 103915996946589)) (node (lf 1153045214430625952) (lf 9150666049822886068324) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 1153061709118619870) (lf 8559982881516640485388) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 756688309476966532) (lf 3277077) (lf 108861181181966) (lf 756688309476966532)) (node (lf 57727649128457) (lf 1116999921649516590) (lf 57727649128457) (lf 57727649128457)) (node (lf 7047012361) (lf 8855392004271011168284) (lf 7047012361) (lf 7047012361)) (node (lf 1639378441600868452) (lf 1112510064575086618) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7822230218758660702340) (lf 3195205) (lf 129752305074196) (lf 7822230218758660702340)) (node (lf 132503030849705) (lf 1144039662764933220) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 8412670153098246389800) (lf 1761367) (lf 1761367)) (node (lf 2023669) (lf 1153042462899437660) (lf 2023669) (lf 2023669))) (node (node (lf 33537051025429) (lf 3375485) (lf 8117459193125526880288) (lf 33537051025429)) (node (lf 16711688377) (lf 136350717116456) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 8486529190285791756334) (lf 69825498701855) (lf 69825498701855)) (node (lf 17114833147) (lf 108860778528776) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218043535) (lf 878297595318222876) (lf 129755660517446) (lf 122606218043535)) (node (lf 8523341883) (lf 138553901154406) (lf 8523341883) (lf 8523341883)) (node (lf 130307766132963) (lf 891811141637423112) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889590897) (lf 7305757406889440149516) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 918820095354028164) (lf 3490079) (lf 8560280120191559106574) (lf 918820095354028164)) (node (lf 2441262) (lf 1080966174479351866) (lf 2441262) (lf 2441262)) (node (lf 1925259) (lf 9298275991627431346204) (lf 1925259) (lf 1925259)) (node (lf 9298240007368015970476) (lf 1112510066051481648) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429642887) (lf 3391829) (lf 8117288053041151606810) (lf 14429642887)) (node (lf 1482931) (lf 86871619387416) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 1080959579624177710) (lf 6376087579) (lf 6376087579)) (node (lf 2007157) (lf 5682236760618164142088) (lf 2007157) (lf 2007157))) (node (node (lf 88521223397525) (lf 13087522846) (lf 8560280130087163756576) (lf 88521223397525)) (node (lf 1126003273486450842) (lf 105564793733166) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1008928926708973726) (lf 8486457139288823463994) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 68726792364093) (lf 140746616209416) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 53330676293661) (lf 878300893987373086) (lf 140751448047696) (lf 53330676293661)) (node (lf 70922862567457) (lf 7084360455804573614104) (lf 70922862567457) (lf 70922862567457)) (node (lf 1108013067185733798) (lf 1112473779751305228) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 141304358969585) (lf 9445669791436188024844) (lf 141304358969585) (lf 141304358969585)))))) (node (node (node (node (node (lf 17314234374) (lf 141304358772929) (lf 140746884644876) (lf 17314234374)) (node (lf 10625756967207516225560) (lf 1026927928028200990) (lf 8560289163674697580624) (lf 10625756967207516225560)) (node (lf 96718788228421268288241696) (lf 9372026936926361485336) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274597) (lf 1112492471449255948) (lf 7047274597) (lf 7047274597))) (node (node (lf 1215997190170861574) (lf 3178789) (lf 9445732842930482954254) (lf 1215997190170861574)) (node (lf 130304812916909) (lf 1135014320964337722) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906611405) (lf 9297915704756752678942) (lf 15906611405) (lf 15906611405)) (node (lf 8523751503) (lf 891816092325429308) (lf 8523751503) (lf 8523751503))) (node (node (lf 31338296188949) (lf 3195229) (lf 96767358402586) (lf 31338296188949)) (node (lf 4094074901) (lf 105563317338136) (lf 4094074901) (lf 4094074901)) (node (lf 14832853147) (lf 1080962878159061044) (lf 14832853147) (lf 14832853147)) (node (lf 8389566565) (lf 78074452492296) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914386186389) (lf 11678081070) (lf 9445777888822361391136) (lf 103914386186389)) (node (lf 68723839311931) (lf 131953073193006) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690051153) (lf 9298113881832055013440) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224768237) (lf 8707863076682223829000) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 7158066364012550996100) (lf 9482761497348356702400) (lf 8559955861018387841038) (lf 7158066364012550996100)) (node (lf 1008911880453079192) (lf 1135014319756378152) (lf 8707863122861712195676) (lf 1008911880453079192)) (node (lf 106115288670369) (lf 9297915703657241051164) (lf 106115288670369) (lf 106115288670369)) (node (lf 7584161833) (lf 936826795805245454) (lf 7584161833) (lf 7584161833))) (node (node (lf 14161191059) (lf 3309873) (lf 8560009907512451268628) (lf 14161191059)) (node (lf 3154436111) (lf 1008922874092453972) (lf 3154436111) (lf 3154436111)) (node (lf 7583965263) (lf 810742502201393192) (lf 7583965263) (lf 7583965263)) (node (lf 8657969233) (lf 1153030368271532102) (lf 8657969233) (lf 8657969233))) (node (node (lf 828746454143238280) (lf 3457383) (lf 8560226083593100328986) (lf 828746454143238280)) (node (lf 1515671) (lf 131951865233436) (lf 1515671) (lf 1515671)) (node (lf 68725718556701) (lf 1035944474071318612) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298276040562678857908) (lf 6936669400828223897608) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8117288054694580748428) (lf 15436177510) (lf 140749300564016) (lf 8117288054694580748428)) (node (lf 103916399665325) (lf 139650460008506) (lf 103916399665325) (lf 103916399665325)) (node (lf 123710025113761) (lf 8855446079352376918102) (lf 123710025113761) (lf 123710025113761)) (node (lf 9445872513900345131228) (lf 8117234002149041668108) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3293453) (lf 8560009904213916385294) (lf 10134610055)) (node (lf 15503532199) (lf 136352529481848) (lf 15503532199) (lf 15503532199)) (node (lf 6912925767) (lf 8855247889082935050268) (lf 6912925767) (lf 6912925767)) (node (lf 1117024664621465768) (lf 990890334245060628) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 117108525670547) (lf 3195197) (lf 8707754996888236507156) (lf 117108525670547)) (node (lf 62126769446959) (lf 1035951072684589152) (lf 62126769446959) (lf 62126769446959)) (node (lf 8043744303020015894674) (lf 9150395800859894513704) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419314385) (lf 15570722920) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6862900449933387776138) (lf 3539315) (lf 96767761055776) (lf 6862900449933387776138)) (node (lf 4362543129) (lf 138549069316126) (lf 4362543129) (lf 4362543129)) (node (lf 9298167940976811344076) (lf 1135039059036438640) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141303956185273) (lf 7674638242969750470664) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521357615247) (lf 954870333587488792) (lf 8560280145480326545468) (lf 88521357615247)) (node (lf 9298023808194401697964) (lf 125359358771296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15772475619) (lf 9372063014101892137072) (lf 15772475619) (lf 15772475619)) (node (lf 2105473) (lf 7674566187574735667212) (lf 2105473) (lf 2105473)))) (node (node (node (lf 92369178402948) (lf 3424537) (lf 8117504219226196017166) (lf 92369178402948)) (node (lf 101716705222793) (lf 963877534721294388) (lf 101716705222793) (lf 101716705222793)) (node (lf 1477237857751449608) (lf 8412724189696705167388) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 130307900350637) (lf 936847139521822752) (lf 130307900350637) (lf 130307900350637))) (node (node (lf 2080579607) (lf 3490121) (lf 9445723839029763080212) (lf 2080579607)) (node (lf 132504104607913) (lf 1117024662070427760) (lf 132504104607913) (lf 132504104607913)) (node (lf 122609976533143) (lf 9371972902526925963304) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056439) (lf 1062977067421630568) (lf 2056439) (lf 2056439))) (node (node (lf 18143888187405) (lf 3359103) (lf 114359947362336) (lf 18143888187405)) (node (lf 1531963) (lf 12483657786) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 9298239972726016966702) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114816731) (lf 9445624753240890982408) (lf 17114816731) (lf 17114816731))) (node (node (lf 8191210140627843104910) (lf 954870333855924252) (lf 9445723866517553774662) (lf 8191210140627843104910)) (node (lf 12953575583) (lf 139654620758136) (lf 12953575583) (lf 12953575583)) (node (lf 134155989721314) (lf 12013600776) (lf 134155989721314) (lf 134155989721314)) (node (lf 70926889394241) (lf 108861046964236) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1335429) (lf 141304224686305) (lf 8560289126291302236172) (lf 1335429)) (node (lf 123705863954589) (lf 1134993976845107230) (lf 9445795929609149972560) (lf 123705863954589)) (node (lf 106115691421873) (lf 8412426952121298173980) (lf 106115691421873) (lf 106115691421873)) (node (lf 62129454243881) (lf 12013633548) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 9961593105864873598982) (lf 3326245) (lf 6936669407425293664276) (lf 9961593105864873598982)) (node (lf 129754989985965) (lf 1008913531800387648) (lf 129754989985965) (lf 129754989985965)) (node (lf 5436465223) (lf 1144008873956327454) (lf 5436465223) (lf 5436465223)) (node (lf 1648386740367179854) (lf 1112510066856788028) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 10330428900450345598984) (lf 3342685) (lf 103364428267546) (lf 10330428900450345598984)) (node (lf 134702859460757) (lf 138548666662936) (lf 134702859460757) (lf 134702859460757)) (node (lf 14698569883) (lf 1080966176693944378) (lf 14698569883) (lf 14698569883)) (node (lf 7852564533) (lf 8707502788712033533960) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719730843) (lf 12483387450) (lf 108863462883376) (lf 121508719730843)) (node (lf 35738221977629) (lf 116560312827956) (lf 35738221977629) (lf 35738221977629)) (node (lf 53332689952801) (lf 9298167925027583557696) (lf 53332689952801) (lf 53332689952801)) (node (lf 139105067180221) (lf 5903597691702104670220) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 81373256810629) (lf 3252619) (lf 6936669404126758780942) (lf 81373256810629)) (node (lf 6778429481) (lf 107214464712756) (lf 9445795936206219739228) (lf 6778429481)) (node (lf 7121298999747529801888) (lf 864785696924631068) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 128108608659625) (lf 16577052686) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1220629) (lf 3424565) (lf 96766955749396) (lf 1220629)) (node (lf 385039) (lf 1080980471888609364) (lf 385039) (lf 385039)) (node (lf 131956429430988) (lf 1008900885806055464) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129722695761) (lf 16577593424) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 32437673631771) (lf 3244397) (lf 122056126218266) (lf 32437673631771)) (node (lf 1466519) (lf 92369580261406) (lf 1466519) (lf 1466519)) (node (lf 12839492372788973043740) (lf 1144030865128407124) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 974935) (lf 8117261021547782684680) (lf 974935) (lf 974935))) (node (node (lf 8117414157133615890572) (lf 16644137080) (lf 108864268189756) (lf 8117414157133615890572)) (node (lf 139100906021021) (lf 131954281152576) (lf 139100906021021) (lf 139100906021021)) (node (lf 141302345474209) (lf 9298240000213807661152) (lf 141302345474209) (lf 141302345474209)) (node (lf 9335178535360133824700) (lf 6493947545257412608012) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13356032135) (lf 3244303) (lf 96766553096206) (lf 13356032135)) (node (lf 15503581351) (lf 139651064365182) (lf 15503581351) (lf 15503581351)) (node (lf 117661100425350) (lf 9150422815860589019164) (lf 117661100425350) (lf 117661100425350)) (node (lf 137454793089250) (lf 891797393312735258) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 99516071190661) (lf 3350935) (lf 8191291198819703324692) (lf 99516071190661)) (node (lf 1369155862660497448) (lf 1135030260728823904) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 121510330785941) (lf 7822257249148155150376) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153054011597586640) (lf 16577822828) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 8043618172539877081226) (lf 3424633) (lf 103364830920736) (lf 8043618172539877081226)) (node (lf 8120639513) (lf 102265856147496) (lf 8120639513) (lf 8120639513)) (node (lf 9298154428528259072156) (lf 1144052855360962684) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 1121531563521933496) (lf 8560081958509419560968) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 105014166282383) (lf 1116999920173121560) (lf 8191291226307494019142) (lf 105014166282383)) (node (lf 9298023808193998979228) (lf 138553498501216) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7315693667) (lf 806222407751811080) (lf 7315693667) (lf 7315693667)) (node (lf 70927023841345) (lf 8560009903114404757516) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1155085) (lf 3195163) (lf 9445669792535699652622) (lf 1155085)) (node (lf 828759099802173576) (lf 1080971125033140276) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1794253) (lf 9371954881531346681884) (lf 1794253) (lf 1794253)) (node (lf 139104396091597) (lf 1153019921635999776) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671562903) (lf 3260747) (lf 8707908119275567382548) (lf 10671562903)) (node (lf 1080969475564880044) (lf 1135043454868357240) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1108007568553853078) (lf 9150666016837537234984) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056419) (lf 6936606350433440595976) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521677) (lf 3178881) (lf 9445669802431304302624) (lf 51129505521677)) (node (lf 94905178124558541550665754) (lf 15033794656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025195679) (lf 8855301945472603127860) (lf 123710025195679) (lf 123710025195679)) (node (lf 9372081034554964132026) (lf 8560226073697495678984) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 35736342749213) (lf 1026927927893983260) (lf 8707908146763358076998) (lf 35736342749213)) (node (lf 17114325179) (lf 7822122132363240767512) (lf 17114325179) (lf 17114325179)) (node (lf 7047274567) (lf 1044933528968298504) (lf 7047274567) (lf 7047274567)) (node (lf 70926084087873) (lf 8707754992490189996044) (lf 70926084087873) (lf 70926084087873))))) (node (node (node (node (lf 1335431) (lf 141303956250817) (lf 5682263785514463297550) (lf 1335431)) (node (lf 106113677893785) (lf 94569275416616) (lf 140752253354076) (lf 106113677893785)) (node (lf 141300197744817) (lf 774711505353768988) (lf 141300197744817) (lf 141300197744817)) (node (lf 66528037642341) (lf 999876089398845452) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 95668115988618) (lf 3162411) (lf 8117261028144852451348) (lf 95668115988618)) (node (lf 1062952877965025420) (lf 1080971125838446656) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 9150539910550412492830) (lf 6375989319) (lf 6375989319)) (node (lf 1974385) (lf 13289021510) (lf 1974385) (lf 1974385))) (node (node (lf 88520954929289) (lf 3318163) (lf 7674737332057157451802) (lf 88520954929289)) (node (lf 1098979476296319124) (lf 11544002588) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 68725987057755) (lf 1026926279700283456) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712114389) (lf 7305577260705321746440) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914654638221) (lf 14228217940) (lf 114361021104176) (lf 103914654638221)) (node (lf 11658630518499585720348) (lf 138550545711156) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 70925010313249) (lf 9372026958916594040896) (lf 70925010313249) (lf 70925010313249)) (node (lf 141304224719037) (lf 78074720927756) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 4764803079) (lf 3383707) (lf 8191048001141289992206) (lf 4764803079)) (node (lf 160535408967720) (lf 116561320181844) (lf 160535408967720) (lf 160535408967720)) (node (lf 9445602264933327044768) (lf 1035922482765021212) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136905372803301) (lf 1044933529370951694) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801155093) (lf 3473719) (lf 103364025614356) (lf 46732801155093)) (node (lf 104465417232550) (lf 1144030866671910996) (lf 104465417232550) (lf 104465417232550)) (node (lf 16107962577) (lf 1144008874627416104) (lf 16107962577) (lf 16107962577)) (node (lf 62129722499121) (lf 1153035865829670992) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10404368998033204142098) (lf 3162479) (lf 8191345245313766752282) (lf 10404368998033204142098)) (node (lf 1368215) (lf 102265185058846) (lf 1368215) (lf 1368215)) (node (lf 139103053766813) (lf 1117015864433901664) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023639) (lf 9445426594857286320136) (lf 2023639) (lf 2023639))) (node (node (lf 52229017165847) (lf 17046790270) (lf 8707755018878469062716) (lf 52229017165847)) (node (lf 106115557073053) (lf 123159530176596) (lf 106115557073053) (lf 106115557073053)) (node (lf 1153045214564941984) (lf 9372081019704308629600) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138711704186634616894) (lf 84671790792716) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1188972293469052934) (lf 3178773) (lf 7305757407988951777294) (lf 1188972293469052934)) (node (lf 3288670217) (lf 1026927929101942830) (lf 3288670217) (lf 3288670217)) (node (lf 860231) (lf 8855301932278463594524) (lf 860231) (lf 860231)) (node (lf 200118633341028) (lf 12013748250) (lf 200118633341028) (lf 200118633341028))) (node (node (lf 6641530511650192507012) (lf 3522881) (lf 120956211920916) (lf 6641530511650192507012)) (node (lf 97318524526761) (lf 1080989267981631588) (lf 97318524526761) (lf 97318524526761)) (node (lf 134154714497172) (lf 8265006128515753967656) (lf 134154714497172) (lf 134154714497172)) (node (lf 1153054011328954544) (lf 1112511168515915868) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 33537319477275) (lf 3539321) (lf 8707709967489032486944) (lf 33537319477275)) (node (lf 16711622837) (lf 125355600674856) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034719) (lf 9298023799943902789678) (lf 53332690034719) (lf 53332690034719)) (node (lf 8389615675) (lf 8191201120230085984264) (lf 8389615675) (lf 8389615675))) (node (node (lf 105014032031887) (lf 94568470110236) (lf 120959567364166) (lf 105014032031887)) (node (lf 4362592287) (lf 138553766936676) (lf 4362592287) (lf 4362592287)) (node (lf 860261) (lf 806232303356608520) (lf 860261) (lf 860261)) (node (lf 70927023743073) (lf 96766418878476) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 17985404941) (lf 3326235) (lf 129751902421006) (lf 17985404941)) (node (lf 8560118009301034123400) (lf 954870335869190202) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925315) (lf 9150620974244193681436) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167116) (lf 12013928496) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429642899) (lf 3211601) (lf 7305631313796454940698) (lf 14429642899)) (node (lf 434227) (lf 1144052853146370172) (lf 434227) (lf 434227)) (node (lf 6241869851) (lf 810743601981456430) (lf 6241869851) (lf 6241869851)) (node (lf 1859763) (lf 8117197971152999383048) (lf 1859763) (lf 1859763))) (node (node (lf 51131384569877) (lf 10470121500) (lf 129753110380576) (lf 51131384569877)) (node (lf 855787295844221082) (lf 16912842876) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 122610245099679) (lf 8855301948771138011194) (lf 122610245099679) (lf 122610245099679)) (node (lf 70926889492541) (lf 122054918258696) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53330676293663) (lf 1134992877333479452) (lf 122059750096976) (lf 53330676293663)) (node (lf 1581121) (lf 954857689203769368) (lf 1581121) (lf 1581121)) (node (lf 1108013067185963206) (lf 806222408020246540) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 141304359002353) (lf 8191291194421656813580) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1597579) (lf 9482770506747171700928) (lf 7305577264003856629774) (lf 1597579)) (node (lf 864779649745649816) (lf 1008913530189774888) (lf 129757942218856) (lf 864779649745649816)) (node (lf 141300197728441) (lf 7822176177757792567324) (lf 141300197728441) (lf 141300197728441)) (node (lf 66527500738601) (lf 806241099852414990) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812127763) (lf 3309867) (lf 7305631310497920057364) (lf 1812127763)) (node (lf 401455) (lf 1135014321366990912) (lf 401455) (lf 401455)) (node (lf 6375989263) (lf 9298239963929923944478) (lf 6375989263) (lf 6375989263)) (node (lf 7584194609) (lf 990900777659367494) (lf 7584194609) (lf 7584194609))) (node (node (lf 101715631349897) (lf 3490145) (lf 8707755000186771390490) (lf 101715631349897)) (node (lf 93696104730989123072213014) (lf 105563585773596) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725718605853) (lf 1144019870012129344) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549813) (lf 8191020976244990836744) (lf 16980549813) (lf 16980549813))) (node (node (lf 121506572181645) (lf 15033524320) (lf 120958090969136) (lf 121506572181645)) (node (lf 106115557187765) (lf 125356808634426) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025212113) (lf 9371972926716181774420) (lf 123710025212113) (lf 123710025212113)) (node (lf 139104664527069) (lf 6936642381429482881036) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 9597689991) (lf 3178765) (lf 7305631307199385174030) (lf 9597689991)) (node (lf 6912598055) (lf 125357413204068) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 1144008873822109724) (lf 1859779) (lf 1859779)) (node (lf 1117024664621465828) (lf 806241100255068180) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10182981059645553156114) (lf 3440955) (lf 108861583835156) (lf 10182981059645553156114)) (node (lf 104465350049934) (lf 1117010368419266646) (lf 104465350049934) (lf 104465350049934)) (node (lf 14295916691) (lf 9371729708147047514152) (lf 14295916691) (lf 14295916691)) (node (lf 132507057856689) (lf 14898937907) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 102815008792731) (lf 3309935) (lf 8560289133987883630618) (lf 102815008792731)) (node (lf 4362543157) (lf 123155906297886) (lf 4362543157) (lf 4362543157)) (node (lf 139103322218653) (lf 1080989266438127716) (lf 139103322218653) (lf 139103322218653)) (node (lf 13872528070710259515448) (lf 87970057289736) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 52228882915343) (lf 94568201674776) (lf 127555966140476) (lf 52228882915343)) (node (lf 139100905971885) (lf 138552693194836) (lf 139100905971885) (lf 139100905971885)) (node (lf 6913040483) (lf 9372026978707803340900) (lf 6913040483) (lf 6913040483)) (node (lf 1153061709118619838) (lf 8707556834106585333772) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 83572078723204) (lf 3293461) (lf 8117459183229922230286) (lf 83572078723204)) (node (lf 89464347826477860678582280) (lf 1135014320159031342) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 860241) (lf 9150539909450900865052) (lf 860241) (lf 860241)) (node (lf 132507057873125) (lf 1112511164086730778) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 7822230220957683957892) (lf 3227973) (lf 140747421515796) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 1080990367493259366) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104422856248672278) (lf 9298167911833444024360) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056437) (lf 1153057309057876060) (lf 2056437) (lf 2056437))) (node (node (lf 51129237069845) (lf 3391869) (lf 8191246169420499304480) (lf 51129237069845)) (node (lf 12416524441) (lf 138549740404776) (lf 12416524441) (lf 12416524441)) (node (lf 69825364451415) (lf 9150611976940543574062) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980599019) (lf 8117459179931387346952) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592719) (lf 878300893853155356) (lf 140750776959046) (lf 122608365592719)) (node (lf 8523341871) (lf 136355548954736) (lf 8523341871) (lf 8523341871)) (node (lf 134706081112293) (lf 1112497968739041288) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590881) (lf 103363488743436) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 918828891447050372) (lf 3178785) (lf 8707854072781503954958) (lf 918828891447050372)) (node (lf 19998916654) (lf 1080971125435793466) (lf 19998916654) (lf 19998916654)) (node (lf 1053962173263921290) (lf 9372062967922403770396) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 9298226494919463764140) (lf 999897535378866224) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7895918115861830975622) (lf 3359063) (lf 8560009910810986151962) (lf 7895918115861830975622)) (node (lf 1532083) (lf 92369177608216) (lf 1532083) (lf 1532083)) (node (lf 8255135771) (lf 1116988376643207214) (lf 8255135771) (lf 8255135771)) (node (lf 8389599349) (lf 6493893499862860808200) (lf 8389599349) (lf 8389599349))) (node (node (lf 88521223397517) (lf 11275427880) (lf 8707854082677108604960) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 116559910174766) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1144037465621479582) (lf 9150539925943575281722) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 114852675792889672658419804) (lf 8191345235418162102280) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 53330676293657) (lf 837756401438113822) (lf 8191345275000580702288) (lf 53330676293657)) (node (lf 35737953509409) (lf 7822284261949826400280) (lf 35737953509409) (lf 35737953509409)) (node (lf 1108012517094375590) (lf 720652909616037900) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 141304358969569) (lf 120955675049996) (lf 141304358969569) (lf 141304358969569)))))) (node (node (node (node (node (lf 1106053) (lf 141304224751857) (lf 8191345237617185357836) (lf 1106053)) (node (lf 10625756967207516209176) (lf 1080971123556745246) (lf 9445732879214366670928) (lf 10625756967207516209176)) (node (lf 96718788228421268288176160) (lf 7822131141761518780444) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 57731273498665) (lf 891811141905858572) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1216014782356905990) (lf 3195173) (lf 9445777878926756741134) (lf 1216014782356905990)) (node (lf 130304007577741) (lf 1144021520219095098) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738445) (lf 954857689606422558) (lf 14832738445) (lf 14832738445)) (node (lf 8523751471) (lf 12617932860) (lf 8523751471) (lf 8523751471))) (node (node (lf 10330320810210796666888) (lf 3244381) (lf 8117360110635189665818) (lf 10330320810210796666888)) (node (lf 93091568025198314593337364) (lf 116558433779736) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070931) (lf 1135006073687605300) (lf 14967070931) (lf 14967070931)) (node (lf 8389566549) (lf 8117206978352254140424) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506572230805) (lf 13087653934) (lf 9445795903220870905888) (lf 121506572230805)) (node (lf 33539064504349) (lf 138550143057966) (lf 33539064504349) (lf 33539064504349)) (node (lf 70925010329693) (lf 9371900858127027437632) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224768221) (lf 9445732839631948070920) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 9463472261) (lf 3162371) (lf 8707529813608332689422) (lf 9463472261)) (node (lf 1008911880453062808) (lf 1144021519011135528) (lf 9445732885811436437596) (lf 1008911880453062808)) (node (lf 141300197695665) (lf 783720903631814684) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121032745) (lf 9529876494) (lf 8121032745) (lf 8121032745))) (node (node (lf 10403111059) (lf 3326257) (lf 8707583860102396117012) (lf 10403111059)) (node (lf 385063) (lf 1008922877850550356) (lf 385063) (lf 385063)) (node (lf 7584096337) (lf 837764099965665320) (lf 7584096337) (lf 7584096337)) (node (lf 8657969201) (lf 13959299123) (lf 8657969201) (lf 8657969201))) (node (node (lf 828750302635278472) (lf 3539303) (lf 8707800036183045177370) (lf 828750302635278472)) (node (lf 2023609) (lf 136349911810076) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441861204) (lf 1080980470345105492) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 991351) (lf 7305604282303086018568) (lf 991351) (lf 991351))) (node (node (lf 8117414157133615939732) (lf 15436636262) (lf 8191345257408394657840) (lf 8117414157133615939732)) (node (lf 139100906021045) (lf 116561118134336) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345490593) (lf 9371972933313251541088) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445872513900345131196) (lf 8191020978444014092300) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208351879) (lf 3326221) (lf 9445453619753585475598) (lf 11208351879)) (node (lf 11745419427) (lf 138550008963196) (lf 11745419427) (lf 11745419427)) (node (lf 6912794631) (lf 9371756723147742019612) (lf 6912794631) (lf 6912794631)) (node (lf 1117024664621449384) (lf 806241100657721370) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 86321931657349) (lf 3244349) (lf 9445624759837960749076) (lf 86321931657349)) (node (lf 62126769446953) (lf 1080987068958376032) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 9297969753449839362088) (lf 1744981) (lf 1744981)) (node (lf 141303419314353) (lf 15570231400) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 8043492070650799079562) (lf 3252619) (lf 8117360113933724549152) (lf 8043492070650799079562)) (node (lf 8120705081) (lf 139648580960286) (lf 8120705081) (lf 8120705081)) (node (lf 8265136760400524181660) (lf 1144046258291196016) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 1153058410315284712) (lf 96766150443016) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 105014166282395) (lf 1008913529116033048) (lf 8707908141265799938108) (lf 105014166282395)) (node (lf 9298023808194401697948) (lf 126458870415456) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504007331) (lf 9372081028500401651824) (lf 15504007331) (lf 15504007331)) (node (lf 70927023841401) (lf 87970325725196) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1155211) (lf 3473689) (lf 8191291195521168441358) (lf 1155211)) (node (lf 128105521225897) (lf 1008913530995081268) (lf 128105521225897) (lf 128105521225897)) (node (lf 745551) (lf 8855446047466539712540) (lf 745551) (lf 745551)) (node (lf 139104127639725) (lf 12013797408) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838675991) (lf 3162443) (lf 8560289130689348747284) (lf 5838675991)) (node (lf 864788446912544936) (lf 1135039056821846128) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1108007568553951430) (lf 8855473075661373751336) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023651) (lf 1153049059969204328) (lf 2023651) (lf 2023651))) (node (node (lf 33537319477269) (lf 3383707) (lf 8117504229121800667168) (lf 33537319477269)) (node (lf 4094124059) (lf 12886310976) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424664121374) (lf 9372026949020989390894) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 17114816699) (lf 114358336749576) (lf 17114816699) (lf 17114816699))) (node (node (lf 8191210140627843072142) (lf 963877533110681628) (lf 8560289158177139441734) (lf 8191210140627843072142)) (node (lf 17114341567) (lf 139654889193596) (lf 17114341567) (lf 17114341567)) (node (lf 134156258156770) (lf 990890333439754248) (lf 134156258156770) (lf 134156258156770)) (node (lf 70926621089889) (lf 8117459182130410602508) (lf 70926621089889) (lf 70926621089889))))) (node (node (node (node (lf 1597573) (lf 141304224686273) (lf 9445732841830971326476) (lf 1597573)) (node (lf 106113677910169) (lf 1135014319085289502) (lf 122060555403356) (lf 106113677910169)) (node (lf 106115691421857) (lf 8855148809891132719132) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121032807) (lf 9396215820) (lf 8121032807) (lf 8121032807))) (node (node (lf 96217938911367) (lf 3375401) (lf 7305604288900155785236) (lf 96217938911367)) (node (lf 129754184654988) (lf 1026927930309902400) (lf 129754184654988) (lf 129754184654988)) (node (lf 6376005711) (lf 9297942726354516951070) (lf 6376005711) (lf 6376005711)) (node (lf 1648379043114500142) (lf 1112516663926652988) (lf 1648379043114500142) (lf 1648379043114500142))) (node (node (lf 10330428900450345582600) (lf 3162463) (lf 8117414153830718210074) (lf 10330428900450345582600)) (node (lf 846777897163571348) (lf 139648178307096) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16846119067) (lf 1116994973712973882) (lf 16846119067) (lf 16846119067)) (node (lf 7852433461) (lf 9445372551661757775880) (lf 7852433461) (lf 7852433461))) (node (node (lf 88521223348365) (lf 13087752250) (lf 8117459201921619902512) (lf 88521223348365)) (node (lf 68723839311925) (lf 123157382692916) (lf 68723839311925) (lf 68723839311925)) (node (lf 70925010329633) (lf 9371954901322555981888) (lf 70925010329633) (lf 70925010329633)) (node (lf 139105067049149) (lf 6493893502061884063756) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1105927) (lf 3318163) (lf 7305604285601620901902) (lf 1105927)) (node (lf 19596214312) (lf 102266125246522) (lf 8707908159957497610334) (lf 19596214312)) (node (lf 9445602264933595545776) (lf 954857689472204828) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 136905372803303) (lf 990890333842407438) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 29138736029715) (lf 3359031) (lf 8117360107336654782484) (lf 29138736029715)) (node (lf 97318524477583) (lf 1117009268907638868) (lf 97318524477583) (lf 97318524477583)) (node (lf 15034097868) (lf 1026915284315570216) (lf 15034097868) (lf 15034097868)) (node (lf 62129722695729) (lf 999913474472263760) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 32437539397651) (lf 3260781) (lf 127553684439066) (lf 32437539397651)) (node (lf 1564839) (lf 11544018974) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441811996) (lf 1008923975818674262) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2040055) (lf 8191047997842755108872) (lf 2040055) (lf 2040055))) (node (node (lf 1302559) (lf 16644595832) (lf 8117459208518689669180) (lf 1302559)) (node (lf 106115557138605) (lf 136352327729216) (lf 106115557138605) (lf 106115557138605)) (node (lf 141302345375905) (lf 9372026976508780085344) (lf 141302345375905) (lf 141302345375905)) (node (lf 9445872510601273245884) (lf 6936669403027247153164) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1122313) (lf 3260687) (lf 8117360104038119899150) (lf 1122313)) (node (lf 15503515783) (lf 878300895061114926) (lf 15503515783) (lf 15503515783)) (node (lf 126457193447558) (lf 9371783744745506291740) (lf 126457193447558) (lf 126457193447558)) (node (lf 1941613) (lf 891811142845382682) (lf 1941613) (lf 1941613))) (node (node (lf 117110136316053) (lf 3375425) (lf 8560226080294565445652) (lf 117110136316053)) (node (lf 1369155863667154990) (lf 1135030264486920288) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 134705007206549) (lf 9150422822457658785832) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011597586608) (lf 17181335680) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 1286173) (lf 3449251) (lf 8117414157129253093408) (lf 1286173)) (node (lf 12953526453) (lf 105564391079976) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976408625308) (lf 8412580084404233699374) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1153058410315186360) (lf 7305757404690416893960) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606352326799) (lf 1144021517937393688) (lf 8560226107782356140102) (lf 122606352326799)) (node (lf 1564735) (lf 139653010145376) (lf 1564735) (lf 1564735)) (node (lf 827491) (lf 806225706286743560) (lf 827491) (lf 827491)) (node (lf 70927023808625) (lf 8707583855704349605900) (lf 70927023808625) (lf 70927023808625)))) (node (node (node (lf 17985404941) (lf 3244315) (lf 120955809267726) (lf 17985404941)) (node (lf 1044936280432255142) (lf 1116999922052169780) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1925325) (lf 9150611967044938924060) (lf 1925325) (lf 1925325)) (node (lf 139104396091565) (lf 1153057305031344160) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893319) (lf 3293515) (lf 9445777882225291624468) (lf 10268893319)) (node (lf 1080969475564880040) (lf 1135043458626453624) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9076798001593970114710) (lf 9298275998224501112872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056403) (lf 7305541231908302716936) (lf 2056403) (lf 2056403))) (node (node (lf 51131384602653) (lf 3277185) (lf 120957017227296) (lf 51131384602653)) (node (lf 105016045559963) (lf 15302230116) (lf 105016045559963) (lf 105016045559963)) (node (lf 140202833862871) (lf 8855446060660679245876) (lf 140202833862871) (lf 140202833862871)) (node (lf 2072701) (lf 8707800026287440527368) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793629) (lf 1080971123422527516) (lf 9445777909713082318918) (lf 53328528793629)) (node (lf 12819226783) (lf 8264843990133075312664) (lf 12819226783) (lf 12819226783)) (node (lf 108203214755541699262988326) (lf 1112516660436992008) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 116061638510497148659695712) (lf 9445624755439914237964) (lf 116061638510497148659695712) (lf 116061638510497148659695712))))) (node (node (node (node (lf 1597575) (lf 141303956119745) (lf 5903624714399380570126) (lf 1597575)) (node (lf 123705863938201) (lf 107213927809064) (lf 127558247841886) (lf 123705863938201)) (node (lf 141300197744801) (lf 6641584557038233780252) (lf 141300197744801) (lf 141300197744801)) (node (lf 7584161893) (lf 999897532962947084) (lf 7584161893) (lf 7584161893))) (node (node (lf 783713206178758790) (lf 3195179) (lf 8191048004439824875540) (lf 783713206178758790)) (node (lf 1433647) (lf 1116998270033264704) (lf 1433647) (lf 1433647)) (node (lf 647239) (lf 8855446048566051340318) (lf 647239) (lf 647239)) (node (lf 7584194665) (lf 16577511494) (lf 7584194665) (lf 7584194665))) (node (node (lf 88520954912905) (lf 3342687) (lf 108861986488346) (lf 88520954912905)) (node (lf 1098981675319574676) (lf 95667980976156) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332555816989) (lf 1080969475228827712) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712114357) (lf 7674512142180183867400) (lf 16712114357) (lf 16712114357))) (node (node (lf 121506840682637) (lf 14228676692) (lf 8117504237917893689392) (lf 121506840682637)) (node (lf 11658900736126696767516) (lf 105565599039546) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 70925010214945) (lf 9298276011418640646208) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224653533) (lf 8190993956846249820172) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1543626759) (lf 3178761) (lf 9445426598155821203470) (lf 1543626759)) (node (lf 1368103) (lf 117659288035414) (lf 1368103) (lf 1368103)) (node (lf 9445602263833815416992) (lf 1080958479038808092) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 132506789388457) (lf 1062947927880466446) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801187861) (lf 3506487) (lf 8117414150532183326740) (lf 46732801187861)) (node (lf 96768768655502) (lf 1008923977362178134) (lf 96768768655502) (lf 96768768655502)) (node (lf 5839167571) (lf 8412499016312405999656) (lf 5839167571) (lf 5839167571)) (node (lf 70926083956785) (lf 14764703795) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10404369013426501156891) (lf 3211631) (lf 8560280126788628873242) (lf 10404369013426501156891)) (node (lf 2023591) (lf 105563719991326) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 1135030262943416416) (lf 139103322218709) (lf 139103322218709)) (node (lf 2039929) (lf 6936696422425988169736) (lf 2039929) (lf 2039929))) (node (node (lf 52229017165839) (lf 17047249022) (lf 114361826410556) (lf 52229017165839)) (node (lf 139101174472877) (lf 125358553464916) (lf 139101174472877) (lf 139101174472877)) (node (lf 9445746397716005126304) (lf 8855473108646722584676) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 141304358985951) (lf 8117261023746805940236) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 92919001325703) (lf 3195157) (lf 103363622961166) (lf 92919001325703)) (node (lf 7046832169) (lf 1035935128356700206) (lf 7046832169) (lf 7046832169)) (node (lf 581641) (lf 8265096193911231774748) (lf 581641) (lf 581641)) (node (lf 200119438671981) (lf 16577151002) (lf 200119438671981) (lf 200119438671981))) (node (node (lf 7822122132367603810436) (lf 3547567) (lf 122055723565076) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 1117018065000661092) (lf 132503030849709) (lf 132503030849709)) (node (lf 1098999269653364884) (lf 8855301938875533361192) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 958547) (lf 1062970470351863900) (lf 958547) (lf 958547))) (node (node (lf 51129505521691) (lf 3187075) (lf 7674737335355692335136) (lf 51129505521691)) (node (lf 12953526441) (lf 126455112319016) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 9371810776238875213870) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523833435) (lf 8560136001704948105224) (lf 8523833435) (lf 8523833435))) (node (node (lf 122606218076303) (lf 107213927710748) (lf 122059079008326) (lf 122606218076303)) (node (lf 8523358271) (lf 139653278580836) (lf 8523358271) (lf 8523358271)) (node (lf 893029) (lf 806241099449761800) (lf 893029) (lf 893029)) (node (lf 70927023743041) (lf 8117360102938608271372) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 95118293049477) (lf 3490077) (lf 140747018862606) (lf 95118293049477)) (node (lf 1044936280432255112) (lf 1008913531397734458) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1925339) (lf 9150666010240467468316) (lf 1925339) (lf 1925339)) (node (lf 9298240007368016167084) (lf 16577331248) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671546503) (lf 3293521) (lf 7674566195271317061658) (lf 10671546503)) (node (lf 483379) (lf 1144052856904466556) (lf 483379) (lf 483379)) (node (lf 6376087635) (lf 1026916384095633454) (lf 6376087635) (lf 6376087635)) (node (lf 1728691) (lf 8190984947447971807240) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569869) (lf 13087506460) (lf 140748226822176) (lf 51131384569869)) (node (lf 1126004373065261234) (lf 17047060606) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699579551) (lf 9371810782835944980538) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926889361469) (lf 127552476479496) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 35736342732825) (lf 1135014318951071772) (lf 127557308317776) (lf 35736342732825)) (node (lf 35738221944865) (lf 1080958478770372632) (lf 35738221944865) (lf 35738221944865)) (node (lf 1108013067185963174) (lf 806225706555179020) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141304359002337) (lf 8560226075896518934540) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1335443) (lf 9482770506747171569856) (lf 7674512145478718750734) (lf 1335443)) (node (lf 1008894837821505688) (lf 1026927928699289640) (lf 140753058660456) (lf 1008894837821505688)) (node (lf 106115557105825) (lf 8486258964412544385052) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258153) (lf 891811142040076302) (lf 7047258153) (lf 7047258153))) (node (node (lf 5570256915) (lf 3326251) (lf 7674566191972782178324) (lf 5570256915)) (node (lf 26941189316623) (lf 1144019867797536832) (lf 26941189316623) (lf 26941189316623)) (node (lf 647183) (lf 9372026940224896368670) (lf 647183) (lf 647183)) (node (lf 8657969257) (lf 1044943977214443590) (lf 8657969257) (lf 8657969257))) (node (node (lf 6789122479188201341064) (lf 3514795) (lf 114359544709146) (lf 6789122479188201341064)) (node (lf 1515699) (lf 116558702215196) (lf 1515699) (lf 1515699)) (node (lf 68725987057749) (lf 963886880033259604) (lf 68725987057749) (lf 68725987057749)) (node (lf 16443547861) (lf 8559955857719852957704) (lf 16443547861) (lf 16443547861))) (node (node (lf 121508719730837) (lf 15033983072) (lf 122057602613296) (lf 121508719730837)) (node (lf 106115557187757) (lf 131953878499386) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345490653) (lf 9298239993616737894484) (lf 141302345490653) (lf 141302345490653)) (node (lf 139104664527037) (lf 7305577262904345001996) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 7674566188674247294990) (lf 10134560903)) (node (lf 11342766243) (lf 131952939196528) (lf 11342766243) (lf 11342766243)) (node (lf 827477) (lf 7822203199355556839452) (lf 827477) (lf 827477)) (node (lf 9150666052579048063144) (lf 891811142442729492) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10182981059645553180693) (lf 3506491) (lf 8117459186528457113620) (lf 10182981059645553180693)) (node (lf 1450033) (lf 1135024766928781398) (lf 1450033) (lf 1450033)) (node (lf 14698602707) (lf 6862999535715749363752) (lf 14698602707) (lf 14698602707)) (node (lf 141303419347153) (lf 14899634270) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 120407194837147) (lf 3342703) (lf 8707863086577828479002) (lf 120407194837147)) (node (lf 3825639449) (lf 125354929586206) (lf 3825639449) (lf 3825639449)) (node (lf 121510330736797) (lf 1117018063457157220) (lf 121510330736797) (lf 121510330736797)) (node (lf 13872496543863466164280) (lf 8117288043145546956808) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 86441664369572614550798358) (lf 878297595049787416) (lf 129754989428796) (lf 86441664369572614550798358)) (node (lf 139100905971869) (lf 139652204838996) (lf 139100905971869) (lf 139100905971869)) (node (lf 15504023779) (lf 9150666050922397696102) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 6493974566855176880140) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 92368171745412) (lf 3326229) (lf 8560181040999756775438) (lf 92368171745412)) (node (lf 97318121824393) (lf 1144021519413788718) (lf 97318121824393) (lf 97318121824393)) (node (lf 663561) (lf 9298113862040845713436) (lf 663561) (lf 663561)) (node (lf 139104396091627) (lf 1062947928685772826) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7822230220957885309060) (lf 3260741) (lf 8191345242015231868948) (lf 7822230220957885309060)) (node (lf 106114751766697) (lf 1117019164512288870) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104419007622332438) (lf 8486529186987256873000) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007267) (lf 1062971569863491678) (lf 2007267) (lf 2007267))) (node (node (lf 33537051025421) (lf 3416479) (lf 8560181050895361425440) (lf 33537051025421)) (node (lf 16711622825) (lf 139649252048936) (lf 16711622825) (lf 16711622825)) (node (lf 52232909938719) (lf 9371972905825460846638) (lf 52232909938719) (lf 52232909938719)) (node (lf 16980599003) (lf 8191246156226359771144) (lf 16980599003) (lf 16980599003))) (node (node (lf 7010483411371519295630) (lf 837755301926486044) (lf 8191345269503022563398) (lf 7010483411371519295630)) (node (lf 8523341855) (lf 138554572243056) (lf 8523341855) (lf 8523341855)) (node (lf 1099008067021611234) (lf 936847137911209992) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889590849) (lf 8117414146134136815628) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 918828892453707914) (lf 3211553) (lf 9445723835731228196878) (lf 918828892453707914)) (node (lf 2441274) (lf 1116994971498381370) (lf 2441274) (lf 2441274)) (node (lf 14832771277) (lf 9372080982320913285148) (lf 14832771277) (lf 14832771277)) (node (lf 9298240007367613317292) (lf 1044933531652653104) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1253401) (lf 3408215) (lf 8707583863400931000346) (lf 1253401)) (node (lf 1466531) (lf 11543969816) (lf 1466531) (lf 1466531)) (node (lf 14967087323) (lf 837768498280611892) (lf 14967087323) (lf 14967087323)) (node (lf 8121131109) (lf 6936615357632695353352) (lf 8121131109) (lf 8121131109))) (node (node (lf 103914654638235) (lf 13087604776) (lf 9445723845626832846880) (lf 103914654638235)) (node (lf 1548349) (lf 117659421818926) (lf 1548349) (lf 1548349)) (node (lf 1144037465621446814) (lf 9371954898024021098554) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 114852675792889672658419772) (lf 8560280116893024223240) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10625612834976808796184) (lf 864777999202385950) (lf 8560280156475442823248) (lf 10625612834976808796184)) (node (lf 70922862469153) (lf 8855301930079440338968) (lf 70922862469153) (lf 70922862469153)) (node (lf 1908841) (lf 1112477078286237708) (lf 1908841) (lf 1908841)) (node (lf 141304358969537) (lf 122055186694156) (lf 141304358969537) (lf 141304358969537)))))) (node (node (node (node (node (lf 1138821) (lf 141304224751841) (lf 8560280119092047478796) (lf 1138821)) (node (lf 88521357631641) (lf 1116979578335592478) (lf 8707908152260916215888) (lf 88521357631641)) (node (lf 96718788228421268019740704) (lf 7895918118056491204636) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 66528037642343) (lf 936847138179645452) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1216014783430647814) (lf 3227941) (lf 9445795893325266255886) (lf 1216014783430647814)) (node (lf 130304812884109) (lf 954870336271843392) (lf 130304812884109) (lf 130304812884109)) (node (lf 15906480269) (lf 963864888861179934) (lf 15906480269) (lf 15906480269)) (node (lf 7583948847) (lf 16577429564) (lf 7583948847) (lf 7583948847))) (node (node (lf 10330428900450345598996) (lf 3277149) (lf 8191147086930162090010) (lf 10330428900450345598996)) (node (lf 103916265447573) (lf 125354526933016) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846151899) (lf 864793394579767354) (lf 16846151899) (lf 16846151899)) (node (lf 8389566517) (lf 8190993954647226564616) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914386186381) (lf 12080734260) (lf 103365904662576) (lf 103914386186381)) (node (lf 68723570860085) (lf 102266661453876) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332690051105) (lf 8855446067257749012544) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224768189) (lf 8707908112678497615880) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 10000343173) (lf 3195139) (lf 9445399576558056931342) (lf 10000343173)) (node (lf 15235080355) (lf 95669055479854) (lf 8707908158857985982556) (lf 15235080355)) (node (lf 141300197695649) (lf 810742501396086812) (lf 141300197695649) (lf 141300197695649)) (node (lf 132506789404901) (lf 12013649934) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161240211) (lf 3375413) (lf 9445453623052120358932) (lf 14161240211)) (node (lf 4228243471) (lf 1026937276360065108) (lf 4228243471) (lf 4228243471)) (node (lf 1513271053890756686) (lf 864785697729937448) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 7583965233) (lf 13960110160) (lf 7583965233) (lf 7583965233))) (node (node (lf 828750302635262088) (lf 3178861) (lf 9445669799132769419290) (lf 828750302635262088)) (node (lf 1564851) (lf 138548935098396) (lf 1564851) (lf 1564851)) (node (lf 12839366271999406669852) (lf 1117009267364134996) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1040503) (lf 7674539163777948139528) (lf 1040503) (lf 1040503))) (node (node (lf 8117414157133615939724) (lf 16107266160) (lf 8560289146082511536176) (lf 8117414157133615939724)) (node (lf 103916399599773) (lf 123158187999296) (lf 103916399599773) (lf 103916399599773)) (node (lf 141302345474257) (lf 9371981940512506298464) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445872513900345000124) (lf 8559955859918876213260) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3162383) (lf 7305703364793423233038) (lf 13355835527)) (node (lf 15503515811) (lf 138551552737404) (lf 15503515811) (lf 15503515811)) (node (lf 127008023044231) (lf 8264979100320919928860) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726115) (lf 846775146571595802) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516339658901) (lf 3309885) (lf 114359142055956) (lf 99516339658901)) (node (lf 1369129474381430824) (lf 1117015862219309152) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 6241820693) (lf 9371756729744811786280) (lf 6241820693) (lf 6241820693)) (node (lf 132506789224625) (lf 16577790056) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 8043618172539944263818) (lf 3375481) (lf 8560081971703559094304) (lf 8043618172539944263818)) (node (lf 3825541145) (lf 11544100904) (lf 3825541145) (lf 3825541145)) (node (lf 9298167940976811344028) (lf 1135043457082949752) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445854497302812360888) (lf 8117360100739585015816) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 122606352326811) (lf 1026927927625547800) (lf 114362497499206) (lf 122606352326811)) (node (lf 9298023808194401632412) (lf 131956428636256) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15772442787) (lf 1466487) (lf 15772442787) (lf 15772442787)) (node (lf 70927023841393) (lf 8117288045344570212364) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 1171595) (lf 3522841) (lf 8560226076996030562318) (lf 1171595)) (node (lf 128104984289417) (lf 1026927929504596020) (lf 128104984289417) (lf 128104984289417)) (node (lf 22146662478) (lf 9150593952646429409308) (lf 22146662478) (lf 22146662478)) (node (lf 139104396091621) (lf 16577200160) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838725143) (lf 3195211) (lf 8707863083279293595668) (lf 5838725143)) (node (lf 8855301943827497320616) (lf 1135039060579942512) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1108007568553951382) (lf 9150620980841263448104) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023635) (lf 1153051258992459884) (lf 2023635) (lf 2023635))) (node (node (lf 51129505521685) (lf 3408255) (lf 8191291205416773091360) (lf 51129505521685)) (node (lf 4228341787) (lf 14228488276) (lf 4228341787) (lf 4228341787)) (node (lf 105785658228184424395685918) (lf 9298276001523035996206) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 16846250171) (lf 8117504215927661133832) (lf 16846250171) (lf 16846250171))) (node (node (lf 8191210140077751713934) (lf 1008892087766876188) (lf 8707863110767084290118) (lf 8191210140077751713934)) (node (lf 12819325103) (lf 6641530511643681980440) (lf 12819325103) (lf 12819325103)) (node (lf 134156258181349) (lf 1112510063367127048) (lf 134156258181349) (lf 134156258181349)) (node (lf 70926621089857) (lf 8191246158425383026700) (lf 70926621089857) (lf 70926621089857))))) (node (node (node (node (lf 1138823) (lf 141304224555201) (lf 9445777877827245113356) (lf 1138823)) (node (lf 123705863954585) (lf 1144001176099864606) (lf 127558113624156) (lf 123705863954585)) (node (lf 141300197744829) (lf 9297870667660967264284) (lf 141300197744829) (lf 141300197744829)) (node (lf 66527500754985) (lf 16577036300) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 86871016292486) (lf 3457321) (lf 7674539170375017906196) (lf 86871016292486)) (node (lf 1062952877965025420) (lf 1035935129564659776) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 663631) (lf 8265006123018195828766) (lf 663631) (lf 663631)) (node (lf 1648386740366983214) (lf 936857586157355078) (lf 1648386740366983214) (lf 1648386740366983214))) (node (node (lf 88520954929301) (lf 3211615) (lf 8560136011600552755226) (lf 88520954929301)) (node (lf 1098981675520925874) (lf 86871887822876) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 9224371956933029675162) (lf 1135009372222488634) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980582645) (lf 5903624711100845686792) (lf 16980582645) (lf 16980582645))) (node (node (lf 103914654638229) (lf 12886040640) (lf 8560181059691454447664) (lf 103914654638229)) (node (lf 68723839311901) (lf 125356405981236) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010313297) (lf 9150666030031676768320) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224719085) (lf 7305550241306580729868) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 7674539167076483022862) (lf 1006706695)) (node (lf 19596607528) (lf 105564660129856) (lf 9445777922907221852254) (lf 19596607528)) (node (lf 9445602264933595545760) (lf 1008900885000749084) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789404841) (lf 1112510063769780238) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29139004497941) (lf 3408183) (lf 8191147083631627206676) (lf 29139004497941)) (node (lf 105015240155279) (lf 1135023663659057236) (lf 105015240155279) (lf 105015240155279)) (node (lf 16107839692) (lf 1035922483570327592) (lf 16107839692) (lf 16107839692)) (node (lf 70926084186193) (lf 1044949474772582480) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 50031738724379) (lf 3309933) (lf 129752707727386) (lf 50031738724379)) (node (lf 1564823) (lf 95668115193886) (lf 1564823) (lf 1564823)) (node (lf 123709890978005) (lf 1144031964640034902) (lf 123709890978005) (lf 123709890978005)) (node (lf 2089207) (lf 8559982879317617229832) (lf 2089207) (lf 2089207))) (node (node (lf 18144022454287) (lf 16912572540) (lf 8191246184813662093372) (lf 18144022454287)) (node (lf 106115557138589) (lf 138551351017536) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564942032) (lf 9298276029010826690656) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 2089087) (lf 7305604284502109274124) (lf 2089087) (lf 2089087)))) (node (node (node (lf 22541666164743) (lf 3293455) (lf 8191147080333092323342) (lf 22541666164743)) (node (lf 8486285992611741450374) (lf 878307492130979886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 7822284264148849655836) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930661) (lf 936847139119169562) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 99516339626117) (lf 3408193) (lf 8707800032884510294036) (lf 99516339626117)) (node (lf 11216124835161333678120) (lf 1144037463741677664) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 134155184283858) (lf 9297996775047603634216) (lf 134155184283858) (lf 134155184283858)) (node (lf 1085497268139327664) (lf 17181892736) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 18143888236565) (lf 3473785) (lf 8191201133424225517600) (lf 18143888236565)) (node (lf 12416622761) (lf 116559507521576) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 8486367060699206123566) (lf 1826911) (lf 1826911)) (node (lf 2056315) (lf 103363220307976) (lf 2056315) (lf 2056315))) (node (node (lf 122608365609119) (lf 711654512359882780) (lf 8707800060372300988486) (lf 122608365609119)) (node (lf 4362592315) (lf 126459138850916) (lf 4362592315) (lf 4362592315)) (node (lf 7315726437) (lf 806229004821676040) (lf 7315726437) (lf 7315726437)) (node (lf 70927023808609) (lf 9445453618654073847820) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2195469) (lf 3277083) (lf 122055320911886) (lf 2195469)) (node (lf 1044931881915957384) (lf 1144021519816441908) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1679499) (lf 9371972895929856196636) (lf 1679499) (lf 1679499)) (node (lf 139104127590573) (lf 891811144321777712) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14429659287) (lf 3342667) (lf 6493974574551758274586) (lf 14429659287)) (node (lf 1080969475564863656) (lf 1144050654123114616) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1794139) (lf 9372062974519473537064) (lf 1794139) (lf 1794139)) (node (lf 2056371) (lf 7674476113383164837896) (lf 2056371) (lf 2056371))) (node (node (lf 33537050976269) (lf 10201686040) (lf 122056528871456) (lf 33537050976269)) (node (lf 138001394393243) (lf 16107536496) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 9298185932829023305780) (lf 123710025162911) (lf 123710025162911)) (node (lf 70926889558109) (lf 9445669789237164769288) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 35736342749209) (lf 1116978478823964700) (lf 9445795924111591833670) (lf 35736342749209)) (node (lf 17114325167) (lf 9371648634557661675544) (lf 17114325167) (lf 17114325167)) (node (lf 128108608643271) (lf 1062947927477813256) (lf 128108608643271) (lf 128108608643271)) (node (lf 116061638510497148122693696) (lf 114358605185036) (lf 116061638510497148122693696) (lf 116061638510497148122693696))))) (node (node (node (node (lf 1204363) (lf 141303419248833) (lf 6493920524759159963662) (lf 1204363)) (node (lf 123708011454621) (lf 878307491728326696) (lf 129757271130206) (lf 123708011454621)) (node (lf 106115557171377) (lf 6862945485923151052828) (lf 106115557171377) (lf 106115557171377)) (node (lf 62129454227497) (lf 1112511163147206668) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1204243) (lf 3244331) (lf 8559982885914686996500) (lf 1204243)) (node (lf 3288719399) (lf 1116999922857476160) (lf 3288719399) (lf 3288719399)) (node (lf 5302181903) (lf 9371954882630858309662) (lf 5302181903) (lf 5302181903)) (node (lf 8657969261) (lf 990900775847247923) (lf 8657969261) (lf 8657969261))) (node (node (lf 101715631349909) (lf 3375457) (lf 8117459189826991996954) (lf 101715631349909)) (node (lf 516153) (lf 98966515908636) (lf 516153) (lf 516153)) (node (lf 68725718605909) (lf 1116998272247857216) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549861) (lf 81372987424776) (lf 16980549861) (lf 16980549861))) (node (node (lf 121508719763613) (lf 14362435670) (lf 8191291214212866113584) (lf 121508719763613)) (node (lf 11658900734477227950108) (lf 116560715481146) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 12987084341976450695200) (lf 9372062987713613070400) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653501) (lf 5682263784414951669772) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 2617368583) (lf 3211529) (lf 6493974567954688507918) (lf 2617368583)) (node (lf 3154452519) (lf 123156846174304) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 1116987276057837596) (lf 1630403) (lf 1630403)) (node (lf 136904835899561) (lf 1153019920428040206) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182836931263069331474) (lf 3359035) (lf 8560136008302017871892) (lf 10182836931263069331474)) (node (lf 104465417232526) (lf 1026938375871692886) (lf 104465417232526) (lf 104465417232526)) (node (lf 14430150867) (lf 8486285992607378423848) (lf 14430150867) (lf 14430150867)) (node (lf 141303419347177) (lf 14765416540) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10404369013426366930962) (lf 3260783) (lf 8707854079378573721626) (lf 10404369013426366930962)) (node (lf 2023575) (lf 116558836432926) (lf 2023575) (lf 2023575)) (node (lf 123709890928797) (lf 1144037462198173792) (lf 123709890928797) (lf 123709890928797)) (node (lf 13872528070710259515496) (lf 7305631303900850290696) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 52228882915351) (lf 878287699444989976) (lf 120958896275516) (lf 52228882915351)) (node (lf 139101174472861) (lf 126458065109076) (lf 139101174472861) (lf 139101174472861)) (node (lf 1153045214564843680) (lf 9150621013826612281444) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304358756543) (lf 8191048000041778364428) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 92919001325701) (lf 3227925) (lf 8560136005003482988558) (lf 92919001325701)) (node (lf 7046766601) (lf 1080971124630487086) (lf 7046766601) (lf 7046766601)) (node (lf 7047094343) (lf 8412670146501176623132) (lf 7047094343) (lf 7047094343)) (node (lf 200119438647396) (lf 990890334647713818) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 7822230220957885309074) (lf 3178821) (lf 127553281785876) (lf 7822230220957885309074)) (node (lf 106114751783081) (lf 1135032463510175844) (lf 106114751783081) (lf 106114751783081)) (node (lf 134155184283796) (lf 9298023796645367906344) (lf 134155184283796) (lf 134155184283796)) (node (lf 111830139851395718072385586) (lf 1112518865097424988) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15944730714125) (lf 3219847) (lf 108862389141536) (lf 15944730714125)) (node (lf 12953526425) (lf 131952670539816) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 8855392014166615818286) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523833403) (lf 7674737322161552801800) (lf 8523833403) (lf 8523833403))) (node (node (lf 122608365592731) (lf 783712106397941788) (lf 127556637229126) (lf 122608365592731)) (node (lf 4228341791) (lf 131956831289446) (lf 4228341791) (lf 4228341791)) (node (lf 958565) (lf 846775145363636232) (lf 958565) (lf 958565)) (node (lf 70927023611969) (lf 8191147079233580695564) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 774704907278172292) (lf 3359007) (lf 8191345238716696985614) (lf 774704907278172292)) (node (lf 19998916654) (lf 1026927929907249210) (lf 19998916654) (lf 19998916654)) (node (lf 1794187) (lf 9372026939125384740892) (lf 1794187) (lf 1794187)) (node (lf 8855504637150434525356) (lf 990890336124108848) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429708439) (lf 3342673) (lf 87971265249306) (lf 14429708439)) (node (lf 417811) (lf 85772107743256) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 1035923583350390830) (lf 8255168603) (lf 8255168603)) (node (lf 9224480056518695862450) (lf 5460875831733246869512) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 85837127663781805736280084) (lf 10604339230) (lf 8191345248612301635616) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 98967723868206) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1144037465621479638) (lf 8412670162993851039802) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 68727329366109) (lf 129751499767816) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 53328528777241) (lf 94568604327966) (lf 129756331606096) (lf 53328528777241)) (node (lf 70922862567473) (lf 1144008873553674264) (lf 70922862567473) (lf 70922862567473)) (node (lf 9076843046387410583718) (lf 806229005090111500) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141304359002305) (lf 8707800028486463782924) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1597587) (lf 9482770506746634698944) (lf 81373390077966) (lf 1597587)) (node (lf 8265006124671624773784) (lf 1080971124227833896) (lf 140753327095916) (lf 8265006124671624773784)) (node (lf 141300197728433) (lf 8855193845887406506012) (lf 141300197728433) (lf 141300197728433)) (node (lf 8121098345) (lf 1112497969141694478) (lf 8121098345) (lf 8121098345))) (node (node (lf 10134659219) (lf 3178801) (lf 87970862596116) (lf 10134659219)) (node (lf 4228259887) (lf 1144021520621748288) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 9372080983420424912926) (lf 1712209) (lf 1712209)) (node (lf 7584161873) (lf 1112516664597741638) (lf 7584161873) (lf 7584161873))) (node (node (lf 720660063086346376) (lf 3539297) (lf 8117504225823265783834) (lf 720660063086346376)) (node (lf 1564857) (lf 123155772080156) (lf 1564857) (lf 1564857)) (node (lf 53332555767837) (lf 1008922876307046484) (lf 53332555767837) (lf 53332555767837)) (node (lf 16443547829) (lf 8707529810309797806088) (lf 16443547829) (lf 16443547829))) (node (node (lf 121508719730829) (lf 15301959780) (lf 127555160834096) (lf 121508719730829)) (node (lf 106115557187741) (lf 136351925076026) (lf 106115557187741) (lf 106115557187741)) (node (lf 123710025212065) (lf 9372026969911710318676) (lf 123710025212065) (lf 123710025212065)) (node (lf 139104664395965) (lf 7674512144379207122956) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 87970459942926) (lf 11208302727)) (node (lf 11745435815) (lf 131954482970736) (lf 11745435815) (lf 11745435815)) (node (lf 21744091220) (lf 8264925057125391384604) (lf 21744091220) (lf 21744091220)) (node (lf 1080992019110461608) (lf 936847138716516372) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 86321931657363) (lf 3522875) (lf 8191246162823429537812) (lf 86321931657363)) (node (lf 35737416622121) (lf 1144031966183538774) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 7084360464600666636328) (lf 14430134419) (lf 14430134419)) (node (lf 141303419347121) (lf 14899142750) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 120409073885339) (lf 3482023) (lf 8707908122574102265882) (lf 120409073885339)) (node (lf 8120639541) (lf 131951999451166) (lf 8120639541) (lf 8120639541)) (node (lf 139103053717661) (lf 1144039661221429348) (lf 139103053717661) (lf 139103053717661)) (node (lf 13872528070710259417144) (lf 8191075019440519381000) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86441664369572614550765582) (lf 878300893584719896) (lf 140750105870396) (lf 86441664369572614550765582)) (node (lf 139100905906333) (lf 123159664394326) (lf 139100905906333) (lf 139100905906333)) (node (lf 15772459235) (lf 9298276032309361573990) (lf 15772459235) (lf 15772459235)) (node (lf 1153061708849987774) (lf 6936696424625011425292) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 756688309476966532) (lf 3375385) (lf 9445624756539425865742) (lf 756688309476966532)) (node (lf 128104984289447) (lf 878307492533633076) (lf 128104984289447) (lf 128104984289447)) (node (lf 860169) (lf 8265105201110486532124) (lf 860169) (lf 860169)) (node (lf 132507057873069) (lf 1153019921233346586) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 3293509) (lf 8560280123490093989908) (lf 1237015)) (node (lf 132503030833321) (lf 1135033563021803622) (lf 132503030833321) (lf 132503030833321)) (node (lf 12618104422856248573974) (lf 8855464068462118993960) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007251) (lf 1153043562411065438) (lf 2007251) (lf 2007251))) (node (node (lf 51129237069837) (lf 3441021) (lf 8707755003485306273824) (lf 51129237069837)) (node (lf 16711622809) (lf 11678351406) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451359) (lf 9150620984139798331438) (lf 69825364451359) (lf 69825364451359)) (node (lf 16980598971) (lf 8560181037701221892104) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191075032088930599054) (lf 864776899690758172) (lf 8560280150977884684358) (lf 8191075032088930599054)) (node (lf 12953575611) (lf 139654083887216) (lf 12953575611) (lf 12953575611)) (node (lf 1099008067021611234) (lf 1112503466297262088) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 70926889525345) (lf 8560136003903971360780) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 7527046286980775231620) (lf 3277089) (lf 8560289127390813863950) (lf 7527046286980775231620)) (node (lf 19998916654) (lf 1116999922454822970) (lf 19998916654) (lf 19998916654)) (node (lf 15906513101) (lf 6641584558137745408030) (lf 15906513101) (lf 15906513101)) (node (lf 8523751527) (lf 1062947930162167856) (lf 8523751527) (lf 8523751527))) (node (node (lf 18143619768341) (lf 3490135) (lf 6936768489915630878746) (lf 18143619768341)) (node (lf 1466515) (lf 95667712540696) (lf 1466515) (lf 1466515)) (node (lf 14832853203) (lf 864790096044884020) (lf 14832853203) (lf 14832853203)) (node (lf 8121131093) (lf 7305550239107557474312) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506840682651) (lf 1409163) (lf 8707863089876363362336) (lf 121506840682651)) (node (lf 35738222026805) (lf 125356003328046) (lf 35738222026805) (lf 35738222026805)) (node (lf 1144036915530088606) (lf 9372080998813587701818) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 114852675792889672658288700) (lf 9445723832432693313544) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756950164884652056) (lf 954870333990141982) (lf 8707854109065387671632) (lf 10625756950164884652056)) (node (lf 96716463925156082222497824) (lf 8265096191712208519192) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 62129454243941) (lf 806241099718197260) (lf 62129454243941) (lf 62129454243941)) (node (lf 141304358904033) (lf 127552744914956) (lf 141304358904033) (lf 141304358904033)))))))
set_option maxRecDepth 524288 in
private def p39113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a40f4806703be153c03280eb03ba0c7c1e683e90242262c9b187b305ea0e0c4b9896712ba22e41b5937582a205547ea536380d2019c07581dd079a077c2a789b326c61c9c3a887b3119a268e4b28962932f4dbc1f981e900d201940d683d3132e1f0c9a89329034e068c1be80ab018e03244c3899306761c3418292f70801265e8d187e10f961f749b881ad0036003c9a889a7136626ac397856d08964a9c4cb918b0c5a110c4d1536fa6de4dd42ce91a326a21f843e587dd134e26cc4d5872f06be4a9c3a486390c661c544bd899f0456261a9bad36f26e725dc9b8c06900ce4dc488381af209d4dc60348067036206d4814536f83d201a4033932503be16748d187cb13654db69878a94a6d71cb41ae8746a6d313e40dd8132a6cf0cbc2195365813204ca9b1c06900ce03ac06381dd130e0fa41f1898b2466263a46cc95711b14d861f18433064607729afc13324ae20ea9aec4b709d14d6e42288cb11c14d660038017044a0ec4069535787da0ac419981dc91a7234c46a8960a6ab07a4034801b0032001c007806726a6077c2ba83f103ba4aac4cd81fb12dd4d4e4bb81f313354d464bb81ef12dd22ae4a688aaa69f02cc18248b792ca22da9a2d34514914d3629d932992e64ca44bb534b8c5e4d0a1d2c069074a4b529a4d19908a2463a9a3c98f13561f444d95345945e1f445205343848617da454c32f023920be41788a906094d062ec86f6a6234c4418252f18e5a0d74978486190c20c1299fc72d0c6e1d1a99ec72d25e14cee1f18432a6730fbc99bc23f05754cd6396835d0e1e18e43a35333819a151247dcae511f54cc638d8312a65f05cc7da532d8fb228f2991c3eb26450c161798304a6571cbc3ac87b8a65307ac4c748f992ba23e2993c2f907620d3438d831095cb25944a34a9195ca1f743ec8a9095cb2b943f38a98a6330d243929318927f26bc3ee898e911f24fc447532580d2019c2b881dea64701a4990c2fb0eca0dea98fc66d0f514c7605a851f0256424a98dc8d1129725344a5431585f20c5297fc06905f64bfa98cc25b0e7a223c49f894ea62f0be41a68310a62b19b4147531387620eec51787e9146d4c4697a8948a61f4c3c56587dd15114c3e3ed87e915314c3651b87db1489078e1f881dc83bf077c19781e2a617056c7d45309907a4c1e4ab887ca60b1c5c33385dd0dd61e8a973c3f125cd422e845815f21694c0e38d87a6906320c44695301a26a401c0a8917890c7253443152ff87be0dca973c06900ce03dc9734923927e248a97ec72d0e224be41908746a5f71cb438a83530e8d218608392f510c14be62de85f6a5ef233c97ac95d115122b63b287bc906720cc456831a9243259449052678636499c42f52f3849617e2978c70f0e8d42260b5908890cb1bbc19c410b868e096c085888f127e2192977c71f06254bb646683fea5d71cbc1f787bea5d3057c0a890a0a5cf15d40f352e585f61cbc3b286f6a5c70be4187431385f20c4a577caeb15de1f2c54a52e18fc62baa96fc96511f54b763ac87ba856f3bbc2288eec856b0ad419682b6a5b7064411252d98172237442cc93910b14b5e25b84d28f5b140c0a2430d85f20c323d4c7ad0db61ea260ccc19197e0e1466452d585f61d7c1bc52d38e6603bc25b84e6a5a31cb438892aca59f1bac2ef52cd85f60dca952c7190f55179e1e884070636499c46645e18e5a4a9221ac731048e17142fa41278bc21b742f3411f824e0c8c08f4431886a0c7c21852cb9b1a36b43f38db0a5930c7c19682709b83363c6e087cb1b854b1e0508144a58b34443e88d36a587200c1f287bca583063495fc065005201e295ec125039e0ce295dc42508260ce295cc92b11b7251446d52b7865a10b226fc72b09bd4ad62428029033601e2959c3590e99113621b844ca5631cb41ae874c84eb09d419787be89af0d541ad822289a3134436f84d6a55f1b6c37684ce84eb1cbc27386ed0f7109be137832104e94ab61ae874aa55703ac074857908ee008a954c0cd09a54a9e1af874ca54b0d7c3a552a380ce0242950c24b0b7a17d294fc7110e894a7607b857507e2139c37687bca53701bc94cc2cb252f20f44ab88a0a52b019c047809100ba016c07b83ed06b64902949c6ad248d4936032924ca5232554449528f80e214a4946c841251724e448352898072125c04252878e2e1bda416c82d113520ae41588daa50b1b04258528391be22264898888a5031e6c37b527fa4a609e293ec957112949ee1508086a4f3021c929d253112949de35c8676a4eb0a6c13c52738e1e1d22938c2550ba608ba005c013001649be133805ca4db145c32b494192ba2502443c22f110e20ae415883f00dd49ae34d8652a4d30c6c453926792ca22b2932c45523b5498e4498955107549862e7921ca4bf00e404340c587e21d64062525d9076496e4aa8846a4b3044c19c525792aa21a292ac86b24a7255c4245251855609e2927c92f1226210a926c48100f5492e41f9249928a221a923c5d10ca5491628e87050efd246e48e891aa48712d426d40c58e5e15c43fa87bc817f02fc0628022a4831cc41218338a47f0fac3b28376a47b0d5c1098120a4770f4c0f984068c2f092c2fd45ff8bfe36f430b8ce68bff17fc3028ceaa473090c2fa523781de139a91ac26504be0ce2919c33b06fe100239bc7250e6d) (ReplayFast.packedGroup 6 0x3cde461814d1f5e123c79b81d522aa120495f909b27060594846509b82a6056484d5155a2aa054c8894f37918605347d78067091e3cdc0a9816502da4e4c240808f000a01e29c9d11321724e948e4537f86c609ea461c8c3236619548aec92712aa224c93a48c39186076c0ea915d222a0fd415e92cd06ca2e545ce8ba1101a10c28aec8c3035a11949c9937f2705230e7d78f3707ea019c24788c322ba195475091cf22361204284808f0126004400a814b08f60f9c3b38374a2b3456432a48c380ce024c14a82cd1142255c46192c786ca0e528aec06722b34e744944f379f5e01ac0408067091e45549c98f37090224a40498957052a228416682cb07ee09648b0915d0d8643ce2d084b09f5f019c9cd814d1f5e45247ec815102c605ac88490b1235a07549d24faf80ce45640ea8faf21e605747e05159829a45647e08faf02ca14249638f9ca2b305340b4817502ba05bc8ac90f3274a426a9cdcfe300e2210c489892f27354f0e9c993751f812116465884490ff24e443f53c1a6fe1952451c91311464ec29dfc89312aa227a7d7c16902a63eba9dec46526ff4dfc49353bb92ae240a9dcc73309d1479e8f3936f1fcd4ede0339397000a023a9dac92d27674a2c29453b184a60b429d7c29506ca09ea9d6c4fd0af54e764ab88a127393cde81d8fc127423cda9d5c7190f494e8603293a0a75305b429453a780d24e9605087aca747019c9d0c03b011d4e7e050850902894e76166829501254e6e32a91d8a73319548f35397890a019c9cac19500f14e4e32a915ea72320f4494865500de3faa9c7d35511e94e36399872f0afd4e2623593878e661cbc2bb538586521bcc2fa5383839a0754879538182a249cc04c935e90df24e4437537f92aa21a41b281348f0f1e1c3c986f6a6df4dbc037537b8ef205d49bcc65526eb493c0384427882a109c19c537388d211bc9b8c2ff05fa008a9b7d24f0ca9106e20d8338a6db48342c8916ea6c712348ea535784b24a6a9aac91311454d360e68578a61f11448ed52f7802e0024243807ea5c309a408c805ea4e7058c036514580ba016c1ad812095e707240e5833895df01cc927865295d7244c4974ae188ea15e22b4c7630e5e1ffc2b487b8953b03cc27348ad8e5e0fac45647bd8e5e1ef2187c2fb07460c3a54cc2f9018e0d441884a9580d20dce17d837295232bbc5488a990f8a2a72548c7d10fba2bca423ca91152a2bac3f08ae0906b211c4aa88349fab1b0c2584ac7a6da4c3c9708ac694173ef40af914483cf0c8c18f81e6927f24fc4d54a0793fa282c3ee8a0695cb167c2a448ef91de119a4cbc845119623da1b9c3e906e51d263968748880328b409589f683c7078c0348ae5234626bc20082170422265c4b98977083210347ea898b05f64c8c1bd89b30dc61b6c3e2874913553f56034812b220510064d78ae52346078c23b846f00d201940038017133649cc3e4835913664c8c1f2842d270215244b985211faa44140ab8401215a25fc10683ad01a520e64a28838a4e726ac3ed899aa1ff06ec4bb474d8e5a1d32572c1e308420194144897e932f4bfc4c58069042e08444b98977071204ac87f440192ee262c095938112e5078e8a18401135e265c0f181e9076e2b942184997a6f2078c0f49273132e2b9657281e303d21fdc5449372a4e74dd4572c401135e4de40f181e9101e265e4cb8976951311dc2bd937f0aed258e5728962930f255c49441e383c607a44c393831305283e3969272930f01a4033935683c7078c4c3898f2346100423b8a0f26e215fc4d987d10e664d444d5938b135d283e5078a0b0fa2281c396938b26a1261e0f18477270a263c9a887c3080207a4034806526e625dc99489af0b3a0f4c0d181a70756201c05580c9018e0df44c589ab1326261c1a286ff24664bdc18241e3a69a10040f49363264a078c4d787f51511078e0f49363264a10040f187f50b424dc4505534da6c607a49929351131d078e0f481e3264a4e1a544c1e9269a16e20f1c7af03d22a249c491a30b2616340f4806900ce07cc0fc83f90fd246748cd918726f64d54090819d03c6273a9aac35f26de281a544d35515114e2e1af9272a7134e249bc89fca71301a403380eb132e07741f88a9ca70f4de44bb538380ce4e0a9c2c57b26e54e0e155904aa6ff01a403383e301ee07729bec63926d54d8e9aa898ea6a70f944008432880310044cd935326fa4d8c9c1896ea6c74dcc9be9353080207a49bf9362a6e707a4034806703be4dca9c1c1e903e225dc9b783e308564e061d9897ea6ff0d5c9bd80c902414df6200876d26eb11dc23789730a924dd29bdc01b0032001c00780ef25554d8e200899b0eda11dc2378543132614748cd5353880207a44cd898f0fc64d549a981fb03f24dbc4b7897301d64d8c090440188024de60348067209606bc8814401880225da9bac06900ca4dd47d5937782d644121b5c2f502560daa4d3c2f506d5100620081e900d2019c99293771366263c1f1881703ba269c19982b10d0a260a9bbc1e90802265c4c7536f80d2019c9b0c323063e07724cbc06900ce4d82200c1e90802468c3e58997264a26ca4cbc99712ed10063e1899726de07a4034806500ce25dc99281df0a9e26cc393875126ee0f543d9896f12c607d41a1896512e623340d3837d08014dde4d987510e4e)) (q (ReplayFast.packedGroup 6 0x4d0a9a5c73126952a7625f8a9ca5bb1cbc96e533f86ba4cfa979c73125e54bf631492fca5f31cc497c52c38e5e4b0a3d6c0690f594a76397929ca54f1cb4953529f8e5a4a7a959c72d25654ab639692aca5431cc4950414780d2051a0a1c069028505260348148829701a40a54449886e112204ac06701291ee639787b886f70bec1bd437985f60de23e0c72f0f811eee39787ba828b01a40a244c38872130a03ec06500f901fe032807e80ef019403b474b8e5a1d2a3a3c72d0e8d1d1639687448f7f1cbc3df40a985fe02a2188c2f9062117de39885f68c2f1cc430b45fb8e6217ea2f9c7310be548e639892388beb1cc42fa45f98e6217e2227c437089d112e21b844a84530bf4114408f80ce023a03dc06500f501e60328078a46f1ccc91b44e58e661392276c73309d9139e39984e689d71ccc27546e98dd24e1299ac80526694b4631b92d0a56b019495a541b8d1e159449b8911927224429afc15701324d7c03954038bde1bda280c50128054e9603393a4a8330ab419c493b922624eaa0bc7b10d1d4d3627e859f2699505601e803f06714e560328485272942fe0328485032a42faa09c8f3282320f4036406384ce0186030800500c5503e38b87a4a81b11f42d384b0a8171de4294494186361b5c4a088aea8131c5c3d55407869e034aa02c1d10671500e27f86f6a36712548d95401834e2c4a134c26906714f4ea00816927a550067e1815d21e94c1e416887090d7255c4354903a60e240a9ffc6450c8616f42fd53fd8e82208a9eac0670a1207549ea4fbfa29a3efc7d681551fb945368a6815102d644328a6d14d02be43c241ec95710794fee7448e8b06714fe621c847aa7ef0ff48df539f80d24e7a91fc2fb247d4fd65458a9f0f9e2a5a483c907127223729f9c4fd0a894f569ea8144a7e34fc480281611f6d4fc60ae817522654e960e193a4a7df1d8c3de53ed8ef219529e0c25900de4a5c1684893a782224a9f5d29705994fa61478d42a7cf00ec0138058a7bb45642a453c987c64f740f253b586ae4f2408e437785f60fa41bb4fa99f5205a40a9816d1f693ea69da817502c23ea29dacfc702ba43e2232c4650ef24ed29f2c48109614f8e5d88ba70f9e2eb29f0c5930a514f7e17d8376a7bb0c8c21553db87ea0b32452c8cb11494f6625b86f6a7af1d0c19c53b5a76a19529eac011011d21e648e8878a7a7054c7d853d1852a06b404952c782a64b1a048c49501214f3e0759144a79b005423d53bba77623ca494c92912ae23ca048c09123554e6e493938392aa224c13c485592ae2152048d1d901224e0c9cd53c9865e10aa9c1d38327914f2e420887f04094f2624c91d4a78f15dc274c73301ee13a29e2c0bb10af251442b53c3813204da48cc94b123121a643493c192aa235a9c1d383277b166c9d7c47d09594e7611f82b2914701c4451884286eb0bec1ba539b8ef2474a572c4fd15c94e6601d9393804a0172440c8cb11014d76399935c8127019c0495391884e0ce43a18822a707123c8e35365851e2d92497c913125e479e2ea8652a3674d8c24c91caa35f026405b40918122127482c51a988fa16a4256515fa59a342a8adc53308f545663af8374a21310ec37b50bf804a01e244ac957112a09e2858cccf06fe33127ecc35708553cde2c2852891870c04119489ba522249a048d1ab11863cdc033848f057a02440a690bf00ce226c0e1911302c205648e492b52171226e0a68067276e023c8e48011000a058403c911308d60512048c8c31136073485888c31e6e123c44d81ad039a070c7ec84811252255c45091090902019c3e183f7059a0a540488005272e01e43d48209175d442624c9108a2ab11949b251498b5a12c2884d1e90b5a12b27ecc465239e4f04889489b891e3cdc461806708ca4edc0478093000a0a547ec848100f206340bd91090caa446c8618099275e226c1b2891310e204da884c465125224b44ab89391142241c16683f7095a16042d6852923c53f669db8465239e3f648e4865507e6249c495892d12aa251449c886910ae241c29485810442088c0c6817b01fa42e48898099026e0dfc05b4faf822a016a79bc8c3091e3cdc0a68faf00ce07349c88957114244242d1809304420a541f982cca213473c9b78fe09e6f3cdc7d74fc1851e2dba7d7c49923cd3cde461848f1f5e019c0e685a32722024c4ab829511420b341f98223044212b403381cd011e010c02280110126168c235938908fa15e42bd83ef1e6e06a40a582fb0eca0dd279bc11706721bd427448c391863cdc24c91ae9e6f3cdc033848f057a3f040a691c7217f1204145807c9f83123c79b88c31f820fd488481ad238e452485f8957125242c285fc48100ce21f445081fd059a0a540488005007601e424c8f5d223204040c090bea293230c88481ad277a42c2884cfc107ea123c79b88c300ce11947ec8481011e024c002829500f20b3445089571252225448193990caa4ebc88d818923c2161c2944fd980ce45648e74fc1918612648ad4f379e6e46cc9b78fd89e6f3cdc7e081691fc53f068af936f1f813cde46193c31e6e42c624c93989e6f0fd4494895711420b3416882951e6e426e01d92a29f5f473c9bc8fe09e6f24bc489884300e2094c77648c380ce123c7d788c3029a3cdc8a491a909024afc03c90b1000a053c04781d52211) (q (ReplayFast.packedGroup 6 0x52ce28494b2ab030734047557f839a0882abec7950b56152423a8672aaf710a4177557990a223daabbc1af0109222e4458930aaeb095c44355738f2a150aab8c9870ca555be329956da49e01baab5c4f311c955a692d889eaacf16742a455658be20ce2ab1c35102415586008805eaabf14240f24083805e4aac14c882d109e020aaaec85111dd4e7e0ea939eaab71c7c9715559912e49241175421a84222d2aabd479026d5556a538562a7bf1d7c9ef555381fa0362aa8d5472a2d553e12882e8aa9b50640ecc1d9011d552e0008052aa93194caa3caeb116955162ea843eaa874e841f6909aaa83076c9d0553f8ac61364225553d856a30f2a9dc2a1011154e60a494d9028954de020844d12ae112aa9ac49d24f554ce242818900f154c63b885930a5954be19f8738aa5b0ccc15954fda9fa1eb2a95c5490a8a1c643ad86f6aa530264a7755278eca0fae1f587baaa4b0fa40a45279a4f24942a91c1d527415486486877caa3f0a1403d551d8556516aa7cc1d50a12023c049847b00220abca7c814aaa370aac928925324bd45560179154a79f4f3c02d5519835e045a2e2c2470b8a08a2a8bc5d524d5545601d941912da04649f3551381ee13aa134c26104d154464229272aa1f13e4a86c4991165506604794192545542e1a8831090bb2174485550987ce0dd2a83c4cb297554160ec81db067150661f69418aa0712fc9dc54778b0e51daa80c18529ff02840a454fd83a653ee23d814929f31d9c1ba54f789fa150aa7ac0a329e7138426154f1863e0782a77c1b1280b13e409948fd8086011419c48f983a65012264c4b509b6132447c88fca9db4aa42bf54eb82325052a74c09701712236419888d04b5539ea45827ca9cb494c04454e3835a0212a70d4dd109b07fc43f884ca9bb126ca6e5155835e455404254df813202e2a6ec1b50109504601c8497035e0544a088084a9b7120c3cd84cd0a9553661f488caa9af0d440924369804a01e21b3c36706d22502a6ac22d015a20a2a69c487050a01f29add35b2845534603694cf90b22102a66c5f1089d532e38a80dca97f52fc92f54c9893606ec04454c781a61c8406a43778ebe0ddaa62c1cd2745530e2d58548a9830d3c97154bf909252f641e806ea9771924a5cc6470ded52de06980d50e424b8aa5ac71f062952ce0e38144a96302640ab9368a95f131421e88c301ad52b603794ab908a23ba940c48308f615243249280a953140437b864908f5529e472890ea94b17d437884e6906b50e441a8052a93f126ca4f40dd86a61d2206bc0dd0012035a9fcc79b0f1214049fc86f6a947070ca1b54a187ce232aa4fc1bb0109527626380b8a9371a3449a9499a4fa49d2a4bc96d00b152563c786f6a927120c3ca8672a92301cca47d26324e95046a088848a91b2094a17548ba52250baa44c82310421d643e0548787d61d943e053418bb64d02491c49d05564ba2458c9231161521614a82caa907498c13c548195e6023c0498043055e0ce2a3fc08f00860ce2a3ec4b709cd51ee35d85e2a8731274a1c547990de119aa3bc4f10a4d496608d9258a8eb2384a39c84500d921a6434946aa8e317549cd8656a8df12ec054546d8082016aa35c09902b604caa34c5d50132119c47788e710de222c46d8133046202d421f54678ed20ddaa32c0f101ea008aa31d25b010951860e2814928bf0dd446586ed28bb1b6c269854aa8b749fc04554598ee21ac432c486990d2508aa2bc01100b551560208022a8a749f414c8278a8a31c7ca27c35125c5513607e80b8a8970014047544989e250eea1d8278a88f24042935445a82a0162a21c6532572508aa20c2b5162950fe155943d8baa09e444d8652a87722744775439805e49eaa1bc17926c550d63148822a867099c1765431880622e4467542f907601c2a16c2af06e950ae27888eea853011c14a8094a84f13cc09a542582e201ca95ec1792579508e263843ea84324ec346541f89e222ca9eec4f311654e9627993c2a6c702840a2535989f24d7a08bc02f0109043e087811706714ba601780868abb157445948d391a61dfa970c04701294af605080d4a5570a6413d52a98eca0fac1ba52958542497a921c1bb26d248ce0008084a2b30a84347496d84ba098c19c4965808e023a4aec2fb27b9256e07592bc92af00ec94a495581da4aaa4a6c18f26b125163e187489287009c970493982ae4ba2499c721255109d639782748bdb1ca42f644db8e56136a48ec72b24851cee392873a8e7f1c9439f47398e4a1ce239ec7250e79137639584dc8f671c9c3d94913879e48ca46ac1792749232e17d91588917122c9b148bf91aa22fa448c8d51121219e46a8866915f253445748c99196232244ec8cb1139222e465888a90e7232c439485d91962172428c8cb10a123964ab88e48007255c001488592ae221247fc91d11fd238e48e88e290eb247443a490d92ba256a45cc95d117121de4b28876918f244c46348ed927225b2414c945105122ce4aa88b2904b255441248eb92aa24ca474c95512191b5e4a186d688cf23ac23348e791d2119a472c8e708cd22d6476846691672394233431b916a0c6a458c8b3063522be458831a904f22bc18d4003904e000a414c829000520964128002a83b01a403381dea71705ec03c846b0289497e24b925ea70b1cb49c553438e62) (ReplayFast.packedGroup 6 0x4e2cb7cc011011d4f3e1f6805b00ba03d49e78119047e0ce2b7bc05d01ea09a2b7ac02702415bce38985e0ade3092c15c56ef8f6e073c2bd56eda54e4ac403056adad5a158ab75c85112294da60dd936924aa022a09bc4f306ca04dc98395ccadd30ecc21856e7811255a416656e585960d0416656e382ea01c23cfc79f0ded5b7627e96dcadc3094c16556df808e1132b6ec59b0af55b6e0c092beadaf50e415096d6acab126cb2a56d9a4f65b5eab482caadab120496056d38b22129a9e8c4f306ca4f42b68c1d3014253ea4aec95d02915a9e1fb96a6ad9f1e1437b56cd808e259422581ad09b2158ab65c5a309594ede0e693b6905f0d44186470b904e1c2c41756c98452008ab63c25125355b1634696b104f15b0e47a893b0d155ae6b5c8086ad83010402e56bf829a01c2b5ec473004550de05094370a161eb4b5dd4c7099e0352b5cc84f2d6f24ec34756b5802610d422656b38fae1a3ab58c89d12795abe020844cad5b24544288084ad57001492656a9804a493294cd29900e15a9e3ba8394ad175a2c43856a583260a0403b413786ca058409b56a3890a06241b456a1814a07040a2569f869e0c32b4ec183273d04ce0af8132a837023c95181ad052a506ab4dd5e328495a661058964ad2f160cb4ac48d094d564e2359592ad270d4406681228bdb08e42ddc5bb0bd95a462478699094d5a3e35c847f095d25a64b487b2ad1b0d9445a968b905a09f2b44c487050e01f2b43c4f302aa04caa05c16d0b0e13c4a0553d1a4ae4a4409a93d104ed5a1635984a72d0724a4329553f89e223a492d858729ba06d4016953e8a4b241c292568191be2bac328567f896e59f607b84e6acf71b7426a5679890212b2b3bc05b089603bc8a2567582d64a3ab39d473121559c628484e1014e130ab37c47f0b421af4255566d839a2592ab9c7970ce9247627e859d2ae50c66b098070821b039c48e4105821a0c64082566b867e1ceaa66c48106d1012e02594ccacd307540a556678d8e1912627c15d24852fe61f181e1064610ba5f4cc4f17d202c45fc4d69acc247da5fcc0af1ad12fa65fc8be8accb10dc23d4be786062f9a5fccbf9016a2feab31c0470895598622e8f76acbf0d5c217565d81de4ee2b2dc32f063e0492454c357115210bab2cd29104ed595e57b8b1701662c72627cbe9188202cc62756558376045ab29c16f00d9594658e843d1641593e5d9843d17855936242819500f9592e37f873a9a0f14d438c87a299ff15c467ec3f10f7d30ae242819f00fd30a622693b8984f30a467e8c2706fe30aa67ecc2907020e1467f4c29985233f41c58d06ac730bec17c9638ac93476422891f6a7fb1e449fe5647832e0f1a682d6471a3234141bf8d0eac8f591c683838719fd591e1c1838d19f9591622a845d238d590e8ec84551eed13262ab84c8ac5f0334b1740e981da03a401156418922021ab1fc45b08ba37aab1ec1972c771e642a35639832e10843cc83c4a487495c92d849b248558de12a8303046558d62ec8500ac6703cc011563190de2104039562f8e420c4ab16c7910e3a151a48bc9a3122d179e15f82370bcd58ae18e874a811700e424b808aaa5f1c04a974c718c1e31c2b14c8b712b1188e304861f0c46339a22bc45708c3118422c8f6488c3471c22bc45708c23d6292fd25b24bd589e92a9368ac4b5894b1386230c2a3382b13d62519d618746dc56258c3e189430c8cdeac47123c45956218d66129ab0fc02f28c7518c41d561d835a13642b3561b83aa4e8ab0cc69b0ca953a607e94e8ac2f009402d561582e25094b09d28d0a4d5846020844a8a9b13c424688e48a8f151c235854cac1f0fb4159560d890201e2b05c15100e158260a696078b0207fab02c481095d03d607a80eb00b54ece9d98466a9f30754a7c8015011d580e012951eac031ec42b255ff833e0a0403e55fd801201e2afdc35b04e157e620e82eaabef05fc3d655f58a12071c2bc55f38ef214aaa35c4f328d557c6483852aabdf232448555ed90e6242aaf5c36511de227413d5497822a009c208841d084652dca0a809f292d57a60e1808eabcf070c9d155e5890e4afaaf1c997094d5186a308144abc30c1c06955df908601baaeec15f00d94556080814f013202e4429925b24ae4552a8fc4872a3d576e36d87488cfb1bf439b46758cea11b433e55d988a211547b255d7849617d2aeac0510c4a4c6248fc867123d574e2848146a58715b496186ed246d1d760119371048a0ce23adc75b0eba11eaae8c35f0249573e0e58092ab9b0a6c13d55cb89e222d2ae4c485032a1512ae3c821103e1c3c95655c588fa16a425855c38e021cf2ae0c757134d56fe38285230efd56f602392a2ab771fcc1f792dcab731f2cadbc3d5080556d636d86df0ada139c19787bcab670f4c20155b18db21b9c2694a99877a2a62ad7c71b153156b61e995ab8fba0d1439d931b080556a635c95a788fe12aa79bc4f11e6d56960dd84f92aba0212ad1c4fd08f556861f887c0ab3f130ca5c559d831201f2acdc4c3297556662a2854d09de1db4acbc8b3124e1952acacae10aee0fc43dd5525aa4a4d8aac9c4750ced564604b87acab1f00a40cd807eab1b14240c09362ab1705ac0365589832a534aac3c50302915616233928b0a49560e0bc81c726c518f6396863ca97319f433b875b2971)))) (q (q (ReplayFast.packedGroup 6 0x11bc23b854b0a8a005c00380d500d2019c10d859f0b5603140f387491326055c9a3913093274d1c86d476f93c22b2c2918aa284ef1dbcb87806500d23ecc13b80c7019a11dc23789931fb60d940b0898b1ff60e942a5499384ee25fc06689930ede5c3c03280691f660eec4e989af0a463fea3b7c277018e1dbc4ee89728edf273c3b7827700d2447487b811513cf117479449dd82be273c3b7827713a627724efc98b025625da4eed1f122da045422e8f7093a7273c13b80c7019a0d4423b846f0a8a152c38d83a525c61e641d883bb0e9228b409589f7018a083c9a29174939f5c3c0f4876f04ee031c066847708de01a4032800f13a63fbc7d9815302aa11447ed8ffb1fc615142a5844b0f324e141d883bb0b6e273c80149d7855651c24e9c277019a11bcb8781e90ede031c1a8847700d2003c0a8816902d64474885912908a24c4c2a591150f324e141d883bb089616dc89889cf8ada4d123b7c277018e0334034806500ce1dbc4e98fb313ae077c87b89cf2e2d275e03489d30ede09dc06380cd0032001c00780172e02083cb8789dd2251274e3b78277018e03340328019000e003c00b89d32e1e275c7e29701041e3fec4eec9930a3e266a4ebd70f13a61dbc13b80c7019a11bc0af89d7041e12b24ebc06900ce077c4e7916c93a71dbc034806701d607a40ee8277018e0fb406681df139e274c0a8897293a701940338f931ff6055415589d6939f11dc237859b0a891dbe13b80c7019a11dc237806500ce5c2c3b789d31f2606bc4e7815302aa3f6c7fd97150a95274e3b794d12e16279c13b80c706a2019c0a89711139e5c142cd85a120da41d44ee89f30eea4154185874913de1f744e949dd84ee031c03383a513ba0d94b8d90548edf5344b8589e704ee031c066847708de01940338fc50ede05740af914b22da166c2a597052e291dbea68970b13ce09dc063835100ce273cb82859b0b4245b48ba971913e61dd43b7914b06161d244f795ad13a7274c1d689deae3309dc063971c93cf09dc06380cd08ee11bc03285452e323f148b6815f13ce2784b8ec3a513ba0d948a5971b8776274ab8cc47708de151403280672e323e4c7fd81af02aa273ab8cc47708de151403381512e22279c4e7906d03e6164c4f0970513be5c6483a570ba9a209dc06380cd08ee11bc03480651f6643dcb858545225205ac4f389cf0b0e07cc2c989e12256277c89897198fee15eab85c06900ca3ecca6890f704ee031cb85910b02d225cab85c06900ca3ecca6890f704ee031cb859717a25205ac4b9570b80d209dca6890f700ce40c406380cd08ee11bc2cd854b22560eec0da89f6a9a309dc06380cd00d20194b8094d11f6644a44b9899302ea148c885970b135d534613b80cd018e5c0403294d11ff65c3c0b08fdb2e2e25dc110812b0736262ab8bc27700ca534406680c72e023fecb8781611fb60c2c0338f9306a216b42d1821920061d247fe81bb140e5c561dd89f6ae1f09dc0638972a9a309dc06680c72e0209dc06394d0ae0311dc23795af8b521512a68c97312fe25dc0ae815f025646dc1d1898aa1ff0f9c9664277ae0201a4b8a909129a243fcad782772e1e44a40b88972ae0301a4b8a909129a243fcad7820f12e605c4b809128ae2b534487f95af2e2a083c4b997012e255c5613b94d121fe56bcb8789732e27055c0af90d2ae1f11dc23785a90a924c9c11054d1a1fe56bc1a8812101d65c3ca689711213e055c4b954d1860203f4ad790ff2e1e019ca68901eae2305440d789ceae1f01a484890f702c625ca87fd60700d2019487f570d8dda1eeab82d705207e06c48375705837606bc8b755af86a201a403280671f423e4c7d995af2e0a04847e280eb029e06bc4e783b913ed5c1603280691f663e8413b9705029a056c7fd85a92e015c164b995af2c0f0ee44bf55af80ca01a47d98fa106a20c447ed86db06ca05641bc89dd21ff068410a95af035109de1a8806900ca09dc7d990ff06223f6c36d836506f2262a87fd60700ca01a413b8fb31f420c0407e970508ee11bcb84814d02b63fecb858ae50a923ff410790feae170eec4bf570992fe0ee44b9560780ca01a413b8fb3060203f4b82835102423f1407581af12ed09de18080fd2e0a01a413b9091223a1244b03806d107620fc92d8857016e00041558086ae0f1e8433c560789220d44034814d02c605c40b790f72252442c9898581043216ac4c7913100de25fc41e83bb11e626bc3f084a6a62701a423b846f0a921c6c1dd8799226225563a49313148109de18080fd2e0a0d4423b846f29a2431c2488955029a05440ae815f213e42cc869806f108620ec416925b04ee42ac20e960712ee083c9988548ac0f06b40dd90d50b3e088213bc299011204ac13b495580da0c0407e970529a20d44b83883b24864354420887f01fa006c00c80070242427c0778955035e581ab83c30101fa5c14a68883b2486435442290c7092211bc4bf970707760ee457288ef09e6434ab83d0b329cf0d94a73570580d20194033901f1f2640c4a68c09902ae534405b562f86a258bab81c5d515dd56be063847708de0d440cb83112b5e1c842a14aaf82b63eca4f0c9e10a3e148455749e193c214744f9570188ee11bc1a8962f0a89239e46d88e6adff10dc21c965c933726744cd8022adfb1fc450756fb8386) (q (ReplayFast.packedGroup 6 0x782973c1ad011d4ac60c4850309020194b0690f180120034a7e4fbf829e54a2706c10115f7053ca6f4acb8e261d12563c4f1092622ca548c50d012650b44fd4a898a12560a540c101023e2bea53ec14128cd29e60da849b0b0e13c4b564a498936021203fc02900fd20dea298836948b1b1c2594a41841e016a51bc4f12a1928d60da94e094630a849b44a2f841a597a516c3a92941281e243807e93fb0d94aab49fb8142050a4fbc0ef024127be3df88ad07ca0f1a4f0d0f10376453a4eec7530efd274e7d48fbe9377155c08649b98e420334a8549b388ee2a24106857a935f1bf430d89ab86921ce24c9c34b2c95263e1ec89d2820f0394083498b92be252c39d497f80a2096a4b9c3e7056125be37d86210e7124fe383830490c718e495847fb869a1dbe38d92e28d5720241ac8a0e8bcf031c0904401818e06821d2c7012cd50d0e10c82ee84ef1d4c4d340dd8f9603163a887b280630f1400bc3e706f5003e248961f00d9001e003837d00ca01a40078fb300ce264c7c94007800e019400796071fb5001e4b9806500d2003c7d98031000e005c1d893271fb6054c0b08fc513de3fea00bc00700620194034800f1f6609dc00b8153044a3f1200bc3a500ca01a40078fb304ee3f6c1dd89bb146e28bc516834303f2037409583cf2006100c4fb879911a223347fd88631346056c28f81071462037c0728a3525ce12dc52484e70a9e2a8a003c031001e09dc0328401000e3f6c06283bb1f8a26ec0fa8a2e800f00c40328069001e3ecc13b8007002e05640b08fa10bce3fea062c1e9074a0194034800f1f6609dc7ed83bb137628bc516834302560f3c4fb80c50ede400c20187971016201c2d688d1200228f45208fef12961aac39f476f8f86532c9a2440180620194034800f1f6609dc003801707624c9c7ed80d502c214d47fd403180ca01a40078fb300ce3e4c23780310ede1f0ca65840102a605841b28fc51ff62b947fe81bb127e278410889fa88031dbc3e194cb00620194034800f1f66019c7c98fdb08023f140d789dd15224c94503440180ca003c7ed803100d23ecc3fd89e1075a084420047fb8ede1f0ca65893e8edf1dbc018806500d2003c7d99003148a204453c8fdb137207a44d5476f80620194034800f1f6609dc3b7900314f23f6c52289b90b563fec0ad896f00ca003c0348fb30ede400c2d28ffd0b563fec27981e9131e0194033800f1f2601a47d981bb1fb6400c7048e0d0686126c2c089af12fe26ac1d187fb131626cc1e795b911a2218c457810701ca5ab24dcc06500d2003c7d980671f2609dc7e28155035e3fec565941d13fa07d44dc4a4580ca003c0348fb3200629e47ed827713c220541d68421148a26ec5208a2d1f8a0d2c37d875302aa1cec3bf890d129129e60a981611f8a16ac7fd476f80ca01a40078fb30f86532c42389e10ede0eb47ed836514f229f43ec8a808edf29149968a4080630194034800f1f6611dc23785491ff6056c0b081550ede3e847ed8fc50e420c1c007806500ce3e4c13b930d0062400c210821f035a251624e94e524a100c64a28031158d4c360328067001e0aac7c952ff893a5ae2925d24b0461499e37d95aa80630eb41d88030826713ccb1881329c4b1724262843e959711dc23787992acd2a8e3ab87b2952b06d489549f3869e4bba4efc45b233d274e3ab85590f651d2e38a874a81bb1f0c3f187e9148a290438d80dc915f00d401b88ae93070f8c217497b905a09e23a5c3530e9525361a9871525c5042693381088bcf14d406a4031a61a2902007c03104ee019c4a68e251c52003c82a836512fe262c4c185e712f5003e0079708930711e42378065069e0a2414892e305be1c7c38d86728bcf25bc1a3806926464bfc1d28a95259a0f9c4d9898f135e4d444bb89830f96038c2f3499380d20d944c592cd07ce0aac4c1494d801e01cc096c843105a4942018c00f00e2210c416806900ce4944818400f84ee01a40038017029a003c4a68031225205c40ba90912216531c183896f12fe0eec1d683a3135e26ac4c7898b0e920d0c1e787530f8650c44d34031801e057cb89815d236e0c1c0038277002e0534a63815700d225344b7897f07760eb41d189ab131e262c3a48343079e04b43e1840311a201bc431883b020e0414018882492ab253487b815f22d925360a8816b2251003e0078069129a27744f9400f93a601a44a689f3060e264c390814d08ee11bc00793130a9205441dd879912aa45d2007c9d300d225344f9830713be264c39080670a6a003c87b8aa3283a5c144bb4aa38b3a1d244d5400f929a05340348067265205440ef859b001d27ce4ef910b02a2452a4efc15d02d243da4a6c9930e42053413b806900ce07a44a68225043614d42d4859f0b56003c0f3874902ba24fc8df89ab931e26bc4bf89ab0df60e8cad583cf131525364e9814d04ee11dc2378007002e0d344ef894c93df001c13b8017069a11dc237894d8a922534a5b49df93c216a410889df001d27861cd92fe801f09dc0348007001e447422e805b1e51274e4c9872104ee274c98b89dd875a25fa4e9c069139e05340338225043614d42cf85ab03ce1d244e98157127e44c24e9c93f21b5264e0a6827708ee11bc0348007002e03542a5871b264e264c4e7c9cf02a2055c84f49cfa122058c87b4993829a) (ReplayFast.packedGroup 6 0x5d760a983652eb9602e263916cb01345b43bc914ab00f02840f05805af6217a4226580387ea5ffac00c5831e7d559e27e95669bb7376c10057ff85360b32a7fc18129fd5ff62b785b6aaa707fc04b9552ad1b13e4b4657fb9f0e237abfcc5d51f0d5fde2799622aa5b0cbca9657f585362e0abf9c4f913f95fc62ea8bd0afdf0d3c1dc830cafdb067c14557eb8bd65ec2bf4c19900ed5f9e19681e0afcb060c0a457e381d60ce2bf0c595200525ee4bd88deafbf23d4beec93b2f615f6e279968caacb162c9b65429928655942264e9187ce0aca6edc1ad2851255e4ab97db2f16376c6ef84551d21376e22e84511bb55f6e4ab8eab0e661cc401d844f08a23a527c3caeb1f0e194aa4ec15502020264a4e56f983aa5be40a557d9887a14aabebc7730ca95f5654e8022afa73a3c2298eae9f0f20b4444822f058209e2702c2952b79255e4ab8ea708ba11446f186f30dc2019c01d8f871c0a3a8401293712f7f17942ea89a09f0f00ec033843726e20094705495792ae5efc7c397d1ac8a57647ab57cf9116195a481c205120614b2462c8571189565e34d95969193232449857cb81d602943d64f879f0e5f2abe6c4f92aa15f2ebdf8feeaf930ff42c68200a88f13c42c38167098e511abe3c4f32da6588c47857c588a23f8abdfc45108ba255cbdf8f58af870624be0c5030a955efe7c3845112ae3f8abdec29b2f695eee27c94791f7d5ee61fa8365059a596444f48279172209abdbc503028d555627885872aa95ed613c889b2a2d5cf6284973c92af255c023844d0be2583e4b2960f2b79526e14d949aaf67261ca8b57b185361a328e6c45b1ed711448eb495792ae3daa7fbc3e308553dae7fb97af1f0e118623091cd08aa3daabd7cff508a63f827fbc45d08b611447af8fe91f0f00ec01293a1279e426a4abc04708961134bd78ff712ae47d422f8f872f623d0a7fbcff71fea3f44bd8d293111649c2bd7c45d08b63dd4023844d0896255c7ff57ad830227eabd5c3fd05a15ea6bb097a788ba5e9622d8f74af471a34475889eaf433fbcbcfc45b1ffd3e1e7b6845b1f0d5e760b48200ada3140cb6855018a065402bcdc59321f30fe4100508982d205bc84e4939927242240b1817121f1422649c9089212545360358fa922995e660d5973d034d5e5eb39979683b3010c0ec579789e6057c2945795883a0f2abc9c46b08ea19e2a40d48106665e460229418af1f0abc049578d808e25940e49418af171cc43998047089d47060e18146a16b05340b48163229a47049cf90b4af1312dc267545d83862354281817f0f5a051c00880a72f0e0dd4465945ca9cf0574a735787855e072c04a5785aee20182bc1c4f309e23cb2bc0d5bd055e0ab4b3680472ee2113422580610e625dfe91b86f524b15df62c1858f1f095dee211826505dd5de675b84c71c815dde08a93e6aeeb0a0cb98c7a10ce946062c1858f23015456bb895bd055e0ab44b284370076019c013973127ce4dc408c95152e6e5dce398844eaee356f415789650076099c131844d08961ba407b9240aedf10dc01d80672edb4dc4a9b576b85065c1aa54c48329515da60b59476aecf06b42b35765891a5d8e27c88b2aec347d422f8f64aebf13cc2789120aebb13e40d88134aeb700ec013926eaeb310f4296575785f20bec1e4575585fe0bec0a457538b1616549125751811e0744a0c574f83aa023aba6c17f03865be43d6574b86f60f9c951574980763ebab4ac58b2d295d1eb4b9745932e01baba1c8f32d2d5b4603393a7030a5b42ba0d5e300d95cfe0e68092ae7b02840a5573b8db61bac2f1547f95e651fab9cc5b70a915cde39980f706715cd61e1813b079518f6398863cae67120c3d0819715c9505e24c9416ae6304449f3572f8f622f7ab96c5af04415cae0758120ae5317243b68674a86f05e4a1b5727893656924abc02512ad27be99589ee928b0aac4a2413382be04caabec4832af9572e24695caa2b31a6c8ac56ef8b4a5bba4b7c7d912dd5c96364940caa1b121ca864a2f87c628ba06ec3d501b92a8e1ec8aa28bdb18142f6563d8b5658f2affc4852bfd5c8e240807cab870cfcae155d181de5742ae0c3d92b814e960ad93a4ae43076c1f78094ab1f1214ac747fb87621feab8fc80727092a6638d8a98a6bb03bc9ae4a9d8e662a7299fc711267d5c763d8971b97c62ec43ee8be4ae0f120cb835719883a0bbab8bc2ab036a2512931d26324a15c560378843105a0bd413e571381d60792b88c5a325095c3e281817f0a915c2e10795f6a4c7498c037570987c20ae2b80c7a12aad5ae64938656ad5b13c42b1567780823ebab35c7670c9558c63428564ac3f1614b005607804e016a95ec027022a4af21a1c0630d8e099c1a184b2ab5b0714208822085ef0bdc179817101754d6e9ad9424ab57163c2535583898e55129d3c185274d55d6a6780b6aaaf140c0c5854aaa53071c284817d02895436143807aaa17161ca7ec4f12c2953962cd84b0a9c311fca6fc6c1095d3ebe0138faea9a34e8cb07909aa9430a8494d546783562c4aa18c5fb0c7d50b61af8748a83b5b4c4cb958aa6d300940209676a6a3514c4795347a492225a9a2c49928414a1623f9284a65b030401145318a6211ea994d23505dd4c9601794dca64713c429453178ba655d2989c47b221310e4884530daa5a))) (q (ReplayFast.packedGroup 6 0x168c25784692e1a019cbc589652b7a011cb31844d2d32072c0e4820f055a2a74273947d0bde1b7c37a82290bca48d401196670056532c06b534584665ddc34b9344aeef08cc01d94c52f02099cbbb805d00124d34c5f91f1218e61acc14911cb17f11448e990bb305261ac88a534da3e611448ea53458f864d34c5e93452bb35764c45d6451eb14d164b295bd008e11340e182950bd2505c9a28935223a261cc4558bda3e662ee22e8f72a69b59b4b22934d1ee162c6a19820d01295c3636393a300c655be10784b2a69b167cac0934d039a13f4b9f8043277215ec157970ca95711548f64233a95662c4119956f0d2a4872ab7c233316252ac930956eb15349947bc54ab846662c4c5486c70966168cc5d9075243201bc24e84f1295562eec5486c7096616a4c588233242562e690798b788a6474ac59d8b3316b62d42298f58b16b3dd4c59c45f08aa475aab6d56d0cb162c62ea86972add14962929544a6630f1c99883c0b15f126c45958ad8ee6146aac2c4992b0962ae3b8851ab15361bc2ea823320c262a4329869723f162a6493929124a1216646e88590179629e34a8697241162862f28640ab0b1dc42c284f1146e5614493843d3141628e37687a29bdb37b46f58338b1431a5c32858998b5211f42a45897835a04c2c49c46b095d61b61e282909ea713c47a958398d2e2382a39c11500c523863b9816f26f11786148977a8a371a5c32a4233b12e2384c5085e108b6173c1198693313662940208faf248e431c495944315de146c46d91f1029a10fca3998388bc3626c2ea986d23e908ce119845b0b9e10a4c4d98a51d4e3aac0208faf0a36629c08985e12b8e25b41f882210d2a628a2f0d89b0b9e146c326812708520bb4b1282950bc2624c38786953146626228dc5a50b5647cc8f898910936146ac53c429044a05347b5c07310861a545759246846719340938233022a17547b585ab042a2c8486b8171241d3daec4d85d50c9a049c8fa8bd1094a2f0a119d89b04662c1e7b598a48467175403082510c9a049c0208faf314e16ac268806f10862c1c5da90d7111208cac53d89b0baa10a4112814d00e6210c575988923e962968fa8453238d628e0a68aeeb1432384c4d907108b64182c4fc72d0e5e2082c4bc8e1312e627aa39c76d0f32195c8da893102de51cac4ed89d04496266c4c8546b13f626cbb0589d81d60882c4dc6c930e96266b798822a84f0d94a13589791c25e9ac4ac45b20e1624e4bd9891aa8a623e8f89877898e431a470c42911c21b14c40943291c361dcc3786c530ea3d9228dc8df11ae238457588b3108a195c28d8072b11b1a6432a588b8baa622634c8652b10f61e488e5885a0c2620e2289058b1030a54c3f541f8936507ac3fd48300dd4b6e08a92dab0f761f438b8644b0ef61dc22e906100de61ec41d587d8c8a190c2de85e4b0f7496c491587986ca0574b2c942eb0ef1b14c3ac5ad09655f2623484b0aaa705440d897c8a7c31dc49f054efa9de06c4aa947278e4e1ca434558738a06062c2a45871804e618601d909b279f4f3c9d14fd588fa169c7ea57c1830a5f02a7bc47d0b3653da4abd861234261844ab919330df1754c36c6992add61ae0ab9869aa1e50bac33c5d522d161864ab986130be47da991c5872645619622a91d8b0c70d94b2c586192ae6184037884315d61acc8f35861ac921a9c2478d69007611342f489572fbb5f74037585f80de5fe6bfc8842b0bb06149cf585b8ba6486ac2cc45b2435454e0ae815122a558ee0ce963ab00f1a5492357b782fe5edaaf9c4c709e257ca10fc42102fa087a465c09f300d0e861d088cab0af06442a34233816608ca8e0c17f0a064702c2ac17130a71dc49bc5851a19a480c9ac9122afbb5f74421584f87fa0812c26c2f901b1612e0b181512196075484744f789ee22cac24c503029553be0a894eeafa31db432a49178f66245c2cb57cd891e1a32bb6c34d06714e5e31786ce92af255c9cb976d2df65f346b497d1008e59b422695bd0bd20a548f9911d268a1a6c8c957cda72e464c9cb89572eda5bec88e91f7298a5f32c23c5d510d313cc434534589f24d12c22c047089a610eade824b2c1d60d62629544adf76114b7d57cdaf9a13e48f957cdaa6e47cabb6d3971fdd028e05184ceaa6f1264aa8542186ca57329cbc957306a1174228939723163d1473980252a6d4e5e228845d308e4e5c01298451ad23ca424797cd1ee54e5e22e8451308e5bec9cb98490d665db47ac8f29091e3dcc02395bd089a13e414a85e928415db6033803b1f5e610c21b976cb08747548e991152176160cbfb8901308561266b496491d9254daaf6d8432bda51aac23d4c52cda3d62c22c0052bd1610e27984c702b6149ac20c6ed307f4ee42bf583d89e6605ac1dc7330e5e15f2c1cc4c50a8d60de14d943ab06b255c22e845b08a23bc47078e0b1ffe3f8c01d9833889a25942f881cb039260c6134925900c160be27c982d91ca24d2c15c77902c214a296ec7f725b960a60e195f6b04f26e4188871b0a8d609611f826c95e7385c70a8af2b0470f8415951af82a6040418191aeb0434ae432b57ffa4ea4efcbff581f8202431ac0ec4951165606e40b8430b0334d54bff58178ef2565ac0ac3e50f7d4f460b093d0b02716448cd58118ece0de2c07c36504f960360d884f90ac9) (q (ReplayFast.packedGroup 6 0x15bc27341a19c9e06842fe845b0f3e0a54c5291632a2a09e4863816329151e7e0d0845b0bfa56f4c5241a19c9e068458395bd2a2a09ee14a917121ae520c93941a19c9e00ecbad826700c2068413d82830d760bbc20b915284f7068413380612eb6393c84d8295055e47844b2966301d6048420b835f06a209ecc3e987b0dbe1b6c27381d506f60f140a698b084f7099c030975b1c9e47844b280eb02420d440d08417007611342f7966321360abc14a929d00ba002434986c505aa189cbfe827b0f3e273cc58479f83aa5cd4969876d0f3e593c2c598fa8f3f51c48b9427b92ca03ac0908351063a01ac8b481e10a9e138453e984b00e62c4c421882d034609ec3c6836307851e363c6879e94fb427487a815714f945a6075812106a20754b9a84e70eda1b7c37687a3031645a4af18b1302c6433a8b4d47122d1478684d82ad04ce4a740d0803b00ba0024030975b1c9e5d4c8f057cb829605141cf83a705dd5d4eb2482950d260b5416d97cb22c65d4c844d08900e620fc46d9890af97114485d915702c65c0aba9d64922c6578c88e81513161578e0c597cb0f5a04841a897350eda51c294ec72d0e621b6437298a0a45b1644ba9514f8b2647ea844c16302d6432253ed86715de45a20d0c03b04ce0174006800900c25d6c727806b00ce48b484489652b7a598c14883ed01d604841ab835f06a20bbc36297fd034206ac24487a914f90686727908912ca598c01d806b2eb6099c030922d052203ac090835705de1b14bfe929d06a20d7c02e800d00ce61ac0d0813b027a578c0ea914eb0d75ff4075986b03aa273c589586b89ce4b4c36f86ed0f4a151a432c6e310c9578e2a0875b08f61e94a7cc6dd0c954b16af1806ea11348b413380612eb6393c035803b21120254c3586c5145e0b9614882e4a11348b4b24975b1c9e0a5415692c50d8a53e484498b1a90601caa7cc45131954b1601d826700c25d6cc584a7d94fa53e4c864a7d852207843df94fb14fa453e68291bf236a453c9628d32b21b453458958b1b1b24782916c03b04ce017400680612eb6393c033922d12ca598c338c0eb0d7604841ab835f05de1914331867108f612f42b984e6b0d700ecc35522d8d76099c030975b1c9e00ec916986b812a0bb40758357024148b6bad8e4f04ce1aecc6c803b00c20ab48f0d3ff06be454e09080eb011d43ae8e984c72175393e875986b21d608cc01d915323c2018c35d98b1007643ac916823322a64784133805d00121aecc6c806302365e04bc394c5052a0ab49ff925905f61b8437786f30e921f0430b84290c7e0bbc337881f041e08540a18e4f32171144749522da1d608cc916986b8bfa116cc35522da2a663cc8f0d7f1160d454ebc09648a1d700ec7d794c504664e8ca7095e72e1a06b48d497f121d6114c86191e12236174c43450eba45a43ac89f922709e24d7a888d153222205a487e5909aabe0522c83c3b901b164162639210b207168c1105233835e48ccb4352cf8db64b3ac80c3ed04415c660cb841d05061e841e5977513e65c62c7fc33306420482124c75d04920ce2027c22d0002013c05b58fd85ce63de19098f6a84f06bca1358fb8b2a4862c7cc15d1e5163de18f82bab1eb02840bc8148aefb5df47bd85891efd453e8df85950b12453ac79c2670d760a0cb8c567382ea59ccc78c7751e6d63be0d8902eb1db166c9424e1f9c3a387c37b5573850655cac75c4750a9563a63ba852ca7e7166c9f9559f814205e40695593ab26567ac73c1af2d0d63963c186f68dcf1b9c2675601893a13e40dd9600ae631aecb9854eb804e0174a758060b1c70d7c09058e187d20792c6fc785103d422684491b4b09b0bfcc2658dd831605241d49556b1b7168425958d98e621cb432158d7883e0bbac6ac16b02c63c62c69c6c7095d634612b822eb19f11f425758cd941e1d24389854aa9b34e9ca8094d92f81632e85d91ab3072476aa72c47d29c963262c084b2aedb0be4bb658c78d8a6302c62c2331e75630e3a19504b183107c17358bf8ee60fe41cc451b8f5e4f8c3e887d7179108ce11998812136146ac53c92723cd3d7e22d845108ba3d7a28dc233310256f428d98a7313662a2c53c233310256f4aec4f639ec6474422a8f6e9ec7114422e8f62afa75f4c22d84511d3960bea558f8908a63d8aa55c45f295555662ea955904f1601e21486c52865571e0be821a8c771b64372872d0bca18eaa44c17502ba447a956d4892b8e4ab436d87c0ab0b143c23d5345946e05d4a174e4fa36a61e472752a186be4ffa28dc2332b0a426c14a851b2736601a28dc23325425614af394c521360a5401d93452fe23ebc8d4851b0ee262e2ac2c233268a5614ade98b2ab0b62cc156966d12ca011cb31844d0392529289dc6972b09146e34b851b26f2249c475941721ca055c89d5585893260bca0b52a1a68a08ccac292a130d76294bf8c03b2f0e5e2cade9785089a0ab43749258a54356149a287c30466193423095bd008e113495086cb2fe2599e3e198a6ab0b4d14119845b08ba2c1c7638ec31eea5e1408d978ca68b1f0c119864d00d64d14c3586c72e1a12cc2d196672b0a3dcc22a91d4b0d74d14119958530d65764a62934cb0d759b4bc098bc9b331ec46cc53458f8608cc326806b268a1b1cb8695c52cce5dde7b8969988aa474ab33c6c70966) (ReplayFast.packedGroup 6 0x4dbe2ed94a889975fa426580f53115132e9b784cb01ea5e9abeac047086e019cbea4f539ea63d42bead6632d6a5f52badc45b1f014dbe265936f01ea3bc422e84caa6df03d4bad845d26de6176ba28699091e632a9b7c45d2e8a011cbc5848f01ea61ec7bc8de30d8a598c9b7844cafcb1b149b7c4e309c217bc2f8936eaeb71174ba280f53185132e26597e9238d59ae050836f2fc9132e2658feeac8b05b4bad53e18f0e57429ebc0472e9d42260a898688997422432680f509961224c2e80472f161934b2291f11d4e598c226958b02d6138c2f885ef10862104575928b2cd6447427993e123f21b1495d98d72ba215bc2b692e110360abc9eb58d78eda5cf6295843d0cad59ae21b80670a120754b9e966b08f56176c5e91f12ec3562cb81ca371075132e2659644aba3208c40f87430f6e0ce2265c4cb30ba44740a880472f16598c22684e309c217c42f795d12e05105e20b8748aba31a4c34b8ea723f24dbe95d859d27fa1bdc3da98de899703d4265911d02a201b441d98bd2a1e4472265c0f52ec24e9c0e881850c9a598cae884e70d261b1426585b70a8e1db49b755d1a74e0744a8082fb03a65e2c91a8185008e03d4b31844d09ce17c436f84cb322e61f4ae8835301ad630e34c96951ee55e96bd291f2a8fb51f42a545c38b8617d2902d2010b0e4812bd2c58723e1422684498c3323603d4bd258c3a112646c07a8f1701ea5764c6b80472f161a642479273108620f4b31844d127623cc2f485f12d2a129cc3d97cd0d16160414a87af25c203dc07a8de3317a3de495d98c2b237117484458fb84566222c61c6c531862082844d0892c8b03d4bb05089afd203d484496451ead422607a8f651fde03d401590893236431c02380f5089a17bcb31843700ce4dc4bc5810102c649cc421883b15d6047c2ea86530cae1a4c34b876d23f2107cc8e911d2a1e47cc270859d103e4ff4c7d591d83162bdac8dd1b5218e64662ea924a97e713445f9591791f20ce41578094b22b4a3429658ad833a152ab1ac5db2c69517e01491e0925b12140c495330a0600240a2814907d2517a476c64906f51fbe1fc8773315a1fbc476892cb04f0d44c13591383aa0252a88c7710b2614b4a88890ab22314240ea8578b21f1644b4d42638906098ac86c7950ce94b4e0d88fbf09f24b4a464c16506061dcc46458fb8f6a1bdac6bc0f51de1632eb698f70b17f09f4c52c363029562460d89358b0f7165435184a6b0e702641b28829112e09f2c35c82d301d619e0d88564b09714240ea8144b0170754b9e57fd81425f92bf8c4f302aa4f82bf4c44101ea5762bd7c779237d5e865ef8cff167d43c624280672a66140c0c490f0af0b0a040c39722919362fc4648658af0351e4a355771852a50eabadc7790a595d4e2df864aae6b28dc4809322a38b1b1cb02513fa27e0d948e2572b82a201b4bb2883aae1b055c88e564f835a4d62af1c8731229571e02c83212e5528ae515822b147503be07784eaaa2b13e40ac836529175a2c9e15419a4b2018a9ccc3030461492e0b78303249601ca903c9293111478614097e88343222411740f581ea0684a8a975b2732478458340f58342009ca8a80f5007649bc94e51eba60e04c26fac49909e202644fe41a18342009401d805d1bea4786b5482d3213537d60d08025007601741339771160d2bce579920708a6473a579c45108b647aa53ec1a50b3607820d0c1a1298a2bcc84d970d052a522ca528df48343068407a8af321364e8c53e8295055a0abc6fa85d5294a03aca0c948b2d5e598cb0d85f5024215bc36e86eb06ae0d4425684b306f611f436482d503461e8c1e28d0523c23e6aa52c06104a25562a45d09b055a4e8c07594192d5e5294b31541981ea4a767f184531ffd37d60d080f52001226e44d988895e703d47f781a101ea00ec2288fe32b7a0a542288fe32002113434c82790bd25ac4be641a1a9c200ec0d08faf2c0603d4579977104ce4a72579caf30342580c07a97f125392bce0d094c52f0246cc35d98f321360ab49d1803b2f0e580c07a806331b2046c0e181c928fe37e457994191be937e66fc8df706715066700809902b25fca9b9ca3711ad4b4e435890f0ac94a8624c97ba83435384b0180f521360ab40d097a0a53b5ebc7f4c45108b63fa28f0c279112e492411883031fb52c1ec52845b160d45a64178060a2a73f7c0a98fcaa29b19e433a86470bc543d60ab910ca16b5cd40d1509d8386571a845d08b02ba05d48494e8d8f622f3213dc28304f5393ec05909e986305ac85a49418b9a25024e7c0eb03c121960a5814502fa0dd2338c6f10be909ee35f98d684c71e84c3941a184ce1aecc6c803b00ba0034030975b00ce023c07586710242598c95040f58076019c72781a121364e8ca7082ad055e29f4093827b004e017402d80f504c60b6416982d710ca12bc259846908fa4dccc3886d90dca08a401180bf014203040f0837b0b420f043d3914d1a0a30d461886151d1909ee0d094e11c9e29f4093909b055a4e8c035803b04f6114c84e978b2ee25e14b3196af01d61ba42fa94190de20d7c27396252c3615bc16a89cf095a11f40d18b12a13b47648ab90bb0b9e1a54577c16315dd09ee72781a114fa09ec84d4a7da1360ab4a7093a32eb6099c3638061253a12cc07598e327fe61f4b3186df0f3f))))) (q (q (q (ReplayFast.packedGroup 6 0x1f546d84d978fa61fac6cb4fdd8fce1f943e68d8c9f5b16147fd40ed81d603b40474f9b9fba3e6c0ad8facb25364a4909858323f164be3e28baeb25b146c5e659298b0a16248f8546fa43247cc2c7920c818703c409c80c328dd649e95183ed011d64960c68368b24712fc07980a8949300bc524591d8e261d22c8dcb57169a0b0c5a45919913a09f2c8bc3e507be1daac87c7a30785622e01492b5031a6122bd8c5e92f61612637086f505f20bfc26780daaf7f52644794dc988ba3722a2ac50905f60bfca2a5757898e0c0c5c556bf8de61b842f15687890e4b0271ece3d32553b460c996889d070c0c5c84e3d9d923a0c71e8e89a4c6389a71ece3d1c153a0e0078e4da98a11447444e3d801e009424380752a1a4b0403c817b08a23a0c71e8ed11c9957e607a8956a9bb0bec17c828129b953f60bd8368a9bb10741e05479850657e2a2ac1c7029537b612a8deca87b49d414d91e1a77e0b2a768c2fb05f2648a74cc58329f93a2637a832b1d26397627396629caf0a345b74231851a2d7a007c231108620b493a800e9ca70a645c14e3980ae0154011423180de08c270fc2551d393856194832705653406ab482c68463382c118802500ca003c15e8327063a0bec17c8d011c2a00ec9b8950d131a2624215899106fe3a1270ace65001e0af419483270562340418e8e150856387c14c8b7907ea3a1270fc23100ea1bcc37786e10dea114470f4e37804a01ea70ac2311bef0094a864dd387ea2642680c23100ea34026e5c03928b5340600782bd093e255cc9286b3287a114414c8e1c8463003c15e849f04623404143845d1bde255c3598dcb1b9f0a64a1e4d0184620c74194800f057a09ac37986e10dea0be46808b4716c208ac5b685e52a1a622c0148de51b9a13542638b669a030c74194800f057a09ac5d4c253168d08c6007845d04612e261298b4c84630af4193831d08560ca413586f30dc20be46e98dd707ea2d941188b89175219bc2f24b95871632f25c4c2fb05f225de5c48b95070e2eba17ed56927b508c65a6822b1711003e739992d1cca37dc007407580ca3b42007ce2700ea0bf40a88071001e12440d7883b24b60214016883f11b6577c4448327065604a40ee8977004e340402b823115f134064bb8027063a0cacc9742319c823b242ea9545016608c24bbc97912ee4dc2007c2fd035e01d40a8800f1bc50bf672982fd00ea557c0a696bf107620f492d88f31a02378c017800f29ba06b470a99310b225a42680cdef005e003ca6e81ad1a010bf617e80751b9e394c70ac2fb05fe61226e7c32706560bec0ee955f2a02062c7648e4132323a12680c2fb05fe3974c8b8edc85fb642c764807505fa17544cf991b1a02557c0a6806d107e236cbbc843e9a03395c9ad8e3885fb1bcc37085e480eb1bcc3708e151c16019471b8075004a515417e802d00724dc4bdf8ea085fb124492d8085035a394c17d82ff1d3101d670a8e0b1b9e38dc032849105fa0bfc7448181030e47840168039005e37646e68def1bae10dc01180751a01478692d82fb05fe02140d68e99829613bc4594e899c2a394a6e7d55f1b9d38de71b8e0b1c2a2404744993b3252394c0c081871d32478422e8dcca3c3164422e84c72c8a375a74cc45d1bdd3a2671b8e0b00ca385401294551ca6557c0c081871d12649cc9289010b22114426396451d0538de7058e15323a394a70ace371c160c9c195812903ba06bc2488e1501323a6427994792d0d3b4601294549d33019422e8de5004a5154744c4511d31385603281af09221bbc37082fd05f60be417f8e15004a25e45998b31004600b404288492d2e390c8f087ab1da23a22b4bc4912ad5385670a8e432d2e373270ac1af092200a4bab8de50b2205542798e1510f624040ff852701fa1314c2657579d6e5a5e24881af022e55ac4244ed1870e2d0a71bc327065604a40ee8e0b2bfe38dc0d782fb166538c647896909bef3994c968e73326637dc7058e2702a20c9c195812903ba12440d78e31050601c441d925b24ae021400081311c6f0d947424e31835e2cb2716c19d2ead385692d9257246537dec998e731cca64b4c9a99391c6e37dc7299273107a23cc420928b02c606b405582fb05fe557c0a581ab0a120a0c70a8e2d1c624c8cc9e96969c2b13bc0b18491036a3b442c8990f327a14a26fbc1ad05f60bfc6f98df7036a052c2848e149c6f38dc705593d8eda1a4cbc94e37b26a38dcc9dce532abf0c9c19582fb05fe050caaf97549c6f02ac0d5828302c649cc420887f107a23cc41d925b326e0bec17c8e2d0b22123cc3d82011c6e0fcc3cb83c2b27364b47329933326a0bec17f8e530a06052c0d68e0b24e620ec92d8e27326f12441558088b26b3904c95990b1ca6009c0349454b26739ccb01992ab2630bec17f8e57322e3b42680c64d0de61b8417c83030baa1794680592f82420182babc7a12ead64b673980f5325711746f1592988ba3792c93c4511c7964962288ea0b2470c0c1b28b86b24311742288dd89b9f11746e7591f8052547aa2ac2fd05fe10dca2a591d8312630ac8dc43705fa0bfc0139454adf31424b7c59178a12052ac6fc18b3185635e38389dcb1970a1c50358c38a065d52c45c19f0f420a1cbab586981aa0d4406d54b9890652e43cd8674ad93011c21b80672cc6113454e85f12d91) (q (ReplayFast.packedGroup 6 0x120403c82df16b608dc363951f057a65945c999678456049c5e9596581a2031c5dd8b0b0dfe5752cb1c5a127c901fe0cc807eb2c30cb418f826ab2bf6464498590f845e222e4458652b1c35b548ba5313b232242a3c4c7890cba1e6c98956298b4607340ec80932c52643c9dc542f893605aca174049a74e54040c2804931c15ab60a896ac9c63588c71856ada48620ecb0555e3a8d6578cb565207a40e5a42caec4812d95542e263950ab2b312ec25c814880ff121c143807eb21f1bb42828d990af558a62bc857d0a0e3662930c7530efa48c6b1489a69a5f0d3c3b74d2da4c248c2231c23f08c510261f1821103c910162048317080932262c391b6947b1c04988952e944f4c6ca974a13947a284c1608a26990f321c6968c890ac234da643cd2f190e15546454d2f8aae1564697590386420ccc09258d784a609547aa54c38906530ab98c38731ad599e35796669ebf0a0cb9844619ebe1182ab2c1e92ac946062c89180af1b5e2cbc65159893a4562bd8c59f2f6153760c994dcaa4b0284a9254f58a0a53d2ab9c6bf2ae5540e002953292df0d244b740f381e6540a731c00f1cc53ac671e8eb0a8371264a0d54fb80d253ea1b3c2f506cd5b0e24c96c2aa5711d4a9559018ec211eac50ccff25d6024ac36c253110d616eb578481004a12bc31796c0b04b0a845bd553fa61201b2a17d53f285d5f360e18964af6313f4ae454ed838e05ec28494ed2ba55ebe2ab91b8aeff360ca5b553b8d325f32a14c0412851515ebd896dea46723cc91988f0a6df17649b7543d8d7e1e54bc994c2a6b3551c9354da18d4250f26cfc49d2a7502962c084ac80930124052844b01ee1eb26cec6c330e936163b897ae9b070024a2b4d819b02360c6c287e11b41360e3e387d51b0536066ce8d810f96367a94cc4c72c29497e1628b4694834e8c01d8a4086f70f041e5875f06f53eb608a818f04353716a6580d29b831a542f584950d1934ee82c845320e10c668ec84532435044e69d811b022611fc2358dc506323704361925f0e923eb430b98a09f5b1bc43758faca4bf1b7c36d8fadacba36642bb4dc19a760454089847f08fa120492f4d9987de1eea292c0090022017218cc47d1a760454089847f09023eb418c95e7274600ecc9381ad040e4a6423f847d090214946cc920d21a64d648944d99890211f423f852509a21efc6cc8dc102e2131c58e4dc1a1aa42ec6e090d89f5b11f423f84810d8e626c2928fad31710c6623e847f09020a5418c92998d86497ec5c929d1f5b35147d6845326b642ea7d6d35b21ad0c66292831923a652fc836431986323eb490b431989e23eb490f90d90b0a05c4c8283189f5b17549ad90bb21b642ac80f945924be249a292cffd20063fec7d0900109e23eb43b884c70a49371669d811b022a1a4c23f847d090211ac14a825100aa08fc16c98250d86365415c83e107da0fbc110857b029a366494c8ffd1f263fec80084f1093655426e0c49509e255426ccc4d1234609d48cd919d0b0a36626cad927056535162ea985a9a77238c03082d9273927de26390d691c70f841f6822289af5c6c4fb8dc109ae238a4fbc7cd0faa1f1c6ca44418de248da089c113090211fc220806105a60a3226bc7e70fa2135a471c7cd0f8a364226bc7dd1b89118e1f697368883044ccac96af04961cc4020844b2cee11fc23e84810236110423185ad0b4627dcbbf923707ce1b7c37683130f4661b2231c24b09660b5415c83e13201110610a84b305aa0ad21a1d213098e436a13ad19b098e42aa089d9590082112cb57846b3206044c197831f07c20fb41f783e704ea08542bd92370de2575c1a182b484eb0104225967708fe11f4240846b00b6088c00485ad0b46052c27381a90dbe1bb4189990e8227640ccac96af0496044c10582070966018416c82b88227640ccac847d2cee1344020844b2d5e110423f849f009a044c03084d70b5a085c2d184a91a76049cb7688e304ea118a69dc24b04ce0ae2471c8e31a4e10f469e48e391c6349421e8d3a91c7238c30f921c88c734ac6a28bf71a7e35241a5870908c5656e19586f509cd135e25984d70c5e6092089d6af04961cc4020844b2cee11f4240846b0226085491e92592efe12cc2bd82f905f65154add83c30351238e3e687d51a2d118e30f84630e7a238c4a85331863e10341f39330b2076564b57804108960ad41a1824b057617d419783e107da1bc4c8184e6b2b35abc12587310082112ca6293a3324e072427386f10dea496403082692bad51d6a3a843eb2af34e43068d3cb04b0b64c125955890e53f2a1bc027286d33f62c687b1167633f45e659538496170aca8c8452b1559ae286966aa9871e54a6155f382e657caca7d7930a91653602085bd0899652e15082ccab9b0d8cae65949853261fab32c50900d2599213fd25304fd651e1438c2ab28b5cec339523390d6496c91953eb8536562c1fe93eab28713cc459883b2bb965060c393d4b27f066495f593dae9e0754b7c993b808a3a4404956e78d365b9ac9cc1d50af564d64b284ad0ade598ab2cc6a7091e129a991c20107064c8a48ec48312390e4e1b2965911820e4ac99c3590e2220543a449f784320d5c4fb59318c5a1d143a686dd064217d2373c6d90dcd3f7637a86e1099d39260af8e4898ef31dc63a87cf18c9365e7ee8d971b12) (ReplayFast.packedGroup 6 0x834bc88cdc983b1844638882f08ae031c1708c1d162531c6417871f13721c5438d86dd0c220b8c170845719be0d4406580c72a024ad42a38219102e597c1968b1318e219042fd96c1024931d623698ea8c23115c66f89b906a2513c38d87150e3e20bc06386112a024ad463a965098ef11f4c49854a98eb151c10c8c710c8a099c0924c73a7a646d2086c56102191846a27871f105e031c38a86d905f231cc25986110822525cbd492350c893076907912d02c246ea308cc73105e031c065944f0e3e1c5438d86d908ae337c4dc835105f21844209862392da0492308c4b3145e597c4fd83e518ea0b743228623050a184460f8c1d1a5a3122311d65f07ca0fcc07e8cad183e188a639d44f0e3e26e441780cb018e1c5436c8cdf05f231cc32282dd246a31d603b8cad2ca131ce10c882f289e1b641a882f918e62e14092821912da104c2dc4c7388ae0864a27871f137220bc06380c119be0d4409280f519ba27ec638965092db25b4a754bbf979a2efc2b08b3a98e331c48a98fb898e331c4887816921f531c60ae815122a13086396872f1031307e63b8c1f0fbe1f1c6354c1f98f21f9463446118c22454488781552385184630890fb02c245e260ed96718ee599c89f4623a30648a480793cb0b02164425992088c2305b40a991348c171844311860d0c4a3392303c60b184230743038c1e98431884638460b984231d43058c729a6719e4bc9959a99bb0f8c66e4d0d8e6660ec6038ec099d718343128c1c8987130c3b586f699cf1cbc1f2976c99c30f84398824b2ed918463118dbd0c2233aa66ecfa903b932b61f1841113f6274a655cc210c2231ca626c219024930de063923c8ff73eec0a98fcc8bff17fc3fd8f9702c23e8a3fdc159265d17fe0b7908a88af001c22b85fe8c3f1f148df46158c2a180c30e861919cd185630a860d0c22338230accdd0c4a36da304c6150c1236d430f8db68c1318343048db88c2b180c30a86191b7917fe1a892e30dba2534aad882f0bfa17fc16e87fb32ae180c30c8d408ff70d4413880550bee10dc3fd45ff86a22534aad85ff2c491fee2e2932c8bff0b842ff8d3d0c4a32b22ffc61d168d115e41780cb018e0d44aad894d01820be44dc8cdf0ff64b8c36c86dd08ae5dfc12685ff05c20cb49e68c4d186e180430d8cae986f351c61b83891a1931361708c4d0432615c21491bf0ba246f436091b51956163c8db4cab9956186c6994c4dacbe1afccbd4c4b988e312c3e78c4ca79b17fc1708b6c9f5364240a1424d848e093222bc32d08d211c4239854b02924f3417182dd12da19cc95f8457147665ec7d4897488af10dc10c97c908ad4f360108015279a093c16d85fea79b10dc2fe85f299bf0d441ef998f25c517fe66f85ff1b724f346db59978a461484552424d849a4cb29b1c5230a422eca62fd32d08e24d8c8944c07980e665c62f856118d5665e2ac855718c1301e6048c070aaa3042ccac045055a0252cc9c0c1019626e4996899b132a25d4cc8c51f236d663e36d8374b31b662c58f851d1639662e5938bbb0a3e2f2a62ec77902e6131c62e4c39985e30e428e8c2cb1cb3d3c22e91b4a65b032c996577f8482639294cc4f10b064a62a1bc115286d501e0308d83280e5dfa570c4750afe2b841f785a10f75662627896ccac6306d427884910b222124479890f011258c4b6959878ee23cdab4bc6bd237956eeadd94f6a797562c0b593caa6a312449a89620810b12440d780852d2e2122cc2c1b51b3d660e22e8f4eb30311448d5597fa36a116c22891b0b1cb08f401158098a6a1342309c6fd0c261ce2b82c7610f715a2e2ea94748cef1adc33b5521847e0ae2275c965011e010c2754a95ae0a43dc54a9030a1031c04a979521129119de33b94bb0f1e176c33a46778cee19e42ed85d931c9372e35c84ae970b00a495a8b8532fe42043b987792d16372c926836504fa225c92496050d921b1c16f91e324525b042e898d11efd372e014997f170a42043bc92b533025a2cb6a951f28be60243b999830d9241f40d784971b956606b45997f170a42043bc87732daa00a4a8f945f256a602407a998133061b243638f7f08b248a2cc1d9832eba4832cc1d96324256606cbf8b8521021de43b98029256a4934b0286c905aa56f48f1568bb2fe2e148408779256a1204b6d9128a10300a4a8f84812db644bc014951f256a120403c814d170a65fcb6a945f249a6024cc0921106ca1dd427990812d1604d2840c481035a06bc840809305aa12ba840d08132e2421acc0d97f0052547c95a8b852daa517cc04975daeba61ac4385809b01245cacbfc0292a3e517c8de8b8509024ad48db8771237e65f636484aeb2f717448de59798b8208a2cbbc56f2a2565d637886eb0a1d65ce4c38656b2e31b24cb1596db2be195aac2c5930b1a483264fc6db32d9323664d8c8d0d0a327a2e3c02104521bc437585c72b0965be075857103c14f363058ce0a0734f349514dcb8556372a66fd03932de337c3008ce4b2df186c3078db4a0731884303861319b927864f09038970b2e1495a945f0052547c3d486c92c0965b637585e4888f2a74011844701f213aacb5c04d024965a69458898b2cf46fc1b29140970b659c5f08481170a12bacb3c02909024934a2f951f129a2e4c8e2996716b6659616f84ae970b00a492682d5170a))) (q (ReplayFast.packedGroup 6 0x183c126898b0e1109364dc835114e629c46bb8d790e3e0934188477b8ab20f7406247378f86148437d89ab129224345cb8709871227722f3cc8119960f5c09583890ea648c44ee41b786a2115c041832d0856084c4dc8b1d06a2115c041832d0856084c10c89b90bce1db42a3894d036e10b43e1820d03d2337c656870910022c7c592851d0e6e25244a8890d1236166458c8b230ea61dec359919a923324642cb4709963e2c943b68cad13c1179e4a681b708ae020c66f85e68c3f1bfc4b145e786a20cb4215820d085a084c10c89b9164e1fdc58f8b0f173506de2fe874b28a20d4422b8083065a10ac1098bc28107020c2fe874b0106115c0db85fd06a209b2200c9eb133e008a0dbc0830bce2ce4200861f28a22f0a041c351036e1c6c38480830bce2ce4200861f13722c3e58e86ff16491c264048748860300ec04a408388ae06dc38483010bce2ce4200861f01060f8c6738cdf163e278658789e116311c2610c880f08610c0630f85e71672100459241b79372337c673808307c6187c2f38b3908020d44aad81b7129a0c046248c0b18de315c6368c630ab232b44b14301929a06dc2f38b390802187c04183e319ce337c4dc87090602312c6038c0f988e37e463347098dfa1c2462d4b9b96322c3c59289e192c62ca2180c94d1372337c673861f0bce2ce420083511bce06dc2a3845717360c0408a92e3052610c437c88190d6e1af47ff9171225a483c8fa85912e562782603cc0f18f90c062f38b39080226e40db85470c3e020c1a880fd0602048420a8c06981f303c634896318f1301e898900321b6484c04c957528492e6e2f38b39080226e42a3861f01060d440928415331a484a58ac54f01de301a0dbc5e71672100430f8e5919ce115c5cd8b151c2e2c8a0d9c2f50e4a08dc1a489ab128e268c41980c5036606dc14d90ee9c2f1a1459449638f9e258a6f3c61f0bce2ce42008b129b6b2c9c59487c5164933ae14d8c24995b1bfc3828c78986f268c55144018426100259ccc37167232b410c92b5304d32b659c92b52ac532ae1a4964a96730d443b7861f19ce115c59c8431042626e458e84310426086459394cb163e14749098c478fb61f2463d4b398bce0be40418331084e031c59c95e508ae032c60ec28b00ed303e6348c0f0ab231f25e9cceb19552f0e5908b250c362c4259cc35105f2020c19884270241031e06381a48bcf0d4459c82130bcd17de2fe85f70c292e6e10c981a961f2c7c587855916512ce666f808307c632b24f0cc67188e31ac4b1c7370ff7258c551461f81060f8c66f8351029a187c10c87fb13f604823fdc9b90c3e115c10c8431101e05344f0846d06a2396440b8c1d0ff527861a889b908ae396430f82190862205c40787fb029a020c59c955b177e27845cd4bbf890e19ca59cc3511372115c72c861f043210c440b880f0ff636d422b864d0515278624283692cb51fee0a689d318ea1fecaad94928c3f053404183e31cb2115c66f89b90c3e10c459c89fb13c2274c2a38795101a1fee14787fb17862f4c5df8fab02d243ba5e9c15302ba2efc7de4bc3a30e2efe34d829b19f11fee3fd91bc93c3337c04183e31672187c72c8ce713720d444b68bbf25c2556c4f04b9b973646f40b6816121f92f06ab2916c93c305342a389fb166e4afcaf28b45173617544f08bc2973746f48bd8153226d27865cd8b3d17a60e240f689e0977f2efc04183e319ce0d4497186df2cba15f42ab934c977f053430f8351299a049259cd5630c3f187c4174b37829a4d8ccc549b3a36a05cc0b0908e8c3f337c673808307c610545e094cb029a27ec4dc8b39136615f4b7f8b450c3e2cdc5df8d410eb64c0a6a0c14d1742662c0959128977f14845df8389173e34363ed9212977f14848df910d0fb604ac5cf461fa9962e645e48bcd0af6141c9818bcb0712187a5a2c46b0af52ce60a689fb167246e463895e52daa1ea47018b9907122f2a59cc557246e1b7c37687a716722e645d98b3b179604ac291838922192ce659b855917462f94095838922152cde59b8b41168a147c3e792128aaf2efc2ab8b450aaa2ce2638d3f123712f060a689b906a231c22abc5570ab22f02041c35108ae10acbb686d90622045466f820d042627ec10c842d19ce26e46868e870db20c4472a983b02ba058470b8e8b1a8239e46f38e2f06ca06ec0414e8b8e664ad42a38795051e321a70bce17256a3b4a72cc457304535066a095e52daa255a724c08f0561384610683e303c1380ec94946e99bb083466e4df98f8a31aa6dec007004536e6063882e9b6f1b242584db5829a01dc065882e9a8335046da8e491d1536d60ba815d1cb1350619a83311c2237e40b08e0299cb11a423885448ff744443fd45ff8bfe3394845817121e933962ff8f9a995b27ec4174c718ede151a60ed2bf105d25b61a8876e88af0d4422b92e28c23010458344578c220b8466f82f90db231c441780cb018e01dc22b896d195a2c4a22bc6110e3e31c441780cb05c2031c03b89b901820b6c22b8cdf183a33947ef91c31a8228bc1068cdd0d9256f4cbf4d4193f6443c0af965099cb307430886c731c9307630886d90e2a1c7c638882f01960b84063807701821b6c36f82e319be0d4417c8b13195a5db467289d3183a086410684290c8217c43dd965d0afa321c9f84ce593f6) (q (ReplayFast.packedGroup 6 0xbe410c859901de096c4f980cb0182253c45d8477133e015412e896f08de26ac23480230866170400585de93570cc459b9979004525be2a5896e84bb0cb412e843288ef22ec587825b13e60304065871f010611dc238977f0bca1b942e0976d1c72102ccb048bb81060ec41d783ad043216641a88b0f01de096c4a787571176020c1d883af075a08642cc8351161e03bc12d894f0eae25be25785b8929f0b8c31a8433065a09b245dc47f0b7122e6c3e8126911f1f145ae4827a8f61792401c4690cf217923abcc752e0d1c9603f81268c47188c090425b81060eb41d7825b16251c261f082db0865096e04183ad07622dcc5098083075a2dc404183ad07362d8c3848083075a2d1c3a9870501060df412d836b1176252c1a486250e79096e04183ad06fa096c3928b7484b703bc04183ad06a2096c59647258ea61c143e295bf12be252c4d5470981de08642cc8a1301060eb41cd837d06a232a46938d0906921d4c3928d2b0f8a1c24288875706d65704642815502be056c1f18fcf214e517c21947579172259c551854f0b651c9610c859901060e6c1d68d0905ea284c693872501de0df41a88ce72586096c11a8d1d190a0f5c1b580e7104d1c2610c859901060e6c1d68d090ea6284c69386fb01de0ebc1be83510e12256445b836b0242049464280c114e2130cb4e8cdc84b70f9410c857114e21ef4708966b023903be10c859901060eb440180ef13c22cec3ab852304b61cc4695867f1a45096e5b480ef13c21d5c2918b3b1006020c20787c30432166450983ad06fa5db411a899f009a32a46958d2712de0d2431087510df6253c4a4888f121a096c34d877c96d30d44041840f05f2490407789e10eae148c10c8599176e03bc4f087571676200c10c85990a4619fc5de475781060ec410c85990eae0eb4694475781060eb41cd83b11a1e200c04183ad0762352c59d89e11006205c041840f0f861d5c4a38a1301060ec4342867f16d232ac6b38ce11b7d2da604183b106a22f6417c8ce1248232e23abc8b713461d5a59dc9e101de205c04182190b320eb41d88d250a46350a4f0c81701060eb41d78c3501060ebc1d6880318761a1433f8c2519c230ca3abc08307620df43ab836b2b822a8c094854f1c22323464d8ce10cfe32624d5c625135503be10c83510242020c2078b0f0e3e0d4406580c101de019459d86e5044e3132077cb690106200c40b840f04321664587871f075a0ebc1d8835118ea1674092970701de1b942f240ef81060ec41d789e118ea03040658b0f0e3e0d4417c82270a0203bc2ef4b37adfe2cda5b4c0830182032c1d683af07360d4417c82191ff63ae4120895516252cee03f85e49673153c64383e50f792cde21d84691a661792599c3e50ffa10ca42cd423098e216249cc93916663ed47d1814f1f8d2c3eb178b0e91f3496c429424193f65ff466e88f908e20902599cb3326163e62599c16702aa3e5a595c02500ed2c661f183e106012c3e04183ad16da10f45b34a138e2a1cb4041835105f21d2c3a48421081e0484092976d04c253aa4eecb6916e62d8c5b58a1313ba2dd44ac8555186d27ae61c8b0f13d634d2587c5230a42347a557cb7316e21cdc6868b6a94271f6c3e48d4883db45b45b58b1303da2cb24f5c51f1a5127765b98b6316e21bec4ee41e39426078a23cc4792d7906ce5af8b7316c62dc45968b75168e1bec3e281b289870f8c4f581dc81df020c18580c101960e6c1d8835105f2089ca1480ef098529c61f1840913d703d4219422788760be4bb69415044e008a4f0c46f08ee152a4c5c98b133f0864a6b498b81060ebc1d8962f0a8d1326c1d84c892db33ac8d3496184524cb22ccc351019a04822abc1bb2bd9132639687330aae396c77085990991245e19a9790917f4c04896815502be3f2a120c04504811cde59b998c8c37131c84845998b32186c0958b1f0fb62c9a30dcba10fb62e622cccb3b0fb62d0a264cb25173e04ac5a0445787b24982120c32d066a090218bd177200a0544899424d9f422abc7fd424180ce1d7495141b79c06155c0db8b1e847b011404741b7966e4832041c45706a2020c196842b0432083410981b712da20bc4dc8547047a090405580cb018225341268b371b7a11a495f801b1ff6317c0ae9992849b001cbbf96ff13c627444fa89e913ca32b428e80e7099106de1a8876f129a0d4422b8083065a10ac10982191372151c66f824d062e2e8466f8b9f036e337c2cc8b4a8bcf1d442ac83dd122d16661a8845701060cb4215821919be2e6466f845706a2020c196842d085607a4106852316661f0c6558951123616642cb855923360d4422b8083065a10b466f8ba310021a9c5ce4317849a0d4422b8083065a10ac0db842d0f8608342f385230e0a0e243a9870912be25644a588b706d60c5c22b835101060cb4215820d16810dae1eb836a862f32acb258317134e04ac59545e786a2115c041832d085608345a181b719be115c1a88083065a10ac1068213043226e42a3882f13f63502126c9b917760d4422b8083065a10ac10982191372151c5d981b706a2115c041832d085a1f0c2158213041a337c4dc8521049a324c6bd83d702560e243a989a7221a22fc4fd896106221be4384424d836e14841a8845701060cb421687c30856083466f89b90df6179c1a487370c36) (ReplayFast.packedGroup 6 0x130c16442598b82151c0d98329064e0ae4305825909862d22305c5e70b82151c2fe8329064e0ae409786e1063a37bc15086bd0e8e0b22301c06f249e49aa2f3c5c10a8e06cc19483270572174432685fd0dc21bcc2ef81e3053632d22e0ce270bd21a4c2dec299093a5b122bed7b3126911be017825308dd151e09785471c661ae4bde8e348a8f0a6c2a3812f0afa37ac35c97bd1bdd15f634996e1113e496ca1c4547ad5e15f42a345998dc20c743a4457d825e1ae4b57857d2f7a3a822bec4c3064e0ca415c96af0dea0cac5c093b908862df22a3ce3301823a7228ac5eb1cdd130e14d82ab1c3506ce18e8329036609b2164c2c90c06183467d86691ab50b2667b8d5f0cd218646ac41b3836604bc34986350d861ae4164446f85421274b6c42c986520c7413596af064e1bbc3dd82510572130c16485d51c6a11bc75044c980725b62261ce7f0baa0b265e78b7f0d122f520d9c62f0dd104be753812f0d26094471e85d5321d04be349812f1ce63a9c71e864d0da21f0c0d9800f1c9a38f43268329064e0bc415c82c91262211423b84511c3a01d403784c288ef123c49388eb0e4e24c4452925b05424564a9a8089059a5b941ea96230abe22bc3aa896885930cb4164840ba91e01ba1c2c48f0e4e496c15091592a6a022416696e50ea20f54b11855f115e25a2196c07532150b2671e864d05f237cc15098fb051a33ca0d9ce73025e094c6f1412f8d260ca419382fb05f20cb40978e71091e003c71e82c9230e58e42108e77070a0f143b6988d124e4a4415992510366386cade8e6e870b461c007819302fa063c6ff8e451c765094bfb883a859304bc7388e3d0c9a1b3c2fe832d0dde1b841be82c90992102c73b87ab0ef20e12205ce711c7a19340078195051d04be19687c30d261bbc37082f91d4e003c71e81e90c9a1b3c2fe812f08ee0df42648293032a06343d583af070a0f343bc8801102e08247218303198e33042f38c7e870b0ebc205838519ad132617d82f9194a328c1bf8387194e102c1c244c392ae37ca23bc29b1c7a19340078329064e11dc0c982b3051a328223bd29b1c7a003c1948327063a0cac700848f032a05ec9fd8e47080713ccaa8412f8bfa04bc164c2fb05f211dc60c8813070a0b241c3838918290b2617d82f9197a0e4460b412f825e1a4c14d9275277e0b22097c5fd001e07a417d82f907e604bc65e84c9079e1f0c4028cc3068a100c468894b0e7d04be1f985fd001e07a471e87c30d260cec26183cf0806234446688cf1156252c45b89a3121a54bc097876d0fe6201432a8cef124e5704bb28aa2825f38f43e18329064e0c7419582fb05f20f14247851527f65cc4c618c231c8e04bcacb45158c9a14543a9893f0516269c0ad8c128a2b308c67695971022145466d44c387e60bec17c800f03d217f426184c9878a3a12261c33b0f861fcc4028cd1199a289cadb447785f60be423b8381172911de17d82f9182a0dfc60b446f8072125c15096d88817204c4028cd6870b0df43e18327063a0bec17c8801101a205c2158cf1199e33146768cdb070a54bc61189470412268c4c78c82879b0bec17c8cbf070e33221d7c2fb05f242c417d82f907060e3465e432d8dde0c9c3dd86d10c9a38f47388eb304bb1a4c1948327053649d41598ca119764a44336889f19721f2c164425b9bba117c757424f8baa2d4a123c7d1135909069299640844f2d645aa860116a507b612a8cd883c7094c1948327063a0cac6f641b38caa249c56388b31cf613cca2a8e4481972e4c1bf8ba081830a6493f929480ab15d41f880f70f7a1bb4276400b80aa0d44005812481072f245e587c51799002e0418421018201540058a13075a0ebc1d89693155d03064c58055961e0d4402a811525dd01560418055081e002c5098b0f0e3e0eb41d7839b07620df41a882f92c5e032c00380c1007e5054673873313d62772065c43b08e6178c2f286b7100503061a88b0f25de030406580230b8258bc005808300aa58ec1d683af07360ec44b082452546337439b81ec81df20ac21f4057887211a42a484d480ab2c3c38f80ef0bc6020c1cd83ad161e0d4402b870901de0ebc97787250182032cb1780550016284c1d882f90dca1bc421d86eb0b7a170412084c303660f942058dbd008259742be81e317a62c544b641b385f25db4a0a824e81df0be41a8808307360ebc58792ef0182015c06583b11426002c02a870901de10cc198824107c60f349a985fd07620eb41cd81b283c7151c4f58b39062d06de3b5910881df102c07a862319ba3ea439784c880af0d4458792ef0182032cb1780550016284c38f8083075a0ebc1cd83b105f2015c20580ef0c866364bb68b37282a091c011847908de19e445c40ef81060e6c1d78351161e4bbc06082f907620eb438f8a1300160154b1780cb00ae1c7c2f1840b0dca001c11340578a8e10cc19683e307ca0f844fd81e300ae1c94077804125f2182c45f8c1f0e6e48a2077c32d1355015e19683312d824ffa02acb0f0e3e020c1d683b106a20be44f9805700aa0974b17894f018203bc12d862b04ce10cc0db85e50cf265e423c41b787c6020c1d783b1001658bc2a38ce709661bc4614857d036d096e8a6812681df253c12e805500ae11bc23480231356170421982670bc5002e587871f01060eb41d783b106a2)))) (q (q (ReplayFast.packedGroup 6 0x653a204c19f2d110986130803f007a60c2130c05b00ba098492c41e382022c12092c12503c63b22196c5c901dd078e0f1840908fe117c6e58ec285d314d4267412f892a23ba092c1e3024a120404584ae824b06cc1748e0b03c6022c092832d0986539409744c392ca598c2b784b2825f5de4097968b029a557c49c432d8dc21bd409284d3065606cc09781e301160c9c17d82ff32b6598c0f284c32ef214f40a681a300da052c41d884108d613bc92d928b09560cb42c085271bc914f6195832703ca557c49c8a951809130e04598ce824b0cac0d9812f063a04940f1808b0dc21bd417c82ff0986656c2258005309a034c26785370a7a12aa261c1e301161b8437a84c329ca133a261c541065606cc097831d024a130c17c80d7029a01b40f1884315d616642cd8eb731563b322ccc1e3148a39ca2a0c1e3098639cc2d08a44823b032408e44c39d8606cc22f8de2865b0cb473244098366378a097c12f1ce50f3624e88ee85d3130c6f141e39d4e64ac0d9c2e903c639cc07a83cd036608cc00792631c410f3673982e901ea078c71e8e2124c6381a174c1e31ce61bcc37083292c0601d42f285fb2fa6022c1e641b383c6381c0d98e7283c7150437486f30dc2178c73980f501160ba412881e30c1238cc2cc82ab2ab210222ccc0f50b311026b018ee285d339cc193832901ea0aec04582e905da150437486f30dc2178c18e84b300c208642048747085e182414085999c32498c71944099ce6022c2598219312603d4370831d0dea0cac17d82f905fe107c2d085a7099e04842048b85004e5e6406d45419ce6538437986e10bca39cc045831d0656099cc3e8541096601842cc85ad2de9150604586f30652099cb609430879b099c31f43af8baa2ed2196cebd264a389a139c2fb05fe1424b344271a4ba292212dc5eb2d8909660078ea684631ec496941e38dc258aa045c273046238f40458eb10d7e3acc35d831d0dc21d1c19386ef0f763abc374825b236a0a0c0f180f504b20ca41388257195e32cc65886890fa2328416d8ca684e708c4196425b86fa022c1188e3d03c603d412c86f306520c742a085fb04b6179c36386c104e63b8c13882570bd60ebc6578ce905c20f322f3c08b2fd2078a2a0c37d0462078c033808b0dde1b8417d82f9086e56f416d82d51a0a309c1398eb10d7e1974335915b0f4d09ce37786e10d821b243d2425b846238f40458e8f0d823a82118c08b04621b1c0f180f504b65fa4c908e8e84b7022c0f182310d8e1b1432680f500ce1bcc37786e105f60be421b95bd05b60b54325825b07860f043d1854122b5096e32686ef0dc20bec17c87a51a0a46d422e8dd68463193404581e301ea096c365963f0116078c07a823084b7022c0f180f5093e096a0f1c08b0de61bbc3708327063a09cc0f186c70d821b2437487bb0e8e5abc2f385df0bee18642ea8d391a7e34f434487d119ea0b6c68945f79dc6114c75045e783c609cc04586c70dd25abc18e86e10d921d1c19386ef0f761b0416a82e10bce38d47738ee31d4217ac1558d4f1ac21f446af45e78116078c36382730d821b8437985df0d921ba4b5785e705be0c743a383290bee182a30ccee508a63a8a305c2ab1c65179e04582df05c20b540f186c70dd20c9c37786c90f761b0437986e10bbe175418e86e10e8e32d46a68d5b1aba35643e8860f1dc9078e0f18ea68a2b49449298922865b022c3608ec884e7078c045869304b61aec3638e21287e3ac212dc08b0de61b844138329063a09c437082310e8e1ba430a8ec284b337743608dee8463022c364825a83c7022c37986e103c608c441382590d8a58fa12cc00f3116537471e85d51c7a193437086ef0f4a0be422e8dd71be237343b983031add08c60f18e3d04626224498884500de3722118c5d51c79078e1968e891c1506ce71e800f025f08cc705408b825e022c70a95bc825f0c9c0458329036639cc09782310d720c74194827303c604bc11886b9063a1b8435e87470de60ca4b5f85f704b23b9212ec2b30125096619386ef025e08c435e87bb04ba39ca089d09b022612b2118ce7304b20ca419382b3053608c2164c49909e252b212cc12f0116019c37986ef06520c9c24082590566192c81c82c901160ca4277960f1ce6179c28a8dd88bcf022c194960f0985145624a95508987115474942c9811604bc19383290566024c24086ef0de6192c03390392c1e39cc12c86931bde3a8414d8895126a116477186c31dce505c76e82b98ad612b212cc329064e06ce159909a81170964164808b0baa39fa045c2591c36022c6ea802f059239fc24e86930986021cab888488117130c12c82c91cfe386c24e81b306520c9c15c812f0d261bbc28a8e7d0d861eec0458e6f2d5e17a42e0c68d126a151e2ea95708117468c73f98a705f60bfc92d88eb303a022ca0b84ef035a39ec0a596dd1c8a13cc73b45159cfe17f437496af1cde14546e08cb70c3a55c449a42c984b20ca419382b9025e1b8418e86b90d7a1ba41648e7c84b317042a3829b06520c9c15c860b0bce04bc2e082592d5e151c2fe81b3064e1bbc75086bd0f763a8c70f825c8bcf06cc2e085470536179a305c5eb1701179e1948327057219342fe86f30dc2177c12a85d1196909662e085470bfa0ca419382b9025e1b8418e85e704b238d435e82c98e8e) (q (ReplayFast.packedGroup 6 0xa0c4f54c638e42134a1d8c3b123f2317e21b930e98b710dc2304c4d8042003400a801f1335312e50c8a6104562a9a623c1932c190ec621b83b13151257621b98a8876325741d88469001a00548018c4700f131262688c4c87630ec4006801512ba311e10a805a92bb11a425643b188e2003400f895d237e312cc4c85a9188e312408a80d307624b6a625c9751896315e86d8171242531361a189949897003421c801f022a5aea624c4710872134426987193131311e23884692b5d25764ba837d08e2007c21b816f02ba05d4623895d226205140d68c4923c600e424b946300dd312600f847102ba44c40a4975508d262642d4875f0a8a1c647679108988f05d40ae80152bd246a489c495d88e211a400f907d204e40d42d4952512b930eeab297a498730c8c9b34c3791e2496cc9b491f9f623e7c0ad8ff0820b165c48f8104986b007c0a283a7029530ce0e395d29853163cc7440a381ae028c0694c2588fe1af48a44c239e3a11548604c1fa4be2dba60ccb6f168e0b045af4c178d36528260ac66d100a1ea25b4c35b16d1304e0598bba98170d541719352980f1f143a895be858b0fcc34982c5323530163af87aa94b3296c3ee8a5897b31424c9c4bd5a33e41c407a8f7497a7468483980f51eed14be38e852f097312e42674bcf87c60f84049486181c60f4c41942d787c20b5c2194391867a02bc383839110c1233616b88cc978b204c9be479f81ee1e7a2b2d4a70ac922f629d880b263d21d6337940890cf14fc95240e986b603a471c81228bef04ec1f485f690bf0eec6974623874e188a36ac027280d184e1098fd885bb0d5416e842a880f0d14203931b0c25136e99f8674869713f42a4410786961f3c072810710be219c96f895309b61b5439d417784ee05dc43a88bc89bf1cac18d88ff09bd2f0e84981571f6909361268ac782ae2b1a0dec12b037923f647e809497770cf449f4bb78a46424a5d1c0b5016226fa5d0d11508a24472380c701015e4c44ae143ad869a0eb42164b9fa6c23fda5cdc2812d512e662a69630972f124491984a6911b0f4411b834111192e562c998e897270fdcbff4b818d6e64325bed09b047e5342524c8b309e6441a518c099146128f65248a3c96db1b1ca724b69847e19723abc7a10ead2d5644a8c748eaf5c1c44a8756969312449624b379b5236ac3ee8d86961716ac362882282af2cdc0ab8b0b1e512c56a6186b716d12c2e58a970d1692058c0ab90f7161605bc0a68b55221602ac3d097332e321074c7982830796591c35f94870e9644c4b8e912a96ab08cc8974b4982ae2d245aa8b1512ae2db489787c300de210c41d8aeb26aa24ec3598e5120620e14b0c4b6da25e01bc4218aeb127644c48188491132e58643e49158932f01bc4cb962096d358d4abe4b4982de055c0b190f716922c2a5aac15722052d265a49102865b13141964b49a2165ccc8958451091a1a9c5a4911496a716249624b49ad5e2cee2f497dc967324d4a0b4113822612ca59bc45d02ae447458acb0b02c6055c8d490f688931ccc3988448961f08cc8de4b0b82ae05c48944ac7a1a6057c8484aaf8f2e1adc33a4a9188fe49da538c323063e0792524ca491a321f1468b4a498fa21f2c6a34a3d9a96346c3ee8d48944f1e843ab4a13b20e03524f5c9eb0cf10cfe19f8a3c93e71e0c3c7910893d71e2c3ce910886231c6c18849e18eb64eaa43cc58d2c0115ce2b9967c837b0f5c4d381bd10f222f24eec3e303c926ae1e89266933f0fdc166498b898e149c459890092df0a1450349618ee22c2a4a7d3952b8a59344a5c00505aa4a8a44dc5090289158e44d92508987130c8da8563108b116c8dd4563898646d422e8f4f04ce158c7ed80252d8266022b1c4c3236a11747a780f524c64152261d4e1237a252c7ed84c308fa1754aef8aeb129e194a261c4c3237253848de894b1fb608cc8a591b71912562c278883b24b623a42b1905501ea3d3c22a91ab09325b322b1c49b264a06d42b18f4f25121364b0891aa8987252c7ed93bd236e25847a7845f08aa46ec8d586c7098621124b0c94b1fb64ef48db80f5108b4154a7091bd0466452cac5884315d621140b583cd0baa49b4b45494b92c2252c4b6d3bd2371252e4b08b852166252c0c4819522164a848a5494b92c253848de85d51296249c46b86530cae55143b684c50d2631da4a5c48100f20014948894b04f12586a7091bd0baa2e148598481236e510c4a7c693095d252e14a82ab2546415247dc299297d234e020805e8eab094c3aa48d1a946070c0bc8a908ffb1ff43dd436b8ea60daa466c355047e09aa45fd6272ca922ee2f58bc49173141423d453988fe1ae42ed85390cf1225623a94db2a0d20be0328025088d20aec9381e0904f17aca4d45138a26586240ad1e124e91d5634d96d688ef0a84359892712622bac23b88eb114a23d48ac82cd0fae5a4239fc0e9024114e63c586f68a6314e42984725868a07acad946f583ea499a086c6ff021a23ec39d46f386b21d1a374c359102a6472365c1f90a42234cadc465d87da5f8a321c713285918ae3fb83b10859002e17c800b075a0ccc19b882f021e3f62311c13b06e5187638a8353062503e607c96328c330ec4404842c8c171c4c96b45f787564f7a2f3d705265619e22ccc48f0d4656aa2a0c2672d8114f6143819f0f42) (ReplayFast.packedGroup 6 0x4cfc31c8af395a610f45554a6392b20fac0a68cb9071e0d0c006843714c6437c85b8fa718461dc4c6594cd15e5298e229845f08b63e7478994cd217125661f5814d1972134421b895914c6318e85e845321bd298e0a68437332e148c0af8ab3186a4234229909692b30fac0a68cb909a20d0c3f0843712b2665c291815f15562acc3168c350ada2aa48468443154125660a68cb921a51e0622a8f1887d70faca658a688e0f053423884690872318a1f5c38f029a0d0c3ee83f308e211a421d8439086e298c28885490a9632e44558af514da0bcc19d8707015e27049ae8abb09a61cac36d871d1b322b5451183d10456285c9a5835b144208ec06f883312b217543c0875307d629fa06fc0df01ce04841078a0894c70d0c3f187e1197e134465e8ba3285a298c38888631897148c62540b594ca02d45524a63974610dca1692a70e22218c3168c4b016a298c8e94cc18456286265fc7dd14da02d42688aac97472e8c53080af138532f655580b514d52a7e62f8a9f15361f245454cbb81b6190c0694cb988e211a421c854b0e26134a65bccb715ce1fac5664cb78fc21f8c5624cab99564fd2649c43b087248fc18592e4986b11c400f81491926051257acc350fba1f4457a4c6398c6152a3acc72f0eb2022c8844cb58e3232c621c84ce995f54a44564cad88761c4431985dc995732ac56787d1159132ae3f487d715e132a61158a6495c722ac50b8ae315ae1f7456a4ae38c6a049a534cae3068515b621c84370ad9298e21c843714ca29bc53484430ada298a653c3bf1301329638984ce994710ec38885e493eb1c3c3ac87a293e30d0c2388469001a10e400f89f50a961f744f8864329961c4c641405788e21c4c02b495f8686003400f80d301b60864321895e9943193c51d4c9b88d2003403c4c9980f20a3a649c571115932361708980991310ec21b85f2990f0a3c4c04c858c1e2692515ca2b1429320e06984d298ff606447a4c6f887610dc30b4c6984724c6262fcc5f15ea1f5c5664c5f8fc61f2c5674add95ba2bb43f48acc85d31c641744c3595e21f2c5764afb88e611a431c86370ce52b8e3ee89ac95bb1f743f18ac89383272c3ee89c0859f55a41674a9786424ada2b6c56d09c9296639787592211293e3e289ac944729645274a17942e288a307c60f12f92a3e21d8c6e94bf11cc234933d0e8e1c443394a2194be2b7a230c05d08c1285e50b87dd1441297e56e87dd151d284e239847106b2645c21748ab91562b9c57187dd1525257e4af8ac9159a1f64562495f92be2b9c3f28aec92bf1f7c3ed8ae292bb25743ea87e115e9257657487cb15cd23ee3ea89b4915722ac54d87d9152d22ae3f387e115d90d0e1a18980876313944cc434394be400c62f847108d2007c45583b1098a637462f88ab076213141a18471001a007cbfe81830746036a1d8c95d18be23ec4558c3518fe01bc420928b076200344af8a132ed23b7c770986094273b6476d986092bf257445588fb18be0ec400698df1d9e6182455c8ab18d223ec1d8800d1cc2397c22a98611e6522ae63f8015086e0544455895f315225d4064960692bf01bc41f88ab098a31a42288c7f02a2215c62f84690042003400a801f190a25d41d985371322266c25681fb15f64342455cc7f02a223ec037884110fe317c5098c83190a0df42388469002a023c4ba8995035a0efc1dc83b3074e150c4d88989132226342c0870506765cc40ff895f11564d3a642ca5f0762068c4ba4c8394be0ec428881a30686278a509c995001a007c62f8a131906317c2388469087610e49098ecf1d9a1e34c564c8380de31fc0a888fb108221fc62f8c830a3a25d41df89b09907054407e801525ce07fa61ac1d5186923ee21b91db001a005447d845308aa320c842926f1e19320e63f806f1076496c62f9411251206b461a913091f7468c47d9074986b11c461a4c7f80de20ec63f83b1207e10dc8b0925b08a6460c1d8843722c200e424b800d002a11547a0926f24f6468a63fc3b11cd639b421b9161001a1154c308f408c1f183c4d64c6d88e25bfc2bf4c5f98da1a4c62f8c7788d212ba637c7110bc531b663791a31352317c16f86c7001a005421b8c6c98df0ec415e8431237e26441fa917498db0174c1745fb848617ea33fc9a50cfe26d262fd1f918ee10dc62f8c6f2346003400a8f6308b649bc8f64c5f88a247e252fca5f18be10dc8e8800d002a31b47b1845300ba099c9044c6d94be317c636843723a2468c4ab80c120d531b662f8a5f076245ac006951f2a1a31fc63691a298ff11a4006807b00f2547cb744c4988d2003403d4a5f92ba297c8df8469327e53340cf8c4894bf5aa4a6683b11906468cb748dd32d52297cb4794cd0762320c8d1843b190a460c1818c7f0bc61c7c4c44a5fa99a0ec4b548c832dd2468c52f8dd3190b63848534a5fa99a0ec4b548c832dd2468c6428a5f024e460c69683f51519297ea6696a91906468c1d896e906060df400680152c0a016c02e8db90c6a297c53383f50baa4612642c5fd024e31fe05582550ba631fcbf78a1c99075aa4234996519030054006805c98ff0c0c2e98a6698fb36e44c44c6f98de46fa63cc469001a01ec1d9807898df0af41d8837d18dd2e5e2c88b9698ef0ec421b845122c131be2188dd298db374c8df4c69886e476a4f5c47308d2))) (q (ReplayFast.packedGroup 6 0x11a403c8471042205142c085ff07fd015e0de817708e210e421b8057065e0c9c1f283e307be0c4c2068acf150a28442bd871509da29bc55f83872f5d015e0de835900ae02d6370874880af08240de8359085a1374006801f016a0e6c1d983ad197631e41d981bd00ae007c1ce847102920dac26e8021001a005462684df080210f44f144df88d210dc29084ad09be055c7f884511fc9137e53190bc89bb11c423481970a910e6e0de836b0736063c51d84b5087a28ca25ac4390e2613521cdc177037a0e6ca6583c88737007c5258caf073502d605a834314721f7c51f40b5841206f41ac842d068611c4234839d07660eb42a4895f00ae02d426f853709ba12c425a44dd803e11c40a48ac514d629ec26e89ec8a6f1cb400680152ded02d61ac83430de6297c38880b50fbe27b465e8ad3332e437c2e790e0816b2b144f480b51582665c32790e089bf11a4258838889bb2aac98e8a04896b1f7c4f480b5332e432435a90ac871310dcaec421393521f7c4cd4209868605dc1048213082206f41ac95db0ff9084e57487df159d083622e8f5a841310740de835902ee11c4234800d003e0b84624894d041a084c1048a4b2552052cc8e80d90a8606a2109c47108d2003400f8549296e084c9548a4a842711c400f8149071108360de841d05c22534624820d042606f42388469001a007c0a2821d0a92190c06d83898bfe275202ac055132106f602a8991068626b43ed81770042003400a801f13360d0c3ed83ff029a07a4238801f042208640a28979136a25c40de839b131906f60718753071206f42a7981487ff313410b897487370f9499043918ade07820bbc1771362293c1a1431b869a0f7c1cd842e862711cc238833107be06da179c439126506fe0068015086e0174c594177868606fc1798313019a0c6c1c8993302ed0e461a182f3062603343e381bf32662bca18dcab10f8e2aaa189c3130f8e1f24562431395ce1f4c56642f386d60bcc56b81bf06b210f4c8e8ab085e70dac0df835906861f241798ac129960c4c10c92a70e1218b4529868915a10c4e1b58a67019a2a9c0068015003e271c06c80b3256618e402f8a1d00a23c5a179c3430f9206fc1ac843d05e6647455242f3a996033453081eb90c633020dfc7af00aa0d0c54d8a9f0f8e03345498a8706d610f4546405586860fcc02a87af0f962a7c57a895d019a0dac5588177887a2b5a02ac055136103963138c88819b003421c801f0c861c4cc8e81bf06a6320a02ac3430fc60334534805501ca27a462f8cb71b320dac36d8ac126fa286c1798cbf045629941a980d10625039602a80cd14d20e440f5831b18de0fac2b683ef1b3233fc3df86db0eca153ca16937d02ee0f4c1ff8a191552270c55080e514e50ffe21e8a1d15a2271c55b8a7701cb0d0411c80e508860bd426f431b83d60d0c3f08af283d70d0c3f0843b087210dc99f871125fa50b41b5895d1556287c4e48adb0ada4b941a0872904722ae453d84b501ca0bd41e7831b11fe110c26e4055819a29a41a181eb00aa0e4467f895d06d60fae56c843d156501561a187e3086e317c65b8a5100aa2ad44318343196e286c1798341046e0afc2fe862d0c662b0c5608cbf0886190c2dd89c5124a22444bf41eb94d20d0c3f181eb196e2944500886314360fac179c2f306d62b021f5c2bf068632dc62f843b087217f43168ac30e5232fc3218713138a4b94071805114ea0bd444642f394364bec65441eb819a07ac179439188721c4c0df89f1099d0dae3198a8e85e729a41a187e1087610e44f6895d14ae28140df856d07a22aac55c872b087a2b4c99f8711143e50b49728341046e0afc4e48a7b03de0bd41c1886125d907ae0668a690042003421c8015003e0bcc4f889d503d6100421e8ca513c50bce53481bf053b26044ca843d134207ae3348cac837f10e429b8ca482ef280c21e89fe81cf0e9c95440df811e0ad2066c3430fba003400f814d071e037c05583eb15ba2bd461a80cd01a6272ca6380d5192607d453f83cf01ce33fc50440e7887204ac0bb8511099d03360a6834307d62b7457a8c3507e602ac1c787dd086e0e4450481eb0e0e0f4c066935d14da0dac55d82f3067624fc53f872b01ce229c97a8765115a20cc43b88cf1b32153c0df83ff053a288a383c1eb01560e3c0a6800d003e036c5568c930a4629fc1e7812b02ed0fae0a6800d003e0fac32194cb01b50fae0a6800d003e37121b5c0ab071e0534006801f14da034c19d893f114e22dc1b58a0907230fc4107996e81bf05341a187dd08e211a421b83eb0f02037c2a58aad12b2148c63140df86861f7426880df0e0e29b206fc34315ba2bd41f988ab071e1f7421d8439086e0bcc19d893f114e0e444e0935d1576134c39586db0e3a366456a8a2307a208ac50b934b06b6288406f823b10650e461a187dd15ba2bd421c81f509a656d455d80e5072125660a6834315ba2bd461a87dd08e211a42a58aad0a46326c49c8fa3086e42f41a183f311561f744ac90e10d72298e22890c892b30d0c57a83f30c9a08cc2ea90ad15aa2b8c15f8c9f1b32288a3c0c3eb12b2298ca65814d197213441a187e118461e0431c8633189611a400680791f451e0621b8aab0a461e0485e4c23829a32e426883430fc2003400a8c2300b932fe1a18cb7154a18cc21e8ac09847) (q (ReplayFast.packedGroup 6 0x64c0f0462b9302077411f82d304d609dc234800d002a0a3403c819903264514197939c8c1b11a400683a70bf701e4146427785a60a2c4c0400b83ba08fc169835504da17f446683e11362015c3e1805508e611a400680150bf619e457d89ad00b6002c4c4827706fa0e748408753131909de1f0800d002a016c13b82888bf723341f0800d002a17ec13b805a8bf70a344c045bb8e5a1cbc40d456d80aa31da2b0c9a10c9e26a226fc56118e1111631b8a8e83bb01540ee444385360aac82441dd930a26a40ee83d9887610dc2fd41dd8d02269202ac9b100aa10ec21b934b0116015c0ee83d91022169c2d685a1135a269400684370c1a3b1c90a91d7241e45c4c598443088a29e40898d3a88c711c421c843709ca0fc69dc80f70af50f6623484ad03b90f4621c843701ee13b20eec1dd00aa10ec21b934b0116003400a89a518b6016c1e883d916d2118a1ecc9a50f5e10e421b897918da48dc4cc84430ac2472c22d91e487a310dc399872d133226b4221860d1d3d09de234800d00f231e430941dd80ae0f6426f805700aa10ec21b934b05a615b44da87f90ffe4ce411d899103d2015c3e18021001a005400f8437134a26b44cd8985068a1bec30681f303f20f449a4873912f225d41fa894707e203ac45b81dd025204ec13b898c847700840068015003e08ea2b6c4df136a4ce402b87f9001a00542b6805b135a26444c289ab06fa0e3c1c68c7d12e915b602a8c5a89bf0b4c00a92a3047e137c4da423b9322266c0fd897080ab01544d8823b00ae0f6640089b4847701541ec83df087610dc9a582d3047654844d284638d12261211dc2d304750f6602a83550c6a18e42fe843b086e4d2c04580b50f86205c40089b507b22b7c5768ad715062b3433e894713461a24551898f14b61554506846315790f662fe86390c6a01541aa80b5102e20044da87c30ea210ec21b934b011600840068015003e26944d689a1131a266c1ec867d128e268c34487b307ae26142aa897908c6266211dc015047513a66ca82b480ab0b4c00a805504774a8cc93939c80ab264402a86b70f8618d431c85fd087610dc9a582d30042003400a801f0c5626c44d289ad134215b41a28739128e248415a898504760f4434485bb136a0a8422187ff1332266c274897903e6499c81f837d071a088463e82228c57015435b863505a618ac31989a08c57264421d84372696269416980550d6e1f0c31c85fd088626c44d689990ada0d1431584e90e7265844bc89532a4220c44c28689247626d43ff899c8c6710dc2ea919089d310e421b84e88c57003400a96ff00b511865238ca1147d0b4e23082d304ce0e2430c8c7685a7118421b843b2686186431582d3130118ae4d289a90d02261230cc2df130111864d8805708d211843628c81095e0e22230c00d002a10dc230846932f915ce39a897d057a10ec21b86c90be6316c4d28c85009a31a22b6c43b0df21c0c37d85e515a914de23a95948227044cc3044f783d230c226fc3ef0565137607a8b7c899710e445c440d87ca18aa200c3530c310ffe19e934e87d703d47a741139482044a1ebc7c90ef50e6e1df88bc86d711f49f9431b8986461a189c4bd0ae50bd61f292dc80af1db402b42f382a253ba170d89f2ba10b5e92494d4846b082c53e42198d325f1a109c4992fe5082635293ea83d711b4a9541bfb1b24ffa0dec483287906de247987a82ef07a426540fb893213da072d74930e103360b6979a816b26c402bc057016a26b202bc34300ae1f644d4405780aa015c0bb84710872005400f8437019a0d541718c0b05ae30e421983e307be284404a814b307e2a52066c0b500aa015c06680fb12fa003400a80e506ae4d4c02e8437037e1b1caec40e581ca26b437d83490c4a06dc11b81bd26a610c41a689710e7a252497a837d131226045dd83b3015e25d20dec2bd2baa25c20dbc6fb036e0af416d89bd14aa08e4aea41b78c4a0d2437d935308620d341be81b7149a26f439e894914524bd41d98bbb015e27620dbd35306420f9415940cd811602d402a805702ee033457883eb15b2289437d81b70e12297411b822b14de1c841798313139a10cc15e95d4836f2b64512834d0379033602a800d002a10dc02e812b2bb20f94c0a87bb277a4aba05ac0b5019a0a7405a80cd00aa0d64396805702ee06dc509842f064e0f94884871107d506f61158a6e836f02d4066805502ee06dcc9983ea836f015c02a80b506b22ccc066872d057a04944f58ca30257268421e8994816b0d0c010800d002a007c109805506b202d4095836b01161cb402a805702ee11cc23883eb14de1c4c18d81b68257015402b8c8d26a502d602a835900ae0dac0bb812b098a10f405a83ea825704ac1b5871303d62a9a095c05506b2015c1b58177178a25f41158ad9016b4d4c1708a3a816306ec87b405780aa06f4238846906b2015c06682170a96082407d80b5016103ee0bb89b4816310341be8217003e033410c8471042205141ac872d002a15b407d8339046a4c844c694cb003e003406a8471028a0bd44fc89bf13b6298409580b1176d0bd617a801f001a0354234807908e205141ff8ba30802148c4e189ff15420cf40718bbb07ae0e6a200cbc3025625e21ffc2f513c627444db89e507ae0cf40718c1307371cac9344209842e007c006821901aa) (ReplayFast.packedGroup 6 0x32ac13b8a590fca1fa407343058016015c00d823b01922a644ce89910f86002c1a281f3132a2624b2589790dfe25242fb92f5131a0dfc18280ab194e06aa17ac00b0e1e0bd44d6899d0686006c3f4899085eb002c3c78793190d0b8e04597c91cc50ac600d899084ef006c545800b19562b2452c87e701162b12073c08b1525015e02b800b08e200840068015003e25d44cd80e7043a0d0c3cb827701160494baa89a92f923ac4c2486b3123e055c71f42778042007c00680151336039c10e8343001611c421d84390f0e29649c389b5018a3b0210ec01b1322002c3f587d71352041e3ac89b481cf006c4c8800b0f261c3c1a180df8fd226b202bc00b08e2007ca9c8056816b008400f800d002a266c0058471087610e452c86f7136a4e1c06291b880af015c00d800b0042003400a801f04420ddc4c6899112ea266c1c08cb53322265202bc9d312e9006e07380b5001600840068015003e265402b81e901be006c4dc9327069a10344b880ab136a0874200842d135a203c4cd80c5020e118c4cc421d81ce002c00d834d081a26d499380df016a26544dc8057056225d4234800d00f211c421c8437065e0f8ca92983f043a25e4276853509be266200dc0df001602d44ca87190562039c234800d00f211cc21d80210036005400f8cb10a6a266c13b82e306620c9c9fc8c8684ef008400f800d002a002c05a89950e32015c6588535133614444c481e90f861fdc4da80c5123209da171c0df001602d44ca871901ce0d0c216831d06b229644d687cf1369037e06f800a80af002c05a89950e320ac44ba80e708d2003403c80df087610e421882e305ea1bdc18e805685eb0c94198842a81cf11a400682b100f202d4005843b08720af4073880d0fee10a420f8125132a25d44d4871905c61bdc398867e85c711c400f875f0f0a05244e940e7857a002c09282f50e3229644da82e300160d0c3e780e685c70b8c4ce42e9801610e417442e3801610e417482f48193032417142f5816a2652171c71903b90b4e22a8f688563002c05a8439132a1c6429f84ce84ef002c1a183a5101226b20eec4390a7e135205ac00b05ea02d208ec70f1359037e1da8980816b02d41a1800b136a037c4d487cd01cf1aac4d640df801610ec07380dd8e2e031e33385e4816b02d40058021001a005400f880d0fee203c40489a9136a266c4d686210dfe03143428963130a26341f083a0818b09dc0ee40b5898a25f41ec80b51352002c17a867e816b002c171880d025618d433386cc80af0c9c21540558baa4682005c00b001a005402e80b50772015c063800b05a600840068015003e1f0c4be89b1018a261402a88110ff2204c656899b136a26444d083410e06260406e838f0706037c4ba40dd81ba259c48692f50ea21b2c08e897481bb0f5c22280dc823b1dfc9228511132a12d405580d1127e262202ac0c700ae002c4be89b1018a261415887c3077200840068015003e26b41a486fb0e7225244a88953121a246c41883d1132201544ba838f0e4a25e41f6811d133620740fc85210efe165c3a7854f0f8104761c787c30df61ce44a988311292243421c87ff136a1d441ea8c072b6e1dfc37a899502ce25c419f893313110156005897d00ae0ee415880c7136203144c283d1132226044d682d3002a015408e838301bf263431180de823b26743ff89b50f861bec1a48739128e268c3a880dd029a2524486877f0efa13c451b8927120249ac29385c901cf13140954055801625f402b83b90562031c4d880c5130a0f444c889810f8626b437d83490e72252448682d30b0220741ed80e70b0226444d6898d0ea60f3c922926700aa54b44ca81e904760c8408e43db86fa0e0c954898c87a31f0c4d689b10df6002c4be83490e72251c4d180c705a600840068015003e200440b89b513360f5c4bc8277154626344c08469001a0f42062c7c30042003400a801f057e26444008817102626d44cd89ad07b60d2437d873b128e268c1eb80c5088b09dc4bc42b1877210ec21b85fd056217cc4d243d1873a188c64c43b9818e02d435b86bd18b5015e06382d3087610dc4d8805707121b0c35e85f3134a0ac48c784551e950ac6005897d018e18143078cad134109de2a7855507a2266212cd55b0ce507762ac8978818f11a4257800b001a005402e838880ab0054274400b80aa002c32682d3190e0154005864d05a611a4006828b00f5015602a81dd05a60f849ce4055801626c402a80c7088a1582063c0c70ada26c402b81dd047e0154169881b10460fbc13b82fb078a096400a82b084ef0ee44d8805700aa208c13b81dd10360fbc063823f05a600541e282b18416392213bc27706460ee406383c303ba01544d8805710360fbc411800b0c9a08fc16980150562023c2b886328773002c32682d30c1a260213bc1dd047e0b4c13589b100ae01540ee881b07de08fc16982b11362015c02a85bb03ba003400a93ce818f01540058277018e0ee432682d308d200342fd427788e610ec230871f1005031e1a7800b0c9a077411f82d308d2003400a969f04d60a4cc9292b52db601e4063805a8017077402a89b100ae002c239846904ee19cc222881b07de0b4c9ce4277801626c402b81dd047e0154169801504ee18ac191831f06ba0d3c40d88231c9215c44c0863385a6183414683c5030e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c600495608a4f05b45ca452387ea4fda290d7bf2cb1144ebdf84a687330c0c3ba839881d35acc166400b801603a227dc00b13c113a6005853089bf002ca3242498016092207cc00b01f11356005873e896b002c417447b801638e223bc00b2efd11ce005932c888f002c223447180164dba234c00b2da1118e00594a888c3002c9b8444580161d6a21dc00b2b4510e6005875c886f002ca7d442d80164a02215c00b08f502fe00580be8047002c011440d82be43da203c92927d910168c0917c88030a54c3c43dbad3e45a212dc2ab04b50f66b13949e87af16244cf938f094d06e61509421105a4a4493e884f116a227c49a8d9f2a6a532427d82cd2dca1a3c0dc88af07ee25a21eac45122ad0f4e263852687a302ec0009534879f0a6c279943a86f31da41bc43b99132023c437989687675f3c9cc43b189e60d94097d919025d0e9614084c287430a04615438faa0a23f21c4c6a722850906155824124a10e063c1949486ef0a6c1298814869305e44fd434585360d0ec16941686835bec7f7433b87761dba188d19b170a3fea187c71d27b10c16279938085f7066cac7850305eb028401494ff028a54940f28a7101d6531c18780d285d34474863906123e652c47f742e38f961f445f042d38a9e06d467e42b1aaf2661214ec48329b21e84be0428fa82606da13bca972e11091e00583ef049108ee00593ef32021ef2111c5132c45087610e815126ed087650590f683ff108441141f98d5a4f020eec3b3051104ae29181fe823b11dc329410d8f6a4d02083d90521b1039e7bb80dfa2e6040486c40dd82ca054c84a40c7867a1c02062c0c508a211747ae40c585a6472a05ac4f1306d015e02b845508a23db202bcf6108ba473a010c2690c89007e190834f037d006eaa292b923cd0056228918a801b1d4c1e789a68017006c006829d00160036174800c801704ac15880150686091c00d800b0e2e041a00dc0150686006c00589911352007c3f389ad0e1e296418e96fc803f00541a1801b132223ec4d44015802a17a4006800b0fea202c33f89a8802b0054005800d101626a200ac9a5001a002c3fa843b086e26d434286171309003600d899100ae002c010800d002a007c4cd80c506861e5405a40c5801608743f4811c816b015c00580c70a7e265421d843906861e443c280c513120cec05a837f131a0bec2fb92e50dee25e44da87330e5a266408689ac816b002c02b87850f221e6405a40c780ae002c238846912ea151438c827706861e643c28795018a26241c580b5816a46f404581252f9226a435991b4818b002c02b87850f221e6400d843b08720be437b83250622031411d80c70a7e089473340c799ca064473340c588e211a454c933280af002c006846900ae01ec03c83bf08e2008421c8015003e10dc4cd80c701ba19b460a828f135a1f0c3f980df131203141d2875f0bee251c43389790af64b7c4ca89bb0761037e02b80c701ba002c234800d00f201ec14787f3136a006c4c883bf182a26b43e1866d0042007c00a899b0e362a640ee87ab12e226543a782e313250376010801f001a00544cd801b132211a403d807900165f244d487eb0686627c06e89891532217c02c838881bb006c4c889a90fd60d0c005800d08d201ec03c83bf01ce037438780de81cf002c006846900f601e41df82f506fe039c8da40df80362644005843b087204948c386f706fe1d7c4c640c780362644005800d08d2015c03d8079077e547c06f894d0e1e30544c48c052f9226a4063898c80af006c005843b0872015c15e899101be1cb4387827706862014be489a9024a1bdc4f987870ebe2634063898906a64b8a06fc021003e003400a899b0036264415e800b087626b43f4834301ba262417c871b14b2208435f86c50bba268430c86fd0ae5037600d8991135a0d143f4800b074a254c418923b122625e44c685f712ea07e41c58404818f0dfc8da86992379015e00d89910036037c1a180c7313e5f2402b800b13020efc06e9187236a26a4073c6b3237a38f44f940dd8016015c4c0801b01be0d0c063989f01ce07a406e822313e60bd400583bf131a26a43af85f7180a21d44bc870f13420f4c20389ac85eb002c4c689a9145a0b0c4c2422385f6263206ec01b01be0d0c063989f00160dfc06e89f305f2262206ec00b00ae26041df829281930d9488040c781be0d0c0738057001620143f982b1018e037400d800b08e210e406285f7044615ec0649237135a26d44bc8995060a2662062c021001a005400f899b135a26d44c680c513121fec1d240dd80160ef469740c785ea0ac406f800b00ae03741de800b0e360d0c3f98805011610ec21c92e3018e0c9437b874f148628545258a3914760b8c4d740dd85ea002c21d80dd14550c161a2810c818f10ec06342f58016015c1df931483bb03440ee42e387aa251c4d180c50f65037e00d82e31322037c4ce42e380161c3c13b428f877e4c7a073c2f501ce09de10e899c81cf015c0058ca70686039c0058277100a26b213bd7c9051e09dc4c0428f803604940078e631ba646d213bc01b0686627c00589f3051d039e17a80570036002c39a80e706860c141718a5910421a4c13b814d0eda10ec21c87970f0e37f49bc8e6884ef260417a80e706860c14171801b0e6a002c52c93151041039e39a801b0016) (q (ReplayFast.packedGroup 6 0x63cc37440ad8c6602b48da8707111b3fc47c88ff310ef13c43e2c49d055650ea383c06f10824a2c3838f672ce63da2383c7070a2a4192383c70710ed02b631980ad1dde3fc47c887c51fe502b631980ad24c63c02056c63305065c544468ead015a4192446c2c910ef14548314837acaa5bacb0047c5893213c4aae89228e8f117477846338f861a8c247874708ba5df4253863311e11d1e24786a30f861174bbe92c485770aec17646e98e8e1f1420e932b0dd11f1620e82830f8a1d1e76887468fcb1a8c34e86a523311d1e3a387dd302a1f944474747a56620dc3f2874710ee16bc44648778fca0ad443b84431ac61f8c45548378506107433a973b0f724a7c26b4833a106160c83e47cf9b2e20dc3e787e90fae370a3e7c8371b2e364c3e78d8e8fcb1a8c34e906724c63fd23e9c8330fca1f4c63d47c5a5e263f499e46e99c0616bc41b42c597ba2f7c3e287c917b61ba45e342c1b23623ec16282c091f72eac15f8b8290cf2094966806908551d1e3df87b9063e1b6c3a347018d425faa1a9c17b0e010876035821c803f0d4c00f47579c5a1d5a07cc00901f11d663f088668e1b163c3ac430f8e660c3a2ecc32911f5141628294f287ff1c341ff43858d360e1229cc5d90a71241e61093908f13022c3c44757833a1d5a413c6a1104d0866247821891ff10a458548fd8d4a2e4a47dc333122d233e24e951c919b59b4b1448bd868e25fa45cc21500c10b061608b78841b08348e448ad839a60fa1c3c3f7070d12fe8f18fed26b6431207cc4bf01f113b694c90c081f303e427648ab9aa61f246aa4405880a22ac456914f22cd22be05898ef20791f763ee88af0fc21f9c5f048af975a1f645d74405880a48148b5451ba7c6146cc9687e917c522b62c6858522c922ae2ca91810b1245da453c8a70b0a163c8cb48a7a34a16248ca488f97b62f7c3e28bdc911b36b46d587cb1b0d17ee5d585fb17b90e361c6888d0fce1f545f1488d97b61f445ef47dd97ba2f6c3ee8baa870f35cc6b583871b21221ec91802290ef163c2c4845b244121d659b88751b5e1f9c6c548758fc21f7c3ec8d8890cf1f1c3ef8d8c85c75c6c171992f175921865ad888f16b1206e6078b268f9b1cccbb947158e2a525440d438d97562eb43e68bb0819725dc0658383071a2e1a3bfc77f2369217e42f8ff102e63e7a42fc17502de43223bfd4890efe3fc242cc84110fe5e7242ac45b08ba3d5241bcd97259636a43e88d869067319c3e68c6a9063162c79e4405a45a10121efc3c9063e0f7c97783ca87930f241e3834d25dd1dee2e9877a905f059c3fb48258ed20dd2385c16d02e63c3a1cad1a30b1e466a027c88910ae013a19ed36d0b062f02153c0290302281a151c31506c103862c89800815b0df4017806f108620ec41f94831112209441c8295054e0a8caa78887045a014c056833d01c21c2a066c775019a0fe40d698a5072920ae0da81690f09205e0af9106902b16447e248139056023a408c0f52315203e18188588ef71deca11480d8b2241b2405c45b20f1202622d90069007009c3a945c7804e200a00cc0190b8d201613d92d11035200e2e287529003116c7e547ff88b645c23feca7113051fee1818165188114b6263852d26b51fe6c39902c8fef508c48383d285d3468c8ca9673232d055e0ab82e88feb480c89181bb30a11fce12a88868fb7057c88147bd82ea5d023d9c45b241d14c606a94af04a214c23d7d1c708b6475a3d5d863223d1e461b281612d4e618c460478f8ba6492a23bc47704d90e660b983f70eea3cdcaf783988a5b5ca429647858b1a43e2174c0731076495c174478189f219f23bfc1611f611df624183150e421e6c2a5477ba50658da058c1b50161055e0ab815d211d0cb62418673065a150a3b7c1c306910b5e129927b106e212c16b80528ecb11547b3475f88aa3bba3aed5dd2b1643da3adc19329a51d662c991628bc75ceccba850f0dbe178a3a9c0690142008a3a8d8d7230d130626080a88e9f3fec39fc4c71f41088e11196908e7b08841128b6905d51cee6ca92a28e7341b40ba90548e6b120cb8044cd899a541a395c7c30b6d1ca6279982a8c673bcc51b8ef489cb192431944bd897a1392132c26520d91c9604b95f6871f0024a9c426581ea3dc212fc25f04ca0e3a38fc30302de02f21ecc09907b11c5e2a697428e2b1e0c40d4711a2ba49aa384c6b52b551c1e0ba98f08e071ad42c78b488e034e5400484852bfe140ca3046ff893e592237ed0bf032a3c84a698f308df757fcac491bc8df3067c1b446f582b22c8a379c3eb1df91b2e0c998ca8d574f444804689aa1a0692340c025090e54340d280788cff41e407a8f7c8cfb056404c8365105221b49e143d980720f62333d0e12c063c6231cc79518422c5231bc17b296518d61458e368c67141c215462b82023e82311c0f51fa51886080901e8c3349f413e461790aa46ba1c9c29b0725183e29191a307f2461a26ac02500ca550495a803b21360acc9ce8321048a135402c460da742426caa1930c88771214032843a8bf71f2c5ef45f78cca2d5216ecb1905b917ce93e94208bcb1de4cb945bb869a0c322cbd8e3037d15b62b6846b2db5101e20396d28ae716449a8456d83020284a9c8b268ac30a040c38b2a8aab1de49d44545830210de0509525086d0bf694a82a105f9) (ReplayFast.packedGroup 6 0x1ad40378843107a4d5449d88f3091e0a6c074965884e3057cba04157891e1a8c02787c306860a0c20e827102ae123c1a04343a34a650c88343418f861f5cba083410b5e34c2138c2711a2a0d061418817234909c668a8073050620ec52491a484b305fcc6187a10e6a56c4269871d0e2652e41ce84d683974cac18f8259070d013e04b804e825f1ec414d868e81f313c435284990689025e35286e8809f013c0e59192809f013c0e5812f0096072c0278633236a120ca2e8706809f072c8c9804f0396012c04b80f9068246d4138834308cf5d7c27c911e8687126445a8467105a4a2cc78980f223d09c60a694d30efd03e624c8ed128f23fc414a84f10685025e02581cb01f209c48da806b01ea12649a28f67239200cca73911f038613a427794a310be01cca468843012e20b4c5f44e9838650ec174c295012509c602581cb0f0203e602781cb0f62012c02380f9114e4654278941a81f3011c3d887c32f0e1efc5ef404f8396012c13882e9236a03e4027812fab123fba07cc04b039609c427482e9236a1ec43e1875f23121264033812f02fe60a40e188d52382007407c90a92a4e05bc0398c611822157441d412fa202032427c812e8ebf012c241945d039646d4383d4e7223913a617491b50d3a04943d8870709d2013e7e896fb2d0e42fc88090a9009e3d0a274c047236a019c3e1978d2f9a5624bc384231f623fd43df92cd06ca5dec6ba87e10fd635fc6be866509d11c1e17491b52f9a56f414a988685d318cc8c942718396012c38387ab236a0ba41388fd1232a5becb439101215226cc1094271893246d407a875f1fe247247b396fb2d0e534c01990c9029a09c23afd1b50ebe5becb4389b331e21d9651b89008ebf1d7c7f042e983961eac8da870700961f0c17491b501ea59cc3b247ab80961c1c0e591930f0303d43c087658eca47223c0d479052a13c424c943a8e0f1c1c34e81250396126402587810f56611424c978d2b7a5dec14a828528923fc23d5cff523fa5becb438585136602b486647818396012c03591b52f9a56f43bf80732ce60a543d5883a8e0f012c0e581250e0e464cbc682832ef51c1e34e84990fca47f4a3c84f12ee1072e02587c30e0e1efc975820f03964b84aec47258d4623d449d94168dd30a6ca4c8b388cfb4bacade427786e62592107c7bf25d6072c180415797be605497582ea809f0c0c27c867d06ca05649e18871009e21b2025c04b02ae083c13b919711fa46e213bc157041e09dc7688ff284ef055c107926320c9083e0ab804b041e1ba435287b108861f0c76891b507ee1c9497582771b251c966b298151aa11ba610781570096412437490bf1e8600bc824849908864944a2d8897035a06ec414872522011ba682488772329083e0ab804b0f62126410786a508861a3e3479274841f012c0ab8fd124c641220abc04b0dd2083c3c090bf1da246e40ab890d08ba3c1a486c6a30542267ca4c88a082af413c0ab8f488f03083c3c0890d057641da384d7bf0e1124363c0804b0d4623ee15082b517051e06025919d041f1ba42c4848d0d46083c85f8ed10f0223ec48683f70d4631fc253490d86ee3bf247dc7b10d4612342c482a1094e5adc47a47818dd2083c85f804b11f6117477d420f8f02012c10788fb8d4612342c488ab894e23cc3fad27d24a11ba63748ffd00961ba4205904f24c63f5a38fc43d24951ba62c4848d0e3e1ba23e7cdad302a361a3c0c589091a1c7e35185128dd3012c7e986a3091a2d4a308c58f25890aeebdf8598841f1a8c38b904c8097012c24395890eb6534cb0192c1029a05ec10791b50576419486591211ed200bcc3942bb89321ba43088f6705763c52374d063203a37d481742138132084a308c499005e09c4ad2908e84e309c415dc4f10b0a262a138c781223d083e02582850d462dba056c4f11315012e0258fef009602b4bcf8ffd0c661f0c35187b10e8e243415e947306360f6c47d8fa082af00bc120404b815a18cc24187c30dd246d4308804b04ce243403194730a4a046c0ab87c302fe140cafb98cd145e083c3e7412da99e1c7a025d0610c6604b431995d9032246d424194e7223a140c9d380a12a025494025421184e201ba025c5032d420af4092953906ea5c3ca3e86e30422012c91a82ba825b04b428a8f14825b46d409696528c231ba48f987c3015a1ba431991b5090622343d8861120ce174c34e8dbb2e76539c925902f203a05fc28195012a4a0dd2308c7c3015a1ba431987b12f52120c44688ab0fea045430896068feb46d43fa90cd02fe140c181816f0efa3112455c4990f621a7445546e9815a18cc374845d122646e4351891728e60f6c74190d4922f498c783491388ba18cc15e85890d462d24781826728e60f6c18d901f060605bc6b688b9188523ee1818d708dd323ec374845b24c641fa374c6a30dd123ee35188fb08ba5d6a47dc58908b611745a48f08911b5c143dc932b32891ba63d886e88c671f0c3d0976b032e0a0c20e97952e0a532c26b40ad815a223405691f3015a18cc8da967323e122ae15592510d1f5ac434746e98dd22f7a056c0ad115623ea486d81525d650ca47dc6e90e0e3ff2455c0ad0c661ba438391b90d46123c3de926320ed1ef62c787bc8e0f1a8cb9746e98f8660543dc932b25d650cc36d87dd26d60bb2319c0ad0f86))) (q (ReplayFast.packedGroup 6 0x98e3e18c650fa631543218bec819b580c7b4975f22420334c8f90ca819b05541e9885d2939029e02587c30b6a101402780a7034e072c8fd8ff302d6562c4218841118e21fc945826323721dd4293928f098e13bc86580a10199098e0b5828304e2098c865427182d6562c946852c84c70a0c0c18c2e8397012c3e184050b6a01c20d3c04b009e45ba053c04b0f8616d4202804f014e072c8dc8c71034e0fe46328c51302a1f4c6358359085e0f843428c3e8397012c02780a70f8616d42028283039647ec7f9975f02d609c4c0a82e704c634da173c2831a6109c60b5828304e20b9c18b87e1251d0c5e1418d1084e305ac1318d870f964a3a131c7c70d064eca0e5c6a3039640147db8b97068a3e520e5c28f02d60c5a053c7c3080a3f248b3917721ee1a8c2478270809f012c3e1804f0a7a157424180a704c60cb48da84310c1e105c2818189256a1df43d881cb0ff642a220bc7c30c1e46d4241858d0f6212640e59101019217ecc06432d8f860e4a131c0a70aba120c29e858d009e012c3e187b1082e098c8da84310c1e072c1968fd083971f0c3528d930f7e521cb8281ca865b1f0c30784310a061cac19642638e56098a20bc04f0a7a029c24c87b10b1a159404b9100865b3634b82932b06590dfeaa993092c15029e2ae84830a7a1634027804b0f86105c8da83f9014e0a14ac787b109320dfcbf4951f00fa00140c4838721724b4c889437f89060a142f3837f03124bdc3d68a711306346a1bfc8af03be1732053c53d009e012c2ae8417236a0fe4241858d0f861ec4053806701ea5fa41bf85b71dde13a42c445b781ea05a4039884110fe5e7410281ad274e259485c81011ead16262348f9f020216dc6c688a918010dfe20b91b52fd20fe42c68c7306fe1624bae8fb08b132164039437f835a06c44b29112814f013c29e855d0096105c8da87b107f2120c3e185890bfa1a74053888d06fe06b40da93a71f221e3c80e45898e561622053c417236a029c7c88fb106ca21e42fdd9191229029e05394e7205d173624185e71915162620b91b50f620fe42c687c30b121734b8b8f908b9b126415e971502d2029c0398e23108620ec41f8889105a03ec42b827904fa22cc152836309ea540480e924b0606175c2e6843d045a02f436b88911179162645781df0b1260546474589915e077c64b44178f8616343d885b7082d159627c81b10ac9105e24187c30506179c3d097932eea0b9c2a18db30e3a1f643ac84171b61157629e804f0aba46d48f8816d0eea5cd22aec04b0f8616d429e858d009e15743d884990b12121c03f82870bce36b4352919504ee42a22c4c04f0a7a012c3e185b50aba1ec42c685fb0f9e0ff42c445fb8d4a16268ca97611fa1136eb81807285cf1f0c3e78dad07e64cac975887509b60b9a2aec53d0b1a013c2ae807f0f621264b44814d030e119c2c490c925a6447a2c4c98b11ca423c48798668abb012c3e185b50a7a013c3d8855d2fd23fbc2c687c32ec2472433e82831a6d15762c684990aba3fc47c884f1036a15922aed2632ec2418a29ec04b009e458a180c5b706020b12274d7050f721d8c21543f7912a10aa1c9c5b706010e1e4b2881301ee598a027c04b0d461f0c2db804e86ff32743fe8d928603120c29e42c58862183c6c3427782ce02b212cc0470f6212342c488f10e4a5b0c47482950bd24b84b0e844e841f0a0c253974111e6053446c97751c4a289a0abc5b704c5029e41581692a7d01c63518bc6809f16245e3404b8096013c0389845269901c602780a700e2120c02586332b1251748dc8ff329ce4482053c04b00e2055c46a87c32382549cc1480a704b2083c0278451308a4752107c48328b9055e038804f0096055c10782c50d6a0c0485f8276860346e41a19687032a117479686f51e350b16027804b00e2055c10791b90d460b147eb91072d0e065437a90ae858b013c03881572b123ff213bd1b91f6e0d942288b9d04ee3f9a107ced10c661144c228fe682af013c02587c302ae46e410786b507ee01bc421935505a20b341288295317a0c045d58a2f00c1083e8dc845d041e03d4a739106841f539c796415780e2120c027804b0f861e840cb81570d6a62f41078bdd111e2f7c2fd87c9058a2f1c63a99330ce50d06a4c8047126a60120abc0710c66013c8ce4071809e47cc0258071009e055cb7d8ffc82af012c02780710386055c8dc834108ba4e8c7bd43418d46123c3de41578682012c027807102ae1174af38f4882af05f40e187c3083a5cb2038c04f00e247ec890975f02ae46e43ba816106fe3fccb4390cb098e603ccb4852a86ff055ca7391b882af47ec7688ff302be055ca48919682af3b447f99479052a62c2038c04f0096055c8dc807106fe0fdc1c3900522665a1c86e815906060e4a1c3d1b905361e44895437f8096013c0ab807123721a8c1bf91a5200a44cc142951f000a0d94bc3915e86ff012c0278157237201c4351858f0eea46e424783872d0e0dfcbed910686ff534c1428d311a86085c96a8d1505de342cb4f837f1a050e1e1a28fd680e346e40358c71070e1ad41fb845100e2210c41e935511e60b3414a85992b7a47721c3c06b18e246e4247807308ba20ec4598387234a03d47bd4387a9ce5e0c07a910682af013c76881571ff90d1607a834388ba3bd20abc1570683) (q (ReplayFast.packedGroup 6 0x490c88142c18c86071416086910396123437490750d4e01bc962883b24b6179a374c4830c9a38f42d587950c725c3c0a6806d10766524bb290308583190c0e2869d03961ba40a6819702fe01b441d845b058241c2374c6e908b64872374c64d1c7a16ac3ca94c32afa58b46108501329a2c1a0e2c1c50daf498c82541c1a3365d040e087da838b071434846d588a2475483788d305421a9cb63469d88b64852348d94920dd1a3635392c4838b1a3432141c1822a009ca1b92bd2b3e07140e086e704d2234c00f94448d1b1a9c38b8683b29241b2321d1930c861a0c0e591f90b56120c3ca970f18423a9c88e8b15032e539c8da46838bda1a0c8fd974921964d344b295e7035a4484baf935e8d0747c433ec4f1093260da321c6170bd918ce27c98368c2f611458345eda4c64182180c5ed21d24894841806f060205c4263935b107620fc115925b10ae0f422f6c6a7091e01bc962883b0b06496c83e85e79b3e154c45943018d4e123c96294a11065072e18081cb2341159646b9544896b13c4a0598af12010c060e583011e8a11748c9430183960c048c984b50029156e46d95448ab3063408a86d48a7b110c93c452d831e08921f6d1431e8a0404855430183960c041efd86f1fa50d1622e8f448603072c8c94211a6aa24ec92d82028397072c10896610422255c8398301068a072c10883df0a7a18ca158c58b05610f7e35390bf091a1bfc800806f16920a84421883b2d5e24ec92d85e91b3e1564348439792ae3c0a108c957039608441cb839d88ba3c0a1cbc1cb04220476359845d0baa378408e4211872e072c1088345060212344ab839d0b161754b42439da17e40fa1cbc301068a255c0e582110d6642fcb51852c872711447c742c1a25a313c8dd421183961acc72b41e5b0de400a0e5c1cb23ed02ee05d88c5072d072e2f381cb12ae0f7c1a28301042245ac7b79325109220f4435806f1ff24ad48688fbf03ca449a108c1cb07be0d141808957042207940ef88af167e0fb495a82c10f322d0c327849b07250b068da83f5166a4ed41db8af883cb1214a998189001201f4ac387ad14e20794199826b05160e744b982c087db1d5479c421192ae0fb4457855b04225ab4b93802f1ddd08467d882111e4d156e79c82111f850fb64ab855b036a15942f68a7103ca0ccc078826b051a30640c589732b0d07960f289dd32c20fb22f6c28d165915968da829307ea2d949e48b2c8ab765247e143df86020d140e583de87270a647c3839287bf179c4ab83df2d4622bc24d85648aa31754bfd954487db0fb416041cba3f2255c83083450bda0c041ef85ab1eca00bc34d81cb05424bfc277855b0abe1544ae48c952cfe368a2f6c34512ae0cf485f8fee868b17b490889570bda41cc30b8301068a160c2f68633a2e60ac615896588c2f17b46b483450bda184e37f855d80823ebc26881070d4e2ee2010c55d004117b62f68957068a41b475a82c48bdb0d142f683008bf71754a2145ed8d661c5a1a2c34523e1179e4ab9060849f049c127434592ae4184180849b09e20d120e5c1cb2871173615a8d568b6f13c4c0b45898396661225ad6112d5e171425a4565a8a60a6442480888abb208c1f288188a7b162c8b9452d8162077c59f452784aa174411744eb8b163f12217c5831061105eb0c876d120d0fe62c18f7087c3544c27541ff8b56065c21081ff2c7a5bcc11243dda38e124c1ee91f083ff16ac3cc81fe87bf65247f743dd89e255221e9cb190c250f260b28be6876f607c7b24393909e02221a2c29928750d0e7528ea90406418219ed94920c10cb660b82510542180c2e4863f0bd254eca5e8934862f255c7ca4301a33a485c8f9895720de0b9e75d82c58d66175408e4263854254ea11cc0252edd083e2d8833d178d080e34d82a1093a180c60b953522b24a546cf96e50d1a08e42f6803507ba22c20e5c8510799069e32a8299273501c63bc93e8809f1f0c025804f00e2029c0d39167232e1a941fe81cb065a46e421882030312314c95a81652195080e89091b905360d9410141cba2ce10142da91fb058a361c03f82872196059c6328187076e5d7c33a85c90fed069e053807100961f0c0d3859503961a8c18042039ae643fc6a840a780e2013c02580a722ce465c0abc6a501bb0ff4bff40a7809e01c40d381b711e620f493e806f24ea3f5a038c04f00961f0c0388483014e0a14ac780dd22ce432c1c991b907f256748b391b902ca580c7b481012242055c0fe9167035a06bc83297e912ca472a0abc61710f903760538071050a120c02781a72b3a0a14ac7960302ae46e41fc80dd0b2a11440db88f7110208040d6845d1e5a3d740d789651e0d055e142958f0f425dacbba819f07920f7c47640cd893a5462053c04f23e601c4027804b0f86029c0d38157237203340a6816902ca3e9405093a7035a46e41fc8595036e23dc440820301fa117477a80f5004e29c4a5b40cd809e03340d340a7809e012c8b780a7237203340b481531f6d03361478ffc814f01c4241804b0f861e841419793014e0534b9c40a7809e01c4025916f019a03d405340cd8d46123c2ca81b7041e23c47db8f9524b606bcc9b40a7851e0d0a038c04f00961f0c20285b5014e121cb0182850bce069c03891fb1ed2033415390cb02ce131c0808263030e46e41fc87751205) (ReplayFast.packedGroup 6 0x407a134c6b51b9d069e0d38fd32bf21b5a121c48f2589069e03a80710d6a395a08dd681284501d68c9807523ed02d6acf83a329fd01d603886b100ea42fc05a84d1311e2ee205ad5f900e21ac403a90bf004a063405a87711b9e418a05ac1150d62175432c892b1b06236cc1a80d480eb47dc03a95f920c101d67f7807100ea1dc43b680b523e201c4358806f10864d54416829925560b341b183f3051a591a064c06f107e236c4218889004e5514262853080eb01d403840b580e246d43b980758d62069a038c0c900e201d408d91a3261e01040128065016a6554b0896c12d5e585cc9185c508f502d685f84d1242602d40c9921f0d662c8c5dc85190a3e38c205ac0b52425046eb3b930e816b1ea490f86b31b0a2f7203ac07100ea02d4064864d1c7a090c178811a848701c403a8487324a42fc13480c88427114482d4075816a16940388025042601d402087cd082a01c4109811b80820094b57961700ba046c121826c8427032403890bf016a084c134c4d1002a114435390eb177101c605a807103cb400ca6290753292468a038c1e5019201c43268e3d016a005417889de83cb02d403880c90c9a38f40f282f12f3e079403880c904d202d2178c0410f9a1694321426980821f342d2864d1c7a5314b57844b09c613841c0836083cb03242288fe3016a5314178405f85421a9c037929b1076094492d805f005a54d2038c071234201c40f2420388a23a041c2961880e3032405a807104063ac490f86ff0b4a01043e6921109fa116cb77921b2c22113427184e10659080e06480b5298a080c05a80c904d2531420bcf931c120b12134c0c9016a01c4134432d8be217bc1964269a98a116c037884315d609a427e82f12dde652402085a5298a389c8389611089a138c2f88416865b109c48393fd2d9d0bc6ca4988484d31ecc196906c80e302d40389001298a498c8394071819202d4a6280710407400c1b0832d20e901c605a85a5019201c421082032f8a382c22d8fff2c225abc27184e10be217bc1ef4203884202d42d280c9298a09a4037884310764d5449d925b06c25844b5784e309c217c42f783df05e2371c1018e2687bf627c9f0436188b66524838426988a2652482c4071816a1694288807109a20324359848907be01043e682230aba5e7ca2a8509038e5994b3895f52dde15ec3b084e32d5e09a42f885ef084e496419c89070dee1d0c38d83608abb14440d485ff0e7e3162111c06f108620ec41e8aeb11e6088a1efc45123563f8c359937a843f071c10f407180e2468403881e587be0322038c0c9016a01c4082921f03ca04162d2857880e3157490f80710aba032435980b5022a02ac2a781e92426167c0268293020901c6064855d243e14443d491bf0d6601c22aec55d016a18c4064455d81921ba422885110aba4762374c0c90d663f02318c2930b4a0454055854f03d2013435381059a6204145fa452d88a240b472582c52235032606491928427169408a818d044a108437440c98a5a02d40648487004a1b2cc929955217e53148f884d1236a0ad4c3b8213026e6094817452b88965ad44434213a11e407424e83ce819314b405a80c9217e4804905821321a2100e263855084275314835920b022a0a64a5240c9816a169429690bf298a14ac0c98421313e084c064989d0442073c8f890bf09a261dc3188b1d0dea100c012807504d25b0237ad12502b6433a201c40302b64472201d0b9211e407424b84028c6361dc0938d45176914ae05a852d217e47c437486f500821c1c2954415ad820984b5787b7082a18c4410452b936661dc8da90c723ee1de488e84f3013214ac482961710ae5132383c5a502f653f40e395d325522d1237ac5a50322471c8da94c5310a447424b84f3302e47da0c8c17b0a12071c0c8889a8dd300940c68c1c8c875844b5784e309c20e062f785f1084e0e0417040218bb60082296c52d1fdd15e621080c88a5b02d4a6285ec8427071c0be8220832303cc2bc40c9822a14b205ac1cb0322121ccaa8369004a42fc06482130c7256f405a8643209a469488284f90f89190e35397f4816b02d48ce8877209518e602082b512ca583c103823f00b102d624783cf016a44aa2f3c48f079e4242109c1cb0322121c1b48193029a42fcc9299550bce461c31c91a5215a084c8824639a30e462c1d891028bcf072c8d980c9032242fccaa82c108cf11448e942c188a260dc27984f1223103260e58191090e0da40c9814d217e6494caa91b50582465c88090a90192119ca4542c1839606442438369032646d485f992532aa07168f890c7223a04de04c8136832307147e985e7038a072c16086391ffa193471e81911f42190c0a6819702fe3f6c1098fb28323193471e81910c87383c58a90028c7307147fe81c505823fec35387168bcf0714bcf82c19fde07160e58643038a0b042f3864d1c7a1a4400a45e78c86072c0e282c10bce11443268e3d0d223a548ed86a7162a06440cb90bb23560f6c74145e788a2193471e863908a2193471e86910bce476a348c03b2f1660ca31cc03b1d8260cc8ea45e7ae9213443538bb9091a114401d864d1c7a10f45e8974723a64b144b296df16de1604c9381c90be219bc48342c18c2e07160e58643038a0b048d189df0c9a38f42d58639029a46742d584830f2a5c3c036883b2096)))) (q (q (ReplayFast.packedGroup 6 0x101a10fc3652625084e13e82790706376a108c36d021d07c63b4842a82ab026427981550fee508c43481f125b1080e2ea81271679079e01d82dd07a601620f2c779031b1754c109544820b57c4aa240c9ad5e01042e340b58d360bf202fc03b00ce121ca91954121360da434082b3273a4f9c12280be8097012c05a805f0116041205ac1e5004a0324025818d00bf017c00a80b483cb017c7e9805f0dad0716279815f2c265772064c05f13be02d68c9805f816a017c205804b019242fc0f28693091e07120f2c6931f2212740e2d49b01d317a4b5740c98082012c04594c512ae56f43488965090654b436998430b561e5422784e7062612dc2a140b5960e017c85f804b0d26102c05a94c512ae1adc8d997c51fe604bc7fc40b588162c1c02f90bf00961a4c06480e90d6e02d20c8c7b10d1d02d685f80b481d311447c78dcf1fd50326205805f217e3e447f08039092e14f205ac393217e11440748fec80e30184292970a80bf017c064802500e2255c2438369016a119cb7d94c509160b02064c04b00e2017c0648191004a121cc92807b0cd207140c69894838b0ad4268829916fe10f45bd419180be0324012804b031a06420dcc17b22590646367804a8193017c012807100961a4c064848732aa543415a99250322123c10984511d2e3a6c88b81b9235906460c8845120a640b409b901a83230a6426885e7098e2dea064d885009601c43498dcf0dfd017e02f804b01160414038846700be012c045810500e25f1402f804b01160324082c6910c2d0326038804b0d26114402f8957298a122c06497490d6e42ec22884c72d363a642c791e88193017c0389749298a116c22884ed23c9017e02f8ffb0d06017e02f80710192012cbcf86b7091e1c2480140c980be01c420b900080bf041402580c90d6e1a4c038824300be01c40f28300819301c4064822320e503260388491020a012c349805f0116064402086d1019210840e2969b26b6509426385810b06172441f885705ee13440f396110f9a5abc27084e30c5a17c42f78787103a1ed43db86f706720c2439141e7a42e3afc03a41c5b0de4362064c06f107620fc92d8857038a05c42638223019246f20e2c22321b10646248869308a21c0c0378b49108620ec41f85810b062bac9aa893b10ae06440e28171098e4d3410181e7328614b410f94e92a51080e263817100de20fc42b883b24b603220f3c20323790716228986f2185064625f85d523dd041603892633129032618183d080bf0324038804b08a2017c7f281c51011017e03884510192012c0f380c900e2017c40540c980e2012c06497c5038a01c4bcf80c980e2114402580c903221adc0e290590e06476a064c105031e01c40258115019207049cb96ae8193032437f4105820a3fec082906d00e2017e08a802700bd0416038804b042204140e297c484c30704be241058096041410886b700e21a4c130824320e9098602586930d6e045401397470daa1c0c0f2421180e25e7c0388191822a009c02f9894820b01c40258451020a06440f3c1c523a50646082804b032207160e0862f2d5d0646038845100961a4c8d586ff26f65f12082c269009601c43499859020a1de442241058baa55b4bcf4091a98e12e406a407180e200940488105236a1b2cafc410580e20244ba496fb038902d631c95bc812301c40128091090e6554a869925038a46d2048c04b01221f0c368409180961a4c0f3807100961a4c05a988f0576012c0388105004a02440c6c0412d8218bc2264091a3ee01c40258693020a02440c9836908d60094045818d0b4a4e24b778260831b012c3498210812346d404891f70ef206342d28191223a13ccacb418d8b6e4d3205ac02501161a4c08a818d00b60044020803f007a035426286e7084e08942d280b50577006c8ff40b5a36600940c68077258211ac08a8559016a5d7cc1b4211a69a17541ee41e7a0d6373c905410580e2049c082988f09a20ebc8fb410580961b4c01292c1022a06342358077051602d421081051f5a079c02d8061007e09b2038c07105e25d243e194c50b5e380c268988f17650706013811511a501d64218211107501c6025807100ea07044ab40759fde012c038807503831adc8fc407580de20ec92d884312764d541a191f680e3185c2f68fee80970aec03a8071009653140e090bf0dae3f4a0e0c07500e2012ca6282bb0382121ccaa992504ea134419686a317710cb68249195220213cc3e241c185763f4c19680710d460aec03887c300ea012c1968395298a39cc8cd904b08b612448cf969b038242aa196d193057701d4038804b298a0cb415d82b52e660cf435a8b9320a90cf635a8e52857701c419680750096531415d848732aa649435a84d111f641b415a85e7098e0a6c6ab42bb865a01d4038804b067a0aec7fd433d891e5314ca4906d0d6a1842196c07500e2012ca6286a5065a42fcb9982b508860a2467c432d80e21a9403a804b298a0cb42439925056a110c268988f1aad0cb603a807100965314178c33d1fdd03a685f97c50542124435a9745094e01bc4219355127603a2121c58f048509a683699491ff5069e248848d1f2901d603a91a12bf201d48258075034e42fc038919b0ee2275a03ac26900ea069c85f861284d301d403881a70d6a42fcafc8269310601047d7906d0bf6) (q (ReplayFast.packedGroup 6 0xd94c39980f013200b41dc40d587d60ab415195bd052a3ddc7bc877328e101e622e831b00f23bc2056cef11ee65cac794405788ba3dc4085854b006a0d1422e812505823cec05680d5091e015cb6988f104461bcca0f91b884470d84a0f82231f05015e34c805681ab02b4092845d006a152c0858f3b01aa0c6c24f8401098e0bf46b4440184463c7a06ac5092b1a53fc0eb83752b1a060405080290dc64abc06a436184463c2a17ec59105f902b6092845d068a00d42a5810b1e760b0414282a70802123c1b08591015a3c447a9898a815b101426380ad24a20904181889700024f12056c0ad1e0d101677b88771e35100624f95d90a96042c243845d068a00d40928285054e0d84bd3831b1e2e131c16e8449070313447bc96710ced0b762cc93bb18510b0622883eb05820b741c082231ec10e0616080472e9e25940d6848f2cc6136411195551f050b761608451050a121c153951f0a7a01f400282dd1e263d7451b944685bb01a4bc589652b7a5d44c9381d1027a1014296842a85830f54023974f1e7e153448782dc821711740858f70845b5d6432b410b82161174109c33d1de1042ecc184510a9600d422e8f3b0b2205b4085822d1dda3bd4b9a8a372b9621ec4168212845b562c41d849f146e62f2085c49f27ae576202bc0571e150316155827f326d02deca18f2880af1a645cc8f82806f3ca424f8f3b1ad208647b84035868a117401a803700ae02dc95a8352816f02dc281817f2986127c05dd7a90aaa3de202bc037006a0d1422e8057256a02ec79191b90df61bcc78884f9091a06ea05dc03708ba62ec1c08f28814f551cc444057806e00d41a2845d024a015c79191b90216123427c88ef10a2029c77e82ab2991029e42a85250d760b0202bc037006a0d1422e81251de2015cc7c8073108620b4a7392511df1015e22d8233093e029c798840100ad029e24f80a729ce3cba053c6bb0a4a029ca738f32806f00d427e859f063600dc0e38417255215ea01bc03508ba02ec01b8485272a0654bd892b515ca001438c876d08a214042508f12806f0d1401b80bb806a0d1422e80c52b1212140ca97b10dfa4ad457284c51e3e1db40ac809906060d9405d40c588ba1d1c03cd4e71e5100d618d80c5006a117403c822d1ee259843bc84650946123427885d50a8b1de445996b889473c6c250c5d507651196960846b31ea0d8c2ea996c845b08b47bd8f2b07031234b46422d9eee1de4bc1822d1e5a123415bc8b30baa5ae2116c77902c305841164079818a00d422e82b702f62a240e38c331136002403c92a9168a169426887a91ee23ddc62e8f16856f00d422e8f711eee3ca40b0838109461284232422d8d3213ccbfb892712025f6432841cd893e08cc6b4410b961e3baa05bc49f1ad200de1198746806b0d1422e80c529a65a1c0bd8035006e1bcc8dc8f511e463c442c18556806f534c0bd96870c9a07347bd8f2b2a2a199a01ac0c533060d14a8f80052b02534c0bd814d2d0e19340f4845d039a3cac782866701320c0c155987330c600dc01a8853110602dc116845b02150736a69817b06d9031624f845d0a9607340628ef3056e3bd4be684f10f8a3ba2062c31b093e1174228854b039a03142a2845d039a1522062d7cd041a03149a28f4c839b152c22e8345039a14fa2aac6bb014d100620095bc8a9711747b8831b08ba0db6247836c839b59b40e64549a68a3dca2a2d2631e0914fe19e8746837706eca34453d890e019427281d532825be4a8480928a6354b440943f78906140c0c283f72f8114160cd85f72b1d129e01481812db601dc23582f4871f121428181892a660e3c2a442adaa3e0024242828500fa56f421d852d2f16129c35d94b90cea14fc28242a3ab7a0ab402399272f164ad4aff93b708760764aa6859d2576047c151852db2a65b7a151d2350d8a1d0c9fe82a28a4b1aec3ca85ab11fe30843a194808a3f0abcae7442589f257aa123c72f048d101624f851f084a10142da8b6a8a3f1aec994443588be486a068c0d109a107ae27081ea81875b7c21a80c32cc514662538f5e8a034b5c22544ed9dda498c77f44eb835e251225fcf3b051e3de21fcc3f91ef5000eac88002885b46bcc35885a884f5f5c7ed40c38906011c03384fd09c210ac323995325c215bc213842d018613340158478897300acb6444a780ce11c42709662892f1aec20e8283032e3d7c3d0977b07961d5c977448b832e10742cf957e8913070c174447b86665f9a213c4fd09c215bc231879b0a851086362859d25760b8220bc1c72f6d1056349869f093e013c80743c7a90e27bc3cb83c6880f18f4a01863e87cf152c3e6850087bb13ac7fe43d387ce0c0210fc4f3043d09660db86a304b10f461899843089d072e24f86930d5e072a0e6d73f055e07321d7c4511eb10e8e41e958a872b05dc79d43938a2263540b88f0e870b3c0c5cb8f288703660c1b6d7db1e510d863858f3502ce3c421a1c5911e750cf69318f02865b160c7b941f18ece07c2184c22900450c061ba876710cd035606a98693206256a17ed6912776591217bd2c9266d0bc6bed8fb2839b0734047801103b21424b7c886525521bb445642e985d209e216ec48d0b066622160c49f009e46fa10fc21f0aa90aee284854484d31fd44244243850a121ca8f807d00520692111c48f0d32) (ReplayFast.packedGroup 6 0x94b5285588683175401a91cd008200d422d961721ae03f40b9880e85cb003c3d942a3804a5a94a7642198546003c01a80e11ff65f147e29691043223cc7d988d901921d3caa242a3801e5e7c01a97c528e61d3c26885d52d5e2ed434c8627177109c608a88e32889088624280350df2121431a8034801f003c11040e9806a03a42be82628443127c4ab97bd20961a64a1f41cf8d32123c1508263127a24ec452885111ea0b346cf81f32c41003e01a8221001e00941d0400f806a08840e7800f2f3e5f1402096110f9a5abc27084e30be217bc3c684210baa3f148018595240d088601a8221008209c403280252d464ad42a0852a84e300d407a822100821f340e7800f0d325e7cb0896af09c617c47c982ab2706249c213988d20061db4210422184425f1401a8025256a5a8c261803504ce03d4228805d005a09043fc901a84433fa495a85d5006a03d4228845b0545073e01a849f009609c402087cd057a06cc2cf90bf0682099cb5785f1283210440e78221275a065c1f782e4868300d485f979e867b0dc43b5432d81ea620a138c45104e10c063ca85ab0a850bf601d808f03b64a8c9ce95c705650b76855919d2a2a440a160d18b00f2475a156c58b23a90a8e82e90c1028e46c213bc2b52fe909c601a90bf1fc5051e0a39250841b603c0a3d34727310476bef965881c320547fd40c389f23ca205dc80d207d02b6ca9842a80f309546d040758d4e1244a4d82410bd200b422640578d4e526a01bc5910b1641da01ac035006e0474056403780f2127c01a82bd12ae0e7201ac0c3006a01d401b819f01760d141408c2b00121eb40d6845d128a3c0a01bc45d1ee2038403a8035006e061c056869900ae11742478f3b0b225b4c71888f311e213bc93e925b055664dc0d6937f028d07ae008802d29c6226a070c0c3073900de02b80368187114401a8075068a0a0402b845d093e57fc05680bb030e650403b800525460a54061969111ea23c449d953b0bd25b7c1068a371eb9030e21780e11ef502ee02b8075068a00d4aff803788ba01e401b40ad80f2598203ac74700f2127c05682bd12ae1a9c22e80bb091e030c0378997108620ec9aa893b24b61c9c78182a100ea367c16681f31ba1030e03c849f015a0af44ab845d24c63c2a056c45108ba02ec03c849f068a02b47b083d502ee13b205dc05708ba3bc49318079093e0af41cb407980f211741d74079817601e42048079017600d4061850303120e3ca998581001259640a488f306c61862061c0350d4e117414d80c313ce5ee47a740c383d6030a109c6a7091e0d020f5c0bb00f2065401a86a7091e11740f5821304ee140ca6182711dfa0a6c353848f07ae09c4786427784ee18cc79142778536109477c8271853660dc347855f1289084e0f580bb00f206543268e3d016e00d4353845d237237a478382a108b63e0458a8f85133e1fd445041eb806a0af4c224079842607ac22e80790a41084e22e8f7104e202ec10981eb0d4e09dcb44818708ba0e14061427783d609c4353848f01865b4c47a893b28ad09c622e8f71042602ec36581eb050e064c97b9529000a59b403f82bd08ba134478b8f291e06131c0ad82a1089a30f499896f08427084c0f5845d1ee211741a186a70186596447a935530063d3a109d66d03d61a9c15e845d093e5ea47b88f4f1e060a8410984d11e2e131c0b982dd1ef21adc2e6421388ba2a241b641eb83d602ec01a807f00ae123c22e849f00f262f47b88f3b04ee3c5a0f5c0bb006a01fc1a2828100ae123c243845d0c9a38f424f84d1018607acbd484491ee23c5c35d84c702ce262c2798f29030e0e043518c5883d70d0c7b840c388ba3cea05dc74708ba0cf424780ad0d4e2cecb6f40b78906019427e842b0c8e13940ca859f298614dc9c381ea815b015c01a834508ba02dc0618ef1067a09c479d849f017602b420f818b054507362388f5e818711741a2803500ae02dc0e680c30e8e127c79d98bd1ee250bc78140c3893e16c424f97a901765b7c35d841f0f2e50d4ab940b780ae00d41a2845d024a02dc061821304e33ddc24f8394818714fcbc58519018502de02b8035068a117424f8125016e1d1c6b4985d1e7502de24f82830e8e5ea42248f3b1ee21aec247859102d6562c25f8271107e55cc78b88db0b9210fc26294f5268259ac05b405788ba015c1d7421184220d22151c283078e1e5c35f88052ae501e619683f880af00d41a2845d00ae5a9400495ff0eb601e4a9481cd893e35a4c5e8f710d321c5a03cd45f2bfe1d6c24f8d691e523dc403c8f1680af117402b87472f9a0cf202bc035068a117402b8747039a065c24f9733050606f405d405780ae1d1a03cc4c72fee159202bc48f08ba02dc7b8403580ae00d41a2807908ba43c41518f770baa158c781410ba4a24d1c08542a3890a0624281828525ee0514ac383e90601088e2ea88c8821717549cc403588a211747ac845d068a00d402b807902163cec1118213093e05dc6b442238426120c234850300d210ac323845b09723dd2085c07908ba4f5c10940d58a06061421b40c586ca06bc30c88492aee00048f5827c80f3049422e8345006a015c03c8f291e9e035479d83651e0606bc06240d5a56a0fac22880d502163c947ae95151e25042e023838681ab4ad41f5845101aa0f547928f1302a6))) (q (ReplayFast.packedGroup 6 0x13842f790030be24aec08687b70e2a18a43a09573080e52ec3c185070ed60dc47fd82f10985008693180750d4e02c401080e1838e0212058c085004200d400796032e2e3ff2010d263001e120c03a86a30d4e1a7c349864d1c7a00d40589603234624742ce879518420d2c0cd919f002a0104b08850109c6182c01040b180ea1a9c7e980750d465f1401a80410f9a003c3268e3d2f3e00dc801407581c202c40428491034e01d4bdf96d280eb114403a91d2834f1244c0988aa81c3498c042800f006a03840dd8025328e072c15082b1034e46e20e5c085016203840e3d717233906ee070808501623f4c1588ffc81c3003c24180b1010a07a43268e3d006a13f40708065004a06ec02087cd2c2210ac2718505228906ee0078035004a651c2288015054246ac0d3d251277e4f6a070c0b12f8a01d47e940b1a4c602c401a800f2c0602140f4849101c222aa058d263010a1144248845b115600d4007960303d2193471e83dd2fc2383c7ff80b11fc5043601a82670082003c3268e3d2c22113427184e10bde4aec19c87430c8a043438a4085a4c60212079c16f017503a6214957b313e1cf2042c08501d200d40078fc52c060e22074c0e901e6127c01a800f0096580c7fe88771ff503ce24f800f0d2603a402780350096580c079900302c3003c241849f006a012c21498070b561e5496d93fd103e0fbc3e086ed0ec6134c18040f3801e120c0748035093e012cb018693082a10a42d581ff0f2a4b6cb878fa10d3e402c7ef95151f7103a624f8035001e012cb0180f301021a8c0749003093e00d402582670d2610a42d29807313e63dc0b084d1006a003c24f804b2c061d3c2528bb282c300d4007864d1c7a009c13840f3806a003c24f804b2c06193471e86a32f8a5e7c70790030163010401b4085892200d4058804101e611340b08fc5006a003cb0185e90922526c0424161806a010422685f10bd21f34007864d1c7a127c02582670d76506420882ed052a5b12079c0e9006a003c4009603228601e48b840e9806a003c24f804b2c065e7a05ec5d3028d02c60078035093e0f5402596032f89003e0588035093e57e40079072816302f403a80b0817b003c37f40b1806a02f4007804d016102f600791a1001e00d424f845b2c92486c800804104ce4e4a05dc3030e3e02f2058d26317a5029e8b99001217e484201bc44d2fca112a007d86f001e02ec24f80350162012c05380e901e657e401b816082ff5efcb4a40f3806a0f5411c903e81d302ec0588220814f03a424885d5128a029c2a9920681d3003c05882e7233902c605880bb01d200d40128541065903a605d80b1006a0094133805d005a090205dc00f006a127cafc80bb0096072c0748f8b1f1a0c5cb4a97b311e503a600780bb01d2072c07996950a8e23ca079c49f006a012c7de8dfb058903a670982c51fad02ee01a849f2bf202ec0748f93036a162c61b969081773f140078ffd0176003c01a849f2bf2069c7fd84f10baa029a05dc00f1ffa00d424f95f91f2600d4058800f093e57e40d3803504ce098401a8e0f057a06cc7d097c500e23ecc27c81ba80e3099c0bf80712d5e56b42f894188163003cbcf80b10396127c01a95f90baa02ec22d80f32d065a52079c49f006a012c8a38dcf208502ee05881cb093e00d4afc845b234e373c83f40b188b603cc01a849f2bf2049c2ea869d0162071c0f582030176517c253905703be06d459e40bb806a080c81180bb216d080e8a8945f214507ae0f5858b040613c44174203806a013433f91c3017706d405d41eb806a45e48a890430b06155c2b090f6838f00d424f95f901e6116c093869d016201340e381eb094e077c10c8203068219fa101c1b5040508661a0917883d7428c86f84b52045071e08e87b28163123401a802507425a8c95a80b1216e5a3484b40b1891a071c82b910f016213e4a3441c78baa00d418183db171d03ce079845b091a00d401296a5217e17540e391c309e2073c2ac90b6839f239ca1141c7806a0094b528559038e047486b41c7806a42fc3d9411d898e0792079c45b006a0094b5291b9217e48843bc85d50766156487240e9801e3ff205dcb3d0ac2077a03bc8850a4d003e03b849f12ae00d405d80e90d66003c2c880f3008211342f4848f023905862ea920681e711442b99058801f02ec0748077093e003c4ab803508ce010422685e9039e41b2074c0bb00ee127c0078957302600548258035008211342f4969111ea24ec155953a817701dc24f800f12ae00d40258085017640fc1ea8035008211342f484912c4223d449d826281770f5407480ba810b127c01a804b228501de01a8219004a01dc2a0826701ea003c24f80f307aa05842ea8451310a0174248802d010a2e842b084c30bca079442484c703d6060485d4161806a00942a0846681e700d410c802500ee5a9417284c3006a00942a080f30ef2127c0b08ba081e700940e382a301e64e2a172c0350432009403b8541001e119a0aac4c702a901de09385d5006a086401282bd001e0b943d98341074a01dc1a1845b068a066418d4345806a46ec86b8561098e05548964343806a009403b83430332130a1a1c4d11c9e34821a0c3410ef20df401a80f50ffe05b422d989509225f6c2b6912c8683079422d89f685cb00d410c80252d4a0b942618341006a) (q (ReplayFast.packedGroup 6 0x121403284e903ae1ae40bf8f411e7e1a943d8803e83cf166cad4914303af3cec3aa9172836f471402741919f8a064481f80b7009e4ef495a94cd2d46053487b914322ae427c518916e83233f14027803d016f3cec053c45522ad00f63638b85004a099c01e926e807f0ad46b2403d80c200fc01e8596803700d405391a90036043485f95d92b1202dc02b817f81fa50e205bc49d032a562485f821d044205fc58a80b7054206dc0c881e6803742fc6b4810d003600bc085875500ad042e24295ff25820d4c10c81cb30e6084a00dd0bf021605fc34d82a1093a0654242801b2a2e131449397b12b3223ac0f385ab282e06da085d0bf090a57fc96082190216075a053c035004216a47c995a9006a0084053825884c33bc422a8fe284b300842d48ef109661a4c363846f1fa5029e2d48d9d277a12cc34986c71fa60a847fe80a7200615f4a0b41918d4a0642007c00f311d090600783b68473003c2214221801e377210ec00f1bbd086600791b48427003c88e420f801e3a9a101c00f1d5507fe00791f683d7003c8f941e7801e3da20eec00f2195075e0078f148397003c86341c7801e47e20e2c00f205d070600791f48377003c8e341b7801e3dba0d3c00f1ec905fe0078f4282c3003c80e412d801e419a086c00f20c103ee007906280e3003c8344035806a01c48b640e180b65ad405f4071806a483c01a807108be3dc2038c03500e23fecb6a80e1317100d603880fb1f8a00d4081d171006f117c79d4035a56a4da401a803681ff117c77840fda932212207dd1a900e3003c8f8800f22c601c40104077859601dc45040e189020194012804129fa14aa064d4d30d824a14142821705de0bdc17540b189020094b5484af05be5b02042c0bd230d01c685f97a880c7003c8f84057801e464a027c00f22c500de8d49156806b114c8d491708043003c7f74015807261ca007c063002a013c0108035006e03d400797612335003e01b8035004203d40279813002a069c02b96df0be217bcb31803b0f9a127c025848f001e193471e807109c61384042894328525414b9092e130463a44c05821d051e5d048d186930e2a1d0437b94bb0f06141c3b5408580e200dc01a802101ea013cc098015007609d48cd81c522066204c894071806a008407a919c80af00dc24f8035004203d40258015091e0f5403886a7283a119a01bc021010a084c0108035010a598c26c8015009e015c12c803b0f9a5cac2c5800f01ea019c247864d1c7a440c8d1879507ee42ac0b192732e8220ec474803730fd0216027805700e21a9c0bf407188a200d4408802080af015c031c40b0029015e00a804f08a200d401080f500ce01ac0d3800f0c9a38f48ce918b1cea13f4b6f96630bde17c427184e108c6015c14780b12345015e0a6816329b642aa027c49f006a008407a804b07aa084c8a14037852a1a14bb392e0804300540278071006e162c24780210d1a412a027c037002a008402780572ec241b202bc0630029013e01b80150a9e127c00781a70d76013c02b972b2e2a00d4133848f004238a483a903100de61fc421883b107e0a5415482a5111220b407d88b310ae09f427a83632a02407c04284c30506631a042c0f3273203fc08185d71281015e0d3800f0d76069c010903f02c241d201bc071006e015c01a4037804241bc01a81ff0082069c00786bb04ce0054c6c803700e2123c010864d1c7a0134132844b089a562c0b584e309c217bc2f8883b051e650c4599075206213bc08692bb0f6e075c38a857b0e82201ca5d833d0ded00de01a8071006e015e0428041091e008422685e900ae412a058c00f0906069c3268e3d0d6e1e542ce867705c20774ab3408588a2069c010800f208e1a9cbff827707fa1adc82f4037804241bc01a81ff0082069c00786bb04ce0054c6c80710042193471e803720ea5d140db4071802a072c031c071034e00d413381ff0042003c026903f04ca63cc0e0806320aa1ce480f80fd00da131c0964071802a069c01a800f03fe01043e680210c9a38f481f98f300e2021482a4015834e127c0078035016203d402580c9037600942438e3706d208e402f950d03ce0f54ab285b1002a1a9c1078ba70d6e148a00ac03501ea08e400a40c9893e00d405880f50096123c00780c90376009411c9947256a5a8c26a80e10d4e11441568512837702c40dd82132f8906ee31180348193127c01a80b101ea012c1ea82391f8902c601080b103d620342478035038e412c35384512cb2416447a804112766012058c03503fe010422685e9001e07ac0e380c90d4e123c01080b1004a651c14d81bb20a907fe228802120b107ae0108035093e071c025903e838f003c01080352c063e4a0ddd7a33005069e0d38451093e06ec0e341cb893e00d40258021207d071e01098948377084c3d741a7804200d4026845b17a9038616e91868193008482540b180423e4a042d4e7206101d6b5a88028043008405880750d4e0382010d26300ea1a9c35180b12346021401081e90922003c3268e3d006a069c7e98015004a121c02087cd2c22138c2708677050e461c8cd816d018a440c0649144834f02c403a86a70d3e467a058d263004200d40079603010a02c47fe8b991ff502c601a800f2c060084be2804100ea1a8c34f86930922193471e87cd1ffe099cb08844d09c6) (ReplayFast.packedGroup 6 0xe160318385026d0e260dd966d03d50e1607a81a7041e117c0e086bb045e0864141977b2f1a5762117d6e329ce210c109882d091104de4ab8137070a008402b838f009e08bc0d392b509aa37dcb518388872b07ac10c9515042508be93a9291113e225c924829b04a60ddc03c822f058e1a940e085c907ea071c10c828717010e3e9db8ed12df65a1c1c4c1eb0432084ca8a81ca870f047c120800f17e504de1c28021026e018c02b838700be19f40f5438780ae069c1298137009e5ea493a829b06ee225c94886a52492227c0e3822f058e17241fa8219050e2aba09bc06300ae3b44b7d96870432084c09b81ca870b102c02b4161809e4ad40e5811f048205821c0c4f302d6164c3b8928e86f3061ca66437184a609547ba436d8ee25f64a2c436b82d610321b0c36532d90d4e2628550839f13c42ea81ce86974364119909e869313cc0d79780868b08549b443438d6261521a0c5cf087e237c575929283db174c0f64215804a5334a3682152cf10cf6c08837908550cb60ad8c2c83cb003c0f243178dbe628a18ad78521ed0c463549854860301a4281842a85ef0a14b9142f5ac22111cb57429d8a0601a421584cd05390bc615e936485d71204c9f40c5818a0862173c59b09fa4f1cb6e42e58ba26342170d7851ea10b760838b04857711f406a40e1a99a00a4032985b00820382147c69b1b9d01d60208074828b009434494cc81230a9c0c092b500fe121ca6682bb01420604014828f0122596cb89814483cf616c0f342bb80fe0aea0a2c1810142051441297ac85a70ad457f42cf8d86636a08bc84d022d0b2eab588492aed00f6058803c858b059ca9882c192122bacc5540c9ac060322158c19305025c8a0f3c0412c225abcb6081e700b50ab60c9953c80bf580c02f42a98f860b4a147c18105e909fe1888062819b4a9c0664271892a1c0211cc3210bb1083629c8a9083af19ac3c4416f888a1e8a0a3c5f3109103a62d686c901d104b624e88e72a89033697d8acb01ad02ee23e98d280e305bcb2994cf0175000e00d8039002a01c406681d70546000c0bf81d70546000c4a281b52f7a3dcc7bb859b2b51000e0c4849d1e8a00bc155800281fb0fd416340cd80e2075c00a80cd01fa04b403f81470eaa13ac897414789d63ca2096c0fd05422e140cd849d03d2051c017825328720714b6c884f0d264d54a7282c7152a077c0fa852303f6169c60440fd970a13ac88140cd83ae03340cf95ff01fa3c5c0bf90aa81fb04b411c8f29035e03f46cf412d9e8a440c04c814f22aa22fc262836b233903368e280cd1e2e42cc09690aa819b0334106823982020712106c0cd028f0a847a781471e5103367a29103063646bc47c80cc83af13ac10992b50312069c0f4811f0482072c0e2805702c20e84004820d0f5905860c4821902c20f22038c01503d2075cc2d94cd2d4600f49de814d152a077c11c82a100e108e695a90ab233a462c1ec910283af5a8c0eb420d835a25120ebc02503ae0e84ca3805704725ed40ff41d784e20862001c945010e06b40018848828f0fd415a8146838b00bc129883481131274155827f0111058624283150e361c84be1414786fa07a40d78b2f173e2de2038c2b5165d0056038801520e2051c8258f030d420dda0a3c02500ca04340eb8d3a80ef1254413401580e2005403b8f7502fe467a03bc07908be3d1200ac07100ca009403b9947028e5a8c0eb92b502c2475c8dd912d002a435a0b0c49d010a0a84350825509920b02042c0852155051e0e08025328e086402b82a10d424f6c450888524e101de0388077299a5fb4b54407780ae070403b81fe825b0a84129943907ea3402038c07129c2580cbd44071828e01c4781845f20e101c615e804d004a0e84a9992b500e202c45ea845320b101c60968071038a058410c85d10419051e0a397a9170a57fc15184c3051e130c5c2845f017b02f478b42a588be3dda151d5ff170a24b2147cf7521ae10b48964147804a0e84a9992b5098609c40588d45051e051c86b428f88a602f485d4271893a0314109403980723fea131c6bd2819096e1fe82ce82a7503c01fc4d71a0a46fa01cc021003600e401f80ff2d1e3ffa01fc03f1f263bc47e98755200100fe7c9825b0d823bc401794e5007d03160a980c484b73e4c23e81e904c6098412d86c709563f542c08ef120023ff480188370d2e1ec47d98069009213a408f8fa10202300a131cb6d04b73bc422f8ffe84b33ffc22c8fe28073008400d80391f26096424e825b0d7253947e982632d5e3f542f49717201a1a94a4d426384c63f4a12dc2591fa6096c131c0c11fc5096e150849d2d5e3f542f4825b20221a942de425b8d36170212ccfff044301e47e9407784aa0a843508076807300e47c9421d804e5844b5780412d82581c9de81e7888248e20ebd6112d5e5ad49de84468073008423e98d30042006c24e847d1ffe0aac01c8fe32d5e12bc2f486932d8900e601c8035200263b401fcffd036a233a01ac49d0d2a096a00dc01b22da00d400d803f00c6075c83681e723363dc43aa968f2421079eb6a8481299a616ca7e814d32ba466c86991d3241a28c489441d7806a006c01f91c500c5064636394cd04ce22e4259403f9ff6006e01a801b1f8a00fc0c841b78b360dac27d834a807f40fc0278fd530b606dc0f391430542))))) (q (q (q (ReplayFast.packedGroup 6 0x12a07ec5151e89038624096db023a42aa02bc00100965e1402b831a819302440258001220644bc5c290910c36560c09688df09e22bac89598ab32e244c2060c25301f9024604082bd056a0a8401b849d03d2012c000851102fe05cc0608f2900f260dc0488f7509e2134478b86b91ee6131cb378d570d4a3de2060c081057a0ad4000804b0902144406096db09a20d145bd84c70191030601b81e90096000428881450182038488a4173857a120428881472d525334145993f030e134430d8b7a828f5ef47bb41078dda141c08183f10aed040e2838761085502f6378864b099502160b68167216500de05e803722e20004042968f22e502f605e804b000202142408103020e44bc1078877242d041e04280bd0206012c00096d50a22041c86c84d1093a0204279815b01320aac4fe91bd05620ab2081d68f0001032606090ba817b127402580012daa021401b85110102486c86b8ed1237605cc26880c9098e467c15082b5079e06e461e4085af7a021424e804b00025b5424080bd06361de408e82b7031a13c4279861b041e435205ec04b00025b5428882b104ea0842042c04b00021444042817b2286427c727811d025a452c2798314810b1274000804b09021444aa8855109e6393cb6d90f6806f114c0428001009600dcb6a80bd21761a542e79442817b012c00096d5042a02f422f8f4508063c5a05ec00100960854b6a82b10986117c08e8f16806f012c8ab80bd26d200da05ec5fd009600040708102810b114c0a3804b0002021422f80bd22ae3cec0eec0e1068902f622f804b00023b4405e8f4f042a46aa05ec04b00025b5422f877b017a085485d408580960004042817badaa2e148a1408580020214a709142810b17f4025800101023b440648084828f012c00091d922e6085415240898b0a578a043c6c12c09003e45988e512d624d4007404b810e498c0258089200103162d086c90965022624e82ab045e51c2043d26300960844800404ba4c6020402580871ffa02247ff82b524c6000435c804b1fa611fc06286a521e6400a062d26300021ae40258e531fa50226931804b0441021e24e804b24c613c4c1b8fd280975384000c00124c60082007c68b0c021fb2000c49d009600040078ed129a608640bd97db0425003e0ff800f0096015c10c945f0f8a13c40ee84c70421003e000804b00ae0864b52800928be144431b800f042613cc09640578ef2275a000c04f00ae000424e83490425000600081ca80af015c10c80010096127428882ab010e069cb0181e503fd015e02b804e810f00bc93c40578002061c02585610a22072c08f824109a2059c2638bea8003012c000945f04310006000816d009d000602780570ef20df42b680010425015e0ff8029009601fc142960312de0864153814d034e013c017849d0556021c424886b284e084a025c0570112012c92881a7105a213ca1c40898102031410d84a703020284284958d029206b404440c584361274118814703fe084c027807f0189051e02b821b009607fc10981a700fe50e40a3821884630a3c02b400189e6127416583cd000221ccc73422f8a2e50ea10dc057054208bc10d82190102013c1fa81cb06060ad45bc85bb16ed08be025822f005e069a117c05704d254d210dc21b009e015c025849d0396069c01782d68437015c15080810396059c10d8213013206bcc7392551b3d086e0c39440842355144499250841f05ecafe8636840763147a241eb8baa61b20e6c7792e79071e4aa8f6a81b3009c08a8d8300c2036412888c2837b13c4b0f408986c602220ddc58d0461065e23e854282f311648ec41778d2e505a0b4c233242d058623e96ca82bb261cbe84137ad2e086209ac1c3332a23440bc841d0422086a095c69b06ed042e1d396f9034503ce086813701ea069c09580f303fe042c02781772bfe4ad410c816102d1042e08582192bfe08cc010410b81ea069c09a81bb006608cc0858020826b59b4be6896503d6084c0d68365301e545427c8899039621bc95a813502ba0082079c12b026e065cbf481bb01e606f4aff8020837b013c10180f5034e1e8414180470906019c107806f262e61fc42081c1052a21fc0e686bb1ebe112c97086df0dda1bc427f8757061e06b41f3854304825822079c04f01ea069c10c80f30042058495a8169842610b40e540f381ea05a4039883f10ae210c4168483041e080cc078213053a072c12080f2832f04ac09b8203045e122c24b841d05061e840cb83cb037a0f1c3a582e3038d08be09b812b04325624010974d29ce084a095c063026e03d40d3822f04be07fc174804f2fd206ecade8965052a06b413c88971132236c43f955928e25514028851d02550ba603196fb04260ba410c81930502517c0e584d1001e0cb2174d6fb04265f6c1d884990711097e07a951f050a001401481cb04be0e1c027425f9da25becac08394845f04dc031802104be07fc0bb804f045e08641c282132f9a070c0be81bb05d24f5424a889d285607aa1c2c15f09e601cc421883b105a607413c8e050375097e09b8385009e03d40d397e90376011c031958b108221fc9458843105a09f413c829525c206b41c78219050620ec107820308be5d840e081eb0d7607540ed821304be4f74c608687038e16e43868d30871f018c0b594e70426644c0f58c3b2645) (q (ReplayFast.packedGroup 6 0x64401e419981fa2e6c0dd94430d3603420c0c04d0336030c07e94cd03ba06640c08b85042a06e414c80d1092a60f20cdc0fd299a077403585110336062400d93bd055b08540dd80f305321254bdd42ab8de259ea154d30727490a9ecaf93ec8003000431042a580022f52150c0011a750a660009030851f000481a427f80023c2a13bc001204909a6000902084cb0004809425f8002405212dc001202d0906000901884630004815422f800240a2115c0011df10886000903284370004828421580024162109c0011df90846000904483ff000481b41e7800240fa0f2c0011f25071600090228377000480f41b9800241520dac00120a506ce0009056835f0004827418d800241020bfc00120fd05ee000903a82e7000482f416580023bda0a7c00120e10516000908482830004821412f8002421a096c0011e05046e0008e28822f000471541138002389a086c7b10932163496940fd8002043207dc011000a034a01cc511009a038407d80392b8a5394b5494cd2d46067cb7481df0c1e2a5464840fb8a22006a079c00120dd038606180c90d26038425940e7800241ca072c00120e9038600086a50b4e41d2064c0c301920346000904a819339d423e84af0d2646a40d9811301ca0094064805523423f4c8a18aef2155032600081b301ca11f425685a7234612bc8d493bd21365a3cb768bd5228642ac8ce84990376440c180865b32a6137430a40c38096466c000826481831b24023992712ca08e4b3180f709ce5cdc91a86df0e8661f2040c0812b4d018e23f803b324e426c01284dd05661834031805881634e8c01d94cd004a081c26e805880975ef47b880b1009601e4913404b800203cc060803b00960af484d9927052a0acc12596af018603445b740c3857a00ecc93847f2746019c02580c308560324b9d86690cde12c45ee80810ad614bc14487c10bc62ee41be8bdf0252579c0a087050b662e743e1845681930af4061909b0076649c159824b2d5e0c8414a84dd08fe0324068c6bd00f2477c9148495025e61fc9109007298a017a064cb570ce62f4419d822b1721030e84d803b324e0acc125829509ba11fc331865f09622f5c5ab8bd101021814c3f90068183000403c9078816b0a6c5af40b18002012c05880fb20f61ae415e82768163014c7b8968f1daa3b5c089802508164022040c48706d200ec01293a321361374c93820b2a5a0164159805f1026018eb6d98fe80974844350804b00a70004079404bad1e483a01ac00120d900be36187430c89000e025842a8003000c060800124c60384064806301fa4834240849d005e09fc8cd90d332e2484c34b85d51192130cbc28b9b22523dc40a781af0202029408b402f80020324060802f0eaa3dc2017c001019200bc8db80fd00c603841bc84eb225100be06480fd01820004150869b093a000c906806301c202d49ed80e723a6227c0d681af24b644a4974958d068a3dc2001c00302fe00bc93180010069000e017800124c6000c01ac0c904fd000e0009263010200d40018062806b00bc07080290a9e030400096d5006a53340f3819b0332474c8b680b5236d00d6070802f0a9e00040408f7101fa0bec0618588805f032407e80e101a200040f4812d005e014c01a8f71068a62da029c001007a3dc201ac001241d00be09680d1005e1b24070811b028a02c2017c0d101c204b408d8001006a00bc0809325109620e40298145016228d4363858d04ae48a20a2c2bd029a0594b918281063500d606880e1025a06d40f480c1000200d4363803d1efe1ec434b97a1055100d607080d1025a0af40a28b9b068a03040008173245200d48f14173818216343d886970fde0c6a0a2c0e101a204b408d849b018200047bf8f7d03761a5c2e88f2b11920b82096c0c10002466c3aa812d00023d1c1349984825b0344070834504d206d4000998525124632073c3f501cd046e00080c921a5039e06082a12dcd030606480c101ce0384068800124c602047b896031bee466c15a8299236e49d400d882d252207a41fa884f113e2de4ca5998508621a4ccb1920c818303f4000811b0182434c080812d038a466a060c0fd02364c94427935501ce0384000926300fe09fc8db82a1018104b607380e101a20bdc360814d0161046e000920d01a203f407380e10002021cb37919b2426094c15094390d4a096a07ec0810002498c00d40e78002498c0408003242103860009263010200e2068c00100c60326000808124c6000a05cc015003502c60178101319228d2048c5d521ca48bc34b87710235015e08080b8809714dc0818576806f16cc2594001806e13ac04880572206000402584812db6015c048803703d203247a283ed016103260488057009600041a2951b231502c601b805703d20204026811f056a0aac57f405780ae012c0008b852c0602c428884d1006e07a408f90911e52040430d8b048163015c0258001170a144426896030d820a1404897850636021405897571e2d02c6000804b170a00dc058810108be471486b40b1806e00040258b85050a07a4b01811f15f90216b4f830d069a0bba02bc091006e07a402580010a22032402b91a1170a5e1486c808506360c0c05880e7023e2bdc58080d105b902c601b81e900960004058803d0631015e025800100ae038418d837901f9038602b800101c2) (ReplayFast.packedGroup 6 0x1dc47bc85a1146e3dca052c1a70ef20294778817503ae080c0399379108621043498aeb251612cc32b8581087a59120ebc0a51de205d40b6d7f900e502963bc81a7014a242457586550d265812052c1a709020294096872903ae3ca40b696fb1e75075e0d3812d0ef21ca42948f2909e204f47b941b5836606d402981cf88fe64d20dac13722ad06ce0b0818fa9c2014a0b0c0530072079409b81e701a259bc10480e4826f04dc0d9847f2d9504de09b818f01a2063c0d981612daa0794c2f81b482c3063c073818f0376073c0b081b3031e053c6ce80e532ba0d0c0f241cf82c2131c1a041378366168c256818f03665c44240813703c90666229821482c3063c01a81610365041e23e84fd0006041c05e8198836b063c07341b3831e03f20ccd3b905ce0cbc3dd418f80a62334029966d298a61d436198b282931db4b3a400980a611f4288818f0366066479483010a064ac40c495032a660a8c20492a3324e0024366873b273a0524190824b06de6334ba986408333014c9de81991ee5063e00d818e8333014c240854f025207a4b0284ad036a16cc36181991ee906d60298481095a169c95a8f79021a3c5a0d9c0c3035f11f40cdc5a70959066679484f903323ddc2e78693093255220ccc64d00a6066435c8f76833304b402981e91eee11fc256819781ee62ca0c7c03904fd03de02389652cc6649c07b8390821f019c0eb8196806310640c7810f006216b411240318832063c0878307213a089406b80fb255e4a8c683803083230ccc021873a83035be4a938bd882ff17ac6d3417ba9a6547c105944a801f1ec434984990a2213c42c287711b66003c9828da482e7076cbc7413d89020754b7c994107a6024a03fc7bb03b601fa09cc14d06d64e7c1c941378466039a08ec365054d0236026811e80cb0c8439d405faa5a0234409873b027209140114017890e193403280170c92139402f91b9088a04f433d8bbf050a04dc08e9186827b005c02f82192d1e5cea02fc6490dde1bb43718487050e1e2c33d8053041a5cea00bc05329c200e400b840925624ad402f8025007642fc17e808080bf5a3c02f8038810314c4951405fb08a62ca00bc05f00a6005c05a813d02ca02048dd845f1e9d059601c853d2e22090a09ec017237204f48db408180725aa432f8080827b19f418d40b5ad1e014a058d5a10f8201fe1f78092802f00e40298ed12d1254340c380052546005c40994e12a59005e02f803900a65434002808f2d12061c9518017324e37dc03f8ed10c8e121c2a780b52d1e575c268844f0ade15d494284b12c1e4e7405886bd06424cec3a6813d0a36468a09ec37116962d741138b4f16b2187c5a840b580a600e4a8680052546017cb448187002e538401c950d000a37dc39d8335065202c405a86b9316502d601c950d000a023c004807f050e121c9f286750ade1e74c049592816300e4a8680050e760c84047807f1da20a1c32d866125de658c99d83c280bf014c24380650856017c265850b016a02c4257918723721af408ec097237d041639d804303c2097205ac0391da254340028813066602d4360873a816b3b44143848727ca19e43cb85b28163121c032842b0d82624a02fc48700ca10ac02f80b5236d017eb47848700ca10ac02f810529c200e405a805f0162011c1e8896481633d3422f91b080bf00e49d094cd2c0600ec84d80b100be04f42984105890e019421580b529c209bc3a8810509621af48df811d0862059422a8f3482cb183c2c98cd2823b00e4b7d88cd0a1d041601c848700ca10ac05a94e1020a5bec2d1850e820b121c03280390856624c35e91bf0ad21d4413785b30ad6023c049823d000a0accb06924d063e0e6c3a68860816b00e424396892a1a061c002850f0572023a01cc0fd29c200e406882b5016901de22f814e80970d94154980e8073034407e803932ba03f401c8c2501fa49d444b924902ca1ae49388145012e05fa01cc10501a200e407e81dd02f601dcb47814080730344082804d0072012c07e81dd056a0a1c0b286b90d7a19b4218860f023a05cc3ba829b1aa505ce0a2807702e50596b0280fc823b06cc03b81b4807303f4082806b01721ae4ad485a7007102e6288806b01710416068812d24ea4a4444f829b04a60b1c0f3828707ea06e202bc05300371754388801a807b094c080954b00ad006e0688b850036005401e85d5020a059408e815504265e1411541058036005408297850302059c263811d2b060b1446e91bf251665c4a3b91b883032e1422f91c5038904162ea8b85003600540828155037504165c2801b002a09940b38b850036005413284c7058a04141109971051d04163b294768037079c00d80150902083c08282b103020474ac1937323710606240801b020a0ac410796d5002a09a412085d5093213c42a241058902006c10796d5002a041412d82690baa04ae24c84f126b10416240820f002a131c0828499039d04162a881ae8037006cb6a81bb002a5ef400d811d0255006e00a97bd003613cc0ff8b8504be056c2639583020a235c3b8950f042265c40c6412b86360ac4068401b845e43dc00d82b1023a08c200dd0f72daa099200ac015007a04b409580d0802b00d4035801b238a005201ec0fd009a066c06181810baa06640dd94232886237c34d869515d6195c3bc91870366))) (q (ReplayFast.packedGroup 6 0xe40f280fd008201246ce976103cd01260688007009a00d4061801b01f2039200dc015008203f4003804d0d72012400d851129ca5714064818d047a0384117401b8036012606e8014803703f400a80d1003659bc079401b800e0134061801b045a03ca00dc04101fa001c00a820300720794b8a804d000202acac5816b1086210408d80e526aa21fc35283fd040a0804071801a800f002422a8006808302e4003c215006a000400396770431001e01a8049002a03f40a795a900ae08643e1801501fa59bc01c81e5009a030c003804105920632020c0fd2d5e17bc2f880152cde56a42c086b9045203f4b088a9d0082005400080270072079423f847900d20524339400781fa5abc2f880412c220004013801500720794ad485810bb665e4bc4880305ea1d7441d884124ae21fc14c81e70426001c1794057806a005407e85b3044a0134a708161018500d6024801501fa00d42d495a9029d00d607e801501ba015c03a95a90b3600d203ac1410436055c0a2405781fa098c00a4049802a00e40f280fd0ba653843f980d0806b005401c81e501fa11fc0008113022e079c06880f301ca0a741bf8298802b039c02b801503ca00d4024807530be034203ac0fd000202ec10e82a08093015c073801503ca03f401a8001001201d4068823303ce115403b82150d8e53940248fd501e62a5414c81df01ca582c0a8884110fe1e140dc819d0d2e303203ac057002a079401a800100de210c41d882d044a03cca8782992b9a540202bc07503ca015c07340d9844e002203ac51101ce036409781990bfa0004b3b8075038d04be06c810988be002206cc0e701b2053c084812f04290426000810903ad04be0a7812f03b61f0c07e86c7022e044c0008a4504ce084ca7584f10926104cbb882ec825f053c00080fd01ca1dc422a800928e629140f3858102d6083a084c0270a81036608480e703ae00040f380d10baa04bc14c815f00da51d442184c511120362097c00106a64af2084c0d102d60902034c4ef09e213cc21580690441006e16682d1046e0a7c1a381088003000401a822b044a006c0d9822a803704bc115813701fa06ec0e2825f04ee05dc00d8f6b03c906ee121812f01fa039c00d823b03c905de07e814d02d608c2097c1bb01fa08ac097966f01cd04be11581bb01fa153c0bb812f042656a20bbc1bb01ce05dc07e94e101a105de115813703ce05dc10481e4837706ec072822b059e03f20ddc17703ca092c0dd81e30486131ca88424b845a08aa0f1c22b026e047c0dd800109a2079c26381e30011090e07e814d02e208c6a6681e48457000401a80f3046206ec07e80e7003608aa118c0f3037600e4115c1e502e2136a06ed4e101f902e6229814e800302e400081e6817346a407e4001837607a411580b9023e002408081e901fa11f428880f3002a07940b18455042a01b441d92571f7e0a64034800101ce117c0a78fd501ca13a4c1c87b10372062c5f7400181fa144400a81e50002034414d82d2802b03f401c801501cd02e6026851101fa08c405c80d104c6038406e80e4817308ac07e80b904860794c2d96a30559090e28882310192058c120c06d10862baca8b80e6847b3f5407e40b9817207940b1823b81ce3dac0a7423181fa02ec11880b903c908c607e80bb02c6538415e804d01ce3dac152422f81ba4862064c04d019203f2116c13703cd08ae9de80fc844f174444582e4834f135c423823a80e3049c32d85e30855000623f8009044a079c0d38fd501e6126407287b100de20ecbb1829900d201242748001023e06ec5fb8071050606e2112c0fd277a086601a81d782ee075c0f285d500de03bc421883b15d620b432986570a2e22cc3438278842703cc2d080e484071604ad441d783ae039a0edc4550011075e05a81a780ee00220bbc0570072039a0aec6b111c1051ec938439254500261018147001104e63b795e9038664ea096c6b12f55041e36d94f880133d140ed8f770012075c06140c1af160302004c10700121b1c0294009825a069c09c810705b60b6416a86930012084c975829502ba3de47b987b1196618946a4415d9f123e040bb8a3d02ba24d2109d93104235b7cc5941a780a6041c3638f7508a604b4ade8f5882735c940d34107b19e069a004c12d026e014c00484b3020e4f5c07b4009801204dc02986930d8e1b249de80c30272614c7b58f88841f01cc421884115d64a2c116410783b6019c08380c303ae080e0ed8f7683ff0b04bf84107ae4a166c08341dd82d652420edc1a708fe076ca6f8f4483b70af40ed41bd893206f20bfc445250d0296033842a8013002477840878f6205fa004c1dd034e021c7bb81dd025a07fc00481a7018612045c280a504065e141588281249a3ca4002808f035a581425686c70b0203dcaf68f1308a63c72052c00906fa19340524009825a014c4a780091e750836242807d0a763412101c3eb230d02967b88f77014a3d3a004c0530012633a0ffc2bd03bb3d140a38f7703b704b40d3968f308a62d20a3c64d028d075e15e80a51e9e069c09681d70d261b243638f79054a173c9239443124e3c5c51b945f1ee63bc409b813930a5075e15e81dd0b02076c0eb8ef11216654410141dd8966069a0ebc1a7057a076c778820302d6075c25941dbac0a069a0ebc1a700e6210c41d8aeb045a) (q (ReplayFast.packedGroup 6 0x2c07a803504c1032e07a82608183598c00040bd810e014c3638fff0002021c07a80fe8177001c00084450a661e9408380a481235394032408780a65814029800101ea002422f800b012243dc04395ff0d8e1b243498b85221e425c11191408123000404395ff003606b403e814d0d8e1b2434980f500122e140058227125e21c404890ed216e17543b9836081230264048813106ca25b2048c099280a21c4416827d06ca659c0869150810f000400d81ad00fa053436386c9170a002c07a800900ca0694140924d000a4a8c14a8279112e226492488db10de4a2c17280870122437c8bc8fbf24410246048946b330e43b2043d0972b0644d203bc32329e1002e005805280af01dc000401b8002023c049800505aa4932007c1fb1635002e00080130016538402b801b01ea003cb2140578002015c03bc0f503b5015e00082bd024a002c364801b0026538405e823900ae01dc0078e95067248d43a181be80ef003c8eb40578d2a000407a80d8801f000411c96632dbe656c27380c10ce1002e00094e101ea0024005808b0d8e015c00781e92f9a02ec043800129c207a405d97cd2df603d400480cb026a05e422c91d31fc60c4485d400f8002002c363801b002608e400780771cb9003e000800b0d8e03d4004800f2955021e22c91da801f000400586c7047217e400d80570b66003c8b7921523aa561445d400f8036015c2d9800b0d8e02f43df800f22e25614746400f8002002c36382390bf2006c02b85b3017a1efca70800f22e64764ac28086801f006c00586c700ae16cc05e87bf01a2003c8e940d1800203d406840cb9d8e116474a407780021bc42fa96de80af000400586c7047211f418085c3000203d4108403780ee0002005c00b0bfa006ca7098cf017607a401b40138002010c0e8808e80170af409298cf0002002c065823912ca17e425780010036023c25985b303d2004405e846b10ca1b6c3a2860901c5002e00080cb011e12cc008801b29c202f4005846b08fa16cc967886480170004a7080cb011e0044070929f096602f400d87bf014a0c0428685b32df6002c0a1876f02fa085ca5a829102a5002e00080070036032c04784b329c2004407083010b665bec0f4896501ea029494f82390bf202f4004813f104a107484e800b0dca1b7409a816f2bf6015a005c00129c2032c047801101c2006c25983010b66002c09a86d90bbd002e00080070036032c04784b329c2004407083010b66029405e8825083a427409f96fb03d2142c94f80430026001411c89650bf203d4004812300160c940bf8057834e015c0718c570c0d038ea7080ba81c3001c23684750b7e052c0f8864a819700040e1801b319e00da05ec001055e074c04940bb800203d405d91732f9a590a05dc0bb003645c400086c7057a049407a80b7096603042d940bb80025f34b7d80f50466098205cc001026e03d426a40758002072c03a8fa1027a4ef40324075800204dc84f81cb00d601d486b93bd2d1e0b3c86980bb21b2436c0b5859327aa1dc4bcb909080eb000403a90ab00ef03d40844075800204dc84f80750012586c848960b10862bac03b929321b101de0008137213e072c03a80092c364244b058843127611fcc9a8271217501d603a90d900ee116485d40778002073c0e540758002116435693571c0a42ea032c065238a000403280f5090264d4c5940658002019407081370172069405e800900ee032c9268005011e4a8cc93873b035a4e741908074819704dc05e8009077e58143498377023e0fb48d18961234102f60008137004a0bf203bc48100ed02e600084812c1a53340028009011e4a8cc93873b035a4e74190807500ef1684256407580ca04dc05e843300ee01d41fe8b8880cb001c0008481026e59bc00b80b906fa06940b28431067a5834065800500c90386061969901bb0004240993481a31164004407d8002120403e40c980024f9416c82df2d564a8a03ed60d129601f205ed21321b6487cc23913080ef45b48b991751c9e01dcc5540bb826e02ea032c065061902ee0d180678036019a05cc00108fe04dc29e801706fa0694b06807d000a1994336808f014a15ac9f240778ab624aa03ac001233642ac13a91a100aa059cb4581551fa604f48814073827a0002034cbf117fe07cc5fd4067b27a0002024c1d92771006e02980010082010c008850903aa4e341398173027a006c363923500925f2cb478290803700040ea8509008200440a58043008e0314a93984100020104021804703aa024c03393b90de2538436f85dd0022612c284814b02e60dd41cf83ab00364bcc0c087bb0e8a12a430484d72439019e000850903aa64442bf85a100fd006e000800703aa1424008814b0086011c05281f100364ee457040579fda11648074049800214240ea938d00820114021827302e60ce4023923500a61b1c1778359037d0106ba780008073000401c813721ee0dac279807310862104575928b22e639948a18e6708be45c422a836d039a455c8ba914b008e113422585a10d8617c42f784e109c60f7c207841a8073000409b845f22e211543639157006b03dc259401b800e1bb405e4015826e45b2003c0670003006c2a780150072079402080fd000e000402686b9006a030c02484b328e6099c2d9827b268a06e2024c007009a00d4061801b002a) (ReplayFast.packedGroup 6 0xee01d80008047001c011409381260002047c08f000102e69518000816f075400040b183860002056c1c90001011e02380008153058cc27409d8016466a04dd5bb29c90266581805116990126000804907c1025e0058fc50816450a048d13122ea484c18290028113002c7e94087800203ec06988cb011d02161af865c80fb0004003814680c700040058190808b0004022823f2545015e00384e880970cdc19881e08087002c137403f8c563f12019c00b228500c6005828c805b0004005801f005a3ffc0198195038200c401f96a90172018c145403f8016007c0168fff006606548b892b521ae467c004826f06e22a02019c0010016007c0e0802d1ffe4ad486b8031256244b48dd8159233e53341378371162100c600581c1005a3ffc00f847d233e102437c921b04de0dc4127402d801607048cf802d22e204dc90a8031184a025c90e40318002002c0169171026e485400f974d225a13e48cf9537243500b6005919f0062002c8cf802d0382007c23e8ec71d860a748968151292100b6005919f21ae00b4018d85f243500b6005919f005a45c40b19490805b001c00581c1003e11f48cf8137184a485490e84e90f6200b4137837116b900b6000801f2e9a44b409b92152c9e4e8a00fc00b006245c4907801f1ffe05aca48919e803f00c48b8920f038200cc90d801f00e6019489682eb2376087c0168593243900b690d81c100e644b4cb186930239007e0e08481242a007cb6d90d7006245c4907858709e200cc90d85d5105d007e0189171241e161c019921b03821204896801f03624afc016403383821204019921d006f1af42574033801600048cf8017038200c48b883f5241e1dd4019921500e644b496393d1118100ce0058097233d00c60058001241e07048cf8137242a00cc7ff96fb2daa44b486b80312436005c6128399243900d60af84da8067483c09b82c9242900c60e0920f2daa435c0ad80312376000435595f28063002c0e096d521ae483c8cf8193299a13441378371098e306a00fc00b241e3b1489681c1233e45c40d88587003e3ffc10f91bb05d600b6af690d6803f161c0d884f3029a582c1d1967502664dd4421887d0eee026c04e882d040209e413e82c307f60a5c32985cb06cd002e0c7800a8037000400396632dbe56f44b283130159002e029801f003608cc000800b01ea00c43648057018a12cc07b80b7222a00b48ea4031803e00c4000800b01ea002422f803301a248748b8912d03fe483a019c001003603d402b800b22ae476c88a83812eed00c6000800b01ea11f425784ad0d8e065a016d0890035000e003859b09fa000a00fc00101ea0024029802d00a6007cc679210805b1b1c21a401f80a6000400f80f5001211548ec80d10869007e00f800b225d007e029801f026e485c0008239007e07a428882bd024a006c1a58ecb28fe00c49a284c2803f000409b801b01ea014c0b496433136598c4b2921f09b206b424c8088801f2c7c0078af68037014ca70801f0036400200fc001003e006c029800b170a53840168137129e0ac4873913d2446012c8de402d80a653845c2801f0036002c01695ff00ca485a016c05329c22e1400f801b001646f40198065000e014ca708b850902007c00d800b2e4a00b403e80bb0b3610ec27e94f7020e4b5c00140338002002c07a800921ce44f4216917e805b024490b401f800e0004029800b0a9e007c2408b85005a1b04942801705ee547c142817b06fa00140d2833d010a023cb928bf9041900b6000801f00a62e1400d800b0066023c002802d249a0a048de912f30e64362019c1ad003e00d40008053170a006c07a80090016476489790d900660264a8a8829237a21b4aff82b11f7e51ac8b64035803e014c01a960500022594005807d041603da01ac001000e007c02991c5024e12042a7801b01ea00240648db709d2487c90d8d450f62095c671401f8036063c800401b80a600d401f801f006e120403e801b041612b201bc00100a600d401f801f0d8e1b2407a8009017a010c0298035052a00fc00f86c7026e002c01b8fb92276402a021c00100a64a8c0218093006a00fc00f800b010e12045c282b100fa08d42564087800256f400080f50012014c01a803f003e1b1c12c403f8a3e000200fc053095e00040298035057a049411c8481003e383ca3f401f80a6120400f8001008e032a00fc01f00a6120404380010016014c96680a9011e4a8c01a84232b8a193409b80b1041606a4067829105de0d74956803e816300040058053259a02a495180350846571432682bd024a04dc07a829100560bbc07480cd069e00fe3d492eb007d02a601a864d0bc1021e00f8053090200d432685e10002014c2408035026e03d4bea8260803f0004003803508460c9419180530902571432682bd024a04dc11c800b01ea0024018802b010e023c07080b12e9602a401182290de21b7415580d900021204ae2864d0b5a082c3cf874f0f46007a054c001010e014c0058239064600d432683252b8a0af4092803101ea120401580e12e9604dc058808f08460024c9180a9097603642d6820b0e9e0c5c00fd663078a360400f80bc81c3001c37686eb01520c2206cc4b300a5021e000804700a603d404340bd88be403a043c48104c100d604380bd00690346000800b01ee291201ac00100a6)))) (q (q (ReplayFast.packedGroup 6 0xd402986bd0093023c0408003006a1ccccbb812d009212dc087403f84a6218201cc101001500d60298483095d007e05c808f004a017cb064019828a033a004c14502a5001e8d48001807200242e480d9000e00d489780190042007c01d808f035a21a400090d88033001c00c401f8072001c06c8035225e04dc90b95dd1076115400f88e923b23674079921f035a06f201ac035027d001e06d800900f6008423f968f003601e409b803b027e3094979929f005a023c0978149007e009c56380070962082c303403f807604fcb478c2508fe006c0ad833500f204bc0a4803f25e6023c056929f005a01340a08059022a081c56384c10c0e196c052407b8076023c0978079004a01ecb0640d9818600e406d9210806b011cc32803a80130364061803501b204dc01c8009007604fc04781ad01c65a3c01685d308fe006c3e1805709a203e422990ba81f3131c4348d9b0f6244aa071d2172422436489785852bd9036600480350f86134401c813702060364908847f00ae058412987c30bfa174c021817f19c5036606c80db21b103660818137098e03642c08585242e11fc25886b9005a010c0f640d9898e040c09b80d9011e04fc0d695ed225e44ac27883992c2a005c01040d9808e03640b0986481b3117c01d4035801200e401a85d301b2039c90890d904aa508c0d088de81b300d42fe847f184a006c22991da806b00e4016968f1b3a487a004c00101b60022000c00102d2008401c8137242e484401a912e80731934077803901b2038c2ea813f007601bc4218aeb008e00e4a2c801f1b3a4992071c03901b2038c2ea803902be04dc095912a81c700e40b680d98c9a040c01d808f027e036402a81ad10d2002407140ef8032008201cc143001200e403c829512f65512004c027022a002201cc079052a19340bd987f0e9d00560108015026e4ef48b64015802a019c01c847f09621ae401684590369005609b85a100de00548ba884315d662ac8b980dbad1e048a00ac59b00290136045804d08fa12c419480db0076056a06dc31d064e022c02695c50b4e033c37087490b3611f4092832b05f20bfccb58e651d9a0ff40bc853b0a6a036c5f48e40809b3f7404580f9177201340a69605095e12cc23f858100423adc76480ef00da193cc8a40f9aef2048401d802701f1048622a81131d2501367ee808b05f20484026984901ae0014ab7808e809b3f7418e832b05f25de458e8181009a02bc7204181807603e4090813f004a0932090c31d06560bfc17c8fdd01b604840c08e412ef202be5c580af1609060618e832b05fe0be47ee80db2ef22c7206dc0d701b665ac013417fa4261ec4906417d804205ee00c810c8287044cb4c40198286040cbde8018828700ec03c8025025e01760a4805c80f705241038058803305ec00c8481004a032c03d4019890205bc0bd803b004a023cb068c47033e061c032847b02a200640a1417b8226619208cc03b023201f20aac35f32d503fe1a7805a81e30c8c07880eb02aa0162058c03b011e02c4070d8ff00c102261ab996a807f0c8418f80e080430084800803f1ff602247058e0f01fe02ec2018fa081ff0224129802120021754935869b126211544528fe3290a03fa03cc03b01710086010847f00f212ba0b0d68f005901e601080890d7201e4016403f807e4ebc010412388be00b201fc0210b363ff42d385a902c2048c80187b10b0205ec01f808d161905ee24c87b101121a9401d808f017206b414a9417126a24dc4c389110ace1364060929d00420224b4795172001048e7058e0f02263f8c22a80bb8076009c04780b900ba2da4004404d809a048a015c04d0055016e02680ba80870134021400980b6002202ec05d0011016602c800880c3018400441118222002208cc1190011045608a8008804b00940044027804e002201dc03b001105e63e181a68217042c0d5415788fa055a04fc0a1013d01fe03f8056810b1cb4042400388fa000a0bbc7f113e900361c1800c82e70aec029405b8076016a02ec03b00b9016601d805882df0bac0294169adaa014a0b3c4491d2905961f2815386aa033a081c0c50262054c062401f88be007a03fc10300fd01960398064818b11540624139964a0cfc58b409f8022027c0a8412d89fa12f2038c06f252e04b2005c07521a9001e003807080030004005813882c3628400041058016041400040f781ee000202fc00b0002001c02f408180160204000407f80fe00020adc00b0e760002052c0a500010566ba58000821f043c0004103800e040a085c10b0001055e00381b682ab001c005847682a7002cc21800082a3204c000414f8016183a0a5c007048d015600580548293002c9ce414780160eb20a2cbcf0001050e00384de8283001c124413fabd2000209ec00708e504d600591a28267002c13a40ed81da0002098d6df000104bec938000823f002c748411d83b2000208dd6c90001045eb4e80008227002cc228000821b00040058956821313dc0004107a5c2000207fd5bd000103f600596e881f3001c23040f5800e1112079c965000103a69ea8000812b025400040e78016468205fc007017d0396005909881c7002c85540e180160aca06cc00b220503460058430819f002c21940cd80160a22065c00b051503260058292818b002c8c540bd801609b205dc00b04d5) (q (ReplayFast.packedGroup 6 0x5c0f4803b001e007c005800d006711fc01b400d8076005c0f480330006005c0f4800d034624e40188b12801b0004001804109a200ec047801703d204a40188b6715fa2dc409981f513260fd45898947129206ac09d88b725ea2d8c00683ff16e60ef45b040418076023c03c800b009a005c0f4804100061874268801703d20fcc0188b6116ce04cc1fa8afd010207d40598807162642d48594041b1fe021201ac03b025e056c0a4808b00b1003e001803b0016005c0f483f300ca168402081a31272003c019d8ff02b5002e0008017026a0fd401a8001002e00cc90c806b008e00ec0478041035a002c001800103d20242023c017006600fc0058001026a00f6ac5883f10ae20e40b584c7007900fe0018001242500ce0018001002e00ccbb0922b0002617c09a4033802e5d840008003026a005c871927310862224b4792712451005e03d801706fa00cc01ac015004100ce0358096802f00cc0278017006a000c33e916c806b00a42d0916e802f005c014c00122e9005e00b84b300061a4c35e86c30052117c8bc4029a29645cc9bd80ee802f000c1f9914b002e05f400c817500d600ec097808f00f203240ad8149048a519c01d802700be04f43a980bf06e6309a00cc0030185005e8a5805300060004026847f2d1e12bc35e8e6d22fa460c05d877b214d005600b817a80232ff40288cd4800b000c2d940018006014c0008004801312bc0294005800601c402987c300120014052848100fe004498f80f50f4e1c3c1c640118006014c00a80650f86120403f8011005201cc08e809505c60554b0282e302061f0c431801907fa026200cc0f7014d004602980a50f86004200ac00300a6120405287c30b66015c008c011007d0016038800501990046001931f2b4e1ea2002c003001201c40298019006a045c04d8047000a0054010895502060ff4451400580a6040c00283fd0029001634987dd023a014c0268baf0f8e1f7c5d88ba70ae2023c0498011000a052c1af835d0131011e00c87c3077e0eec0239385141e03ec190815a808f1f0c0298047071a19b4018409b804e025601d812f00ba01e201ac019006a000c3e185b30a3600fc38793852996283c1df83a90646035c07d815132b2133a011c023010709140ad403580a61f0c04a401980a600643e18083006a0252041c01900a61f0c041809580ae11fc0184083800603a449c800309a22c6c58e813307fa393a00cc00309a21f0c00c83bf0776020c2d9854f01d2002c49c965716362ca4b8f87d11649020e00187c3010604cc72783fd0a362c6c5d3938503ee2c0a041c00309a22ef45d287d71765006600187c3003216cc01fc03f17622ebc3e48ba6807f00fc5f287e3179900fe3e587d717950066001803501d224e45948b1b0f962c9a004c07100a61f0c07e814501a200640048147076a0d641ab8095013600fc04140a5850e05ea041c00309a21f0c2d9881b01061cdcac28e4f015e428204dc0030f86014c038809500320d6406883b501fa03a46da809b00ca24e204dc7c300e2014c00480d1076a00641ac8357012a00fe02f803f0205025603f8481008f011c01840898006012c05d893880e302545ba808916ca1f543e587d70fa22dbc5b98b6b16e24cd4b8f8070811301ec3e180190012022204ac7c300fe01ec3e1809b012a2d9204dc00300a6026c5b784a916d611fc3f487e30149026e001805308fe026c5b287e70fc202965b8817716e5026e03d87c3012b059400c808986ae01c657e8b4700a20182023c47f00fd00d600181370215000e0528053009a02240a680b901c20354058819f033a062c010806d107e215c01a8ecf21b644c49328e0d3122131490c8003018e53dc270878c806b02e405280cf011202c40cf8021006a094c0384035819e02e41fe80a501120534058819f004201b4420887f107e215c0c5819d01c2014c056803501be02a486c912f08aa07f42c68e0d23b206b490b84c5008e025404d96dc816300d406780b101c202b406880b9029e0bc206ac1230149033e08180a4817302e405880208173033c0528089029a014c035806d002a02e441d40cf80a602b40528089031200840c2818b020600d422f9173213e00b48a58fd502ba45d2063c5ef026102a686c91730152487a05cc0ad21ee543c8b7408980a611f405680a5018e0234076996b06420c7c04493bd01aa0412044c0b9018e029405680ed32d60d6c1a8832101120f04052810316ca2d1c15f811f16bd02e606380a5015a023495a80b8818f033c57e80c7015a036c5b08b1301b203840688b650716452a070c1af00a5036e029847d033602b4029847d006a2c4c06c80d102ae532c5b2805716e22dd43e89174818f031c052810304a62d1c02280fe818f029457e810316260df45b08253168e011402d804306ba17f40638b7081b302940818053015a07d40fb8b6516d6169c0048ba8819f02c405cc035006102c601a817a814b0294056c03523520432052c053007604bc03c804d02b6052419a8061017663fa045c2450ea663fa040cb6b15fa07ec5b2404981d665aa01ac03500a61ae4091804900f7001c029405f804e0162024c483006a012402986b90035012601d80350116120c02f87a100a61af403c812f02b601240a483350602555c26680e080bf017c01d815b02e60114058405f8076) (ReplayFast.packedGroup 5 0xa2002c0110c9a008c0bd813700ca016c00f82c90041000e011802b000601bc4219355008d000e0f480210072000c03980050099008e008864d004605f2015c69b0021007e01880210206007c011c01100e200b200fc037003e1154015401f80ae00c403d80210017004434d81310be2030400f806f0c06210c2e49355004600cc1288295005e041c024804f07c6002a02bc0112f7a015a039c01f001100c6008864d02f5005e12880308023005c05a81228017002c0084015802a0222038c00b03f1014e00a80ba8007037402940018002000c04840698006393a032cd9d00a5016e0009218805f00bc0294059859e014a02bc001026901460018132809f0054b9b404d895a014a023c00b27610116001895480871af4029404188fe014a01ec003034500e62408052806f000c04e40358002436a019c00b059900c600582c68047002c168401f8d86014a00ec0012005001e02980070051005e073805302fa001c01b81dd22e5005602680528017002c0294013803a021ca6394c0801b009c08881188017007c019800d0016004c01d808f004e01e400b81e902f6032c00a809f0045005600181e90a9e008405b81092801004e006801702060fd40898455235500360098123001a5a3c00a400d800217f400b801306fa007c00580ab03d2011402d8743060e0d6c01a833f160207ec0fa81ef001a04e40188b30806b004c022805b06b6002c183801706fa007c05581e9161207ec0fa81ef001a2c945a080318b42060c03b40158026007c3618103001605bc0188c1e8027007c00580130d860054b4787310c75004e01d800b004e01e401a80130072016404180be807300ec097814900f100d6183803500be011405e4035807601e4041813c8027000c009803b011e04bc005802700f205bc00f801703d20fcc0518035139e59bc018837a806b009c01a40138016009c36c830b007202840c180130232034a01cc00b0616007c3c986db0076023c013816f002e07a41f98159078600c4078966f02a100de00192108057000c8e9401f8002002c00b814f02de003c8018001026a005422f802d2d1e617c90f4015809a02ea007c0011d9d00365e48b8d00020cfc2fe80428017000c007800d0016005c0f483f309a2023400f854f0b4201d401c802102c600540348beb016e068a00ac003002e007c006807508aa002c2d080150d8601341f98133098e0fd48db91d3018e030409884e109c617c41ef401f801e008400a800f001a005c01b803d08aa00ac00f90ba807b00f40814037802a003c006800308aa474c015801f818e046a00ac02d08be0032007c017001a040c1fa8014801b))) (q (ReplayFast.packedGroup 3 0x440018009000e002c007806500b2012c00a8053002e014402a9474802f007c008800100460024001800b001e019402c801500da210c9aa89cf002e0182007c007005a049c2e9800b0006002403d804508a6059c029803d1641002e010800982f6001e000804100860022000c001000e000c00f800b001e009402e400f816a010400d80012539001e0bd801c8003001c0148011001e01ac03d803f006a0004a8580b700b5003e001800f00a500a60d6801080470a54005401f800a04ba008c005011d002e0018078800b00ec001c0110c9a05ec0108003018a07ac0084003820600443268003004605ec00280210016) (q (ReplayFast.packedGroup 1 0x5ac03480e50aa24292001c003003100060008063000a000c03d801f0012009c3a980a1001a01f402f95e10025003e00580233161002603380018002) (ReplayFast.packedGroup 0 0x2c03d800f029a000c0b580051cce0002002c00b000e01ec007800302e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39113 : (runProg 6 (evenMask 217) (s39113,get4 s39113 0) p39113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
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
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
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
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h22 h34 h36 h38 h44 h55 h72 h82 h85 h98 h103 h108 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u18 (R u1 Z45 1) 18) 34)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s39113 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3299,(R (R Z7019 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R Z801 u8 8),Z4228,Z7807,(R Z801 u8 8)⟩,⟨Z1628,Z5041,Z1628,Z1628⟩,⟨Z2649,Z6058,Z2649,Z2649⟩⟩,⟨⟨Z300,Z3475,Z7164,Z300⟩,⟨Z1135,Z4506,Z1135,Z1135⟩,⟨(R u101 Z1935 101),Z5199,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u55 Z2813 55),Z6497,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨Z576,Z3742,Z7335,Z576⟩,⟨Z1307,(R (R Z4738 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u101 Z2310 101),(R Z5437 u22 22),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2950 57),Z6740,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z702,(R (R (R Z3992 u8 8) u22 22) u72 72),Z7482,Z702⟩,⟨Z1503,(R (R Z4821 u8 8) u72 72),Z1503,Z1503⟩,⟨Z2435,Z5721,Z2435,Z2435⟩,⟨Z3183,Z6874,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3315,Z7048,(R u65 Z33 65)⟩,⟨(R Z827 u72 72),Z4304,Z7833,(R Z827 u72 72)⟩,⟨Z1648,Z5085,Z1648,Z1648⟩,⟨Z2665,Z6138,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z437 65),Z3546,Z7196,(R u65 Z437 65)⟩,⟨(R u55 Z1158 55),Z4592,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u36 Z2016 36),(R Z5313 u22 22),(R u36 Z2016 36),(R u36 Z2016 36)⟩,⟨(R u55 Z2866 55),Z6590,(R u55 Z2866 55),(R u55 Z2866 55)⟩⟩,⟨⟨(R Z614 u108 108),Z3784,Z7372,(R Z614 u108 108)⟩,⟨(R u91 Z1380 91),(R (R Z4762 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2345,(R Z5475 u22 22),Z2345,Z2345⟩,⟨(R u121 Z2982 121),Z6767,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z718,(R (R Z4028 u8 8) u72 72),(R (R Z7670 u44 44) u108 108),Z718⟩,⟨Z1530,(R (R Z4847 u8 8) u72 72),Z1530,Z1530⟩,⟨Z2469,Z5816,Z2469,Z2469⟩,⟨Z3204,(R (R Z6910 u44 44) u108 108),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3376,Z7077,(R u65 Z118 65)⟩,⟨(R u91 Z970 91),(R Z4358 u22 22),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1765,Z5116,Z1765,Z1765⟩,⟨(R Z2697 u100 100),(R (R Z6206 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z488,Z3598,Z7261,Z488⟩,⟨Z1208,Z4652,Z1208,Z1208⟩,⟨(R u121 Z2109 121),Z5345,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2901,(R (R Z6636 u44 44) u108 108),Z2901,Z2901⟩⟩,⟨⟨Z660,Z3835,Z7394,Z660⟩,⟨(R u27 Z1399 27),(R (R Z4781 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2375,(R Z5500 u22 22),Z2375,Z2375⟩,⟨Z3089,Z6792,Z3089,Z3089⟩⟩,⟨⟨Z751,Z4080,Z7718,Z751⟩,⟨Z1547,(R (R Z4882 u8 8) u72 72),Z1547,Z1547⟩,⟨(R u121 Z2523 121),Z5869,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3263 u119 119),Z6937,(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u100 100),Z3433,(R (R Z7145 u44 44) u108 108),(R (R Z192 u72 72) u100 100)⟩,⟨Z1025,Z4436,Z1025,Z1025⟩,⟨(R u36 Z1837 36),Z5171,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2784,Z6292,Z2784,Z2784⟩⟩,⟨⟨(R u27 Z515 27),Z3641,Z7280,(R u27 Z515 27)⟩,⟨Z1242,Z4710,Z1242,Z1242⟩,⟨Z2207,Z5405,Z2207,Z2207⟩,⟨(R u121 Z2934 121),Z6688,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z681,Z3879,Z7460,Z681⟩,⟨Z1446,(R (R (R Z4800 u8 8) u22 22) u72 72),Z1446,Z1446⟩,⟨Z2401,Z5580,Z2401,Z2401⟩,⟨(R u121 Z3142 121),Z6853,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z773,Z4154,Z7784,Z773⟩,⟨(R u91 Z1584 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z6001 u44 44) u108 108),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3279,Z7001,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3303,Z7024,(R u65 Z21 65)⟩,⟨Z806,Z4244,Z7814,Z806⟩,⟨Z1632,Z5066,Z1632,Z1632⟩,⟨(R u36 Z2653 36),(R (R Z6073 u44 44) u108 108),(R u36 Z2653 36),(R u36 Z2653 36)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3495,Z7173,(R (R Z324 u5 5) u8 8)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4526,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R Z1957 u98 98),(R Z5215 u22 22),(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨(R u55 Z2824 55),Z6510,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨(R Z589 u44 44),Z3747,Z7344,(R Z589 u44 44)⟩,⟨Z1346,(R (R Z4748 u8 8) u72 72),Z1346,Z1346⟩,⟨(R u101 Z2317 101),(R Z5445 u22 22),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2954 57),Z6744,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z706,(R (R Z4000 u8 8) u72 72),Z7652,Z706⟩,⟨Z1510,(R (R Z4827 u8 8) u72 72),Z1510,Z1510⟩,⟨Z2443,Z5735,Z2443,Z2443⟩,⟨Z3192,Z6880,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3321,Z7056,(R u65 Z66 65)⟩,⟨(R (R Z878 u82 82) u85 85),(R Z4316 u22 22),Z7839,(R (R Z878 u82 82) u85 85)⟩,⟨Z1652,(R Z5090 u22 22),Z1652,Z1652⟩,⟨Z2675,(R (R Z6143 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨Z455,Z3564,Z7230,Z455⟩,⟨(R u55 (R u21 Z1163 21) 55),Z4604,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨Z2051,(R Z5318 u22 22),Z2051,Z2051⟩,⟨Z2870,(R (R Z6603 u44 44) u108 108),Z2870,Z2870⟩⟩,⟨⟨Z618,Z3811,(R (R Z7377 u44 44) u108 108),Z618⟩,⟨(R u91 Z1384 91),(R (R Z4767 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2353 u38 38),(R Z5479 u22 22),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z6772 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z722,(R (R Z4036 u8 8) u72 72),Z7697,Z722⟩,⟨Z1535,(R (R Z4853 u8 8) u72 72),Z1535,Z1535⟩,⟨Z2476,Z5847,Z2476,Z2476⟩,⟨Z3208,Z6917,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3384,Z7110,(R u65 Z129 65)⟩,⟨(R u91 Z979 91),(R Z4366 u22 22),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1812 u100 100) u103 103),Z5132,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u101 Z2734 101),Z6252,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z498,Z3604,Z7266,Z498⟩,⟨(R Z1223 u22 22),Z4664,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R Z2140 u44 44),Z5352,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2905,(R (R Z6642 u44 44) u108 108),Z2905,Z2905⟩⟩,⟨⟨Z669,Z3859,Z7435,Z669⟩,⟨(R u27 Z1403 27),(R (R Z4785 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2379,(R Z5507 u22 22),Z2379,Z2379⟩,⟨(R Z3101 u108 108),Z6824,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z755,Z4108,Z7770,Z755⟩,⟨Z1551,(R (R Z4886 u8 8) u72 72),Z1551,Z1551⟩,⟨Z2541,Z5954,Z2541,Z2541⟩,⟨Z3267,Z6941,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3441,Z7149,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1035,Z4452,Z1035,Z1035⟩,⟨(R u101 Z1890 101),Z5176,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2792,Z6340,Z2792,Z2792⟩⟩,⟨⟨(R u91 Z541 91),Z3665,Z7286,(R u91 Z541 91)⟩,⟨(R Z1250 u72 72),Z4720,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2220 u108 108),Z5410,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2938 121),Z6713,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z685,Z3883,Z7465,Z685⟩,⟨(R u21 Z1467 21),(R (R (R Z4805 u8 8) u22 22) u72 72),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2411,Z5599,Z2411,Z2411⟩,⟨(R u121 Z3150 121),Z6858,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z777,Z4164,Z7790,Z777⟩,⟨(R u91 Z1591 91),Z4910,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,Z6012,Z2594,Z2594⟩,⟨Z3283,Z7005,Z3283,Z3283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3307,Z7035,(R u65 Z25 65)⟩,⟨Z813,Z4252,(R (R Z7820 u44 44) u108 108),Z813⟩,⟨Z1640,Z5072,Z1640,Z1640⟩,⟨(R u36 Z2657 36),Z6080,(R u36 Z2657 36),(R u36 Z2657 36)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3515,(R (R Z7181 u44 44) u108 108),(R (R Z349 u72 72) u103 103)⟩,⟨(R (R Z1146 u82 82) u85 85),Z4538,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u37 Z1962 37),Z5264,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u55 Z2831 55),Z6572,(R u55 Z2831 55),(R u55 Z2831 55)⟩⟩,⟨⟨Z593,Z3754,Z7350,Z593⟩,⟨Z1356,(R (R Z4752 u8 8) u72 72),Z1356,Z1356⟩,⟨Z2329,(R Z5457 u22 22),Z2329,Z2329⟩,⟨(R u121 Z2974 121),Z6753,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z710,(R (R Z4008 u8 8) u72 72),Z7657,Z710⟩,⟨Z1519,(R (R Z4834 u8 8) u72 72),Z1519,Z1519⟩,⟨Z2450,Z5748,Z2450,Z2450⟩,⟨Z3196,Z6893,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3339,(R (R Z7061 u44 44) u108 108),(R u1 Z90 1)⟩,⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22),(R Z4334 u22 22),Z7850,(R (R u18 (R (R Z908 u2 2) u17 17) 18) u22 22)⟩,⟨Z1656,(R Z5096 u22 22),Z1656,Z1656⟩,⟨Z2682,Z6150,Z2682,Z2682⟩⟩,⟨⟨Z472,Z3575,Z7239,Z472⟩,⟨(R Z1195 u85 85),Z4616,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z2061 u72 72) u103 103),(R Z5324 u22 22),(R (R Z2061 u72 72) u103 103),(R (R Z2061 u72 72) u103 103)⟩,⟨Z2874,Z6618,Z2874,Z2874⟩⟩,⟨⟨(R Z639 u5 5),Z3817,(R (R Z7382 u44 44) u108 108),(R Z639 u5 5)⟩,⟨(R u91 Z1389 91),(R (R Z4771 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2358,(R Z5490 u22 22),Z2358,Z2358⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6776,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z728,(R (R Z4044 u8 8) u72 72),Z7701,Z728⟩,⟨Z1539,(R (R Z4858 u8 8) u72 72),Z1539,Z1539⟩,⟨(R Z2483 u108 108),Z5851,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u55 Z3219 55),Z6924,(R u55 Z3219 55),(R u55 Z3219 55)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3390,Z7114,(R u36 Z161 36)⟩,⟨Z989,Z4396,Z989,Z989⟩,⟨(R u36 (R u34 Z1819 34) 36),Z5141,(R u36 (R u34 Z1819 34) 36),(R u36 (R u34 Z1819 34) 36)⟩,⟨(R (R Z2774 u38 38) u53 53),(R (R Z6265 u44 44) u108 108),(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩⟩,⟨⟨Z504,Z3616,Z7271,Z504⟩,⟨(R (R Z1227 u8 8) u22 22),Z4676,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2165 u98 98) u108 108),Z5362,(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R Z2909 u119 119),Z6654,(R Z2909 u119 119),(R Z2909 u119 119)⟩⟩,⟨⟨Z673,Z3863,Z7440,Z673⟩,⟨(R u91 Z1423 91),(R (R Z4792 u8 8) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2385,Z5538,Z2385,Z2385⟩,⟨(R u57 Z3106 57),Z6833,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z761,Z4124,Z7775,Z761⟩,⟨(R u27 Z1558 27),(R (R Z4890 u8 8) u72 72),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u18 Z2554 18),Z5969,(R u18 Z2554 18),(R u18 Z2554 18)⟩,⟨Z3271,Z6974,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3447,(R (R Z7154 u44 44) u108 108),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1039 u82 82),Z4478,(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R u101 Z1898 101),Z5183,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2798,Z6462,Z2798,Z2798⟩⟩,⟨⟨(R u91 Z550 91),Z3689,Z7296,(R u91 Z550 91)⟩,⟨Z1254,Z4728,Z1254,Z1254⟩,⟨(R u37 Z2278 37),Z5417,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2942 121),(R (R Z6724 u44 44) u108 108),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z689,(R (R Z3976 u8 8) u72 72),(R (R Z7470 u44 44) u108 108),Z689⟩,⟨Z1489,(R (R (R Z4810 u8 8) u22 22) u72 72),Z1489,Z1489⟩,⟨Z2418,Z5649,Z2418,Z2418⟩,⟨Z3172,(R (R Z6863 u44 44) u108 108),Z3172,Z3172⟩⟩,⟨⟨Z784,Z4180,(R (R Z7797 u44 44) u108 108),Z784⟩,⟨(R u91 Z1598 91),Z4928,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2630,Z6026,Z2630,Z2630⟩,⟨Z3291,Z7010,Z3291,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3311,Z7042,(R u65 Z29 65)⟩,⟨Z822,Z4280,(R (R Z7826 u44 44) u108 108),Z822⟩,⟨Z1644,Z5077,Z1644,Z1644⟩,⟨(R u36 Z2661 36),Z6086,(R u36 Z2661 36),(R u36 Z2661 36)⟩⟩,⟨⟨(R u1 Z411 1),Z3522,Z7190,(R u1 Z411 1)⟩,⟨(R u21 Z1151 21),Z4546,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u55 (R u37 Z1972 37) 55),Z5305,(R u55 (R u37 Z1972 37) 55),(R u55 (R u37 Z1972 37) 55)⟩,⟨(R u55 Z2862 55),Z6578,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z605,Z3760,Z7365,Z605⟩,⟨(R u27 Z1365 27),(R (R Z4756 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2336,(R Z5462 u22 22),Z2336,Z2336⟩,⟨(R u121 Z2978 121),Z6758,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z714,(R (R Z4020 u8 8) u72 72),Z7663,Z714⟩,⟨(R Z1526 u22 22),(R (R Z4842 u8 8) u72 72),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2461 u44 44),Z5801,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3200,Z6902,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3353,Z7071,(R u1 Z101 1)⟩,⟨(R u27 Z945 27),(R Z4344 u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5100 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2691,Z6170,Z2691,Z2691⟩⟩,⟨⟨(R Z481 u2 2),Z3591,Z7257,(R Z481 u2 2)⟩,⟨(R Z1199 u119 119),Z4636,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u121 Z2096 121),Z5338,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2897,(R (R Z6632 u44 44) u108 108),Z2897,Z2897⟩⟩,⟨⟨Z645,Z3823,Z7387,Z645⟩,⟨(R u91 Z1393 91),(R (R Z4776 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2369,(R Z5494 u22 22),Z2369,Z2369⟩,⟨Z3074,Z6785,Z3074,Z3074⟩⟩,⟨⟨Z738,Z4054,(R (R Z7713 u44 44) u108 108),Z738⟩,⟨Z1543,(R (R Z4872 u8 8) u72 72),Z1543,Z1543⟩,⟨(R Z2487 u108 108),Z5857,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨(R Z3258 u119 119),Z6928,(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3417,(R (R Z7138 u44 44) u108 108),(R Z188 u72 72)⟩,⟨Z1008,Z4412,Z1008,Z1008⟩,⟨(R u36 Z1828 36),Z5161,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6272,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z509,Z3633,(R (R Z7275 u44 44) u108 108),Z509⟩,⟨Z1234,Z4692,Z1234,Z1234⟩,⟨Z2170,Z5384,Z2170,Z2170⟩,⟨(R u121 Z2930 121),Z6670,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z677,Z3873,Z7455,Z677⟩,⟨(R u91 Z1427 91),(R (R Z4796 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,Z5572,Z2392,Z2392⟩,⟨(R u121 Z3132 121),(R (R Z6849 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z768,Z4136,(R (R Z7779 u44 44) u108 108),Z768⟩,⟨(R u27 Z1566 27),(R (R Z4896 u8 8) u72 72),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2568,Z5994,Z2568,Z2568⟩,⟨Z3275,Z6983,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R Z295 u72 72),Z3465,Z7159,(R Z295 u72 72)⟩,⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),Z4498,(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨(R u101 Z1903 101),Z5190,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2803,Z6472,Z2803,Z2803⟩⟩,⟨⟨(R u91 Z558 91),Z3708,Z7301,(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4734 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R Z5427 u22 22),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2946,Z6732,Z2946,Z2946⟩⟩,⟨⟨Z698,(R (R Z3984 u8 8) u72 72),Z7475,Z698⟩,⟨(R Z1498 u85 85),(R (R Z4815 u8 8) u72 72),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2430 u103 103),Z5675,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3178,(R (R Z6868 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨Z793,Z4204,(R (R Z7802 u44 44) u108 108),Z793⟩,⟨Z1622,Z4980,Z1622,Z1622⟩,⟨(R Z2645 u119 119),Z6040,(R Z2645 u119 119),(R Z2645 u119 119)⟩,⟨Z3295,Z7015,Z3295,Z3295⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z3300,(R (R Z7021 u44 44) u108 108),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R Z802 u8 8),Z4232,Z7808,(R Z802 u8 8)⟩,⟨Z1629,Z5053,Z1629,Z1629⟩,⟨(R u36 Z2650 36),Z6060,(R u36 Z2650 36),(R u36 Z2650 36)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3488,Z7166,(R (R Z321 u5 5) u8 8)⟩,⟨Z1136,Z4508,Z1136,Z1136⟩,⟨(R u101 Z1939 101),Z5206,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u55 Z2814 55),Z6498,(R u55 Z2814 55),(R u55 Z2814 55)⟩⟩,⟨⟨Z577,Z3743,(R (R Z7336 u44 44) u108 108),Z577⟩,⟨(R u18 Z1324 18),(R (R Z4740 u8 8) u72 72),(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R u101 Z2311 101),(R Z5439 u22 22),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2951 57),(R (R Z6741 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z703,(R (R Z3994 u8 8) u72 72),Z7485,Z703⟩,⟨Z1504,(R (R Z4822 u8 8) u72 72),Z1504,Z1504⟩,⟨Z2437,Z5723,Z2437,Z2437⟩,⟨Z3186,Z6875,Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3316,Z7049,(R u65 Z34 65)⟩,⟨(R Z828 u72 72),Z4308,Z7834,(R Z828 u72 72)⟩,⟨Z1649,Z5086,Z1649,Z1649⟩,⟨(R u36 Z2666 36),Z6139,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u65 Z441 65),Z3550,Z7198,(R u65 Z441 65)⟩,⟨(R u21 Z1160 21),Z4594,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u36 Z2017 36),(R Z5314 u22 22),(R u36 Z2017 36),(R u36 Z2017 36)⟩,⟨(R u55 Z2867 55),Z6598,(R u55 Z2867 55),(R u55 Z2867 55)⟩⟩,⟨⟨(R Z615 u108 108),Z3789,Z7373,(R Z615 u108 108)⟩,⟨(R u91 Z1381 91),(R (R Z4764 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,(R Z5476 u22 22),Z2348,Z2348⟩,⟨Z2998,Z6768,Z2998,Z2998⟩⟩,⟨⟨Z719,(R (R Z4030 u8 8) u72 72),(R (R Z7672 u44 44) u108 108),Z719⟩,⟨Z1531,(R (R Z4848 u8 8) u72 72),Z1531,Z1531⟩,⟨Z2470,Z5819,Z2470,Z2470⟩,⟨Z3205,Z6911,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3378,Z7078,(R u65 Z125 65)⟩,⟨(R u91 Z971 91),(R Z4360 u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u36 Z1773 36),Z5123,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2698 u100 100),Z6210,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z492,Z3599,Z7262,Z492⟩,⟨Z1210,Z4656,Z1210,Z1210⟩,⟨Z2112,Z5349,Z2112,Z2112⟩,⟨Z2902,(R (R Z6638 u44 44) u108 108),Z2902,Z2902⟩⟩,⟨⟨Z665,Z3841,(R (R Z7427 u44 44) u108 108),Z665⟩,⟨(R u27 Z1400 27),(R (R Z4782 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2376,(R Z5504 u22 22),Z2376,Z2376⟩,⟨Z3096,Z6821,Z3096,Z3096⟩⟩,⟨⟨Z752,Z4088,Z7719,Z752⟩,⟨Z1548,(R (R Z4883 u8 8) u72 72),Z1548,Z1548⟩,⟨(R u121 Z2525 121),Z5870,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3264,Z6938,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u100 100),Z3434,Z7146,(R (R Z193 u72 72) u100 100)⟩,⟨Z1032,Z4440,Z1032,Z1032⟩,⟨(R (R u36 Z1843 36) u44 44),Z5172,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨Z2786,Z6318,Z2786,Z2786⟩⟩,⟨⟨(R u27 Z518 27),Z3658,Z7282,(R u27 Z518 27)⟩,⟨Z1245,Z4712,Z1245,Z1245⟩,⟨Z2214,Z5407,Z2214,Z2214⟩,⟨(R u121 Z2935 121),Z6690,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z682,Z3880,(R (R Z7461 u44 44) u108 108),Z682⟩,⟨Z1447,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1447,Z1447⟩,⟨Z2404,Z5582,Z2404,Z2404⟩,⟨(R u121 Z3143 121),Z6855,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z774,Z4156,Z7786,Z774⟩,⟨(R u91 Z1585 91),(R (R Z4902 u8 8) u72 72),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R Z6002 u44 44) u108 108),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3280,(R (R Z7002 u44 44) u108 108),Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3304,Z7027,(R u65 Z22 65)⟩,⟨Z807,Z4246,Z7816,Z807⟩,⟨Z1634,Z5067,Z1634,Z1634⟩,⟨Z2654,(R (R Z6074 u44 44) u108 108),Z2654,Z2654⟩⟩,⟨⟨(R Z326 u5 5),Z3496,Z7177,(R Z326 u5 5)⟩,⟨(R (R Z1143 u82 82) u85 85),Z4528,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u37 Z1959 37),(R Z5221 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u55 (R Z2827 u53 53) 55),Z6512,(R u55 (R Z2827 u53 53) 55),(R u55 (R Z2827 u53 53) 55)⟩⟩,⟨⟨(R Z590 u44 44),Z3749,(R (R Z7346 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1352,(R (R Z4749 u8 8) u72 72),Z1352,Z1352⟩,⟨(R u101 Z2320 101),(R Z5450 u22 22),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2955 57),Z6745,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z707,(R (R Z4002 u8 8) u72 72),(R (R Z7653 u44 44) u108 108),Z707⟩,⟨Z1512,(R (R Z4829 u8 8) u72 72),Z1512,Z1512⟩,⟨Z2444,Z5736,Z2444,Z2444⟩,⟨Z3193,Z6886,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3322,Z7057,(R (R Z87 u82 82) u98 98)⟩,⟨(R u18 Z898 18),(R Z4320 u22 22),Z7841,(R u18 Z898 18)⟩,⟨Z1653,(R Z5091 u22 22),Z1653,Z1653⟩,⟨Z2677,(R (R Z6144 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨Z459,Z3566,(R (R Z7231 u44 44) u108 108),Z459⟩,⟨(R u55 (R u21 Z1164 21) 55),Z4608,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R (R Z2058 u100 100) u103 103),(R Z5320 u22 22),(R (R Z2058 u100 100) u103 103),(R (R Z2058 u100 100) u103 103)⟩,⟨Z2871,(R (R Z6604 u44 44) u108 108),Z2871,Z2871⟩⟩,⟨⟨Z621,Z3813,(R (R Z7378 u44 44) u108 108),Z621⟩,⟨(R u91 Z1385 91),(R (R Z4768 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2354 u38 38),(R Z5480 u22 22),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6773,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z723,(R (R Z4038 u8 8) u72 72),(R (R Z7698 u44 44) u108 108),Z723⟩,⟨Z1536,(R (R Z4855 u8 8) u72 72),Z1536,Z1536⟩,⟨Z2477,Z5848,Z2477,Z2477⟩,⟨Z3209,Z6920,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3385,(R (R Z7111 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u91 Z980 91),(R Z4368 u22 22),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1813 u100 100) u103 103),Z5135,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R (R Z2748 u85 85) u119 119),Z6257,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨Z499,Z3613,Z7267,Z499⟩,⟨(R (R Z1224 u8 8) u22 22),Z4666,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨Z2150,Z5354,Z2150,Z2150⟩,⟨(R Z2906 u119 119),(R (R Z6644 u44 44) u108 108),(R Z2906 u119 119),(R Z2906 u119 119)⟩⟩,⟨⟨Z670,Z3860,(R (R Z7437 u44 44) u108 108),Z670⟩,⟨(R u27 Z1404 27),(R (R Z4787 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2380,(R Z5508 u22 22),Z2380,Z2380⟩,⟨(R Z3102 u108 108),Z6825,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z758,Z4112,Z7771,Z758⟩,⟨Z1552,(R (R Z4887 u8 8) u72 72),Z1552,Z1552⟩,⟨(R u18 Z2548 18),Z5958,(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3268,Z6942,Z3268,Z3268⟩⟩⟩,⟨⟨⟨Z247,Z3443,Z7151,Z247⟩,⟨(R Z1036 u82 82),Z4456,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 Z1891 101),Z5177,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2793,Z6346,Z2793,Z2793⟩⟩,⟨⟨(R u91 Z544 91),Z3666,Z7287,(R u91 Z544 91)⟩,⟨(R Z1251 u72 72),Z4722,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2221 u108 108),Z5412,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z2939 121),Z6720,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z686,Z3887,Z7467,Z686⟩,⟨Z1470,(R (R (R Z4806 u8 8) u22 22) u72 72),Z1470,Z1470⟩,⟨Z2412,Z5604,Z2412,Z2412⟩,⟨Z3155,Z6859,Z3155,Z3155⟩⟩,⟨⟨Z780,Z4168,Z7791,Z780⟩,⟨(R u91 Z1592 91),Z4912,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u55 Z2600 55),Z6014,(R u55 Z2600 55),(R u55 Z2600 55)⟩,⟨Z3284,Z7006,Z3284,Z3284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3308,Z7037,(R u65 Z26 65)⟩,⟨Z815,(R Z4254 u22 22),(R (R Z7822 u44 44) u108 108),Z815⟩,⟨Z1641,(R Z5073 u22 22),Z1641,Z1641⟩,⟨Z2658,Z6081,Z2658,Z2658⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3517,Z7182,(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1147 u82 82),Z4540,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1969 37),Z5282,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2859,(R (R Z6574 u44 44) u108 108),Z2859,Z2859⟩⟩,⟨⟨Z596,Z3756,Z7362,Z596⟩,⟨(R Z1357 u82 82),(R (R (R Z4753 u8 8) u22 22) u72 72),(R Z1357 u82 82),(R Z1357 u82 82)⟩,⟨Z2332,(R Z5458 u22 22),Z2332,Z2332⟩,⟨(R u121 Z2975 121),Z6755,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z711,(R (R Z4014 u8 8) u72 72),(R (R Z7660 u44 44) u108 108),Z711⟩,⟨(R Z1521 u22 22),(R (R Z4836 u8 8) u72 72),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2451,Z5749,Z2451,Z2451⟩,⟨Z3197,(R (R Z6894 u44 44) u108 108),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3341,Z7063,(R u1 Z92 1)⟩,⟨(R (R u18 (R Z909 u2 2) 18) u22 22),(R Z4336 u22 22),(R (R u18 (R Z909 u2 2) 18) u22 22),(R (R u18 (R Z909 u2 2) 18) u22 22)⟩,⟨Z1657,(R Z5097 u22 22),Z1657,Z1657⟩,⟨Z2684,Z6154,Z2684,Z2684⟩⟩,⟨⟨Z475,Z3577,(R (R Z7241 u44 44) u108 108),Z475⟩,⟨(R (R Z1196 u85 85) u119 119),Z4620,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R (R Z2062 u72 72) u100 100) u103 103),(R Z5326 u22 22),(R (R (R Z2062 u72 72) u100 100) u103 103),(R (R (R Z2062 u72 72) u100 100) u103 103)⟩,⟨Z2875,Z6626,Z2875,Z2875⟩⟩,⟨⟨(R Z640 u5 5),Z3818,Z7383,(R Z640 u5 5)⟩,⟨(R u91 Z1390 91),(R (R Z4772 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2365,(R Z5491 u22 22),Z2365,Z2365⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6778,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z731,(R (R Z4046 u8 8) u72 72),Z7702,Z731⟩,⟨Z1540,(R (R Z4869 u8 8) u72 72),Z1540,Z1540⟩,⟨(R Z2484 u108 108),Z5852,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3234,(R (R Z6925 u44 44) u108 108),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3412,Z7119,(R (R Z162 u2 2) u8 8)⟩,⟨(R u18 Z1001 18),Z4400,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u36 (R u34 Z1821 34) 36),Z5144,(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R Z6266 u44 44) u108 108),(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R (R Z2776 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z506,Z3619,(R (R Z7272 u44 44) u108 108),Z506⟩,⟨Z1228,Z4680,Z1228,Z1228⟩,⟨(R (R Z2167 u98 98) u108 108),Z5366,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R Z2910 u119 119),Z6656,(R Z2910 u119 119),(R Z2910 u119 119)⟩⟩,⟨⟨Z674,Z3864,Z7441,Z674⟩,⟨(R u91 Z1424 91),(R (R Z4793 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2386,Z5540,Z2386,Z2386⟩,⟨(R u57 Z3112 57),Z6834,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z764,(R Z4130 u22 22),(R (R Z7776 u44 44) u108 108),Z764⟩,⟨(R u27 Z1559 27),(R (R Z4892 u8 8) u72 72),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u34 (R u18 Z2557 18) 34),Z5970,(R u34 (R u18 Z2557 18) 34),(R u34 (R u18 Z2557 18) 34)⟩,⟨Z3272,(R (R Z6975 u44 44) u108 108),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38),Z3449,(R (R Z7155 u44 44) u108 108),(R (R (R (R Z272 u2 2) u5 5) u22 22) u38 38)⟩,⟨Z1040,Z4480,Z1040,Z1040⟩,⟨(R u101 Z1899 101),Z5184,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2800,(R (R Z6466 u44 44) u108 108),Z2800,Z2800⟩⟩,⟨⟨(R u91 Z554 91),Z3690,Z7298,(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4730,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2285 37),(R Z5418 u22 22),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2943 121),Z6725,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z690,(R (R Z3978 u8 8) u72 72),(R (R Z7471 u44 44) u108 108),Z690⟩,⟨(R Z1494 u85 85),(R (R (R Z4811 u8 8) u22 22) u72 72),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2421,Z5659,Z2421,Z2421⟩,⟨Z3173,(R (R Z6864 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨Z787,Z4182,(R (R Z7798 u44 44) u108 108),Z787⟩,⟨Z1606,(R Z4957 u22 22),Z1606,Z1606⟩,⟨(R Z2641 u119 119),Z6030,(R Z2641 u119 119),(R Z2641 u119 119)⟩,⟨Z3292,Z7011,Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3312,Z7044,(R u65 Z30 65)⟩,⟨(R Z824 u72 72),Z4288,(R (R Z7827 u44 44) u108 108),(R Z824 u72 72)⟩,⟨Z1645,Z5079,Z1645,Z1645⟩,⟨Z2662,Z6122,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z417 1),Z3524,Z7193,(R u1 Z417 1)⟩,⟨(R u55 (R u21 Z1152 21) 55),Z4548,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u37 Z1973 37),Z5308,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u55 Z2863 55),Z6579,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z608,Z3762,Z7367,Z608⟩,⟨(R u27 Z1377 27),(R (R Z4757 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2339,(R Z5463 u22 22),Z2339,Z2339⟩,⟨(R u121 Z2979 121),Z6759,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z715,(R (R Z4022 u8 8) u72 72),(R (R Z7667 u44 44) u108 108),Z715⟩,⟨Z1527,(R (R Z4843 u8 8) u72 72),Z1527,Z1527⟩,⟨Z2463,Z5806,Z2463,Z2463⟩,⟨Z3201,Z6906,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3372,Z7073,(R u65 Z115 65)⟩,⟨(R u27 Z954 27),(R Z4348 u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5101 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2694 u100 100),Z6186,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z484 u2 2),Z3593,(R (R Z7258 u44 44) u108 108),(R Z484 u2 2)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4640,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u121 Z2100 121),Z5339,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2898,(R (R Z6633 u44 44) u108 108),Z2898,Z2898⟩⟩,⟨⟨Z647,Z3824,Z7388,Z647⟩,⟨(R u27 Z1395 27),(R (R Z4777 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2371,(R Z5495 u22 22),Z2371,Z2371⟩,⟨(R Z3075 u44 44),(R (R Z6786 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z739,(R Z4062 u22 22),(R (R Z7714 u44 44) u108 108),Z739⟩,⟨Z1544,(R (R Z4874 u8 8) u72 72),Z1544,Z1544⟩,⟨(R u57 Z2490 57),Z5859,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3259 u119 119),Z6929,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3418,Z7139,(R (R Z189 u72 72) u100 100)⟩,⟨Z1014,Z4416,Z1014,Z1014⟩,⟨(R u36 (R u34 Z1830 34) 36),Z5162,(R u36 (R u34 Z1830 34) 36),(R u36 (R u34 Z1830 34) 36)⟩,⟨Z2780,Z6276,Z2780,Z2780⟩⟩,⟨⟨Z510,Z3635,(R (R Z7277 u44 44) u108 108),Z510⟩,⟨Z1236,Z4696,Z1236,Z1236⟩,⟨(R Z2193 u44 44),Z5401,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2931 121),Z6672,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z678,Z3874,Z7456,Z678⟩,⟨(R u91 Z1428 91),(R (R Z4797 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2394,Z5574,Z2394,Z2394⟩,⟨(R u121 Z3136 121),Z6850,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z770,Z4140,(R (R Z7781 u44 44) u108 108),Z770⟩,⟨(R u27 Z1571 27),(R (R Z4898 u8 8) u72 72),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2578,Z5996,Z2578,Z2578⟩,⟨Z3276,(R (R Z6985 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R Z296 u72 72),Z3469,Z7160,(R Z296 u72 72)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z4500,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R (R u101 Z1904 101) u103 103),Z5191,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨Z2804,Z6474,Z2804,Z2804⟩⟩,⟨⟨Z560,Z3716,Z7303,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4735 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2296 37),(R Z5428 u22 22),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z2947 57),Z6736,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z699,(R (R Z3986 u8 8) u72 72),Z7476,Z699⟩,⟨(R Z1499 u85 85),(R (R Z4817 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R Z2432 u103 103),Z5677,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3179,Z6869,Z3179,Z3179⟩⟩,⟨⟨Z796,Z4206,Z7803,Z796⟩,⟨Z1623,Z5003,Z1623,Z1623⟩,⟨(R Z2646 u119 119),Z6041,(R Z2646 u119 119),(R Z2646 u119 119)⟩,⟨Z3296,(R (R Z7016 u44 44) u108 108),Z3296,Z3296⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3301,Z7022,(R u65 Z19 65)⟩,⟨(R Z803 u8 8),Z4240,Z7811,(R Z803 u8 8)⟩,⟨Z1630,Z5064,Z1630,Z1630⟩,⟨Z2651,Z6066,Z2651,Z2651⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3489,Z7169,(R (R Z322 u5 5) u8 8)⟩,⟨Z1137,Z4512,Z1137,Z1137⟩,⟨(R u101 Z1940 101),(R Z5213 u22 22),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u55 Z2815 55),(R (R Z6506 u44 44) u108 108),(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨(R Z587 u44 44),Z3745,Z7337,(R Z587 u44 44)⟩,⟨Z1330,(R (R Z4742 u8 8) u72 72),Z1330,Z1330⟩,⟨(R u101 Z2313 101),(R Z5441 u22 22),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2952 57),Z6742,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z704,(R (R Z3996 u8 8) u72 72),Z7487,Z704⟩,⟨Z1506,(R (R Z4824 u8 8) u72 72),Z1506,Z1506⟩,⟨Z2438,Z5724,Z2438,Z2438⟩,⟨Z3187,Z6877,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3317,Z7050,(R u65 Z62 65)⟩,⟨(R Z829 u72 72),Z4312,Z7836,(R Z829 u72 72)⟩,⟨Z1650,(R Z5088 u22 22),Z1650,Z1650⟩,⟨(R u36 Z2667 36),(R (R Z6141 u44 44) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u65 Z443 65),Z3551,Z7199,(R u65 Z443 65)⟩,⟨(R u55 (R u21 Z1161 21) 55),Z4596,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨(R u36 Z2028 36),(R Z5315 u22 22),(R u36 Z2028 36),(R u36 Z2028 36)⟩,⟨(R u55 Z2868 55),(R (R Z6601 u44 44) u108 108),(R u55 Z2868 55),(R u55 Z2868 55)⟩⟩,⟨⟨(R Z616 u108 108),Z3792,Z7374,(R Z616 u108 108)⟩,⟨(R u91 Z1382 91),(R (R Z4765 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2350 u38 38),(R Z5477 u22 22),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6770,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z720,(R (R Z4032 u8 8) u72 72),Z7673,Z720⟩,⟨Z1533,(R (R Z4850 u8 8) u72 72),Z1533,Z1533⟩,⟨Z2471,Z5842,Z2471,Z2471⟩,⟨Z3206,Z6912,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3380,Z7081,(R u65 Z126 65)⟩,⟨(R u91 Z973 91),(R Z4362 u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u36 Z1775 36),Z5126,(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R Z2699 u100 100),Z6246,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨Z496,Z3601,Z7264,Z496⟩,⟨Z1219,Z4660,Z1219,Z1219⟩,⟨Z2117,Z5350,Z2117,Z2117⟩,⟨Z2903,(R (R Z6639 u44 44) u108 108),Z2903,Z2903⟩⟩,⟨⟨Z666,Z3854,Z7428,Z666⟩,⟨(R u27 Z1401 27),(R (R Z4783 u8 8) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2377,(R Z5505 u22 22),Z2377,Z2377⟩,⟨(R Z3099 u108 108),(R (R Z6822 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z753,Z4096,Z7727,Z753⟩,⟨Z1549,(R (R Z4884 u8 8) u72 72),Z1549,Z1549⟩,⟨(R u121 Z2529 121),Z5871,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3265,(R (R Z6939 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3436,Z7147,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1033,Z4444,Z1033,Z1033⟩,⟨(R u37 Z1879 37),Z5174,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2788,(R (R Z6322 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u27 Z522 27),Z3661,Z7283,(R u27 Z522 27)⟩,⟨(R Z1248 u72 72),Z4714,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2217 u108 108),Z5408,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2936 121),Z6698,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z683,Z3881,Z7462,Z683⟩,⟨(R u21 Z1455 21),(R (R (R Z4802 u8 8) u22 22) u72 72),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2406,Z5583,Z2406,Z2406⟩,⟨(R u121 Z3144 121),(R (R Z6856 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z775,Z4160,Z7787,Z775⟩,⟨(R u91 Z1586 91),(R (R Z4903 u8 8) u72 72),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2592 u82 82) u98 98),Z6006,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3281,Z7003,Z3281,Z3281⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3305,Z7030,(R u65 Z23 65)⟩,⟨Z809,Z4248,(R (R Z7818 u44 44) u108 108),Z809⟩,⟨Z1635,Z5069,Z1635,Z1635⟩,⟨(R u36 Z2655 36),(R (R Z6075 u44 44) u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩⟩,⟨⟨Z343,Z3508,Z7179,Z343⟩,⟨(R (R Z1144 u82 82) u85 85),Z4532,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u37 Z1960 37),Z5233,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u55 (R Z2829 u53 53) 55),Z6520,(R u55 (R Z2829 u53 53) 55),(R u55 (R Z2829 u53 53) 55)⟩⟩,⟨⟨(R Z591 u44 44),Z3750,Z7347,(R Z591 u44 44)⟩,⟨(R Z1354 u82 82),(R (R Z4750 u8 8) u72 72),(R Z1354 u82 82),(R Z1354 u82 82)⟩,⟨(R u101 Z2322 101),(R Z5451 u22 22),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z2956 57),Z6747,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z708,(R (R Z4004 u8 8) u72 72),Z7654,Z708⟩,⟨Z1513,(R (R Z4831 u8 8) u72 72),Z1513,Z1513⟩,⟨Z2445,Z5737,Z2445,Z2445⟩,⟨Z3194,Z6889,Z3194,Z3194⟩⟩⟩,⟨⟨⟨Z88,Z3326,Z7059,Z88⟩,⟨(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22),(R Z4322 u22 22),Z7843,(R (R u18 (R (R Z904 u2 2) u17 17) 18) u22 22)⟩,⟨Z1654,(R Z5093 u22 22),Z1654,Z1654⟩,⟨Z2678,Z6146,Z2678,Z2678⟩⟩,⟨⟨Z462,Z3572,Z7232,Z462⟩,⟨Z1180,Z4612,Z1180,Z1180⟩,⟨(R (R (R Z2059 u72 72) u100 100) u103 103),(R Z5321 u22 22),(R (R (R Z2059 u72 72) u100 100) u103 103),(R (R (R Z2059 u72 72) u100 100) u103 103)⟩,⟨Z2872,Z6611,Z2872,Z2872⟩⟩,⟨⟨Z624,Z3814,(R (R Z7379 u44 44) u108 108),Z624⟩,⟨(R u91 Z1387 91),(R (R (R Z4769 u8 8) u22 22) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2355 u38 38),(R Z5481 u22 22),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6774,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z724,(R (R Z4040 u8 8) u72 72),Z7699,Z724⟩,⟨Z1537,(R (R Z4856 u8 8) u72 72),Z1537,Z1537⟩,⟨Z2481,Z5849,Z2481,Z2481⟩,⟨Z3210,Z6921,Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z141,Z3386,Z7112,Z141⟩,⟨(R u91 Z982 91),Z4372,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5137,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2753,Z6258,Z2753,Z2753⟩⟩,⟨⟨Z501,Z3614,Z7268,Z501⟩,⟨(R (R Z1225 u8 8) u22 22),Z4668,(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨Z2162,Z5360,Z2162,Z2162⟩,⟨(R Z2907 u119 119),(R (R Z6650 u44 44) u108 108),(R Z2907 u119 119),(R Z2907 u119 119)⟩⟩,⟨⟨Z671,Z3861,Z7438,Z671⟩,⟨(R u91 Z1421 91),(R (R Z4788 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2381,Z5536,Z2381,Z2381⟩,⟨(R Z3103 u108 108),Z6830,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z759,Z4120,Z7772,Z759⟩,⟨Z1553,(R (R Z4888 u8 8) u72 72),Z1553,Z1553⟩,⟨(R u34 (R u18 Z2551 18) 34),Z5962,(R u34 (R u18 Z2551 18) 34),(R u34 (R u18 Z2551 18) 34)⟩,⟨Z3269,Z6943,Z3269,Z3269⟩⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3445,(R (R Z7152 u44 44) u108 108),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R Z1037 u82 82),Z4460,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R u101 Z1892 101),Z5180,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2794,Z6348,Z2794,Z2794⟩⟩,⟨⟨(R u91 Z546 91),Z3668,Z7289,(R u91 Z546 91)⟩,⟨(R Z1252 u72 72),Z4724,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2222,Z5415,Z2222,Z2222⟩,⟨(R u121 Z2940 121),Z6722,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z687,Z3890,(R (R Z7468 u44 44) u108 108),Z687⟩,⟨Z1476,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1476,Z1476⟩,⟨Z2414,Z5634,Z2414,Z2414⟩,⟨Z3158,Z6860,Z3158,Z3158⟩⟩,⟨⟨Z781,Z4176,Z7793,Z781⟩,⟨(R u91 Z1596 91),Z4914,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2618,Z6016,Z2618,Z2618⟩,⟨Z3285,Z7008,Z3285,Z3285⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3309,Z7038,(R u65 Z27 65)⟩,⟨Z816,(R Z4256 u22 22),(R (R Z7823 u44 44) u108 108),Z816⟩,⟨Z1642,Z5075,Z1642,Z1642⟩,⟨(R u36 Z2659 36),Z6082,(R u36 Z2659 36),(R u36 Z2659 36)⟩⟩,⟨⟨(R Z352 u103 103),Z3519,Z7183,(R Z352 u103 103)⟩,⟨Z1148,Z4542,Z1148,Z1148⟩,⟨(R u55 (R u37 Z1970 37) 55),Z5294,(R u55 (R u37 Z1970 37) 55),(R u55 (R u37 Z1970 37) 55)⟩,⟨(R u55 Z2860 55),(R (R Z6576 u44 44) u108 108),(R u55 Z2860 55),(R u55 Z2860 55)⟩⟩,⟨⟨Z602,Z3757,(R (R Z7363 u44 44) u108 108),Z602⟩,⟨(R Z1358 u82 82),(R (R Z4754 u8 8) u72 72),(R Z1358 u82 82),(R Z1358 u82 82)⟩,⟨Z2333,(R Z5460 u22 22),Z2333,Z2333⟩,⟨(R u121 Z2976 121),Z6756,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z712,(R (R Z4016 u8 8) u72 72),Z7661,Z712⟩,⟨(R Z1524 u22 22),(R (R Z4838 u8 8) u72 72),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2455,Z5750,Z2455,Z2455⟩,⟨Z3198,Z6896,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3351,Z7067,(R u1 Z99 1)⟩,⟨Z936,(R Z4338 u22 22),Z936,Z936⟩,⟨Z1658,(R Z5098 u22 22),Z1658,Z1658⟩,⟨Z2686,Z6158,Z2686,Z2686⟩⟩,⟨⟨Z478,Z3578,Z7242,Z478⟩,⟨(R (R Z1197 u85 85) u119 119),Z4624,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u57 Z2067 57),Z5334,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2879,(R (R Z6629 u44 44) u108 108),Z2879,Z2879⟩⟩,⟨⟨(R Z642 u5 5),Z3820,Z7384,(R Z642 u5 5)⟩,⟨(R u91 Z1391 91),(R (R Z4773 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,(R Z5492 u22 22),Z2367,Z2367⟩,⟨Z3052,Z6782,Z3052,Z3052⟩⟩,⟨⟨Z733,(R (R Z4048 u8 8) u72 72),(R (R Z7705 u44 44) u108 108),Z733⟩,⟨Z1541,(R (R Z4870 u8 8) u72 72),Z1541,Z1541⟩,⟨Z2485,Z5853,Z2485,Z2485⟩,⟨Z3240,Z6926,Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z175,Z3413,(R (R Z7121 u44 44) u108 108),Z175⟩,⟨(R u18 Z1002 18),Z4404,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u36 (R u34 Z1822 34) 36),Z5158,(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u53 53),(R (R Z6268 u44 44) u108 108),(R (R (R Z2777 u22 22) u38 38) u53 53),(R (R (R Z2777 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z507,Z3620,(R (R Z7273 u44 44) u108 108),Z507⟩,⟨Z1231,Z4684,Z1231,Z1231⟩,⟨(R Z2168 u98 98),Z5369,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2917 57),Z6662,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z675,Z3866,Z7453,Z675⟩,⟨(R u91 Z1425 91),(R (R Z4794 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,Z5541,Z2388,Z2388⟩,⟨(R u57 Z3117 57),Z6835,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z765,(R Z4132 u22 22),(R (R Z7777 u44 44) u108 108),Z765⟩,⟨(R u27 Z1560 27),(R (R Z4893 u8 8) u72 72),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u34 (R u18 Z2560 18) 34),Z5982,(R u34 (R u18 Z2560 18) 34),(R u34 (R u18 Z2560 18) 34)⟩,⟨Z3273,Z6976,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z290,Z3456,(R (R Z7157 u44 44) u108 108),Z290⟩,⟨(R Z1041 u82 82),Z4488,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R u101 Z1901 101),Z5187,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2801,(R (R Z6468 u44 44) u108 108),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z555 91),Z3694,Z7299,(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4732,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2287 37),(R Z5425 u22 22),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z2944 121),Z6726,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z691,(R (R Z3980 u8 8) u72 72),(R (R Z7473 u44 44) u108 108),Z691⟩,⟨(R Z1495 u85 85),(R (R (R Z4812 u8 8) u22 22) u72 72),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2427,Z5662,Z2427,Z2427⟩,⟨Z3174,(R (R Z6865 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨Z789,Z4184,(R (R Z7799 u44 44) u108 108),Z789⟩,⟨Z1620,(R Z4962 u22 22),Z1620,Z1620⟩,⟨(R Z2642 u119 119),Z6034,(R Z2642 u119 119),(R Z2642 u119 119)⟩,⟨Z3293,Z7012,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3313,Z7045,(R u65 Z31 65)⟩,⟨(R Z825 u72 72),Z4292,(R (R Z7829 u44 44) u108 108),(R Z825 u72 72)⟩,⟨Z1646,Z5083,Z1646,Z1646⟩,⟨(R u36 Z2663 36),Z6134,(R u36 Z2663 36),(R u36 Z2663 36)⟩⟩,⟨⟨(R u1 Z424 1),Z3525,Z7194,(R u1 Z424 1)⟩,⟨Z1154,Z4550,Z1154,Z1154⟩,⟨(R u55 (R u37 Z1974 37) 55),Z5309,(R u55 (R u37 Z1974 37) 55),(R u55 (R u37 Z1974 37) 55)⟩,⟨(R u55 Z2864 55),Z6586,(R u55 Z2864 55),(R u55 Z2864 55)⟩⟩,⟨⟨Z612,Z3763,(R (R Z7370 u44 44) u108 108),Z612⟩,⟨(R u91 Z1378 91),(R (R Z4759 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2341,(R Z5473 u22 22),Z2341,Z2341⟩,⟨(R u121 Z2980 121),Z6760,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z716,(R (R Z4024 u8 8) u72 72),(R (R Z7668 u44 44) u108 108),Z716⟩,⟨Z1528,(R (R Z4845 u8 8) u72 72),Z1528,Z1528⟩,⟨Z2464,Z5812,Z2464,Z2464⟩,⟨Z3202,Z6908,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,Z7074,(R u65 Z116 65)⟩,⟨(R u91 Z964 91),(R Z4354 u22 22),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u36 (R u34 Z1726 34) 36),Z5106,(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨Z2695,Z6198,Z2695,Z2695⟩⟩,⟨⟨(R Z485 u2 2),Z3595,Z7259,(R Z485 u2 2)⟩,⟨Z1201,Z4644,Z1201,Z1201⟩,⟨(R u121 Z2102 121),Z5340,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2899,(R (R Z6634 u44 44) u108 108),Z2899,Z2899⟩⟩,⟨⟨Z648,Z3825,Z7389,Z648⟩,⟨(R u27 Z1397 27),(R (R Z4778 u8 8) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2373,(R Z5496 u22 22),Z2373,Z2373⟩,⟨(R Z3076 u44 44),Z6787,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z747,Z4068,(R (R Z7715 u44 44) u108 108),Z747⟩,⟨Z1545,(R (R Z4875 u8 8) u72 72),Z1545,Z1545⟩,⟨(R u121 Z2516 121),Z5863,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,Z6934,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3420,Z7141,(R (R Z190 u72 72) u100 100)⟩,⟨Z1021,Z4420,Z1021,Z1021⟩,⟨(R u36 (R u34 Z1831 34) 36),Z5163,(R u36 (R u34 Z1831 34) 36),(R u36 (R u34 Z1831 34) 36)⟩,⟨Z2781,Z6282,Z2781,Z2781⟩⟩,⟨⟨Z511,Z3637,Z7278,Z511⟩,⟨Z1238,Z4700,Z1238,Z1238⟩,⟨(R Z2194 u44 44),Z5403,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2932 121),Z6678,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z679,Z3875,Z7457,Z679⟩,⟨(R u91 Z1429 91),(R (R Z4798 u8 8) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2395,Z5576,Z2395,Z2395⟩,⟨(R u121 Z3137 121),Z6851,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z771,Z4142,Z7782,Z771⟩,⟨(R u27 Z1572 27),(R (R Z4899 u8 8) u72 72),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2588 u98 98),Z5998,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3277,Z6986,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R Z297 u72 72),Z3470,Z7162,(R Z297 u72 72)⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53),Z4502,(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u22 22) u53 53)⟩,⟨(R u101 Z1933 101),Z5192,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨Z2805,Z6478,Z2805,Z2805⟩⟩,⟨⟨Z565,Z3718,Z7304,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z4736 u8 8) u22 22) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2304 101),(R Z5431 u22 22),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2948 57),Z6737,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z700,(R (R Z3988 u8 8) u72 72),Z7478,Z700⟩,⟨Z1500,(R (R Z4818 u8 8) u72 72),Z1500,Z1500⟩,⟨(R Z2433 u103 103),Z5692,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3180,Z6870,Z3180,Z3180⟩⟩,⟨⟨(R Z798 u8 8),Z4210,Z7804,(R Z798 u8 8)⟩,⟨Z1626,Z5008,Z1626,Z1626⟩,⟨Z2647,Z6044,Z2647,Z2647⟩,⟨Z3297,(R (R Z7017 u44 44) u108 108),Z3297,Z3297⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3302,Z7023,(R u65 Z20 65)⟩,⟨Z804,Z4242,Z7812,Z804⟩,⟨Z1631,Z5065,Z1631,Z1631⟩,⟨Z2652,Z6070,Z2652,Z2652⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3491,Z7171,(R (R Z323 u5 5) u8 8)⟩,⟨Z1141,Z4520,Z1141,Z1141⟩,⟨(R u101 Z1941 101),(R Z5214 u22 22),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u55 Z2816 55),(R (R Z6508 u44 44) u108 108),(R u55 Z2816 55),(R u55 Z2816 55)⟩⟩,⟨⟨(R Z588 u44 44),Z3746,Z7338,(R Z588 u44 44)⟩,⟨Z1345,(R (R Z4745 u8 8) u72 72),Z1345,Z1345⟩,⟨(R u101 Z2316 101),(R Z5443 u22 22),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2953 57),Z6743,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z705,(R (R Z3998 u8 8) u72 72),(R (R Z7636 u44 44) u108 108),Z705⟩,⟨Z1507,(R (R Z4826 u8 8) u72 72),Z1507,Z1507⟩,⟨Z2439,Z5734,Z2439,Z2439⟩,⟨Z3188,Z6878,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3319,Z7052,(R u65 Z63 65)⟩,⟨(R u65 Z872 65),(R Z4314 u22 22),Z7837,(R u65 Z872 65)⟩,⟨Z1651,(R Z5089 u22 22),Z1651,Z1651⟩,⟨Z2674,(R (R Z6142 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z450 65),Z3563,Z7201,(R u65 Z450 65)⟩,⟨(R u21 Z1162 21),Z4600,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z5316 u22 22),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨(R u55 Z2869 55),(R (R Z6602 u44 44) u108 108),(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨(R Z617 u108 108),Z3810,Z7376,(R Z617 u108 108)⟩,⟨(R u91 Z1383 91),(R (R Z4766 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2351 u38 38),(R Z5478 u22 22),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6771,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z721,(R (R Z4034 u8 8) u72 72),Z7678,Z721⟩,⟨Z1534,(R (R Z4852 u8 8) u72 72),Z1534,Z1534⟩,⟨Z2475,Z5846,Z2475,Z2475⟩,⟨Z3207,Z6913,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3382,Z7109,(R u65 Z127 65)⟩,⟨(R u91 Z977 91),(R Z4364 u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1811,Z5131,Z1811,Z1811⟩,⟨(R u101 Z2732 101),Z6250,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z497,Z3603,(R (R Z7265 u44 44) u108 108),Z497⟩,⟨(R (R Z1222 u8 8) u22 22),Z4662,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u34 Z2135 34),Z5351,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨Z2904,(R (R Z6640 u44 44) u108 108),Z2904,Z2904⟩⟩,⟨⟨Z668,Z3858,Z7430,Z668⟩,⟨(R u27 Z1402 27),(R (R (R Z4784 u8 8) u22 22) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2378,(R Z5506 u22 22),Z2378,Z2378⟩,⟨Z3100,Z6823,Z3100,Z3100⟩⟩,⟨⟨Z754,Z4100,(R (R Z7769 u44 44) u108 108),Z754⟩,⟨Z1550,(R (R Z4885 u8 8) u72 72),Z1550,Z1550⟩,⟨(R u121 Z2532 121),(R (R Z5927 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3266,Z6940,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3439,Z7148,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1034,Z4448,Z1034,Z1034⟩,⟨(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),Z5175,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u53 53)⟩,⟨Z2790,(R (R Z6324 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨(R u27 Z531 27),Z3663,Z7284,(R u27 Z531 27)⟩,⟨Z1249,Z4716,Z1249,Z1249⟩,⟨(R Z2219 u108 108),Z5409,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2937 121),Z6706,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z684,Z3882,Z7463,Z684⟩,⟨(R u21 Z1461 21),(R (R (R Z4804 u8 8) u22 22) u72 72),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2407,Z5584,Z2407,Z2407⟩,⟨(R u121 Z3149 121),Z6857,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z776,Z4162,Z7788,Z776⟩,⟨(R u91 Z1590 91),Z4908,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2593 u82 82) u98 98),Z6008,(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3282,Z7004,Z3282,Z3282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3306,Z7033,(R u65 Z24 65)⟩,⟨Z810,Z4250,(R (R Z7819 u44 44) u108 108),Z810⟩,⟨Z1636,Z5071,Z1636,Z1636⟩,⟨Z2656,(R (R Z6076 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3512,Z7180,(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1145 u85 85),Z4536,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u55 (R u37 Z1961 37) 55),Z5261,(R u55 (R u37 Z1961 37) 55),(R u55 (R u37 Z1961 37) 55)⟩,⟨(R u55 (R Z2830 u53 53) 55),Z6570,(R u55 (R Z2830 u53 53) 55),(R u55 (R Z2830 u53 53) 55)⟩⟩,⟨⟨Z592,Z3752,Z7349,Z592⟩,⟨(R Z1355 u82 82),(R (R Z4751 u8 8) u72 72),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2325,(R Z5452 u22 22),Z2325,Z2325⟩,⟨(R u121 Z2973 121),Z6749,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z709,(R (R Z4006 u8 8) u72 72),Z7656,Z709⟩,⟨Z1516,(R (R Z4832 u8 8) u72 72),Z1516,Z1516⟩,⟨Z2449,Z5747,Z2449,Z2449⟩,⟨Z3195,Z6892,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3331,Z7060,(R u1 Z89 1)⟩,⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22),(R Z4326 u22 22),Z7845,(R (R u18 (R (R Z906 u2 2) u17 17) 18) u22 22)⟩,⟨Z1655,(R Z5095 u22 22),Z1655,Z1655⟩,⟨Z2680,Z6148,Z2680,Z2680⟩⟩,⟨⟨Z471,Z3574,Z7233,Z471⟩,⟨Z1182,Z4614,Z1182,Z1182⟩,⟨(R (R (R Z2060 u72 72) u100 100) u103 103),(R Z5322 u22 22),(R (R (R Z2060 u72 72) u100 100) u103 103),(R (R (R Z2060 u72 72) u100 100) u103 103)⟩,⟨Z2873,Z6614,Z2873,Z2873⟩⟩,⟨⟨Z628,Z3816,(R (R Z7380 u44 44) u108 108),Z628⟩,⟨(R u91 Z1388 91),(R (R Z4770 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2356,(R Z5487 u22 22),Z2356,Z2356⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6775,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z726,(R (R Z4042 u8 8) u72 72),Z7700,Z726⟩,⟨Z1538,(R (R Z4857 u8 8) u72 72),Z1538,Z1538⟩,⟨(R Z2482 u108 108),Z5850,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3211,Z6923,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z149,Z3388,Z7113,Z149⟩,⟨Z985,Z4380,Z985,Z985⟩,⟨(R Z1815 u100 100),Z5139,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2764,Z6262,Z2764,Z2764⟩⟩,⟨⟨Z502,Z3615,Z7269,Z502⟩,⟨(R Z1226 u8 8),Z4672,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R (R Z2164 u98 98) u108 108),Z5361,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R Z2908 u119 119),(R (R Z6652 u44 44) u108 108),(R Z2908 u119 119),(R Z2908 u119 119)⟩⟩,⟨⟨Z672,Z3862,Z7439,Z672⟩,⟨(R u91 Z1422 91),(R (R Z4790 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2382,Z5537,Z2382,Z2382⟩,⟨Z3105,(R (R Z6832 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨Z760,Z4122,Z7773,Z760⟩,⟨(R u27 Z1554 27),(R (R Z4889 u8 8) u72 72),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u34 Z2553 34),Z5966,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3270,Z6945,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38),Z3446,(R (R Z7153 u44 44) u108 108),(R (R (R (R (R Z270 u2 2) u5 5) u8 8) u22 22) u38 38)⟩,⟨(R Z1038 u82 82),Z4468,(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R u101 Z1893 101),Z5182,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2797,Z6458,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z548 91),Z3670,Z7295,(R u91 Z548 91)⟩,⟨(R Z1253 u72 72),Z4726,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2276,Z5416,Z2276,Z2276⟩,⟨(R u121 Z2941 121),Z6723,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z688,(R (R Z3974 u8 8) u72 72),(R (R Z7469 u44 44) u108 108),Z688⟩,⟨Z1483,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1483,Z1483⟩,⟨Z2415,Z5641,Z2415,Z2415⟩,⟨Z3170,Z6862,Z3170,Z3170⟩⟩,⟨⟨Z783,Z4178,Z7795,Z783⟩,⟨(R u91 Z1597 91),Z4920,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2623,Z6018,Z2623,Z2623⟩,⟨Z3288,(R (R Z7009 u44 44) u108 108),Z3288,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3310,Z7041,(R u65 Z28 65)⟩,⟨Z819,Z4272,(R (R Z7824 u44 44) u108 108),Z819⟩,⟨Z1643,Z5076,Z1643,Z1643⟩,⟨Z2660,Z6084,Z2660,Z2660⟩⟩,⟨⟨Z406,Z3521,Z7184,Z406⟩,⟨(R u21 Z1149 21),Z4544,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u37 Z1971 37),Z5297,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u55 Z2861 55),Z6577,(R u55 Z2861 55),(R u55 Z2861 55)⟩⟩,⟨⟨Z603,Z3758,Z7364,Z603⟩,⟨(R u27 Z1363 27),(R (R Z4755 u8 8) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2335,(R Z5461 u22 22),Z2335,Z2335⟩,⟨(R u121 Z2977 121),(R (R Z6757 u44 44) u108 108),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z713,(R (R Z4018 u8 8) u72 72),Z7662,Z713⟩,⟨(R Z1525 u22 22),(R (R Z4840 u8 8) u72 72),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2458 u44 44),Z5751,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3199,Z6901,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3352,Z7070,(R u1 Z100 1)⟩,⟨(R u27 Z941 27),(R Z4342 u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5099 u22 22),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2688,Z6166,Z2688,Z2688⟩⟩,⟨⟨(R Z480 u2 2),Z3589,Z7244,(R Z480 u2 2)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4628,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u121 Z2093 121),Z5335,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2896,(R (R Z6630 u44 44) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R Z643 u5 5),Z3822,Z7385,(R Z643 u5 5)⟩,⟨(R u91 Z1392 91),(R (R Z4775 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2368,(R Z5493 u22 22),Z2368,Z2368⟩,⟨(R Z3073 u44 44),Z6784,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z737,Z4052,(R (R Z7712 u44 44) u108 108),Z737⟩,⟨Z1542,(R (R Z4871 u8 8) u72 72),Z1542,Z1542⟩,⟨(R Z2486 u108 108),Z5854,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3247,Z6927,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z181,Z3415,Z7124,Z181⟩,⟨(R u18 Z1005 18),Z4408,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u36 Z1824 36),Z5159,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),Z6270,(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z508,Z3632,(R (R Z7274 u44 44) u108 108),Z508⟩,⟨Z1232,Z4688,Z1232,Z1232⟩,⟨(R (R Z2169 u98 98) u108 108),Z5371,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u57 Z2929 57),Z6664,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z676,Z3868,(R (R Z7454 u44 44) u108 108),Z676⟩,⟨(R u91 Z1426 91),(R (R Z4795 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,Z5555,Z2389,Z2389⟩,⟨(R u57 Z3118 57),Z6848,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z766,Z4134,(R (R Z7778 u44 44) u108 108),Z766⟩,⟨(R u27 Z1565 27),(R (R Z4894 u8 8) u72 72),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u34 (R u18 Z2561 18) 34),Z5986,(R u34 (R u18 Z2561 18) 34),(R u34 (R u18 Z2561 18) 34)⟩,⟨Z3274,Z6977,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R Z294 u72 72),Z3460,Z7158,(R Z294 u72 72)⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),Z4492,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u22 22)⟩,⟨(R u101 Z1902 101),Z5189,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2802,Z6470,Z2802,Z2802⟩⟩,⟨⟨(R u91 Z557 91),Z3696,(R (R Z7300 u44 44) u108 108),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4733 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),(R Z5426 u22 22),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z2945 121),Z6731,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z694,(R (R Z3982 u8 8) u72 72),Z7474,Z694⟩,⟨Z1496,(R (R Z4813 u8 8) u72 72),Z1496,Z1496⟩,⟨(R Z2429 u103 103),Z5674,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3175,(R (R Z6866 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z790,(R Z4194 u22 22),(R (R Z7800 u44 44) u108 108),Z790⟩,⟨Z1621,(R Z4965 u22 22),Z1621,Z1621⟩,⟨Z2644,Z6038,Z2644,Z2644⟩,⟨Z3294,Z7013,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3314,(R (R Z7046 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z826,Z4300,(R (R Z7831 u44 44) u108 108),Z826⟩,⟨Z1647,Z5084,Z1647,Z1647⟩,⟨(R u36 Z2664 36),Z6136,(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨(R u65 Z434 65),Z3545,(R (R Z7195 u44 44) u108 108),(R u65 Z434 65)⟩,⟨(R u55 Z1157 55),Z4552,(R u55 Z1157 55),(R u55 Z1157 55)⟩,⟨Z2011,Z5312,Z2011,Z2011⟩,⟨(R u55 Z2865 55),Z6588,(R u55 Z2865 55),(R u55 Z2865 55)⟩⟩,⟨⟨(R Z613 u108 108),Z3764,Z7371,(R Z613 u108 108)⟩,⟨(R u91 Z1379 91),(R (R Z4761 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2342,(R Z5474 u22 22),Z2342,Z2342⟩,⟨(R u121 Z2981 121),Z6761,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z717,(R (R Z4026 u8 8) u72 72),(R (R Z7669 u44 44) u108 108),Z717⟩,⟨Z1529,(R (R Z4846 u8 8) u72 72),Z1529,Z1529⟩,⟨Z2465,Z5813,Z2465,Z2465⟩,⟨Z3203,Z6909,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R (R Z7075 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u91 Z967 91),(R Z4356 u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),Z5108,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u38 38)⟩,⟨(R Z2696 u100 100),Z6202,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨Z486,Z3596,Z7260,Z486⟩,⟨Z1206,Z4648,Z1206,Z1206⟩,⟨(R u121 Z2106 121),Z5341,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2900,(R (R Z6635 u44 44) u108 108),Z2900,Z2900⟩⟩,⟨⟨Z654,Z3830,Z7392,Z654⟩,⟨(R u27 Z1398 27),(R (R Z4780 u8 8) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2374,(R Z5498 u22 22),Z2374,Z2374⟩,⟨(R Z3077 u44 44),Z6788,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z749,Z4072,(R (R Z7717 u44 44) u108 108),Z749⟩,⟨Z1546,(R (R Z4876 u8 8) u72 72),Z1546,Z1546⟩,⟨(R u121 Z2519 121),Z5866,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3262 u119 119),Z6935,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3432,Z7144,(R Z191 u100 100)⟩,⟨Z1022,Z4428,Z1022,Z1022⟩,⟨(R u36 (R u34 Z1834 34) 36),Z5165,(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨Z2783,Z6290,Z2783,Z2783⟩⟩,⟨⟨Z512,Z3639,Z7279,Z512⟩,⟨Z1240,Z4704,Z1240,Z1240⟩,⟨(R Z2195 u44 44),Z5404,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2933 121),Z6686,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z680,Z3876,Z7458,Z680⟩,⟨(R u91 Z1430 91),(R (R (R Z4799 u8 8) u22 22) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2398,Z5578,Z2398,Z2398⟩,⟨(R u121 Z3138 121),Z6852,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z772,Z4146,Z7783,Z772⟩,⟨(R u91 Z1580 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2589 u82 82),Z6000,(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3278,Z6988,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z298,Z3472,Z7163,Z298⟩,⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z4504,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨(R u101 Z1934 101),Z5195,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u55 Z2811 55),Z6482,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨Z566,Z3722,Z7332,Z566⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4737 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2307 101),(R Z5432 u22 22),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2949 57),Z6739,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z701,(R (R (R Z3990 u8 8) u22 22) u72 72),Z7480,Z701⟩,⟨Z1501,(R (R Z4820 u8 8) u72 72),Z1501,Z1501⟩,⟨(R Z2434 u103 103),Z5707,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3181,Z6873,Z3181,Z3181⟩⟩,⟨⟨(R Z799 u8 8),Z4220,Z7805,(R Z799 u8 8)⟩,⟨Z1627,Z5022,Z1627,Z1627⟩,⟨Z2648,Z6054,Z2648,Z2648⟩,⟨Z3298,(R (R Z7018 u44 44) u108 108),Z3298,Z3298⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39113 ok39113)
