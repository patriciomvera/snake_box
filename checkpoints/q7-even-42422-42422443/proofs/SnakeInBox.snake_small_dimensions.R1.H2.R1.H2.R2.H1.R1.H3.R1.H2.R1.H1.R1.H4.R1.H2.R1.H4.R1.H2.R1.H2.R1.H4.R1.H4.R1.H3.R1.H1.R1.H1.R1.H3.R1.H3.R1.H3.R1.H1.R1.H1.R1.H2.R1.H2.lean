import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s31810 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260781) (lf 57349) (lf 57349)) (node (lf 128654538801314) (lf 131956832206950) (lf 128654538801314) (lf 128654538801314)) (node (lf 128106595147913) (lf 9445624755439914237964) (lf 128106595147913) (lf 128106595147913)) (lf 1153054011731804336)) (node (node (lf 9961593097067773902854) (lf 774711504548495400) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318390276241) (lf 12013797408) (lf 97318390276241) (lf 97318390276241)) (node (lf 1108007568553951382) (lf 655386) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599003)) (node (node (lf 88520954929289) (lf 7822131141761518780444) (lf 88520954929289) (lf 88520954929289)) (node (lf 11584834534455804051482) (lf 130853897093200) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 15772475619) (lf 122058407919676) (lf 15772475619) (lf 15772475619)) (lf 141304358969585)) (node (node (lf 88521357631633) (lf 1135030262674980904) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325167) (lf 1044909887320621064) (lf 17114325167) (lf 17114325167)) (node (lf 8255283307) (lf 1153051255569743952) (lf 8255283307) (lf 8255283307)) (lf 3424565))) (node (node (node (lf 1006706695) (lf 3391869) (lf 1006706695) (lf 1006706695)) (node (lf 15906218125) (lf 1112477078017802248) (lf 15906218125) (lf 15906218125)) (node (lf 1941709) (lf 846754799297970190) (lf 1941709) (lf 1941709)) (lf 1859763)) (node (node (lf 97316511015049) (lf 123156980432942) (lf 97316511015049) (lf 97316511015049)) (node (lf 417811) (lf 12617441340) (lf 417811) (lf 417811)) (node (lf 6376087579) (lf 1153030364848504858) (lf 6376087579) (lf 6376087579)) (lf 8389500989)) (node (node (lf 2214830107) (lf 900818891990007836) (lf 2214830107) (lf 2214830107)) (node (lf 68723570860077) (lf 8781280757807751200776) (lf 68723570860077) (lf 68723570860077)) (node (lf 57731273252903) (lf 127558247841886) (lf 57731273252903) (lf 57731273252903)) (lf 3547567)) (node (node (lf 8265006124671624773776) (lf 8486457131592242069548) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96718788228421268288241696) (lf 8781289767206029213708) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 68726792429613) (lf 3440961))) (node (node (node (lf 13356032135) (lf 131951864864796) (lf 13356032135) (lf 13356032135)) (node (lf 12819243183) (lf 9395658764) (lf 12819243183) (lf 12819243183)) (node (lf 13893165199) (lf 122055320911886) (lf 13893165199) (lf 13893165199)) (lf 16980549813)) (node (node (lf 14295474323) (lf 1035945571703898198) (lf 14295474323) (lf 14295474323)) (node (lf 1515671) (lf 15838576691) (lf 1515671) (lf 1515671)) (node (lf 12913288357382577635406) (lf 129753110380576) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 70927023726687)) (node (node (lf 34636831121435) (lf 1035951070067343388) (lf 34636831121435) (lf 34636831121435)) (node (lf 139100906021037) (lf 891787497707880456) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870068535266164902) (lf 8560289146082511536176) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3260687)) (node (node (lf 1384489) (lf 1135030263480287284) (lf 1384489) (lf 1384489)) (node (lf 141300197695649) (lf 7305631306099873546252) (lf 141300197695649) (lf 141300197695649)) (lf 69826438324327) (lf 3211601))) (node (node (node (lf 122891) (lf 16107962379) (lf 122891) (lf 122891)) (node (lf 26941189365801) (lf 1153019920293822476) (lf 26941189365801) (lf 26941189365801)) (node (lf 981902380739747986) (lf 9445624756539425865742) (lf 981902380739747986) (lf 981902380739747986)) (lf 141303956185273)) (node (node (lf 10671546515) (lf 1080956279746527256) (lf 10671546515) (lf 10671546515)) (node (lf 4362543129) (lf 108863664291910) (lf 4362543129) (lf 4362543129)) (node (lf 8265145767599913156766) (lf 8560289137286418513952) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099734106334)) (node (node (lf 122606352326799) (lf 1008901985317273640) (lf 122606352326799) (lf 122606352326799)) (node (lf 4362592287) (lf 9127460872) (lf 4362592287) (lf 4362592287)) (node (lf 132506789404841) (lf 1062958370958999622) (lf 132506789404841) (lf 132506789404841)) (lf 3293473)) (node (node (lf 128105521160329) (lf 131955758268502) (lf 128105521160329) (lf 128105521160329)) (node (lf 15302557896) (lf 7305703363693911605260) (lf 15302557896) (lf 15302557896)) (lf 9372026984762365821102) (lf 3277151)))) (node (node (node (node (lf 548869) (lf 3285391) (lf 548869) (lf 548869)) (node (lf 1417261) (lf 1135043460572610680) (lf 1417261) (lf 1417261)) (node (lf 876623) (lf 1071933684510752780) (lf 876623) (lf 876623)) (lf 2023669)) (node (node (lf 96216999387271) (lf 864783497096069160) (lf 96216999387271) (lf 96216999387271)) (node (lf 132504104607913) (lf 891811143248035872) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839167513) (lf 15972810778) (lf 5839167513) (lf 5839167513)) (lf 17114816699)) (node (node (lf 101715631349897) (lf 1008898685977034780) (lf 101715631349897) (lf 101715631349897)) (node (lf 16845873339) (lf 1071984262045827123) (lf 16845873339) (lf 16845873339)) (node (lf 64328745951333) (lf 140750105870396) (lf 64328745951333) (lf 64328745951333)) (lf 141304224751841)) (node (node (lf 106113677910161) (lf 1144046258022760488) (lf 106113677910161) (lf 106113677910161)) (node (lf 35738356162593) (lf 8560289124092278980616) (lf 35738356162593) (lf 35738356162593)) (lf 16040960235) (lf 3473719))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (node (lf 130304812884109) (lf 74772159815688) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 1062927584632979470) (lf 5436465223) (lf 5436465223)) (lf 8121131109)) (node (node (lf 97317584773261) (lf 123157785739322) (lf 97317584773261) (lf 97317584773261)) (node (lf 1466515) (lf 655411) (lf 1466515) (lf 1466515)) (node (lf 6107602973) (lf 130849266335770) (lf 6107602973) (lf 6107602973)) (lf 139105067180221)) (node (node (lf 33537319477261) (lf 900825489059872796) (lf 33537319477261) (lf 33537319477261)) (node (lf 68723839311925) (lf 78074452492296) (lf 68723839311925) (lf 68723839311925)) (node (lf 108203214755541699262988326) (lf 129757942218856) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3227913)) (node (node (lf 1368227) (lf 1117024660526923820) (lf 1368227) (lf 1368227)) (node (lf 106115691421857) (lf 792710503452590092) (lf 106115691421857) (lf 106115691421857)) (lf 13429788191944845590572) (lf 3547567))) (node (node (node (lf 1188963496369373188) (lf 131952670171176) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 105015240155279) (lf 1112485874379390988) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978770998018190) (lf 7305703364793423233038) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 991351)) (node (node (lf 14295670941) (lf 136354475409528) (lf 14295670941) (lf 14295670941)) (node (lf 1466519) (lf 15972810803) (lf 1466519) (lf 1466519)) (node (lf 140202833862875) (lf 8707655924293503942688) (lf 140202833862875) (lf 140202833862875)) (lf 115457138711704186634747966)) (node (node (lf 52229017165839) (lf 1117024659453181980) (lf 52229017165839) (lf 52229017165839)) (node (lf 139101174472877) (lf 1071931485487054856) (lf 139101174472877) (lf 139101174472877)) (node (lf 57731273498665) (lf 8191246184813662093372) (lf 57731273498665) (lf 57731273498665)) (lf 3162395)) (node (node (lf 31339370061833) (lf 1135030263882940474) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602264933595545760) (lf 8707583855704349605900) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 13503584176538450182222) (lf 3342673))) (node (node (node (lf 1206980094170578948) (lf 756690508969213980) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11215908654132681343016) (lf 1112485874513608718) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1745107) (lf 1152999578523009038) (lf 1745107) (lf 1745107)) (lf 1121531563521933496)) (node (node (lf 14429642887) (lf 900818891721572376) (lf 14429642887) (lf 14429642887)) (node (lf 8120639513) (lf 1071965570347876403) (lf 8120639513) (lf 8120639513)) (node (lf 9371950412022486253726) (lf 8781713116566119088160) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 9408965512754617893054)) (node (node (lf 855771900802154638) (lf 1080966176425066536) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8523341883) (lf 130851011411976) (lf 8523341883) (lf 8523341883)) (node (lf 136904835899561) (lf 8707863110767084290118) (lf 136904835899561) (lf 136904835899561)) (lf 3440941)) (node (node (lf 1044936279962468488) (lf 131956832010342) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12027664488512300269574) (lf 8707655913298387664908) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 141303419363565) (lf 3309923)))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 59927477723149) (lf 1135043461646352504) (lf 59927477723149) (lf 59927477723149)) (node (lf 12175328519692063621130) (lf 8781650055176219508748) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2007219)) (node (node (lf 927828394321764486) (lf 1035920282936459304) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8855301943827497320616) (lf 1112519960582537248) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 189121772027928) (lf 1062946276330831898) (lf 189121772027928) (lf 189121772027928)) (lf 2072701)) (node (node (lf 50031738740763) (lf 6641602571436743295004) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738222026805) (lf 76974940848136) (lf 35738222026805) (lf 35738222026805)) (node (lf 134706081112293) (lf 129755660517446) (lf 134706081112293) (lf 134706081112293)) (lf 9482770506747171569856)) (node (node (lf 106113677893777) (lf 9297969755648862617644) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738221944865) (lf 639588114645499916) (lf 35738221944865) (lf 35738221944865)) (lf 16040943843) (lf 3440955))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 34637904994319) (lf 1044933528968298504) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989319) (lf 6936696425724523053070) (lf 6375989319) (lf 6375989319)) (lf 8389566517)) (node (node (lf 792721505079378060) (lf 1035933477075992640) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 16443220149) (lf 14898937907) (lf 16443220149) (lf 16443220149)) (node (lf 191321063718940) (lf 1071986461069115418) (lf 191321063718940) (lf 191321063718940)) (lf 139104664527037)) (node (node (lf 10805813389) (lf 9298023790048298139676) (lf 10805813389) (lf 10805813389)) (node (lf 33538661785629) (lf 8190993954647226564616) (lf 33538661785629) (lf 33538661785629)) (node (lf 128108608643271) (lf 140753327095916) (lf 128108608643271) (lf 128108608643271)) (lf 3195149)) (node (node (lf 6912598055) (lf 131956429144110) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171377) (lf 999876089398640652) (lf 106115557171377) (lf 106115557171377)) (lf 139104396091597) (lf 3260743))) (node (node (node (lf 110512261177481) (lf 131954280783936) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040452263) (lf 1112497969007476748) (lf 16040452263) (lf 16040452263)) (node (lf 22549241934) (lf 8781442890692871716878) (lf 22549241934) (lf 22549241934)) (lf 2040055)) (node (node (lf 116560313417874) (lf 136355549151352) (lf 116560313417874) (lf 116560313417874)) (node (lf 2023591) (lf 17180917811) (lf 2023591) (lf 2023591)) (node (lf 140202833862863) (lf 891800692518862880) (lf 140202833862863) (lf 140202833862863)) (lf 141304358985967)) (node (node (lf 52228882882575) (lf 123158725378078) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100905906333) (lf 720650712538939400) (lf 139100905906333) (lf 139100905906333)) (node (lf 1621361843598311464) (lf 9445624781828193304636) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3359007)) (node (node (lf 10920940896786848227366) (lf 1117015865776078912) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 581699) (lf 103363488743436) (lf 581699) (lf 581699)) (lf 140203907735783) (lf 3195229))) (node (node (node (lf 95118293082253) (lf 864776900026302492) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474381414440) (lf 1466394) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6376054855) (lf 8781713106670514438158) (lf 6376054855) (lf 6376054855)) (lf 8389615723)) (node (node (lf 2214797335) (lf 1080980469002698776) (lf 2214797335) (lf 2214797335)) (node (lf 16711622837) (lf 122053777408080) (lf 16711622837) (lf 16711622837)) (node (lf 140752589668512) (lf 11811815472) (lf 140752589668512) (lf 140752589668512)) (lf 70927023808577)) (node (node (lf 1318945) (lf 123158725460008) (lf 1318945) (lf 1318945)) (node (lf 12953575611) (lf 8781442887394336833544) (lf 12953575611) (lf 12953575611)) (node (lf 136904835670185) (lf 9445795924111591833670) (lf 136904835670185) (lf 136904835670185)) (lf 3506479)) (node (node (lf 12550791341) (lf 1008923978502946900) (lf 12550791341) (lf 12550791341)) (node (lf 127008023044231) (lf 846753701128798220) (lf 127008023044231) (lf 127008023044231)) (lf 141303419363505) (lf 3539303)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 11879686285) (lf 630578722608611336) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 8781713105571002810380) (lf 1794255) (lf 1794255)) (lf 2056419)) (node (node (lf 79724190736521) (lf 1144006673993547816) (lf 79724190736521) (lf 79724190736521)) (node (lf 8855301943827363070096) (lf 11812134960) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 778331) (lf 1044938474622779418) (lf 778331) (lf 778331)) (lf 70926889492541)) (node (node (lf 85232590957989897410068490) (lf 9150359765465805717532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 33539064504365) (lf 630578719991365640) (lf 33539064504365) (lf 33539064504365)) (node (lf 1099008067021611234) (lf 15570108496) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3162371)) (node (node (lf 123705863905425) (lf 9298023798844391161900) (lf 123705863905425) (lf 123705863905425)) (node (lf 70922862534705) (lf 639588118269378572) (lf 70922862534705) (lf 70922862534705)) (lf 2056427) (lf 3326269))) (node (node (node (lf 10134610055) (lf 15033565251) (lf 10134610055) (lf 10134610055)) (node (lf 11142112670088899641358) (lf 1153019920025387016) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 6375989263) (lf 96766553096206) (lf 6375989263) (lf 6375989263)) (lf 16712114389)) (node (node (lf 5570256915) (lf 15034024080) (lf 5570256915) (lf 5570256915)) (node (lf 93696104730989123072213014) (lf 15570108467) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 108862389141536) (lf 1826911) (lf 1826911)) (lf 1139548161054703804)) (node (node (lf 103364831715468) (lf 1135017067730141212) (lf 103364831715468) (lf 103364831715468)) (node (lf 139101174472891) (lf 9445372551661757775880) (lf 139101174472891) (lf 139101174472891)) (node (lf 131407143526599) (lf 999895880608383024) (lf 131407143526599) (lf 131407143526599)) (lf 3326221)) (node (node (lf 15503515811) (lf 1008911881727377460) (lf 15503515811) (lf 15503515811)) (node (lf 141300197728433) (lf 1152998479010938892) (lf 141300197728433) (lf 141300197728433)) (lf 9298240007368015970476) (lf 3195211))) (node (node (node (lf 900812294115631238) (lf 16107765771) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 131403384938639) (lf 1112516660705427468) (lf 131403384938639) (lf 131403384938639)) (node (lf 14698586323) (lf 891790796914212878) (lf 14698586323) (lf 14698586323)) (lf 2039929)) (node (node (lf 2080563219) (lf 7895909108658213191704) (lf 2080563219) (lf 2080563219)) (node (lf 4362543157) (lf 135801497845808) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612319) (lf 1044923081460154400) (lf 140202699612319) (lf 140202699612319)) (lf 141304358756543)) (node (node (lf 86441664369572614550765582) (lf 1135039058096914462) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 9298023808193998979228) (lf 9445453616455050592264) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 128108608659657) (lf 1071960072789819452) (lf 128108608659657) (lf 128108608659657)) (lf 3178785)) (node (node (lf 128104447402121) (lf 1135039060378615872) (lf 128104447402121) (lf 128104447402121)) (node (lf 15369674953) (lf 127552744914956) (lf 15369674953) (lf 15369674953)) (lf 140203773452463) (lf 3342685))) (node (node (node (lf 918828892453732493) (lf 1134992877669023772) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 97318524493969) (lf 12013142042) (lf 97318524493969) (lf 97318524493969)) (node (lf 122609976631495) (lf 1062937480237678618) (lf 122609976631495) (lf 122609976631495)) (lf 8523833403)) (node (node (lf 3825410057) (lf 1117015863091724312) (lf 3825410057) (lf 3825410057)) (node (lf 12416524441) (lf 129749620490291) (lf 12416524441) (lf 12416524441)) (node (lf 7181492323) (lf 130853695766576) (lf 7181492323) (lf 7181492323)) (lf 1729453183866961984)) (node (node (lf 1297054836638056472) (lf 1008923975550156840) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 12819325103) (lf 891787498379329544) (lf 12819325103) (lf 12819325103)) (node (lf 9150666052578913616040) (lf 1153043558988234832) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3309873)) (node (node (lf 12550791331) (lf 131956429471830) (lf 12550791331) (lf 12550791331)) (node (lf 1035945575462789254) (lf 8191246158425383026700) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 141303419314353) (lf 3441003))))) (node (node (node (node (node (lf 90117) (lf 3309933) (lf 90117) (lf 90117)) (node (lf 128655344124076) (lf 136355549806712) (lf 128655344124076) (lf 128655344124076)) (node (lf 15638012041) (lf 999876089399083020) (lf 15638012041) (lf 15638012041)) (lf 1153054011597586608)) (node (node (lf 9961593105863866925062) (lf 783718703803252776) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 106114751766673) (lf 10738393120) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108003719927611542) (lf 14898937882) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 16980598971)) (node (node (lf 10805780617) (lf 1008893188418813980) (lf 10805780617) (lf 10805780617)) (node (lf 11585104751533025091634) (lf 135805658841168) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15504007331) (lf 127555966140476) (lf 15504007331) (lf 15504007331)) (lf 141304358969569)) (node (node (lf 123705863954589) (lf 1144037461929738280) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114325151) (lf 1062924286098538504) (lf 17114325151) (lf 17114325151)) (node (lf 7449960547) (lf 8781713150650979549278) (lf 7449960547) (lf 7449960547)) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3416479) (lf 1543577607) (lf 1543577607)) (node (lf 103915728511117) (lf 12013600776) (lf 103915728511117) (lf 103915728511117)) (node (lf 1679501) (lf 891790796242763790) (lf 1679501) (lf 1679501)) (lf 1728691)) (node (node (lf 97317584773263) (lf 864790094165835828) (lf 97317584773263) (lf 97317584773263)) (node (lf 1482931) (lf 16577429564) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 122052099571738) (lf 14967070931) (lf 14967070931)) (lf 114852675792889672658419772)) (node (node (lf 33537051025421) (lf 9297969746852769595420) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570860061) (lf 9445363544462503018504) (lf 68723570860061) (lf 68723570860061)) (node (lf 61029808365639) (lf 129757271130206) (lf 61029808365639) (lf 61029808365639)) (lf 3383707)) (node (node (lf 8265006124671624741008) (lf 8486466138791496826924) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 96718788228421268288176160) (lf 9445372553860781031436) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 1639378441399517284) (lf 3473729))) (node (node (node (lf 7305658333200028598407) (lf 131951999082526) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879702671) (lf 12013633548) (lf 11879702671) (lf 11879702671)) (node (lf 16040845519) (lf 127552879132686) (lf 16040845519) (lf 16040845519)) (lf 16443547861)) (node (node (lf 14295670931) (lf 131955757809750) (lf 14295670931) (lf 14295670931)) (node (lf 2023609) (lf 15839158380) (lf 2023609) (lf 2023609)) (node (lf 12913148743045081579550) (lf 130852622024736) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 70927023595583)) (node (node (lf 52229017165851) (lf 131956428996636) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100906021021) (lf 74772159610888) (lf 139100906021021) (lf 139100906021021)) (node (lf 9076870067985174806694) (lf 8781650074967428808752) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3293455)) (node (node (lf 26940786663433) (lf 1008911882130030650) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197630113) (lf 720652911562194956) (lf 141300197630113) (lf 141300197630113)) (lf 61030076833839) (lf 3244369))) (node (node (node (lf 221195) (lf 16107962435) (lf 221195) (lf 221195)) (node (lf 35737416622125) (lf 78068748337166) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 999877188910710798) (lf 1744981) (lf 1744981)) (lf 1153058410315284712)) (node (node (lf 14429642899) (lf 900814493674995736) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 135802974240838) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194654) (lf 8707863089876363362336) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881521099734106302)) (node (node (lf 122608365609119) (lf 1080959579355201576) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523358271) (lf 122054918258696) (lf 8523358271) (lf 8523358271)) (node (lf 136904835915945) (lf 1071965570347958342) (lf 136904835915945) (lf 136904835915945)) (lf 3326241)) (node (node (lf 828759099802173576) (lf 16107962568) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 15302557900) (lf 792710505600253964) (lf 15302557900) (lf 15302557900)) (lf 9372026984762097385646) (lf 3318163)))) (node (node (node (node (lf 90119) (lf 3309935) (lf 90119) (lf 90119)) (node (lf 33538393350157) (lf 1144050659827368056) (lf 33538393350157) (lf 33538393350157)) (node (lf 647179) (lf 1152998479011381260) (lf 647179) (lf 647179)) (lf 2056437)) (node (node (lf 96217938927759) (lf 109962438246440) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030800529) (lf 98417028759584) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120885273) (lf 17180917786) (lf 8120885273) (lf 8120885273)) (lf 16846250171)) (node (node (lf 828750302635278472) (lf 1080956280014962716) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16845889723) (lf 5239505895649074839560) (lf 16845889723) (lf 16845889723)) (node (lf 130307766132963) (lf 13288210502) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751809)) (node (node (lf 123705863954577) (lf 1008901985585709100) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738222010417) (lf 8707863076682223829000) (lf 35738222010417) (lf 35738222010417)) (lf 15906726115) (lf 3522871))) (node (node (node (lf 2617368583) (lf 3408255) (lf 2617368583) (lf 2617368583)) (node (lf 1062952877965025420) (lf 98415418146824) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6376005711) (lf 1152999578522566670) (lf 6376005711) (lf 6376005711)) (lf 8121131093)) (node (node (lf 97317584773257) (lf 131953878761530) (lf 97317584773257) (lf 97317584773257)) (node (lf 11363716799950966136882) (lf 1466448) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8389353501) (lf 140746078945306) (lf 8389353501) (lf 8389353501)) (lf 141304224719085)) (node (node (lf 2214830093) (lf 1008911880116764700) (lf 2214830093) (lf 2214830093)) (node (lf 35738221912093) (lf 6493893499862860808200) (lf 35738221912093) (lf 35738221912093)) (node (lf 108203214782563847118569510) (lf 130857453863016) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3260681)) (node (node (lf 1859747) (lf 1135039059036438572) (lf 1859747) (lf 1859747)) (node (lf 106115691323553) (lf 846753699786342412) (lf 106115691323553) (lf 106115691323553)) (lf 1639378441399468076) (lf 3162439))) (node (node (node (lf 1188972292462395396) (lf 864785690951942188) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131404458762415) (lf 846775145632071692) (lf 131404458762415) (lf 131404458762415)) (node (lf 22549241934) (lf 792711605111881742) (lf 22549241934) (lf 22549241934)) (lf 1040503)) (node (node (lf 98966516727954) (lf 139653010292862) (lf 98966516727954) (lf 98966516727954)) (node (lf 1564839) (lf 15973376110) (lf 1564839) (lf 1564839)) (node (lf 123710025195679) (lf 8781442900588476366880) (lf 123710025195679) (lf 123710025195679)) (lf 115457138711704186634616894)) (node (node (lf 52231030448159) (lf 1135039057962696732) (lf 52231030448159) (lf 52231030448159)) (node (lf 139101174472861) (lf 1152996279987683336) (lf 139101174472861) (lf 139101174472861)) (node (lf 66527500754985) (lf 8560181066288524214332) (lf 66527500754985) (lf 66527500754985)) (lf 3195163)) (node (node (lf 57728186064937) (lf 131954818678848) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933595480224) (lf 8781370831999322030092) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 13503516619794991923246) (lf 3424599))) (node (node (node (lf 1206988890263601156) (lf 774704907478728732) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1369121227842879528) (lf 1112497969141694478) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 2007253) (lf 8707863079980758712334) (lf 2007253) (lf 2007253)) (lf 1153058410315186360)) (node (node (lf 7895918115861830975622) (lf 123158725328920) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953526453) (lf 1071965570952183878) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490593) (lf 9445795903220870905888) (lf 141302345490593) (lf 141302345490593)) (lf 2105473)) (node (node (lf 999887088878010510) (lf 900825489865179176) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 4228243487) (lf 140746616209416) (lf 4228243487) (lf 4228243487)) (node (lf 128108474212521) (lf 8781650087062056714310) (lf 128108474212521) (lf 128108474212521)) (lf 3457325)) (node (node (lf 8560118009301034123400) (lf 136355549610104) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12027736546106338197510) (lf 8781442889593360089100) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 132507192107185) (lf 3359079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139265865973805) (lf 1144050660901109880) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 1695949) (lf 9445732841830971326476) (lf 1695949) (lf 1695949)) (lf 2056439)) (node (node (lf 927837190414786694) (lf 131952670801960) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8855234388183685070992) (lf 1153009474127421472) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 189124053745688) (lf 1071953475719790618) (lf 189124053745688) (lf 189124053745688)) (lf 8389615725)) (node (node (lf 85232590831888008332066826) (lf 6862963500321660567580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738222026797) (lf 6493884492663606050824) (lf 35738222026797) (lf 35738222026797)) (node (lf 15906709733) (lf 130855172161606) (lf 15906709733) (lf 15906709733)) (lf 9482770506746634698944)) (node (node (lf 123705863938193) (lf 7084387488397454164012) (lf 123705863938193) (lf 123705863938193)) (node (lf 70922862567473) (lf 78074720927756) (lf 70922862567473) (lf 70922862567473)) (lf 16846282987) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3277185) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 1112516660436992008) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731143) (lf 720654011073822734) (lf 7449731143) (lf 7449731143)) (lf 7852564565)) (node (node (lf 792721505079378056) (lf 131954281414720) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 1098981675520925874) (lf 14899634270) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 191323345469468) (lf 1153051255569743898) (lf 191323345469468) (lf 191323345469468)) (lf 1153060609606975724)) (node (node (lf 12684894365) (lf 123158725361692) (lf 12684894365) (lf 12684894365)) (node (lf 68723570810925) (lf 8559928836122088685576) (lf 68723570810925) (lf 68723570810925)) (node (lf 131407277777095) (lf 891809488611885104) (lf 131407277777095) (lf 131407277777095)) (lf 3244301)) (node (node (lf 11342766243) (lf 7084387492795500675124) (lf 11342766243) (lf 11342766243)) (node (lf 106115557171361) (lf 1044912086343434252) (lf 106115557171361) (lf 106115557171361)) (lf 9298240007368016167116) (lf 3293511))) (node (node (node (lf 110512261243017) (lf 1144019866924638272) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819226767) (lf 98415686582284) (lf 12819226767) (lf 12819226767)) (node (lf 22549241934) (lf 7305757407988951777294) (lf 22549241934) (lf 22549241934)) (lf 2089207)) (node (node (lf 116560313417880) (lf 138554572406908) (lf 116560313417880) (lf 116560313417880)) (node (lf 2023575) (lf 17180917879) (lf 2023575) (lf 2023575)) (node (lf 123710025097375) (lf 8707755003485306273824) (lf 123710025097375) (lf 123710025097375)) (lf 141304358985951)) (node (node (lf 52231030431759) (lf 131954818400286) (lf 52231030431759) (lf 52231030431759)) (node (lf 7084401006900703232156) (lf 8191075019440519381000) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1621361843598295080) (lf 999902477678149692) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3408159)) (node (node (lf 89464347826477860678582280) (lf 1135030264285593664) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 680003) (lf 108861046964236) (lf 680003) (lf 680003)) (lf 132507192058031) (lf 3244381))) (node (node (node (lf 94568470151309) (lf 123155772473372) (lf 94568470151309) (lf 94568470151309)) (node (lf 97318524526737) (lf 2023450) (lf 97318524526737) (lf 97318524526737)) (node (lf 5839052823) (lf 9445795893325266255886) (lf 5839052823) (lf 5839052823)) (lf 8389615675)) (node (node (lf 1677910025) (lf 1008923974476415000) (lf 1677910025) (lf 1677910025)) (node (lf 12953526441) (lf 127550328799283) (lf 12953526441) (lf 12953526441)) (node (lf 140752589668512) (lf 122057602613296) (lf 140752589668512) (lf 140752589668512)) (lf 70926889590849)) (node (node (lf 35736342749213) (lf 131954818482216) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 7305757404690416893960) (lf 12953575599) (lf 12953575599)) (node (lf 9150666052579048063144) (lf 1044957166320730192) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178801)) (node (node (lf 15772016813) (lf 131956429455444) (lf 15772016813) (lf 15772016813)) (node (lf 1035945575865450695) (lf 8560136003903971360780) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 141303419347177) (lf 3211625)))) (node (node (node (node (lf 10872832134) (lf 3473785) (lf 10872832134) (lf 10872832134)) (node (lf 15906250925) (lf 1112466082901360648) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 9445795892225754628108) (lf 1925327) (lf 1925327)) (lf 2056403)) (node (node (lf 88520417992845) (lf 123156846215212) (lf 88520417992845) (lf 88520417992845)) (node (lf 434227) (lf 16577331248) (lf 434227) (lf 434227)) (node (lf 745555) (lf 108857020432410) (lf 745555) (lf 745555)) (lf 8658067517)) (node (node (lf 1286173) (lf 1008901984511967260) (lf 1286173) (lf 1286173)) (node (lf 33539064504349) (lf 8190984947447971807240) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892455) (lf 15838576720) (lf 1892455) (lf 1892455)) (lf 3195139)) (node (node (lf 123708011454609) (lf 123158725492780) (lf 123708011454609) (lf 123708011454609)) (node (lf 70922862469153) (lf 8190993956846249820172) (lf 70922862469153) (lf 70922862469153)) (lf 1941613) (lf 3350935))) (node (node (node (lf 11208351879) (lf 16107307075) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567662002214) (lf 1112467182681440268) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 7449731087) (lf 103363622961166) (lf 7449731087) (lf 7449731087)) (lf 16712114357)) (node (node (lf 1237139) (lf 16107765904) (lf 1237139) (lf 1237139)) (node (lf 1515699) (lf 15570722920) (lf 1515699) (lf 1515699)) (node (lf 69825364451415) (lf 10738073632) (lf 69825364451415) (lf 69825364451415)) (lf 1153060609204256956)) (node (node (lf 1302559) (lf 1008923974744850460) (lf 1302559) (lf 1302559)) (node (lf 103916399665325) (lf 720650709317664776) (lf 103916399665325) (lf 103916399665325)) (node (lf 131407143297191) (lf 1044931877553176624) (lf 131407143297191) (lf 131407143297191)) (lf 3162383)) (node (node (lf 15503581351) (lf 9298023803242437673012) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728417) (lf 87970325725196) (lf 141300197728417) (lf 141300197728417)) (lf 9298226494919463764140) (lf 3244363))) (node (node (node (lf 900812294652502150) (lf 16107765827) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 131404458745999) (lf 1112518859728715788) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 8191246159524894654478) (lf 14295916691) (lf 14295916691)) (lf 8658034793)) (node (node (lf 5838725143) (lf 1008892088638734360) (lf 5838725143) (lf 5838725143)) (node (lf 3825639449) (lf 1112518862144634928) (lf 3825639449) (lf 3825639449)) (node (lf 140202699579551) (lf 1062937480238071840) (lf 140202699579551) (lf 140202699579551)) (lf 140204578824415)) (node (node (lf 88521357582479) (lf 1008900885805629480) (lf 88521357582479) (lf 88521357582479)) (node (lf 1564735) (lf 96766150443016) (lf 1564735) (lf 1564735)) (node (lf 128108608659625) (lf 1153024867290447932) (lf 128108608659625) (lf 128108608659625)) (lf 3211553)) (node (node (lf 101716705222793) (lf 1144046259633373248) (lf 101716705222793) (lf 101716705222793)) (node (lf 15369674957) (lf 129751768203276) (lf 15369674957) (lf 15369674957)) (lf 9372026984762366017742) (lf 3162463))) (node (node (node (lf 112161730035853) (lf 1144000076923781148) (lf 112161730035853) (lf 112161730035853)) (node (lf 106114751783057) (lf 16576544794) (lf 106114751783057) (lf 106114751783057)) (node (lf 118211661586583) (lf 11811553306) (lf 118211661586583) (lf 118211661586583)) (lf 8255266875)) (node (node (lf 10330428900450345598984) (lf 1080990364607496216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622825) (lf 129754385449040) (lf 16711622825) (lf 16711622825)) (node (lf 106993846205060452603936802) (lf 140749300564016) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 1729453183732744256)) (node (node (lf 1297071879269629980) (lf 1080981569588084776) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 12819325087) (lf 8191246156226359771144) (lf 12819325087) (lf 12819325087)) (node (lf 1925227) (lf 1062977062656868432) (lf 1925227) (lf 1925227)) (lf 3326257)) (node (node (lf 15772016803) (lf 1117015867252473942) (lf 15772016803) (lf 15772016803)) (node (lf 1035945575865442438) (lf 8560181039900245147660) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1153054011731837160) (lf 3539307))))) (node (node (node (node (node (lf 155653) (lf 3342701) (lf 155653) (lf 155653)) (node (lf 128655344107682) (lf 138554573062268) (lf 128655344107682) (lf 128655344107682)) (node (lf 127556839325832) (lf 1044912086343876620) (lf 127556839325832) (lf 127556839325832)) (lf 1007715)) (node (node (lf 9961593105864873598986) (lf 810740301567524904) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132503030833297) (lf 16577200160) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108007568553853078) (lf 15570108442) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 17114816747)) (node (node (lf 12416458905) (lf 9150296715071022415900) (lf 12416458905) (lf 12416458905)) (node (lf 94905178124558541550665754) (lf 140749501890640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1053968771944571042) (lf 129754989428796) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 141304358904033)) (node (node (lf 88521357598865) (lf 1080989266169593896) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581121) (lf 1071931485487497224) (lf 1581121) (lf 1581121)) (node (lf 8255299691) (lf 9445804952201567518828) (lf 8255299691) (lf 8255299691)) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 130304812916909) (lf 16577003528) (lf 130304812916909) (lf 130304812916909)) (node (lf 15906480269) (lf 78070694494222) (lf 15906480269) (lf 15906480269)) (lf 9224480056518695862450)) (node (node (lf 88520417976457) (lf 131953476108340) (lf 88520417976457) (lf 88520417976457)) (node (lf 1532083) (lf 13289021510) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 127550328799258) (lf 16846151899) (lf 16846151899)) (lf 141304224768237)) (node (node (lf 1946378253) (lf 7084387479601361141788) (lf 1946378253) (lf 1946378253)) (node (lf 35738221977645) (lf 639585915622244360) (lf 35738221977645) (lf 35738221977645)) (node (lf 61029808136231) (lf 130856782774366) (lf 61029808136231) (lf 61029808136231)) (lf 3178761)) (node (node (lf 8265006124671490523280) (lf 1080981569856520236) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 96718788228421268019740704) (lf 720652908340920332) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 1639370194860933164) (lf 3506497))) (node (node (node (lf 1122313) (lf 123156577148968) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 9396215820) (lf 16040468655) (lf 16040468655)) (node (lf 14966972559) (lf 129751902421006) (lf 14966972559) (lf 14966972559)) (lf 16443547829)) (node (node (lf 14295474329) (lf 126458870759526) (lf 14295474329) (lf 14295474329)) (node (lf 1564851) (lf 15838666860) (lf 1564851) (lf 1564851)) (node (lf 12913288357382577569822) (lf 7305703374689027883040) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 69827243663455)) (node (node (lf 18144022421519) (lf 1117015863360159772) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472885) (lf 999873890375385096) (lf 139101174472885) (lf 139101174472885)) (node (lf 1908841) (lf 8781713125362212110384) (lf 1908841) (lf 1908841)) (lf 3326223)) (node (node (lf 57727649128487) (lf 9298023806540972556346) (lf 57727649128487) (lf 57727649128487)) (node (lf 7121298999747529801888) (lf 8191075021639542636556) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 69826438324271) (lf 3260753))) (node (node (node (lf 1155085) (lf 131951597060120) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 12013649934) (lf 35737416622121) (lf 35737416622121)) (node (lf 696403) (lf 1062927584633421838) (lf 696403) (lf 696403)) (lf 9445854497302812360888)) (node (node (lf 10671546503) (lf 8486276976612030644248) (lf 10671546503) (lf 10671546503)) (node (lf 3825541145) (lf 1062958375723958342) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161129118) (lf 8781650066171335786528) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9445881521099733975230)) (node (node (lf 122606218043535) (lf 1080962877890134056) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228341807) (lf 127552476479496) (lf 4228341807) (lf 4228341807)) (node (lf 132506789388457) (lf 1153030364848586822) (lf 132506789388457) (lf 132506789388457)) (lf 3375401)) (node (node (lf 1044936280432255142) (lf 136354475868280) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1630279) (lf 8191147079233580695564) (lf 1630279) (lf 1630279)) (lf 9372022478413690945710) (lf 3342687)))) (node (node (node (node (lf 155655) (lf 3482023) (lf 155655) (lf 155655)) (node (lf 59927477755949) (lf 1144052858850623612) (lf 59927477755949) (lf 59927477755949)) (node (lf 745539) (lf 8560289126291302236172) (lf 745539) (lf 745539)) (lf 2007267)) (node (node (lf 113811198713999) (lf 954855489643642920) (lf 113811198713999) (lf 113811198713999)) (node (lf 132504104607889) (lf 1062947929088426016) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120868889) (lf 891809487940616218) (lf 8120868889) (lf 8120868889)) (lf 16846119099)) (node (node (lf 17044376608787) (lf 9150341751067296202780) (lf 17044376608787) (lf 17044376608787)) (node (lf 1126004373065261234) (lf 630578716367486984) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15638241507) (lf 122059079008326) (lf 15638241507) (lf 15638241507)) (lf 141303956250849)) (node (node (lf 88521223381137) (lf 6862999537914772619308) (lf 88521223381137) (lf 88521223381137)) (node (lf 35738222010401) (lf 8781650052977196253192) (lf 35738222010401) (lf 35738222010401)) (lf 16846266603) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3441023) (lf 4764852231) (lf 4764852231)) (node (lf 1433647) (lf 74774777298952) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 87970459942926) (lf 7449747535) (lf 7449747535)) (lf 8121131061)) (node (node (lf 720655664502898824) (lf 1116994971833925690) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685090997) (lf 974928) (lf 12685090997) (lf 12685090997)) (node (lf 8389304349) (lf 1062971565098647578) (lf 8389304349) (lf 8389304349)) (lf 141304224719037)) (node (node (lf 4093911069) (lf 1080969474154692636) (lf 4093911069) (lf 4093911069)) (node (lf 68723839311917) (lf 6936615357632695353352) (lf 68723839311917) (lf 68723839311917)) (node (lf 108203214782563297027211302) (lf 140753058660456) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3326217)) (node (node (lf 3154452519) (lf 1008911881324724270) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744817) (lf 891789696731136012) (lf 141300197744817) (lf 141300197744817)) (lf 139104396091621) (lf 3211591))) (node (node (node (lf 1188972293469052934) (lf 123156979802158) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 131403519221903) (lf 891789696731340812) (lf 131403519221903) (lf 131403519221903)) (node (lf 22549241934) (lf 8191147080333092323342) (lf 22549241934) (lf 22549241934)) (lf 974951)) (node (node (lf 116558702772370) (lf 131956697333860) (lf 116558702772370) (lf 116558702772370)) (node (lf 1564823) (lf 15972884590) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 7305757417884556427296) (lf 140202833862871) (lf 140202833862871)) (lf 115457138711701987074490430)) (node (node (lf 17044242358287) (lf 1144046257217454108) (lf 17044242358287) (lf 17044242358287)) (node (lf 103915996946589) (lf 87970057289736) (lf 103915996946589) (lf 103915996946589)) (node (lf 1621361843598311524) (lf 8707755018878469062716) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3244315)) (node (node (lf 57727649128457) (lf 1080981571198697536) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933327044768) (lf 9445453618654073847820) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 13503584176538449985582) (lf 3227993))) (node (node (node (lf 1206988891270258698) (lf 810733704497758236) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 1369129474381430828) (lf 98415820800014) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1761367) (lf 8781650056275731136526) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 1253401) (lf 1135017067461705752) (lf 1253401) (lf 1253401)) (node (lf 12416622761) (lf 122052099571763) (lf 12416622761) (lf 12416622761)) (node (lf 17181712606) (lf 103365904662576) (lf 17181712606) (lf 17181712606)) (lf 70927023841401)) (node (node (lf 999903581619609750) (lf 1008911880922071080) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 8523341871) (lf 792708306576998408) (lf 8523341871) (lf 8523341871)) (node (lf 136905372803241) (lf 8707908146763358076998) (lf 136905372803241) (lf 136905372803241)) (lf 3408175)) (node (node (lf 1044936280432255112) (lf 138554572865660) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 98531217821735768159698950) (lf 9445525676248111906828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 141303419363561) (lf 3424615)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 11068532865974057410572) (lf 1144052859924365436) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1794253) (lf 8707908114877520871436) (lf 1794253) (lf 1794253)) (lf 2023651)) (node (node (lf 927837191354318991) (lf 1116985076229275688) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8855301943827497320592) (lf 11811577904) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 189124053729304) (lf 891816085010481178) (lf 189124053729304) (lf 189124053729304)) (lf 8389615677)) (node (node (lf 85232590957989897477251082) (lf 7084324429206577840156) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738222026781) (lf 6936606350433440595976) (lf 35738222026781) (lf 35738222026781)) (node (lf 16443580645) (lf 140750776959046) (lf 16443580645) (lf 16443580645)) (lf 9482770504547611443392)) (node (node (lf 123708011454621) (lf 9297996777246626889772) (lf 123708011454621) (lf 123708011454621)) (node (lf 70922862567457) (lf 6493893502061884063756) (lf 70922862567457) (lf 70922862567457)) (lf 1958123) (lf 3277117))) (node (node (node (lf 11208302727) (lf 3309953) (lf 11208302727) (lf 11208302727)) (node (lf 61026049777679) (lf 1062947927477813256) (lf 61026049777679) (lf 61026049777679)) (node (lf 5302181903) (lf 8707583856803861233678) (lf 5302181903) (lf 5302181903)) (lf 16980582645)) (node (node (lf 792721505079361672) (lf 1135012668878323776) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 516153) (lf 14899142750) (lf 516153) (lf 516153)) (node (lf 1567320846086340636) (lf 96767761055776) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 1153060609606975676)) (node (node (lf 103914654638221) (lf 131954818383900) (lf 103914654638221) (lf 103914654638221)) (node (lf 95509714830349899919622172) (lf 8707502788712033533960) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 131407277777063) (lf 8707755012281399296048) (lf 131407277777063) (lf 131407277777063)) (lf 3260685)) (node (node (lf 11745435815) (lf 1008908583192444980) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728441) (lf 1062926485121351692) (lf 141300197728441) (lf 141300197728441)) (lf 9298240007368016167084) (lf 3342663))) (node (node (node (lf 756688309946753158) (lf 15034023947) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16040583343) (lf 135799081926668) (lf 16040583343) (lf 16040583343)) (node (lf 2752593) (lf 846754800640425998) (lf 2752593) (lf 2752593)) (lf 2023655)) (node (node (lf 2080579607) (lf 139654084034686) (lf 2080579607) (lf 2080579607)) (node (lf 9076653869361316282518) (lf 96762392371248) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862815) (lf 8781541979780278698016) (lf 140202833862815) (lf 140202833862815)) (lf 141304358887647)) (node (node (lf 86440483642843358226989070) (lf 1080981568916996126) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9298023808194401697948) (lf 8707583853505326350344) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 132506789404901) (lf 1044938474622943292) (lf 132506789404901) (lf 132506789404901)) (lf 3440927)) (node (node (lf 97318121824393) (lf 1144037463540351040) (lf 97318121824393) (lf 97318121824393)) (node (lf 811075) (lf 9395896332) (lf 811075) (lf 811075)) (lf 132507191861423) (lf 3277149))) (node (node (node (lf 112160656195725) (lf 131951865495580) (lf 112160656195725) (lf 112160656195725)) (node (lf 132503030849709) (lf 108863664209946) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641372183) (lf 10737680410) (lf 52232641372183) (lf 52232641372183)) (lf 8523833451)) (node (node (lf 31338296188937) (lf 1080981568514342936) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526425) (lf 127555362160720) (lf 12953526425) (lf 12953526425)) (node (lf 17181712544) (lf 127555160834096) (lf 17181712544) (lf 17181712544)) (lf 1729453183866994808)) (node (node (lf 35736342749209) (lf 1008922876038512680) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575583) (lf 846751502105542664) (lf 12953575583) (lf 12953575583)) (node (lf 8855486620552901755048) (lf 1062971565098647632) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3211569)) (node (node (lf 12550774947) (lf 1117015867118256212) (lf 12550774947) (lf 12550774947)) (node (lf 963883583378350214) (lf 8781496932788888633356) (lf 963883583378350214) (lf 963883583378350214)) (lf 132507057856689) (lf 3309929)))) (node (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 12684992653) (lf 1112467182413004808) (lf 12684992653) (lf 12684992653)) (node (lf 1925339) (lf 9529671694) (lf 1925339) (lf 1925339)) (lf 2056371)) (node (node (lf 97316511015053) (lf 1144008873016803372) (lf 97316511015053) (lf 97316511015053)) (node (lf 483379) (lf 12616958003) (lf 483379) (lf 483379)) (node (lf 1007707) (lf 999907975236206618) (lf 1007707) (lf 1007707)) (lf 8389566573)) (node (node (lf 18143888236557) (lf 6862999529118679597084) (lf 18143888236557) (lf 18143888236557)) (node (lf 68723570860085) (lf 8559919828922833928200) (lf 68723570860085) (lf 68723570860085)) (node (lf 57731273482311) (lf 15972810832) (lf 57731273482311) (lf 57731273482311)) (lf 3318163)) (node (node (lf 7084274890716363292816) (lf 1035937877001551916) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 96716463925156082222497824) (lf 8559928838321111941132) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 68726792478821) (lf 3375425))) (node (node (node (lf 13355835527) (lf 123155771523083) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 720652909616037900) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14966972615) (lf 108861181181966) (lf 14966972615) (lf 14966972615)) (lf 16980549861)) (node (node (lf 1728659) (lf 131955623592020) (lf 1728659) (lf 1728659)) (node (lf 1564857) (lf 15570231400) (lf 1564857) (lf 1564857)) (node (lf 69825364451359) (lf 122056528871456) (lf 69825364451359) (lf 69825364451359)) (lf 2089087)) (node (node (lf 18144022454295) (lf 1080981568782778396) (lf 18144022454295) (lf 18144022454295)) (node (lf 103916399665309) (lf 9127018504) (lf 103916399665309) (lf 103916399665309)) (node (lf 9076870068535266394278) (lf 1062946276331094064) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211535)) (node (node (lf 15503515783) (lf 123158725558324) (lf 15503515783) (lf 15503515783)) (node (lf 106115288670369) (lf 6493974566855176880140) (lf 106115288670369) (lf 106115288670369)) (lf 9298240007367613317292) (lf 3342667))) (node (node (node (lf 900812294652559497) (lf 131955757334539) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8781505959783715618958) (lf 1071955127001006092) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14698602707) (lf 8707754993589701623822) (lf 14698602707) (lf 14698602707)) (lf 70926621024313)) (node (node (lf 10671562903) (lf 900812294651707416) (lf 10671562903) (lf 10671562903)) (node (lf 8120639541) (lf 891816085010481203) (lf 8120639541) (lf 8120639541)) (node (lf 140202699514015) (lf 1071944679627030560) (lf 140202699514015) (lf 140202699514015)) (lf 140204578693311)) (node (node (lf 122606352326807) (lf 1080958479843557416) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362592315) (lf 103363220307976) (lf 4362592315) (lf 4362592315)) (node (lf 136905372803303) (lf 999907975236288582) (lf 136905372803303) (lf 136905372803303)) (lf 3244321)) (node (node (lf 128105521225897) (lf 123159531028564) (lf 128105521225897) (lf 128105521225897)) (node (lf 14228750536) (lf 130851279847436) (lf 14228750536) (lf 14228750536)) (lf 9372026984762366017710) (lf 3211615))) (node (node (node (lf 1171471) (lf 123155906691102) (lf 1171471) (lf 1171471)) (node (lf 132503030849681) (lf 135805256138778) (lf 132503030849681) (lf 132503030849681)) (node (lf 122609976533143) (lf 12616957978) (lf 122609976533143) (lf 122609976533143)) (lf 17114833147)) (node (node (lf 10805780631) (lf 1135039057694261272) (lf 10805780631) (lf 10805780631)) (node (lf 16711622809) (lf 129750358917200) (lf 16711622809) (lf 16711622809)) (node (lf 15504023779) (lf 108864268189756) (lf 15504023779) (lf 15504023779)) (lf 141304359002353)) (node (node (lf 1297071879269613592) (lf 131956429094952) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 17114325179) (lf 8707754990291166740488) (lf 17114325179) (lf 17114325179)) (node (lf 7449976939) (lf 1153049056546455632) (lf 7449976939) (lf 7449976939)) (lf 3375413)) (node (node (lf 15772115119) (lf 1080990368768245846) (lf 15772115119) (lf 15772115119)) (node (lf 15638012103) (lf 8707754992490189996044) (lf 15638012103) (lf 15638012103)) (lf 1085498367919587504) (lf 3178861))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 286725) (lf 286725)) (node (lf 128655344124066) (lf 139654084690046) (lf 128655344124066) (lf 128655344124066)) (node (lf 745551) (lf 1062926485121794060) (lf 745551) (lf 745551)) (lf 111830139851395718072385586)) (node (node (lf 87420906365063) (lf 837761899331797032) (lf 87420906365063) (lf 87420906365063)) (node (lf 106114751733905) (lf 846775146974248992) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120885333) (lf 15838576666) (lf 8120885333) (lf 8120885333)) (lf 17114816731)) (node (node (lf 12416393353) (lf 7084306414808068325404) (lf 12416393353) (lf 12416393353)) (node (lf 12819341499) (lf 140754065293392) (lf 12819341499) (lf 12819341499)) (node (lf 1876069) (lf 130854501072956) (lf 1876069) (lf 1876069)) (lf 141304358904001)) (node (node (lf 106113677910169) (lf 1135039058768003112) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260913) (lf 1152996279988125704) (lf 35738356260913) (lf 35738356260913)) (lf 13355992209000642732130) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 130304007577741) (lf 891811141637423112) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695823) (lf 999877188910268430) (lf 1695823) (lf 1695823)) (lf 8389599349)) (node (node (lf 97316510998665) (lf 864793392700719162) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466531) (lf 16577511494) (lf 1466531) (lf 1466531)) (node (lf 137453853434066) (lf 129749620490266) (lf 137453853434066) (lf 137453853434066)) (lf 141304224768189)) (node (node (lf 4093878299) (lf 9297996768450533867548) (lf 4093878299) (lf 4093878299)) (node (lf 35738221977629) (lf 5903597689503081414664) (lf 35738221977629) (lf 35738221977629)) (node (lf 108203214782563847118798886) (lf 140752387571806) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211529)) (node (node (lf 1335331) (lf 131956429127724) (lf 1335331) (lf 1335331)) (node (lf 96718788228420168508112928) (lf 9395453964) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 1639378441399517228) (lf 3522881))) (node (node (node (lf 9740061028098481635332) (lf 131952669949963) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 16577036300) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714383) (lf 130851414065166) (lf 16040714383) (lf 16040714383)) (lf 16443416757)) (node (node (lf 14295670937) (lf 16107962512) (lf 14295670937) (lf 14295670937)) (node (lf 1466535) (lf 16577822828) (lf 1466535) (lf 1466535)) (node (lf 12913288357382309134366) (lf 792721500716531744) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 115457138711704186634747998)) (node (node (lf 34636831121423) (lf 1144037461124431900) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557073053) (lf 1062924286098096136) (lf 106115557073053) (lf 106115557073053)) (node (lf 66527500755045) (lf 891816085681651772) (lf 66527500755045) (lf 66527500755045)) (lf 3375385)) (node (node (lf 57727112241161) (lf 131956429242426) (lf 57727112241161) (lf 57727112241161)) (node (lf 9445602264933595545776) (lf 8560009903114404757516) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 69826438291503) (lf 3293521))) (node (node (node (lf 24740957888517) (lf 711654512695427100) (lf 24740957888517) (lf 24740957888517)) (node (lf 35737416605737) (lf 16577052686) (lf 35737416605737) (lf 35737416605737)) (node (lf 958549) (lf 1071934784022380558) (lf 958549) (lf 958549)) (lf 1153058410315284664)) (node (node (lf 14429708439) (lf 1080958478769815576) (lf 14429708439) (lf 14429708439)) (node (lf 8120639529) (lf 1112518863621029958) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918370892693662) (lf 8707908125872637149216) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 9445881518900173848766)) (node (node (lf 122608365592719) (lf 1008908582387138600) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228341791) (lf 129751499767816) (lf 4228341791) (lf 4228341791)) (node (lf 136904835899593) (lf 8560289158177139441734) (lf 136904835899593) (lf 136904835899593)) (lf 3375405)) (node (node (lf 1044931881915957384) (lf 138553499123836) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 12027736550504854511682) (lf 8560081960708442816524) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 132507192107241) (lf 3514795)))) (node (node (node (node (lf 548871) (lf 3391859) (lf 548871) (lf 548871)) (node (lf 59926672416781) (lf 1117024664419237990) (lf 59926672416781) (lf 59926672416781)) (node (lf 876635) (lf 8707863078881247084556) (lf 876635) (lf 876635)) (lf 2007251)) (node (node (lf 783713206245908614) (lf 123156577779752) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 7084346957107568115856) (lf 1071955128343183392) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 189124053745748) (lf 96762392346650) (lf 189124053745748) (lf 189124053745748)) (lf 9372081034554964132026)) (node (node (lf 32437673631771) (lf 9297915703657241051164) (lf 32437673631771) (lf 32437673631771)) (node (lf 1548349) (lf 5903588682303826657288) (lf 1548349) (lf 1548349)) (node (lf 15906676963) (lf 127556637229126) (lf 15906676963) (lf 15906676963)) (lf 9482770506747171700928)) (node (node (lf 106113677893785) (lf 7084360466799689891884) (lf 106113677893785) (lf 106113677893785)) (node (lf 70922862567481) (lf 8781713103371979554824) (lf 70922862567481) (lf 70922862567481)) (lf 1941739) (lf 3391803))) (node (node (node (lf 4764917767) (lf 3473791) (lf 4764917767) (lf 4764917767)) (node (lf 26941189316623) (lf 135798813491208) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436465167) (lf 6493974567954688507918) (lf 5436465167) (lf 5436465167)) (lf 8389566565)) (node (node (lf 792713258540826760) (lf 123158188392512) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 16443187381) (lf 2023504) (lf 16443187381) (lf 16443187381)) (node (lf 191323345469524) (lf 1062977062656868378) (lf 191323345469524) (lf 191323345469524)) (lf 141304224653501)) (node (node (lf 4093878285) (lf 9150449837458353291292) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311901) (lf 639585919246123016) (lf 68723839311901) (lf 68723839311901)) (node (lf 131407277777123) (lf 130857722298476) (lf 131407277777123) (lf 131407277777123)) (lf 3178765)) (node (node (lf 6912548903) (lf 1080981569990737966) (lf 6912548903) (lf 6912548903)) (node (lf 141300197744801) (lf 76971182866444) (lf 141300197744801) (lf 141300197744801)) (lf 132507057823917) (lf 3227975))) (node (node (node (lf 1188972293469052932) (lf 123158187761728) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11745419407) (lf 891811141905858572) (lf 11745419407) (lf 11745419407)) (node (lf 22549241934) (lf 8707655914397899292686) (lf 22549241934) (lf 22549241934)) (lf 974935)) (node (node (lf 116560313385106) (lf 131956831551590) (lf 116560313385106) (lf 116560313385106)) (node (lf 1368215) (lf 16577839214) (lf 1368215) (lf 1368215)) (node (lf 123710025162911) (lf 8781496943784004911136) (lf 123710025162911) (lf 123710025162911)) (lf 115457101795695841518534718)) (node (node (lf 52228882915343) (lf 1080956280149180446) (lf 52228882915343) (lf 52228882915343)) (node (lf 139100905971885) (lf 6936696422425988169736) (lf 139100905971885) (lf 139100905971885)) (node (lf 1621353597059760168) (lf 8781541995173441486908) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3277083)) (node (node (lf 57728185999369) (lf 131956429291584) (lf 57728185999369) (lf 57728185999369)) (node (lf 9445602263833815416992) (lf 96766418878476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 13503584176538181550126) (lf 3178845))) (node (node (node (lf 9887652997285959254020) (lf 837755302262030364) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1369129474381430824) (lf 417818) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5839151175) (lf 8707908115977032499214) (lf 5839151175) (lf 5839151175)) (lf 8523849851)) (node (node (lf 18143619768329) (lf 1008922874964770840) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416622745) (lf 122057803939920) (lf 12416622745) (lf 12416622745)) (node (lf 15101313184) (lf 108863462883376) (lf 15101313184) (lf 15101313184)) (lf 70927023841345)) (node (node (lf 999903581619609742) (lf 1080969474959999016) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8523341855) (lf 8707655911099364409352) (lf 8523341855) (lf 8523341855)) (node (lf 132506789159081) (lf 8781713137456840015942) (lf 132506789159081) (lf 132506789159081)) (lf 3440943)) (node (node (lf 11745468579) (lf 139654084493438) (lf 11745468579) (lf 11745468579)) (node (lf 127008023060679) (lf 7305757406889440149516) (lf 127008023060679) (lf 127008023060679)) (lf 132507192074417) (lf 3457383)))) (node (node (node (node (lf 1335431) (lf 3408249) (lf 1335431) (lf 1335431)) (node (lf 12685025453) (lf 630578718045208584) (lf 12685025453) (lf 12685025453)) (node (lf 1925325) (lf 8781695091172493295628) (lf 1925325) (lf 1925325)) (lf 2023603)) (node (node (lf 927837191354310790) (lf 1134999474738790440) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8855301943827497287824) (lf 12013928496) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1794139) (lf 103359462211610) (lf 1794139) (lf 1794139)) (lf 8658067565)) (node (node (lf 85232590957988797898440714) (lf 900814493943431196) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311931) (lf 7305541231908302716936) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 14898937936) (lf 16443613413) (lf 16443613413)) (lf 9482761497348356702400)) (node (node (lf 106113677861009) (lf 1008911881190506540) (lf 106113677861009) (lf 106113677861009)) (node (lf 35737953509409) (lf 7305550241306580729868) (lf 35737953509409) (lf 35737953509409)) (lf 1925347) (lf 3309885))) (node (node (node (lf 13355786375) (lf 85771571191836) (lf 13355786375) (lf 13355786375)) (node (lf 61027123585039) (lf 1071955126732570632) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449862223) (lf 8781370833098833657870) (lf 7449862223) (lf 7449862223)) (lf 16712114405)) (node (node (lf 1204243) (lf 1144019868133081152) (lf 1204243) (lf 1204243)) (node (lf 516135) (lf 16577708126) (lf 516135) (lf 516135)) (node (lf 191323345420316) (lf 103364830920736) (lf 191323345420316) (lf 191323345420316)) (lf 1153060609606910140)) (node (node (lf 12684861581) (lf 1117002669220626460) (lf 12684861581) (lf 12684861581)) (node (lf 106115557187757) (lf 8781289765007005958152) (lf 106115557187757) (lf 106115557187757)) (node (lf 128108608413863) (lf 8781541988576371720240) (lf 128108608413863) (lf 128108608413863)) (lf 3293453)) (node (node (lf 15503532199) (lf 9297996781644673400884) (lf 15503532199) (lf 15503532199)) (node (lf 106115557105825) (lf 1071933684510310412) (lf 106115557105825) (lf 106115557105825)) (lf 8855504637150434525356) (lf 3162443))) (node (node (node (lf 900803498022609030) (lf 15034024003) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 16040452239) (lf 1044933529236733964) (lf 16040452239) (lf 16040452239)) (node (lf 14430150867) (lf 8560136005003482988558) (lf 14430150867) (lf 14430150867)) (lf 2023639)) (node (node (lf 5838675991) (lf 5829873772398985314328) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 96765009854512) (lf 1515577) (lf 1515577)) (node (lf 122610245099679) (lf 999887084515360800) (lf 122610245099679) (lf 122610245099679)) (lf 141304358887615)) (node (node (lf 86441664369572614550798358) (lf 131956429013022) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9298023808194401632412) (lf 8781370829800298774536) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136904835916005) (lf 1062952873400860732) (lf 136904835916005) (lf 136904835916005)) (lf 3490079)) (node (node (lf 128104984289447) (lf 1117024661869101120) (lf 128104984289447) (lf 128104984289447)) (node (lf 14295867593) (lf 122055186694156) (lf 14295867593) (lf 14295867593)) (lf 131407411994799) (lf 3293533))) (node (node (node (lf 112161729937549) (lf 1116978479159509020) (lf 112161729937549) (lf 112161729937549)) (node (lf 106114751783081) (lf 135802974158874) (lf 106114751783081) (lf 106114751783081)) (node (lf 103367511432038389123694614) (lf 846764694902669338) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 8523833435)) (node (node (lf 2214797321) (lf 131956428963864) (lf 2214797321) (lf 2214797321)) (node (lf 16711688377) (lf 135805256138832) (lf 16711688377) (lf 16711688377)) (node (lf 6913040483) (lf 129754184122416) (lf 6913040483) (lf 6913040483)) (lf 1729453183866994752)) (node (node (lf 35736342732825) (lf 1080980470076440616) (lf 35736342732825) (lf 35736342732825)) (node (lf 17114341567) (lf 8781496930589865377800) (lf 17114341567) (lf 17114341567)) (node (lf 9150666052579047833768) (lf 1071978764487606352) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3260721)) (node (node (lf 15772115117) (lf 1080990368634028116) (lf 15772115117) (lf 15772115117)) (node (lf 1035941177416278150) (lf 891789697402585100) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 141303419347121) (lf 3391851)))) (node (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 15906349229) (lf 135798813048840) (lf 15906349229) (lf 15906349229)) (node (lf 128657491869900) (lf 792711602964217870) (lf 128657491869900) (lf 128657491869900)) (lf 1859795)) (node (node (lf 88520417992841) (lf 864786795630952494) (lf 88520417992841) (lf 88520417992841)) (node (lf 417827) (lf 12617932860) (lf 417827) (lf 417827)) (node (lf 745499) (lf 1062958370958917658) (lf 745499) (lf 745499)) (lf 8389566525)) (node (node (lf 33537319477275) (lf 7084360458003596869660) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064438813) (lf 8707493781512778776584) (lf 33539064438813) (lf 33539064438813)) (node (lf 61029942616135) (lf 17180917840) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 8265006124671624773784) (lf 131954818514988) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 96718788228421268288241712) (lf 8707502790911056789516) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68726792478765) (lf 3408193))) (node (node (node (lf 13355901063) (lf 123155771842588) (lf 13355901063) (lf 13355901063)) (node (lf 11879702695) (lf 806232303625043980) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 9530114062) (lf 16040714439) (lf 16040714439)) (lf 16980549845)) (node (node (lf 14295441555) (lf 123159664787542) (lf 14295441555) (lf 14295441555)) (node (lf 1515687) (lf 16577790056) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 127554087092256) (lf 69825364418591) (lf 69825364418591)) (lf 70927023824991)) (node (node (lf 18144022454287) (lf 9150548916650155622428) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021045) (lf 846751500763086856) (lf 139100906021045) (lf 139100906021045)) (node (lf 9076843046387410583718) (lf 1071953475720052784) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244303)) (node (node (lf 8486285992611741450374) (lf 131956429193268) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 141300197695665) (lf 6936696424625011425292) (lf 141300197695665) (lf 141300197695665)) (lf 1957999) (lf 3178833))) (node (node (node (lf 106507) (lf 131955757334595) (lf 106507) (lf 106507)) (node (lf 1450033) (lf 1071933685114978316) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 8781541969884674048014) (lf 14430134419) (lf 14430134419)) (lf 113643749955258445950943288)) (node (node (lf 14429659287) (lf 1008898685708599320) (lf 14429659287) (lf 14429659287)) (node (lf 4362543145) (lf 1112497972228702268) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161194702) (lf 1153009474127659040) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 140203773386943)) (node (node (lf 105014166282383) (lf 9297933724652820332584) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592303) (lf 108860778528776) (lf 4362592303) (lf 4362592303)) (node (lf 132506789404873) (lf 1044943972181082182) (lf 132506789404873) (lf 132506789404873)) (lf 3277089)) (node (node (lf 128104984289417) (lf 123159665246294) (lf 128104984289417) (lf 128104984289417)) (node (lf 15302492360) (lf 140746884644876) (lf 15302492360) (lf 15302492360)) (lf 8855513644349823500462) (lf 3244383))) (node (node (node (lf 9961448981879698046982) (lf 1116979578671136798) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751766697) (lf 10737836064) (lf 106114751766697) (lf 106114751766697)) (node (lf 1108007568553951430) (lf 13288128538) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 16980599019)) (node (node (lf 10268893321) (lf 7084261378811794538524) (lf 10268893321) (lf 10268893321)) (node (lf 1531963) (lf 135805524607056) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 12617121852) (lf 15369789603) (lf 15369789603)) (lf 141304359002305)) (node (node (lf 88521357631641) (lf 1117015864165466152) (lf 88521357631641) (lf 88521357631641)) (node (lf 12819226783) (lf 999873890375827464) (lf 12819226783) (lf 12819226783)) (node (lf 7315742819) (lf 1071986461069115472) (lf 7315742819) (lf 7315742819)) (lf 3391797)) (node (node (lf 102266259734690) (lf 131956697989220) (lf 102266259734690) (lf 102266259734690)) (node (lf 13490512009) (lf 8781541968785162420236) (lf 13490512009) (lf 13490512009)) (lf 1153054011731837104) (lf 3195245))))))
set_option maxRecDepth 524288 in
private def p31810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d845be87e30ef23ad276bc0310132024a6b6ce85085e3bac34d842d1d2e2c5c2138e950d42334c6b78d7116fa0e4436a8ed71ada17b42138ee984ae3ac276bc1cd1ce939f673984548ec739f43b14ed58f923b1e3cd87629d47398c20f4e8784ae1792731c5930b22189258bce85084e102c2048ec31dd23a1c217842d0856398c7758ec70d363b5476b81610daa3a6c748841d162e00740358731103e1c9c72c8ea29daf102c2048ed69d3705847304e878d423582731ce851dd23b0c12f8427085e398c1c881291d0e1cdc39887e3103e1de43ad826d045a3bac74d813b1dcd3bae3508c5c9dd31a845fe4ee7872205ea772c207002e025a771c26d02f608b409d80969dc335ac6b184371ab935ae216842b1ad53b7e2528593083d3b760d582069cc313ac7304edb8dbe139276cc60d0c321ae276bce591ad13b562058409180239646b84b178816102458b8e5916f93b4e36a85e09da318d435c4ecf85ea0f12766c10705a93b0640e87491d820452765c10300ad3b26116838504d93b1e20584091ade39645ff4ec588c612d2742ce851a153b0e106820b17f91ce63cd87389d0f102c7434ec185fe095c2ca8207002e024a75fc5ed0da2178275ec8090ebd3aee40e8749022a095c17f8eb98b2a08ac1014eb7903e1f4275ac26d04e208b40e68d6d1d6717b4758c5950bc13abe00b8e8c9d5b049c2594eab8a0e0f8a754c03909053a9e04d8ea584ae0252742ce971d093a8e12b80970bc2007c2f6804b039a35b2750c8011d3f37242594e9d8b2a107a74dc095012e3a6601880b49cc7102c2048e629d2f33f41068d109d2b00c404c80909d2704b42594e918062027c0484e8588123a142d387ff1d1f207c7384e5b803a396a746c3351d170bfc744c595040d3a1e094806c9d0b35347428127193d3a1620384b31d071f5440487c508a93a060368e7f8e7239f63cd87c908a939ee4cc8071116939e66a886d51a9d39de00e806a9ceb11541388e739c8e1f1a738c7c108a9396e2048e5a9cdf195c32984de9cdb0b1c310853c9cd701a43978731103a207c3a48727022600340254e698146399e12680929c9b05847264e65803a012a731ccd31cb22f023a7c8090e9d0aae2f885e081b3045408b80d905560562730c6d509c9397e35386ad0c49397601b83ff07ed396e729806a9cb31a84108812f0b4e366c0364e5790061f5a1d7c3af07820b5272ac2a9054e006a729cd9b0b4d394608480569bab00740e68dd49c9f14cc1fe83f69c9b095c04b4e4b84ae024a724c1251269391e3f187789c8b1f243ec844d080e12c2721c42500f506ce6cb82d507ee0fe40d9843d0036117c2404e4183c2041c02d4e3f82b6057c16a48038fc6200a273c42300f5138e273841909c538f620d841d09c1038e07184808f07194c1be87828dcb194c3724e3b824a2ef23dec7bd082138e60358e37889a38d639c879b0f911ca640a87288cd719443354e338e7a38c640f87fe9b7319446dc4e0b9c160a6a383c2fd1b710f361bb870707990c1614e810f060938be16082bd02d1209e41488269c5b12840a781129c570b341e64e299b3e1cba713c7af102a1cfa712c7db103a1efa3d3c7a70f5220923c0c8190f011e36414878c8e3f1e04181871f0f212cee0928b3a9c4706dc29f450b8a161892710c6510ad21992702c6511c09387e30d86b49c3b0e042ef4e1b83a236ae15c8dab0ec937960ab82ab857237943aa429b85360aaa70cc6530cfa1b8270bccf51a06082c5ec416f8c7a1ad20b5c16b059a05ba70ac1791c271cc4708c81f0eb51c8639087a68fdf20343f74e0f8ca218ec17886649c1b13f429f4e0b8f3e1dfe411877e8f071a2437247238e461e0c15c47eb90521faa704c2b91b561d1a703c1bb0ba61502702c6350cc9380e33e86249c0304945a14dff81d60b526fec2a50ca61a2431242b385460aca6fdc67306070a7418146bb8cfa1b8a35bc6bb0c161ada6fcc65701be115c2404df78ca218dc6ee4df58c7a1ae46f9c6190a3128463288a109be318fc35c4def86be0e961d28a13857236ac3ce48f38ca223ca1e7c6550372140c29e43cb879e0af41e54a1185f618e433449d793ae28443778a129bdb04c403a47f5818a01d20c3c2f5030e042a1dfc3bf075a0b5238ec71d0fe907ae17981eb078f0b2c1e34deb85ee19aa6f4c2b91bcf1dbc6f2c8190f0d37863288de09bc7108c03b4de185f619aa6efc0df021507b60db854083cf079c15f81ec9bbb0bec33448ef91de23e26edc2fd0cd523ce17e866891df23cc24388ee9bb306ec27e853c9baf18dc3314dd580d6374e1358dd18e62207c3ba4dcf8122024c02c805701ce0dfc17c8d969b9b09142ef4dcb8e6a372640487d49b8f11643124dc58b12107a6e1c1030195370625186249b7f00b46dec2331b6d01ae02f806a9b77009c0254db98c6a199a6dbc061010536d612180929b67077c02c4db180b2015c6d7c2f903c936b6411880e8f5720743d54dab90521e0a6d4c0171b4f14cc1fb4da5805a020a4cec51f1339368e397873b903a1cea6d0c10105a9367e40e87489b3b1d2c40f873c9b37200c3f187369b33110c2f14d978caa06dc16a4d9586fa1a241864d93888e025a6c8c42307bd363e17a8197021536360dd85429b1706dc29e4d8981be12020ebc1dd03ae0b526c3c4f70a4d) (ReplayFast.packedGroup 6 0x37620f6c65503d91b8632986e08dd3194c37446e38ca61b8a334c6510cd1199632886648cc7194433146e78ca61b9a333c6510ccd14fe32a853e9b1b19546c645438caa150a6c5c6551b1514f632a853c8a8319542a04da9887e36a26c4c6571b1111fe32b847e8903195c24044858cae121212cc44704b1185e30b8e6c8ad315a46fb4efd81462e9601e84411b691f8640487e08e6301ac398881f17493bee21f841e84ef028c0818bf103b6075471f827703393be612382d490171f8c4054ef78a1a14543124ef5880a0f7a779c6c10b99399e2238e6684ef38fc05183ab04ee0b5401c808e9de30ef47754083805a01841e887270e7a1eb4024804b0102020c1f480d706d606b470d4eef8d060812775c0331dd53bb61d5824b052d3b0602f8ec09dd700d416a4e1b9cca01241728e1a9dcb141c2a6c51f0a993b8615c878710323b763b7823a9da312240244ec1803a3b02396c79b0e593b2632d89e49d8338dc0344ebb83be0172757c595048a0802755c4071d531a842594ea7804e3992752c0f702f93a6e013840a9b5b0ae43038dad0f09096601d825901253a5e7708431086635da0f0c1e105a91e2e15c87a90f153a363898ed10e291d2e40f874a8ebf0134395c72b0ebd3a062cb8edc9c230b5401d824f012d1f4670887d098ef31dc5df8121175531de095812518ed39ae1078bd09cb707340264de78e4e374640f87309b2b00747544d5b854a36526acc12f024e2ec26abc6870dc9355635085a69aa700740e6806b1ba209c26a6c01d1cd5325e6e8826c98ab094c16a4bf1806201525d2c72700910c36152837b06192bf60968afc96eb095c6c94afd825e049c5d24af98812101c74b47ff872222ca3f6c6190b2614fc2f247e7880e1a6c25947d5854a0c323cbc2570b2a0802241c65709051dee1c8826c8ef31cc440f8727081703dc02440d98b321892027c04f086610d42188429084e353406c8c551aa635640b0840b0ef210a40928c968817013c21480d9084e353421a8c550862354c0b084331ab2355c20587799d4e2fc2205c429084e10d462a84311aa605847488b75004e10cc6ac840b041e007472d806d0d221cdc39887e3103e1de439386971ab613ac36a8e9b009610740e68d551d01036602780d9085210d461f40d99a9a013c21884290ef603640b0812719450366213804f0852353406c809b08661dec752812719511dee6a680d90136013c21984310852109c2058409080e1dec09d81611aee35d46518ee50d42169c76087fc8ef7353406c809b009e10cc2148427012a095c3bd479590321fb23bdc409080e35fc1068e9681b33534027843108523b2406c813b02c2328c7728c030246097c205840700da3aec39747498b2a080a06cc04f085203641c5c12f024e2eba1c3c79b0ef503662138d4d1d22013c214840b08120e1c02784291dca10c406c8c031aea1a8472d40d9809e353406c84291d923b94213840b07162bec57f8c0700da1cdc3f187790f2e09b41168097002e00ec01c8e8d0d3636041d78eea8717013c06c84291d923b9421384090d42169c3ff8801103e20243ba879504da08b4757809681b3109c6a68e91009e10a4205840901b20e1e58c8e591705036602784290862102c20487e7009e353476484291dca109c1c3838b07260e140b884350862102c2038eeb0faa2be457e8c07003a01b43978731194e207440f8de70e921c9c06c81c31b751f566a6804f0852109c20484070b4e1ffc400881f10121fcc3ea8e5b096a118c60584eb0daa3a6c20a84a51d561ae431e83e29d571c4c38885ed0cb230140e68eab0aa53bae214840b0d221a846038d81003a13ac36a806d0e261cc42f6881f1af61c9c7544ee5841a346a764c42908663472759c4570c493a1628385529a9b013c6a68e849aab17b46aa4ea9839a36ea742c42919fd203e40786069a9b013c7428d4c9cf739ec4984ea18daa3aca742ce85041a1024203812d1d2f1a8475085a69d0b013c2148cba9bcf0bfc6a8c2570b2a3b923f3cc031cb235d23abc7e70ead35362148d1a847b0ae46f3823c9a972df43124d498a0e1692395c8090e55351e07b804c95bf050c3b0c0f702f1013e3b08d4d1d0a351c2158e971a921a5c6a8804f15be13ac6a54e8f896239e675b87c095bf013c3b08d47085a10ac6a48d4d1d0a1a5c73c8d51085e314c6a78e9715be109c6a5809b02c23a6c04884e309463aa26a5cccd0846352c7478409080e1ffc3e885a509623ad62838d8f88c60f8a6a5c12119292dce3ff881f0f81013e3b08d4d1d0a1a5c6a88d470856352474b840b17de2dcc275804e96e71d846a38bef085a10ac6a48d4d1d0a1a5c73c8d51085e314c6a78e970d22109c6c781611d363a4420e8b73003a01ac39b87310fc6207c3bc87271d0217b46a581cd1baa012c116801f1b253a063898ec90bc1363e5f7840b009f33340958e80809b013c000804c9adb363c17a8d69859a0f120c3c0dd030d1f2e40c87ca96fb165c20f4b178b32165c31247618ec2342a573c749103a1d623b0cb171d0a109c217842d08563bac5be87610d361a4404d8161012a024401d80390d422b9c5728d6f1ae20ebc12d84eb0daa1c440d182fd05a92df63508d688ec33a142178eeb0d3610b474b8b17084e35b409d86a119a635bc6b88391025a1b5412b8ee71dae)) (q (ReplayFast.packedGroup 6 0x3c0281dcf7b1ff21d143ec50398b32107a81bc5cb10161d0a81ac13f1e0940b604e902ca067086403d503188e22782817c423014e40b610c8076a05710dc2e550278062028477c8d87204d40a623884c2a04f041c5f8502581ce121280ac031202907860ec81e0a04717dc2dc463d8c7a1462810c4370f0d407e08e84a10286130c3ee87df0e961ebc089901d801a0fa277cc0911df2024a62ac24f18a9406e2448178a03305940b382d49df30dfc77c501784ca256a80ac0a11b69404e3938e9a9e973a6c01384311e951c9e3938dd11e19404605e847908c1403e3c98606a01b050c2508112a0170f3c1fd5009807200ec16a4f1188663c42803cfd5083d2b9e24f813f02262b9c0bc500580421de2801c49f027e3d8c08941d38e461d940e950018bc215542f24fff9d7a1d027fec0ff05a93fee02082d49ff310e40a480809fef00b421a813f023a368e0408da300d13fd62be85a49fe703dc7604da7887e369a7f7c4251fdd3fc604d8dec9fdf088403d4fed835614127dec63b1f793fae210851307bd3aee0558eba9fd311c47eb4fe785e6079211fc23f04013f9621c814f01093f8e341830c9fc305842228e909f9311c47bd8fc91fad3f7e04f844704b238fc7484fdd813e3f6e0188e4b888e392a7ecc2ed056539a62238e689faf10cc28f83e69fab16347e9c58b0c493f46065864701993f3e2dc841f0d22125c25a4fcd87d608b428d85de9f971a442574fc98f5e1f4a7e3c257040d3f163c487dc9f87108420f4fc18cb61bd27dfc21b0b6d3c1e2c4843f0bce3c1a7d4c4391f513ef617886669f7702f42304fb9815e3ed27dbc5891df53ed60f3888a9f670fac7138da49f63163c10d82009f5f118c7bd4fad81463b6c126825902be056c71f81d7077a0a5a7d5cd951bce39da7d4c14f01013e9e2c7821b1ed53e9621280a51f47088403b4fa1888e3a527cfc79b0f7105fe04f803102fe057c0ad8f9d9b0e0152355c6ab0c493e6e0558f9982063da27cbc0a91f2b089c6f14f938042012a7c8c72f00dd3e3e38b87150cfa1ba27c6c0930302025a288c37d0d121ba2285c5110a153e2e27e853c9f13104c20d85b69f0f1fbc15c4f85812200e416a4f8388ae12027c0c5890bd616da7a0c43b1e813dfe2c485e70b6d3df605b81169b43127c08b4109821236827bdc49909613de639c80689eef0de43ea4f7589863dce3f087b09ee3108428b85bb0c7e0f8a7b7c63f0d693db63d587249ed710842fa85130b6d3da61ff803700ad3cfe2f688110daa3cfa26fc6d509bd3d9e346830c9ecb1cec0404f638e9e1d040404f618d2e16aa7afc0a91e8d3d760528dec9eb714cc1f94f599b6e1d0c723826a9eaf1f547404f5587ba3d4e32185189ea310744084f4f8d2e169a7a6cdf907e93d2e23887250f560fa27a4c0a91e853d1e10c80729e8b108c03a4f438432378a7a0c0211b793cfe20e85da9e7b04940364f3b878602ac0d14f3987fa0f8279bc0ab03be0a5a3cfc3a10f1e1e7a79ac5e509c6146c23683ec9e67110401e822d012d3cc624f81149e5f11a43124f2d89da0692795c79310613ca62d38f27881e12ca792c3fd07b93c8e31b855709fa1462790c40307c13c7e36a87129e3b04046c34f1b806e0ffc02c4f139b3e127c78981129e331e1441646478c8e0aca78bc46309613c566cf849f022e3c4e00887869e23147c1f54f0f8f260c0a778c3ab1de13c3600e80689e17040c02a4f09887e3c1e29985de9e0b00840404f03841e39da780c24d01293bfe07e810505a93ba621f83f49db7028c126844701293b0601080489d7f00846db4e97888200f47254e6d888200f404b41bf8a6a06fa735c06b000236da730c02d1c9f11c41f44e2d84663692711c14f101a388600680809c3715f411985cc9b9f00f43d44d8783aa076c16a4d6b805a0fa241ac441007a0242419c0210e5e1cec6db482985fe208e2238d509043007470d481f8062373a3f6c6130fd920762148ec0903310a42274815841a39aa3f3c12d0fcd204e2c98ebe9023110c730480f88863b6a406c0631c5920263268d868a531934294452b8c9a14aa296c64d0a59149e326852686030a7418044778c9e11da32fc6490cbd1b2e32586ca8d9b192c36646c78c961b1a367c64b0d9d1b2632586c887db0f441f6411980c6046208bc063022d0456031811487cf0f441f343eb87a20faa089c06302250216030808480ff018403f408180c202021f4c3d107d101a602f806880db017c036406f80be01ba3ddc7bb1d2d201e2238ee88f7710a46b547a9887e393a3c9c7a90f251e6e40c87ba8f0b20643c247998f361e623a2c79b0e891e2640f87888027207c009476b901a1daa3fdc823101d1ede41187b68fc7208c410478f90461e3a3a8c8290ea113ee3f184fa8ff31f8c41a47f7901220ca3e6c8150f991ebe40a87ae8f0f20743c34719903a1c623f4c81d100d1f6e40e87da8c0f204c30347bb9022181a2c3c7fb0b0d1ee63fc85868f6f1fdc2c344fb8fd213ea208c7bb08211e263dc84108f0f1edc20842b98f120ae23c2c78705711c6e3c282b880271c6c00947198e32004a6d2c43500c23692383c6510e0d117e32a8e2281c7117c07146bb8ca61aea706c2fb1c41381e32a8e069bef19547064ddb8ca2376a6ebc6511bad37ae3288dea9bbb19446ee4dd98caa) (ReplayFast.packedGroup 6 0x105485551798d4215f47294529853a0d9c3c544f7835e13dc294434986921ada8bbc447007a14e41fb44e1886a13828bac0f720d145ce41686ca9f9b00b439d87ab1f9a36da829c09d00ee104c8294079884a08a403c5171872209c28b7c02708e23dd41f4516d893e0484089516b825a45a624c8ea8a093100c1ef4d6b89321f6c39d8ff90292007c82444e18f561cec0168d6b010211b42705167804e0faa8b2c20f00d5458e0959012a2c302440d1803900760eba8afc0e709013de62598f790fb145760e68e64a28f03dc8a3515b813645660b08834a2af1abc2da5155906a133c45c51538256441e883806c9ff700fc7fd51518c760bc4159514f88460f728a6ce351031452e21983e8a2930064067510f9d7a443a7adc03d08820fd21e4c43f1eb50bd617a83c8a28f013439487c308a941a6010842f1e0b4264024473180421cc24ccc3eb20f6113a4cac13b1b25264e21a8d6a931f053c78249158c7e1aca488c48320d21202195c64905d203543c240bf817e006a18fc32b06620c7c4d94327864e263448883111229263619383150636263a489c0210e4a012a193c913131a0c9c4c94991a28e26644c883111329451e8a38993063a263a8a3c31706522632398c01d0e6145166ad85e0a28710bc6db514184a2095416a513f8a1a14bc7f64e239b3e1cec21c8e22a27b113c3a787c4a27717a4864513989020fea89bc53907f544d632a86530bc944ce1088ceca26333dc897c20b1a092796070801a93bf0dfc1bd8e8891d7277c475848b13c937be13281ad1bdd44b6217808488a710ac229512b839a2d9a894c41d082a17a42d95127885e3122892c41d0832448e32a86530bb54466217844ea22f00fc1fb51118042432a4fdc26d20de36924fac73b1b4927c66ce880c91df23bc4f889fb091227d24f8c48d091627c287dceeb00b5354668c8e7121f632fc88b8eb71aa2446287dcd192222340c0998e7f21f544862be842d0f0d4446642849f222e108c5ec84211a52084474fc6a100da3a7c39a50fba22e44442108d2908462f6455f8abb00d201b400e820f16ca33d408183bd21f5446e71b8d18a223108c5ec90f3222232fc88d8d51223f1f0488e42ab8daa0aaa6a8c4211a52108c5ec805f1a32104c6e8874b00d201b400280090b3e321424f8113022e1e2409d813f05fe10b46a88c42a237447488d87c0a23b115468c5111a22210846948d1909d634b434b8e7122373adc88cc4b3093e3212888c4211a52108c5ec8d191a4210ac24c9117207e12cc71b9110a22f108c88ad0f317b1444e09d846d098d444602f806900da00242cf9089a1121142887c7c508a1443610785a689c304ec270510b9c42044a884c125093e044a883cdcb096135466a88d2aa20b04846425103893210ac3c45101885e3c1287fcebf188543f601683eaa1f702ac0d250f9a1d639da87bc11d041e01b2872cdd10e76439403450f581ca037402b50f3824a321217cc2f903d1394e729806e903f0ffc40f50f1844243be2c78204a1db1a8468147998f321f6280fc43108e2407a1dec10307560edc1de8fd11dd602ec7ce50eb803a008475f80811cca01241b580d504c206b441050e9820e439e15680ca9f3b02ac7ce50e580020202871c02707d140fe73c84509bbb109481f45bd888e3b5a2b8c5711bb916d62da84170b7943862e98681837614f233fc67f0d02107a86fc36d0d91437612d815f0129436e20080371b4d43662b48a1107c1435e38a87130c6a377223dc61f059e11ec2a1437186e21f5286ac03d0882024a869c66f0d91434632086830faa0af415943a186c20e82867c42b219b112c71284c0a19710bc227908b1b6d43262c485b8a18f126425950c5800201a2861c5eb088e177a860c42d089d42fe40c908b1b4942e628f90b89b331b546cc50bd804e42ee85a8f10a173153c85bc71d0f6542d683d8818a16704ac858d079089942be2bd86910b7142b63c387fd0b4d3eb62f78faca15710742db50a980720efa853c4691fa94296845844ca14711ac79750a19c6e427e00e909d825601a284dc7291d35426683f844c9ecb177c71ec6d509ea38f226fc44309bd1c967b28724a12f049424f84b0a12b3f4c32885729fa716f42db867f1fa5424e2898f7ea12311140b08090a11f0f0c14c508d827e421621790850899422e3a287c8a1131e1c3df5087815237b2842c7bf0e763c12841c13f010142063df844aa0ff1cb43e4507d8daa138a83dc7af0f8541e671a8068a0ef39e425b507596e620626cdc01d0b4a366c0355073803a206471a806aa0e3127c3c44edb82c23b6a837c73b0ee541b627f84fd00360fe41fb843d01c541ae29b82d4a0d310f41fb50678e76413a832c01500b5418e2c485e0a0c319141594fc78b2a3f1a82fc50720bb1a442dd505b8d061f5282cc0ed019d3e8e2128fa2a0a7027410c9052a0af3be482ac1650121414e12180770126105c00b8200a073129481c5051894a128c81e504f805a10d404044118f5e1042826c59f0965412e0a48439005a11c426187e50e8a3fe27f5c4031fd54126261846d07e9411e21f8ea2a08b08cc042481f888200dc1fb881f07e936f621d8dbca0871a5c25b50418a7a0fea371c68906fa1b8a3f1c7e30d4540fe053822700ed284e509839ea05b108c816503d8a1e145c3124f01813a))) (q (q (ReplayFast.packedGroup 6 0x45b2945c4ef118d39ce2278e7304d501ce09b8072a51303fc05d80cca50f00c45ba528580020fa2941cbdd24d22e9a940c47124c52586133826312c11dee106877aa4ff03fc05d80eaa4bb024c20d84450036081c04780e181c2497293ec14324ed41ae2008e4120d60fda93dc4ef13c549e662a8e6c9e6704ec7995277823e3b9a93ac16704b639b2929c44124a535561068d54a4e7038c00d4e8b9d160462937c49f24dd49c636a85ed100d42b62be90aca4c349842d5526f824212c2936c25b02ce364a0dfc1a9037d49ae1cd817aa4d3018c24f844d24cf44843df5265889a3c4c3df526382861284261526184e238c43ba45298a52181a926c0632499497e1ba83c4a4bb0dec0b6525b825a45ac3e88ee6a4b304a40bd4249849202541ba8294a0ab00e482a5257893e049425952558ca6195c0b084e89df300ec77c52538caa195c01e83faa2f3028c124815f011d2d1624f8499168918760818bf081cb028c126923b21ba162422385eb0bc2039414a861d07861b927dfc58f1f7d2796216842919a9091e4f280a121aa09241238835088200c48bc8bf11caa041c813923924a319541fd49e583b6077c05090d50492091c41a844123da00c472a923907f619541e789e4a49f04ac7bd5231882648c2926c4a10f0d492e24f84991945415e22280310142415a08ac4a102860452924c58f0486080a923c12518e949162c785b2a48704ec35e84c4a48300c404f8eca9eef08147bb8200a47f105420e85baa47b1f04229523b888a058404a50c3888a025a7c2ce3f1f09039612684470b12430c73385e105260a5404a80e507060bcc6cb52398cae039c16a523782663bfc0ce523585260a5417981e886e31a0c1b8521d885a4282779c4371de5279601889e51b0d45e607f8bf0a2df48143df4e258812389278ec0ab1e3941b610891789bdf0b7c6f746158c2a41b2801c12120052b9e0908ae69e2b018c78a4f1380c63c4a6f0ce191bc139ae2178e6a8e4f0494393498d886245ba18fc31f13193cfe2218f3e9cb3017c72c4f6d82423db28edc4eb23b5398621a8e60a267083c899512f841e44ba861c24d218513ee1ea84faa1fb087c90e4549886a43f227bc54909ed44de21f9136a27f165c89f50d1867e434286ec44721b93c062238f00a3d30d148f4523388460f8a7f6c5971fd9038e32b80e29c1b18dc7065231883616e26cecd9d023148be1b9825ca45b163c2dc522b8932130a712c4990b8a114c71284c4a453091414a429d85420a746d04e1d9c3a176a913c4fd0ab6362a912ceff21cd488e1ff83dea42f01ac384cdd1242d1c1e3848706a44310a48b34f1da442015c78e8058a44300d401981091b0e017290fc217060e09040ff521d8b1e0c1c10151d988e210c42614dbf805a10d48ec8dbea437083c90cc44d1c6a473a6d9c4031b65485e3e09118a42b147c4674ed19da20fa2909c5e3098948461b581ad01aa2082907c46d092548367de8578a36b07348da8732a41702747335209880e1132903c1e7112518e631c86629bcf16542f78dcc9b2b00746ca8de722c948161e8849908621e1a901c42107c548060138e4ea3ff009c39787ab1c9d47f625891fb885640fa8fcc125220d47de2c78200a3eb10e46b551f387fe0f728f8cf67012d1f960a4843909321f928f7c45708fd408624c9020a3db00c40508e66a3d7125c74e4f2b8fda1f522f1c3690cf20c0c79586c88bbb178c20d85dca2d344843e791689c9f10c47274de18dce1e0c1bb835698ef2bf463b42e785ce197a2b8c6390ae118c6318829a8f4f1e9c351456d8ada37828f4c2eb0c83190415951e78e160bdc6dc51e58c6a198a3c0c7810535478e1c086e6a30b19bc3654f9d82ba058c7ce4fe58242463a3a1c43b0e8538a68458fe48e4f127c8c28e2900d918ee00e80210e4e012a178c63b05e14786014802b0f090bc617886689f9b10d47e651df8bee1abc2dc50f586fe015c02c90f5020e06d416a51dd8cb623228edc6d902c613928ecce271e211f963f284c2a3af0214837826ca3ab39cc13651d387261a6c37b51d1893240a28e7c12b00d916f612b85bca39b09ac16f826ca397082c8e4c12f00d9471e39d87bf103115be02b856f00a947162178021039a46528e1cf410e7647063df90c0a37f007403591bd9ba21f04860498f807a006a03fc439131d011e023826500fd46ee7638ea49efb0bfc7be51b987223a928dbc7c3236b1ca46a3507f804e41fa8d9c441007a20d41fa813b08da130a83fd07f103146c66e8874b00d2001480651af8b2a17928c0c03d0f8e4604405840f0b911d0e3a18db6a35b00b478851ab885a46a634d91a78896469673c84b2a34711c445f51a18052051404047258e4a01228cfc13b070a05ea3a1c743101617328cec017079e0fda8cdc43322cd466601b83f68fcb1f943a28080a32f10bc010844f20ff41fc0255195889e41fc7324ea7903241fc7534f6d893e04fc08a4dbb804e36ec7b68f10a3270eec8c8c1330349463e09f817b0eb61d643a5873b010a01fc203800d0225463610e813500e5462e0968ee6a31304cc1dd8358a30f02ec07f80cea30b04940894dcb9b9601b28c1c4450121460622087c70f7e202c3ed84c5098204ec236809707f608b428d85cea2ff064c0c18834a2fb025c0c58092a2f70eec1db8600a157) (ReplayFast.packedGroup 6 0x1bec3fb87c4a47b440c91e533390064cf2994c0a116c14b0e34884b6a55700749554b73a1822dcc9995249a58648028f6c58f1f85468e2fb84f4a04f127c0909306a02b0f4424c84118822480278cc69726512ade1dc8716871b1a8425b417f871a3c62050c17f014247b456740a182fe494c553817f0142405455b40a1a04e02840188db302fe4e1c55f5027955e05fa80fc7fd1fe905fe0188e5502fd091e8168bfe82ff05fc12380a123da207c689417f848e47b4813901f234647b40508247204e05fc80f938907ca1eec924928fa05a2f2a924d28f23da49229c4c3e50f76302466e8d7700e633fc3ef8ca8a03f409c12391ed1a4a05fc12391ed1986407c64452ff8fc24e3a924d02d176d468e8168c10848f091c5e0c0311ca9091e816824684ef3d1402b80c5229d091e0bf91a3204e091c686817f2346091c050843704ee2f049c68bad0286048422987c10f7e1d2c78981150afa0bfc5fe91798436492213bc17f2346091c13b8cb9048e31fc83cd079000a4bbc3a787c5218109de0bf91a301424e220bfd027048e00c405091790c3a09dc6c381db02fe4bfa8d1d02723462f5c81391a3272232f29c9c4871fad4e4681380a1006236cc8d18d21272243043e087bf1ba21eac788800121394e468138d172347091c25c80310142090c0479025097213bc8d15079a0f2114a9c7c7c508a54e3640f8bf6a71717dc7df5389903e342a9c3cfe925871ebc9615385800242ea9c1c47113f1037e06f8484a6eb2dcc7fa4073844601ca3efc4710286498c250811f0fba1f7c3a587af26ea044a82ac44520a940562229014a703090c7d8537f885a10ac608537d8256491a98fc243263d387e3078e1ea273188c30b9138a6b708949ad4613844a17dc30950d18d0643443ea834301954d6e2fb935aa6f713bc45c5379899e12029bbc21704012cee0958b3a93d327ac4f4854b12e50d361a680ce9c43146c6e6410d827e38848b64013821a004a9bac00d1c9d3bbe0928e229b1b3bbc7bb49218652248214cc5f50b6a16dc7c082990526162c8f38d8d0ae5063600c9149031a03429b9c21b0b714dc609983b703494dbe34d90c6a6db050c6125157844a455a636c42d18d94dae34d84b68ef304743bc4c79824a31e29b4c40107e9090612090fca6cf10bc8505365826621d29b1c125190d3e262fa8f88a6c3049459e535f824a30721dfc149209d0bd61df82f4a55f146c957505794ca36945525027a0ae111416082bd204d4d7632a86510aed4d6e1dc82989b9b16546e653598bde0914149535783ae0a4a9aac22d0bc14bb615192eca6a7091474447798ef201a29a8c5f1269f1b54758c2451d614d3608e8c80a69717e49a253499c2601a29a3c2431cd94d0e9a18eaea68b0ee414852999cfe427a309c3b90529182630486130ca64a629a1c24d1d12201c10b868906194d0615282a7040d4cfe96f880b267b1f1c860533b83823a9a99cc0a3266f090c91d53358a660f2488b85db1c3a120430d86e4a6671a5c94f5331848a085c148532f842e3aba996c03707f10cfe19f8204a65714c47f64a31946628c416a53298afa168a392c0210e494c9e24c84aea64b084461d5267a4ce4302991c01901a14c8620784aea63f085c1475229842e48a275dc1031d7548a62f792289bcf110c6f3531d8ca2194c38a531b824a3092410c43b00421cbc399873b0e5202046db882100914c5612293149e6f091479b4da78d221af4389424b8bf210fc2998da7222e092c0eb4da78bf2369a836c12f20d94c66092863aa62f43043df929318394c5610b8294a62707048cb4da7887e14cc6d38577222e010433082d50497092c36b85dc904303541b5823510414c4621f85331bcd4c3e1049228a61b127c60e530b807a0fd2984c12b260f1a5c25953058c9619342e453038db21c52768c0271da103661038e8101b14c0608e8c7aa0f3047483c52ffa4fe4bf623f860f08ae4a248c38133056549e609d9278a5f704740bc52f982c23cfa97bd12b1a514bd605a8e96a5e702ec0b6524d886249326ddc1cd1b754bc60dd8540a5df04748064dd39ba6459296fc42d25bd16662cc8200a5db0bac16a52eb8ac217f2974c42b1b054b9e15282a71d114b9615680d2a5c704c406552e1888a058404b52df8afa172a72bce570b554b7609d8834a5b711b409d922aa5b3120c27452d7a526470296ac45320f6393a969cb7308954b4632b865309c54af610692bca59f026c12b923aa59b0784084805ca59708247bb52c98a3e153a963c161258b095c7364ead8d423ab2726c4451c994b0e3e1845286b30d640f88354a58312fc4f752bf96e616aa95ec6a10b554aee006840aa5731d2c80652b78afa10cc3c34829827620a295ac6a121594ace1bb86e6a56310b467c52af845a1772956cfed0c494aae84c8e9aa55314ec1fd5243888e095c4039243012d377e07180d1019a0bbc6ef52a7801640828b8c20d22e14a960e08d46932b007c4ca529380c64a4a951d26916794a8610686a1253f15f42d3529d841a1a84794c12d1e514a6e090811690371fbc40d51b7a36e430284dc81921361f0a82cc0b720b14a6635c870ea35f111c329865504ae46ba94bc49923b14a5635e85e49d17006405b8e8aa527127c89052918f7e114a8b4c49922d14a3e22984710f7e1f6c931528d800a)) (q (ReplayFast.packedGroup 6 0x34ac2168d188fcf44a468787e70d22321409084b2a72310ac68c5129885234623f3cd510b123edc2dd9129045234b43f38d02904b41447e14823824a3c323e2cd1905fe1f14092849f1aa201b4786820916ca028467a820b041e495c2588d290d2219cc233858f104616e418186010f261bac351c8250d451f166e487c510464304695511da4ae37243e2911ca6830bfc104873b085e36dc3c3822d0af6080a97ec90f00e2225a861c0312185140e0dc85030a7d3c9e09f904e8b533c9c2d452e782624b8a7bac43908e23dd44c952e3814a3d12932d2fd090924960ba83a0864f48c42f0431f864e0c7c492891d0626247a492c32506322492783c2571e0d487681e9222a3ab024c1bf809089a319e418144c989a2132420f50ef9bc6139c85ac131016541be09280688e4b008409f9003000a1c9282bd0b52441048e53282a7054a44643e08dd120ae432c11681ff0412085c0368a9f024629c282bc01f1ca93fc601e844107ed3a663a581129cd710bc75f4c9788863b4a572c2a305524b8a546c4251fe101e609a8078931f0a9c154898e946b2b0c5468a35144601f416382a705920aa452e90f10036010c51f8abb152e47145214a35951a28d4994822d217e2a92546ca8d14c928fe2108a3e951b2b0c54682a70552006c01e8ae5113e41cc5524ae59782288a546d0f114852a1e04d8a81884637b251fc51307fa0f7a51ac58f26811de611692e683e7082412181fe810f39540f9877927222f0451a8a8d010e00f49558ae48ef34e445e08779010e083c15d82c905460aa422a87c11ba201b408d921c810f021c52148ff854e0a947e348b7885e22d68528e371cd507ce37e81f29163111c6c98e990129228e21085130b6507ce54f88a308521de40f98391054e163c1528207045a227c8ea844e9147228c3bc81f307220a9c2c782a5040e08b444f8087149e04a4453cc9700d9228e3bc81f30722097c16282bb078a021c45193290169228e15282a31146229c18d813924c9227e104854283e707cc37ec21f0a870a9c15290ee83e72a1c3bc8087147e082c097811f9cfe01b2043c77904be021c72a821d277a00c416382c5054e0a940ff82050b2a0972088c1cd20fd021e87887791502097c16282bb078a39548378595153e021c99480311596044482b40878ef216542bd825f277a07cc56587790722097c04380b3113e04461198a64810f0e4472a825f0c420b1c15282a3007a150c043889f1146229c45988b1063a17fc2e388b50dfa22da043c3911caa00f455283d1085a0a94043807114e22064031811f0f82249408888fea77b395415382a51bc607fc04480b2a77708cc865506fa1e21de45408a9f054e0a94103822d1caa007c561877b0ee6391c39d87c710322a9401e914314c9415e561905720de1dea878c2a7054a43c29dcc40f09691de63bc939195024e4453253b7803a38e2872c7c121ca1efa9dac01d242d4e465448a70a71300b45524a89885e2a24833535381021cec833c7bf22312a3e15382a526a52a2639d8d9f021929d6833872e94bb0a9c152821b21dd28de1168e888ef32a5c3bc902d054e0a9472a803d15124e249c88a8e8ef32a5c15382a92772263c3bc93b7146d1de63bc92ab054e4a6c9da8a5c8ef3395400f8a4f003a1de453a52ab88524aaa9dcd02d152d04460888788a76f0a9c9dac2a5272128de0508a372536289a9d3c24d088e16242f585dea72309347445329806e3952985c09900e924c6498831d1249499615282a310de21b41888870a43b042c065520f8452390a177c0cd05de0342254c4a926524e745e980a1243a2d7a254d30b27224c2c254803d08824ca486087c30e521f345d38bd924ca03dc907530ba76a4ca2934c03d088249a2907d20f009949ce1658e810a7949a6985919d24e512a601e8441265202841fe83f70a364ed49db84a9161a4996090842d0afa215493493a7027605d441a8e6d275209ec42844a9807a11041fb851b261611b486087c710164b7c1168e6d0276133c254485582424992254d0c10f923b1c3e187cd0f7e03dc0bc8857092221542549120a76f4ca401e844107fa0fdc28d930b21821f1c40592df045a39b407384ef090211a41f0855513c54ed6050921d21822cec3e087bf1ba201a400493b3a5262cf29a6c00b001e4482994d39d1a164d3499453b18ffa1f3c2d284b1275f141c23183e0a7433b1c9d0438d825a0e329a6d34d17a94eb61398e6ca7470074836534d803a4d349d153ab9cda04ec3b053a581ee427c09593a48db31c5c38986610db20b529d4c83504fa39b2907c51b0a96483c1fd53a7a1821f1c3e48ec7101605e479992de8a03140429e53a58e6a3af49d053a380d21cd475e80f7274305e409d93468f4b1d5c3d2539da05a4e26050929b169a4a6c9ce9389273f491c40e539da5362eea83ad075253d4e36092881ca71332ec94dd02d271202849c6939d253643043e087bf1ba21eac095806900023c445b2529b81422c7486087c10f7e1d2c3d58f11001a4e7c58f917905fe2c3424f929aa73f0f449498b0ca73b0284951939b9f4e2d9a951c43307a24a8a9ccc69b072a1bda9cbce3700d94e560508b66a7230284588538da6524e26816843327124aac9c4938d1f4e42f45ec538da71243043df83d117b64a4c5d3538997aa458e00e9162a67b) (q (ReplayFast.packedGroup 6 0x1f0475b8d510002393c687903520ce2f6400e8b6523e6118c8798f7aa0cf3fbc65fc7c91d8e1f0475b80671a42354408d8f7b08c647cc0988b65190a2b7c65f50358012019c69084990f821f9c00187890af63adc3df8d511a5244846958efb1f962d9481a801d17b140d6694806720ce118c91990350a32426630f8619094d419e0338d2109323dec257811b0d42139c10e8d02a06b183c30584a69f97488c1ff80370c2a4ef27b9ce4f1ee64762696c44d20f6398267ac49923f92afe2d58abb8a0e48ca55cd2330b661f162318fca80cf1f9c3e28abb19ea2ae462180a3013a028468c8cbf17b22d9400e80672132102a033cabb19ea2ae462180671a521f14051809d197e12a469580a116ca2f640138d0f190a04747868abd9c264eaa55ccab920ce346255cc7c5157633d455c8b65015632fc3f3873b1b3e4e4255ccd19157633d43e287e7008a113455c87bf01521cec81a8cbe95732d940108abb0fce2ae455e8bd9003a43cc034863b0e5e1ccc39d87291d7e02049088ec08b2f0f7c1ee86430b2d2aee0338d290f8a34b45ec9105197e34643f3844f0f8e200c0528b650136310c010825f1aa22afc55d91751e8236dc695822d0886165474e9039094647ac28d90571a1e14e431290ed21df11ac91950ed8a0e43bc104821d21da16aa8f5c4430bca177c36a8602a2eb34643f390a4a20b34646968bd90f8a1f9c22687c10f7e1d2c39d910501324e4462151058fce11343e48ec716ca44143b08c8500ce44145b287e71a5211343e48ec70f861ca43e08e311d6e354455c8abd0282127c09e84b10966118c23384650d2603dc75283e3009a0e5c283826703861e2c2d2857f0c0d40d681a8c849a5b019c694820f1a321f9c71b8d2ca23b163420d803723e6487422b83f48453028c9ce40679a3239fc6428d5122ea08a45ec8067197e4ad400280010fce2afc55d9003223a310c34884450b1e20942dd4067a2ea08a45ec801d16ca34b40338009000a000c00087e71fc232146218d19093e47ac2284229a56a354403d8229026232fa114d1751aa24ad403d800500021f143f38c852006310c04e8cf5045204dc68152b5841234b41108bd8a2eb45d488d8bd8a2eb45d465f91d782623fba8bac221256a04dc6818d190f8a32141148cf5013a3774621917516c908a61148d190f8a1f9c1c891d7188602645b28ea50fce443a8ebc13f24ee1d6c3ac810d8e961cec0864229825a475c1148d02a56b354403d51d79aa2046c03d511f887a445601b83f7244e0162696d0f300d91f16642911f23ae00240028001222a2d946968bd900be127c3e2812500da3f846218d1908aa47ae3e087bf0e964d046d047c5997e475c00287e7000234b45ec90031886047468c84550f821d2c8848da1027605043e251d79a5a2f6468c8455269e1f0288dd06f190944566968bd9003a1f9c642911b20dd2086397873b1041385e2c785978b2e1462410cf41104134b66a88d2d1bdb04dc03a4d2d9a5a34ac6a88d031bda32fc03b8c85222a310c09f8e16a22b3544642849f00c601dc1048d031a5a34ac3f39115007a343c1e88221256a34a288ac4451aa201dc03a8c85023637b465f8d031a5a34ac8c18093027608b410487e7205a088467a8d29072215f4789877304d9385e10487e7043233d4119839123ad34b669691150236354403a4d2d9a324c245ec8e1719ea34b47ca8d289a5b385c67a844323d64d4469651eb88861f9c6a8869708a21f0475b91eb09654c269848d18a77f00749a7cdd120dd4c266428e1719ea1f9c73f806d00d2082400282450e920bfc89e8da0a1ff17ac7edc443269d385e2218d51157e2aec9848bd921e6321470b85891f86414488f806d041216ec348911c9c2f321424f930917b243cc70b8d29041e441a70bd30917b243cc642846326122f642218d511c2e1cbc036820f1a520f8c2c490ff1f85385e24f8e17106e4c245ec805f1fb632fc22187e71aa22afc55d87870af6107c9df850720a234a4107806d0e6e200c7b08d2d09d621ca9dfc4631aa20f8a88fcdd1223d385e70b8bd926133f6c65f8d511bd9385e7ed8cbf04be019498481331c2d4c2608d87e7223601b278fc4eb1e3d43fe55f8abb20a13f6e98487e71a3211343e087bf0e961cec87f93bf1fb6310a9dfc7e72723043464250ff8fce346422687c91d8e1f0c39487bf0e761f046e88b65080a427c07b8bd9009a3d1408d817902fa04ec132883521fd4c2668c87e726122f649c8921b1a514e462218d51157e2aec2c4882507bd4c2668c87e71bc6088410e8d291a0645de22687c11d6e38c494e512989ea0f2c4574fb78d5e44ea6a4c20f239e1cdc39a88031b923d3c20793088fcf1f9c621842f1a311f9e7db9129007a1f9c6948d19085a34ac9c88cbf22ee2d949df8bd9220a482c67a80f708aa1f043e187c91d6e38c43948ec7009a102420384b11d4a118c1338d49246545de6a893bd07fe45da9dfd2991a314eae12693aaa77b488c7a991f2a72334642168d2b225200f43f38d291fc2456c7348b6517b233d4963c01d1cfe45923f3c7e7225344a468747e78fce3ede9c88d208fcf34649638cbf1aa210b46958fb7094612942038abf157611543e0903d0fcd4b1e68c8429085610b46878d21258e34aa3f3ceb71aa21f9c5ec812b1e2f3c5c1f147e78fce) (ReplayFast.packedGroup 6 0x2845b98a39237e40b453042759556166c6dd8043058a0a1413a90d50142292c3108a23237e290a310c6210c22108c28c8ef48c2f027430b42c59b76292c0219053058a185e05182c989522a2a162c0431b76414c0508a4b058e0b1415d82c91556185c51891bf14ad185e3bc8dbb1556021c6e1804320a6290c3bc8617008636ec0508a4b227226748df8a26a273010c6dd80a10809370e164803d0882456489c4833906639da6ddcaab010e010c0918a6d9e92290a525c779159528de00e8dba8cef08cc21d8f58897b10b42be87fd0fd24c1440283870e7608cc70d8dbd010a09b48e68363269a12f48f0867722e519be216857d260a1cec1198e1b1b7a021413691cd0cde0d8c9a684bd23c245ca021caab152e1de451a859b0bfe17f40438a37008629b408d8133023e292a536ca3714da2b2a572c2a30552370a536ca35010e2a7c536869126664a7a536c2a505460eec1aa4043946a021c16382c915ca040c5658e55150e010c1fe8d910a0e310a51bcacb146a15f49998d548ef328dc53693290ef24e248658aaaa7f3108c6f64a6da7f24fec53647f58fea0172536cbc114d94fee9738086a7f323fc5328aab14861de445b53f7946a2aaa51bcaab11fe299451182a7054a008451b90caa0ff0ff41e484170b260f741ef84571ded1d96865906920fe1efc0d682e50e760744040876527eb0dac06a87229df3145c57348cf919e234270bce17040531e620b83dc864f16241934bed97da1a5c5f449dd93ba24ca456c121174d0dd60958c7886e70dd41b993f290ff0b4477c410f90ee22b4087887e860b0d9c18253f38062023a9f7d3ef27e3049c0968c74a7df31f40908cb693bb277425689e6a7db33b4097812717514fae209841509c94aa6020843f25512fce5d9812717e54fa60908c208af3075c2bc53e788260fda9f2d32d07ea10fc1e748cf8a96233a9f1c6ed130549760d4803b24b94f862ef8510a7bf15f472c53dd8132207a9a0c81920f6264a88fd11f268135ae00e8d6aa7b7100c0188276a03b45b480d901c8ec704ec3b18178a7b316548f547f588461fd29ebc7d91d8e05e29eac69724ad4f4e34b90c68fcb10e43f24f05805a3c1478844df886a264c8ba846d083a137a7d9c02d086a3eca6ebc6631bae18d42d95353885e04fc9a953d1813201da9e7c1491aa14f363c185dca0ef09143a446858d0a1b826f4c11b1fdd08e66f482389b8b111c6e24817a0ee11321bfc37f09c91f8e3f18816a573163c10150158d1a3dda3efc4310fbd32b6656814918511fd63fa914ea00f12847b9c14308624a047b987dd001a4ae26f9c60b1be527064e0831113a516a675b8e310b510fc6218901481d3038c00d83f101d212127f9c137241d2b9e82890068e570484573813f000a05e43958ff2a79711ac7e953c9a0a242aa9e3c13716c9471e8e3904ea78b39fc41153c38b12110c7e153c188c64b0a9d5c11b09cd4e460908adea6eb10848f95357818a24ca9a8d03d07bd4d3e6f68de49e9700747a54f05a0f64462621d37521812f660138f0484b7096c6c94a158ac207b24edc1b517b126de2ab8f8a874b193416f81af07490e9e2ac8f8a87470d9c6fd42b5874e0ad41d149b386660c844d944198832106c347432586260cb419289b693af310c4eb8a1513b54d0601b83ff1ed201646fc92272659422e7fc908b08a54c26211930aa56f118c25752b5807a435497080b4a43b108490e527f87fe00dc02d525596ba49360e6800a98871af462147e78de21f9a492c2e1124909461e8924c837f09440df4e1b8876386a268c36909a140462519010903f2f0440f51578bee455a927c03324fd187604f861ca423111492a4a8b810e2a2a57dca3515f5020e21a80829e6b110c79a41b39ff606ca6a6c0631a99460621b9180a00b1a1420f4d6ba00a427a3f2cd6b0fca1cbc86251fd9c6e208a6d9c0ab1b65476616f8daca14b10a48528e2c9e8f04c47a35175805a1b542218fb38bc2176c116851b1f6534b62178d2ca26310e4030873b0f0e003c7fc506b806e41aa815c57d2055446e1e892b6a22f049421d813f1e261cbc84e8001000a400a886d16d000a3fca155c44305554416107811ea1e70e6437b50ed893e40fe81f84b09fbf11442318e8e9ca300c47ef809f1ca13d3691183e108263d32086c7c1021a1efa125c3fd049509267338039049a17bc12493569bcb111c6f250a99cce09648545067839a451a782c4291e09411630f85189c6738cc716503b823612da81ac39b1a113e862be910c8c73375c31c83e29bcb392c2ca8257002e107c04a8f671d11354621d90449a57445c7c14d2986d63792690c20f1a21346608181330339343e32d89ea9a07127c0a78f74997f04cc1154c85a26644c2621c9d7188628563788a1498871bb44ec4a158de628525ecc37f24711f9e37689d28c470b2431184808017002c68c45d78bae06ec2804067a49e04ac81d87d900021ce484e400b9aa22f640058d0f0fce019c6908453197e2d9610e84e68fcf1f9c69480671a42114c3e08eb70932340c35084b3024e32123f3c0671a42114c6a88bd90016419c687400b80ce348422987bf0fb61eac24c87e708e2393c9008d2d245613041f3800b16ca310c09d92051f4217046954d519aa2019c69084530f82374488d4d5180ce348422987bf0f56))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0471d8c749dd700547754e859d0a1c5a775d0e91dd53b868e39341217e036c770538f87fe3d6a770c36b1dc135069268d41271307346795379840e0cec100412982520844036499988522662841d08b2106320a6b4c2c11ad145465a38b5515122cd2320c34f0c811f8e16190608cbf04cc8a842e38c4e0b8c3f1865ea6d30bb42bb479f841a3302339cd3b1a66147c69f435d86ba1e7c3395351990a2f6a518ca31012519ce339835d062e0c0a1decae50779074616f81d0854b17c415251df844a477a99ac03727c94976127925c93670cb44d9528188624a02849c42121251c2e31a870a89af117426b4041887e0102041c01d01052ae62128ab8a21b04fc8864821803a208236cd31d0db145d621a9174a66710fc99a511d882e44728aad1551eb512a60b884a88c13194430443c5829e31d2182c3c506094b363ab8770a50b08746ad433f869e0cfa92fc2fb1b71025e0498189012d0f1e15f83c6a43b09f47d851e1803a39dc6e880829c4f389c79351bf893e446a8b9c13b16e945967e687bea2bf070407680549fff111476f4ef988423be20bac0d502ea03ea019c0370066120a715c2c11c553a8601b93689263110c750492792620c4419489268b2f105c2cb4ed3848a3b4a773cfff1dcd456655d87c09e9f42bc6fb85da8e171c2c30b4e579b3a10841ef4dd3a29e364423185071cae12d233bc20f0cee08cc0008dd29d9f09542ca820704020c1c1154e0b87fa0f223c9ce311d6e0f3634b93211e9d0a261798289079912f625e929e8d731a0c35c47919c160ad2391c0d506c21c8a3c0c0e726f10f163c0879085930dec164418f831e3b3a13fc2f304fe0f12351c7930d45383670685b4a2773fec1fd5009a012025a89cc64d03624fd287ac65503760b52717ce2f24bd42be2ed81bb0bc1352e81c8d4aa0f710849a8505b88420f721afc5030035074e1af81ad05be074a81bc5890bce176a414c8291b4140a621180991bd93d1e7a08233087640da795c2cf03c93bb69698f609c5338a42294ed38b2a3a249bb8d5b1e553b160b0819e9d770c1c77f4e999406281437989ce9d0b17443884e379c6e459270bc73b0afa1e1c0078dbc941b195c32a83f294171a447d049d59416283437989d49b8717ac864434d869a03326ddc6af043e44ea6ced0512785363632d86f89603103c2d14aef89321a5c2574ae18352093c8fb4ac38442163c223825723ee080c00b80971ece109a03cc09b00f1135e26b915e83a306b413281d08b9f1b0477985cf081e146c260846d26592aee75b8789215e12ca559c2271c852a9667f8aa5013a029c0548c3b15762d72552caa51e8e32da552ccff154a2d740508c3b151231f2552ccff15662a9255dccb71567423463e4aa5a05a30ea54fc4231f952a3e2f781df01563bb401a4a8b841e3fd43fe88050e761ce46de800122c92a16000906e94e3131411686bd0bc1207e01b840100b5186e12b92b48bab36342dc4543813e207a213c58f084a107a20cc14f00fe12846ce425d9d321cf2046c20f1982082c12f820914e232dc65d808d0c36144c0058a850a86163c12e8fc3084e106465c8441185a47145118b4c883320643e087bf1ba21eac23480bd08c231d4236928520dd097630d8a8520a232f492384530f821efc6e887ab1e1a01a45a680011446393c65c408d9976144c0058a850a2e143c21085430b1e40f418486a91c2e08142dc81a921c2491c0468fc31df2125c65e8c7508a61f043df8dd11d6e1eac7118f0d096230b45a6846304ae47cc6618fe91971023600584190baa0e04661825d0c02110404687051972147c4624a718412163c53884210b7529c6104820b196e1ac435486910a86163c63a9247093e29c410282ff1ef2127c0028da11b3e10841f187cf1d8929c654281ab0c4a108423483e294db127c7bc4a61a3aa05b229dc1e712e50106020853b07ed0cbe24c8f7b065e12ba52ecef509163a1252bc4292051292e212822127a128e604c93da8493111c1244a31a1ea0242513c49f024a017c1e8844d0f82374475b878900da167c92b4a238842487423491f2933b108490190111df1227e23480cc8abf163c7b884210a260f7c90185b70b7611a42af86a925591ef62c484ef09ea1de622185e91da51886026848b0aa10e860b983a08c2f0bdc332437786ee355a1a1c45712210b261a1905a858b1a1470c85b883b3118c55d405988e2103c204938f0fc213042e0845320f60f9a01ac059006a00cc966405980ae01640ec8108854f10bc2168ba0854b0f0c78f42518afa0fc20f9c57d08761ef2035ca9700d6048e050812280d72a5c3bc82a7054a07cc54b82c50c421de41648a71010e01ac39780a3054e0a9412182071dfa48ec2bd8aa504a22aca164c2c500ca0a9c1528a2b003a2974547824303fe2bec580820900d60b2430b872f14f20a9c15282431dfa081c91d8ae10af60944577477982462a5a310c01d1445048e162812315550b165558a6d010d09d62018eba808709d454b80430412150c162804304122bec1068a43153e2aac043813509cd0b16021820f113e2b0a13aca5d00860b14555820904e90b160218afb058a2aac04382a504120a8c1db813306a509d613a8086858b290c1088a9e84eb02a46f14043808609d46dd82a727022bea13ac0431b7609d452585f91556) (ReplayFast.packedGroup 6 0xa5a8ecc8190f7e1eac910864d0f861ca421490e30f923b1c3e0874b1d6e0f44560909b01ee11cc2378005009a06bc6438121093e41c4937916d1d4a12cc27c867108ce05048ec51258886449473754139d3a40e425194119dee3cbe91990ef1e5d4fa63d58b931c9e4fa2a07c4430cfe3702a06cb9d15122ecaa05cf27027e1d0475e918a8ae71fdc2b9940b0015157e10f855ea817206428987c124064dae75b92e588c6502a2b9c5731fd6002a2b9c00b0fee10a422687c11d6e144c901846324de2cf4214844d0f823adc93787c30f9a1ca43df87ab01ee488402684950a36070432c85730be63fcc63e8c8b025a4daa961c58f25854a2694482d5020e4b92a05d26f174d40d61c89034a813095c1004dc18886448c6e0841e8747403c1d15407890e1beaa02cb93005a422c9f4cfcd08862f5a613d3e90966125c24f841f0886431c61353e9825a4fa2a01c12d02422cfa9ffc9e5273f02cc7d15247988e46965448c88a193109475b8c1f093e41c4259857b04424172838c06320e132e62219038823f31d4092811e8fef1fdc65c4f63801a045a770c5eb27fd37f694a86f48993196c2648a028fef3d8c5dd87f7273e33023fbd2470fee469477085eb0b12108410d82451f624ae48648f710356140c2ee85df1bfa110c3c186ff05220a54028846920b54ffe11286a921913b860508ee0a2cb44642219164a6b31b5427a84e0a34b1fdc8d29359273f10a45138c74a6b33fac6604f35827608b479a51fb9ee247ea923ccb5234a02342149247272d22d611988b4a687118c90152d38daa13ba927c30704a6080a8fdc21f1b7616242238dc504ae43f43a491f7061206ac28186250bca128c6ab4e898b1200c42238dc504ae2dd47b38e890a06177c2f285e9070613646ab51e1827622c28d2cf6317751fd60ef84030fe927c64f88fa89fb717c47ed4f639ec6004c9fc4f6399723d8c7d180138026029c3fb5175889e1f1c3df866f9c8e202c3374013a78e004a787c595005a10bc22790cb0f7e08b439d87ab0e920804827854913260c1c00c81a90276146c23690e9249e179432982d48b0f3c3c2c34e8f9d1e4462854ce230f7d3d962c48f64a02b1a6c8d291188027004c65c8f6398ea127c6608cb7024e1a84669d1a51031004e669801319723d8c6164f658bd245d27b1c2211fde046c2c4802d085231d42278999217e1efc28d822d1c461d2465e8d5b08861792770cc2d005a42a266ac5c10f11334e65a8cb9002630b48528cc2999b405410248139ec63cc2009d02d0026108c409934e998b07642d549e59fe62b0a009c9e51026004c6f1821d19a6331466a8ccd19cf4b4c9504cd38026204c6f1821d198627941e88de3041231d4031849f215a1a8465b4277893247ec25940139026004c7d1925d16aa334c674803104ee339c2fe8541242909de2018276902702643fbc01316991d961268447012a399c00b85ef268517562c785d48493088c09b84e683bb09342238813010e0924111920b0072027412c8f010bde0772124c447013a17bc1248077082e448a195d3a70a064e020d3c5072222471c1b590570a42009c85d88190f861ca43e3871d0c9a3b8411d81cf0ede01341958552802732e4009939f1775004e009800b150629fc3fb825f1972011421181a70b7e1d9461688192222471c82b87c70f8606c41b5871d0e523b8411d81cf0ede013419593ff0aa51d9681687f6834f009c85d8cc280273d942a287f704be32e4013842907a2011453f8a831776017c00e9403015a30b404191e11ba20824786876519864d6475781c1034e31d400989128ecb3d945dd8cb91506151453f87f704be500c616801d004e10a43b290c0a8071fdc65c8777198638862f784471c42415a7b2c7f71972500c7b252af804e1cec3d59143255e48827b2ccc1004e10a440c90570f7e146c39d87ab21c611b4a028cc30bde40b461690cb209e08b409d85dd1a5a32f42218f64a80b20643df83d1252631d2a01cfa70fed402680c9008a7fb122c2a952fd872609c24afd2fd12bd1fde65c87f727fa32d466088190f8237447818bbaa7fb32d43fb8cc1197220643e08e311d6e4f1c980ccb714bb08346aa86a1081e16ac28392b724651fde65a8cb90fee297400e8bba94bb10a49fe8bba8fef1fdc2128cb908520114980800b196a20640e687c70f7e1f0c38e87ab0e52438c52e804ca603162421485e70a2611343e087bf1d6e1eac55c9201092e4f0c65e52c3844248cc231842509ce16ec08d92c28fef32e401387f72153330c85d800a8fef10a411085132466118c3fb84e69f0310847c0824d088e4e9c6ce8df7059e0afc16593009d5304bc75446d78ab20f720eed0a9052e07740eb90190dae13bc74654018d42169c57c92d28fef113473c87f6a7ff141c77a53fd811a38e23fbc11b0962127c63a4777a73a32e238cc7f70eed0a862c78206853f0a7c150871887030e042ec86ba8ab706dc2ad8df69eab3d541ef53fb829e10e40928da28b17162c7e14eb38c863aca95fc09b2319482634b92bf08c648242d38409081e4f9622893db9cf212ba904c801100637243e39209095d4afe9198507257e1152801c21d19d91d7e07b875f1d493fde0168435200600147fb45ad8b5a17f2802c2ed20c106f60dc81bd0035355e6ab90050dc94c060b690089c77)) (q (ReplayFast.packedGroup 6 0x2a2485d8daa834f004c21483e5034e3d243fb844d15121f046438eb71c6240d483ac2491549069e53280130b4e0f9483a8b5b152a108c0d38ef4a0eb01f41f2881926821f043e387c31d6e38c438e872920ea1fdc0598a89190e4a742118ded18f941d6718813108463bd4273850704123ad40e68f5fa7fa013275acb670b564f1c3508b5c94e73adc71890348027169c7af80131ebe10941f28f5d1d6a1fda009c02d2176166c51a842507ca41d47ca90870026422c5448a731912320c841cd9d1de941d603e90539fde04c49cf4f5f80ca0f948424a63853a298a76fd30b27a2046c10490529d6b10a422687bf0f5646b4214844d0f7e1eac2a4851b0e763694116802d151201f43e387f91fe6491c2c4908308863d942f28c8b18fa1af49cc4ac788a6348a532c00b0b4f01941f28545028a04c47f78eb514ca169c51a8ac7165634b46914eb580ca0f942a28145150e299403283e50a8a05140988fef1889299603283e50a8a05149738a64957f105420986df02c613a2532c06507ca15140a281311ebe01941f28545028a169c5328abf152e2a6c5958d2d19e52cae89f842316553ab68b78452957f10a422787c10f7e1cec3d585490a362afa669c49f1d592afe211813109ce08246aa904f027638c475b93c71d6a34b46698d0108c61a8455f4eb588863cfc74e8d091916125c7564d559c623d8475a879299a734b46698d091e7e3402669c6a126423552595c4432825299603283e50a8a051409884e70412108c54385a708522994595844d0f823adc71893c7165a1a846aa85ab081e141c6c784ae94cb04c42738a870412108c40c87c11c6244fc9e38c3b14ce299435092490b5631042838ede96e3129420f45a780ca0f942a281450b4e2dc46698f5d084a34ba669cb710b4e41d484d8b8e96e301941f28545028a04c47af85a720ea01941f28545028a04c49718a8721362cd48528b6e8b4f169c03283e50a8a3d240a245a780ca0f942a2814520ea169c09892e3150e2cdc5b893c722322ddc3e086a11c6235546698b488b4f41d403283e50a8a051409892e3150e2a0405484e7041215f486087c10f7e38c439d85a70d4243b47168de6a1db4f1c5965075a1da443c86087bf0e7601941f28545028a04c4273820920ea2a040548a870d424f1c6768e2d1875443e03283e50a8a051409884e7041243b49e38d0710321a843e08e310b4e3224669c40f024e334a876d09b00ca0f942a2814515022a1c0548d2f19ee009c9dd8c44a13701941f28545210b475c0a249ad84c226b26ccc5f11b31414e3e48ec70f8e391c2238a309dbf110c76f8f2ea06b2c040ecc1d90719407634b86f69e5330346078feb16353c3e09691b896031a845808828898f04ec35e84c69e03111c74e4ed78132392a749c00b1fd62da22b9d03519f60e54676427f86e609fa0dfc40f260d05160df87f70ae605140169353174d38869ac84e8837f002c2b98145172638843fb8e930ae6051421484510f923b1c3df87db0f561f043a58eb70062021c74a8b75027606fc76b8121203a49ba76bd29717611fd65d387f517ad06fe0188b7504ae46bc223840302ca059c0f081bf1c824022239c47302f138862b9814517261fdc7498573028a10a474a8ed7179e17bc1268e21089a1f043df87db161a3adc1e88121093e41c494093070af62c6c64b8b229daf10a412f8451016a1f043a58ed70b2a095c72588b1002e04ec10382ff161a04847984ed7885211443e0874b04be426c0028ba704ae47848b64e9588520f449414e938ae605145ed4e3da21e05e26e3c1210412095c5ba874902760bfc89e8f3088e7315409d90c2828b1fdc0a28dc71512002c21190490a2a1434201914f005a021c539847318f64294644908b0392320a6e3c1450fee10a40058a390806453c2318c1d024243b26e0c6a1089a1f0475b8e311e5136ae0168429210631f46448137043a110c7874a31813200c476b8e95045a04ec135915f02f11fd61e8842908a21f0424c87c91d8e1efc3ed874b22ee04849498143022a49ac9094473814e1fd2132ca89190d07760188a3083a3165422190391b8107262218e9d2072371a0a3c5f909e9051600587f7039205140a341b18892107a0a3c02d26a62cf20a2c819210a42343df87c30f92051c0a2873b0f561ca47638da5244219340d881dd214a108c63d8a6f2066046c07b8ea5009a0b7c6d581d083bb00b440c87bf0e763694842813b2116423403e81dd08521eac871846d18f6322464185ef08864abc71e8fcc83bb20643e48ec704be02cc7a2811b228e099475241c98fee072423992a303ba1fda6f3d3c719d920a63508e9283bb2ca45128b6910522d6c82981dd041248245b54829885245dc294d3c716b911ce3fb81c916cd0a5e9e3916b19d907268ec83d103920a5c9ce9316852f20643e187290f7e1eac910851b0f923b1c23985ef01ee480402681c1052e379c6204297813a093478082971e8911ce8168c46839320643e18729282a467c07b804d2136001440c87c10e96072461c8c7b0242127c4148112839320643df87ab244206bc84d80050852438c23784730c9a1f041e8917703924f1c3a58eb7153a31f4090849f20e249bc0898da10afe16042338528a82b0f4496b8c7b085245dc9e38c7ca33f10a467c9177278e341a14bc11b233e) (ReplayFast.packedGroup 6 0x118621484610b12179c84988a304121a44839844d09f22cf2230c42908c22d9c54cca2716791186230914d14b7208c64340358f8a00d4214800b089a1f046e88a1716523fac6228a59944e307250bc82318391f1601a800b142e111c1f28145002610a41e8844d0f821f1c3df8eb70ff21eac3ed8a5917ae3f8458890e322ce146c97c8ba717be127c838857b14b62f6c2f384210a2616cc3e2920294b7111c34b84af04ae121c6fe4a598932480452b8b1102763a4250bc0131725245620189e2898f201c2638b7491db00c492144618852020e00e8e36806b002c230803501063fac67b8429105f289c63d4779825e4dba230c46100151b7e2c4877888c334b401a8461010513e673c925688c33fac23085bf08520f4488c87c10f7e3adc643925720e219c427c4461841e118411688b688c310a410784030f2611842148a27191511862f6846089c33d4464b44618852083c22887c11ba201b40928595192e320a01ac083005a004c21483e5028a20bc54b8be714923fac2018d2d17ca110c88c87c70f7e1fe439d87ab1b6e413c2a4822d0276146c79f8bed19f616542f284610dbe1b6c01a89f503321382230c7ab0a92146c4c9846d0886100c7f58fcd0bca1af436d86f513ea122c230891511d920be04180610b7e004c21483d1105e28d450b8a59182a34b46068bb3093e44643e087bf1d6e1e2427c86711b3a4d0c2574a1787ca051469691190f7e1eac4c9846d0a92146c39d8429005a36dc1168a35008a004c7f584031e52296c50b4a95805a1cec3d58db71e6a413a50cc50707c11e4e22887c11dda4ebc3c9482f801610a422787bf0f56152428d873b209e04ec4c987c70ff21f0401690cb07ca05140098e61105d285e2ca913f08863f342f286df0db600d44fa84e10332428c230c40307c23bdc2b2906508c127d620a84a31dee4122417c22d17ae16542218f3f0bca2f7c35e86970dea1bdc24382630f25020e41789f5010628d488c87c11ba228945b3800b0abe424c5ae8209239127d641789f522320074016806108520f443e087bf0f86374439d829f0e522a6487c49f5803a10a475388191c721efc13089f4905f020c005802d00fa004c40c87bf17b616242f393e881eb083c9cb408387ca020c07a882f028903d607a882f96b610a410787f1a6c24e5a07ac02d0b7e004c21483d1163a2c4c50c8a17089e432c2ca87c10f8e1efc1168231045e1fe439d87ab209e15244c9813b0a36036c58690711f5215fc58d852708863cfc3f885e516461e2c35e869721e5020e21483e5010605c48508144810710a407a801d1c6e2a6454a8c7b0106208a07ac3e50fee004c5e7802d0b7e004c21483d11032432c82b87c10f8e1efc5d38a4500162904118822f0a3641c43fc873b0afe160403f904f0a4e2f5c09d814d0fe21fbc79f878b105e03d45ef40839ba2020a55cc6d31ded2a8e0508c4494d3140c0d34a658b6e28c62dd86af0c0127c617f9076904b40b459647b999da1b3e09a8b648b4f04d490744f98e761eac6d28549045e13e429387950f711506211809b257e379211ed0a908a503d61cc86cf203903be01689f0802703bc0098a65205e40b412480f508520f9421190870fee11343e08e311d6e311409bd035154903d62148423089a1f041e88ff315663e54113811b013a2a9407a90bd20ae146c62385eb034d03d675b8b2500c6127c2598abb0d3617dc59c40ef94ca004c2d3842907ca209421180ef25ce1fdc22687c11d6e38c407a8137013240a4676925d1bca15042fe9215206a351209bcc4f206a379a07ac42907ca169c0098a65104a03bc97387f7089a1f2476387c71c8e108c07a809926124f4476f811b041217f451888c7088a13ba07aca6507ca169c009882501de4b9c3fb8429188a45dc9e38c3a81df108c21483e51dea141c0778c39150e1fdc22687c11d6e38c407a820909ce04dc676903519ed03d62148cf71b82379a077c42907a20f9440c87c11d6e1d2c5348a870fee2a8c10484e7023604dc6d580ef22ee31f424f904d20e103be40c87c91d8e1f0c39487c70e3a391c8958ac51a0a2d9c02692c90a9e03d4077852104792a8e40c87c11c62419c75a4a6988520f946228a69026204dc3fb9177187529a640c87c11c621f0c39487bf0f561f1c38e842909ce08242d586a121da07347af90e2904b299400985a708520f9441292e70fee11343e087c70f7e1c745518a4b1fe633b409687ab1d6e166c51a842907a2307c534926f18a23f5c86484871dc929a67f9858919da04b42128c1f184e29a434d85e919f529a62c48a69093e3dcc55c8d9d18992a8e21483e50b4e004c532882525ce1fdc226859b146a3fcc7f7811b1546292c61d4aa38f923b1c3df87ab0f823adc1c8817d14963074533927d24de3104231848924663f5c6ce8c46904b3fcc21283e51dea475c3fb8fef0236209461c8b5b217a2b0c67c4825885211343e48ec70f861ca43df87ab0f8e391c3e0874b0b3628d41e88825039a42f408890e324420134002864f0a4203d40778dab047a341c5518c7d1b3a4034680423d8722462c137836b047936ae14e8a6e904b2ca45ae8a25167a49f48388b630af6111441241a7848a41dc6ad85dc8027069c532801307ca4b9c3fb8a890852113464387c11d6e38c481a8087085211343df873b005a))) (q (q (ReplayFast.packedGroup 6 0x7c0008261027601a4859811b025e1fdc7348b2914ce30ec05583bd1a310a265518b6684c32da40508c4682ab00d427c859b02aa2d6c1308c391e0a34b467c8cf31eca31ec67d8125093e40541b34261806a10a422687c10f7e1f6c75b803108422a6c2cd8a3507ca163c2e18cf31fc21114417415589f2166c01a8013085220643e387bf0ff21cec3d5815500fa3c1485f9341209e152450b822d045e08c432780db0a3634b4644858919063d942218fcd0bca1af41cc8171243202c43de826104c6223c14488ae8733055c3aa8a6f19161e1432d83990df1055601a84f90b3605542df8a1708520f9451a85450cea1fdc90c8209041630748d78589176631f250bc429024a0d9c10593968ceb30747ee8b3c82ab055401a88190f823adc6e884f90b3628d421483e50b1e19d43a9800121762da45678c471fc21114210882f8fee3f0c095849720a23c5a3a9d0b320de1fdc60e8fe1167919d601a88190f82374469290bb000241bc6414155806a20643df87db0f561f046e884f90b36017c21484991d5a20bc2df92d508e2295c000802f07ce1304859906f0a3a19d41b787b70ea60552417c7c11ba200d496a9387000241bc64444f9806a13e4782802d0a8a42fc4cc822d0a3634b433d93d90dcb10a46918a27190519ee2148e911a5d13e621484f9105d170e24c938714ae45cc67c44f9806a20643e08dd10a8a10a41f285c30cf613e437280011332146c50b8c450b2a2c4e12b91ea942f20643e08dd108520f94513820f239e1fdc50b8fe1183913e66918c4116c613e4589467b806a20643e08dd108520f9433d86e5000242ec6978b69188e13e461346e59c6e41bc643467b806a10a46918d25270a38da2e1c8190f7e1f6c21484990b864b5452b801f000204ec71b8b751889170e01a8429270e4b5469780011c6d161e11d92cd02ad09761f2825c86cf20643e0874b1ba210a41e88125093e41c48378001000a266488481170a3a19ec1b3858684bb02ac12e4527825e4e5a1d5c24520ee503c9e64129814604a212ec5eb048a086c7579077052a140c1d583c31b9a177422186890dc9096e1c1825a806b00d4005414584ba413a094ce6921ba096422380171da500d62e18027025200d4009842907a2051403e852717ba17bc22687c10f7e4fa42bd9071174d149e0948013028a170c21483d1089a1f043df873b0f562e9c6d2852722cd051658e803507ca04a40a2801326722e4a58ec01302522f5c92485c2953313b446345c3825200d4009842900162c440508b93005a170c5ed85f515322f742c493e921012a6601a812900262c440508b93005a10a41e8844d0f821efc4cc873b1b4a149c5d345c3802604a401a8b1100160f940a280ab03be291c12f806b07a21f145ee85ef1e163bc479b45278b8641c214cc21b0a4d074e0848dfe82530a64955803500160a64214844d0f821efc6e8873b0252074c793939b1fd6321a0e9c00b163a2ca45b3929b0a2610847498f7f0412473a094c299085211343df87ab0e761f1c3fc87c11d6e374401a8a99234236947938993167a193c116812902e2002c12f81df080604ac8e7820914de31f49a584f5191625c434b904303a6501a54cc42914b32a6421480a114b12c760508feb18892b2e62080a116c50a6602f842907a20a640168acb003a41cc22687bf0f861cec3d5829f0e52459c32690ea95970f943fb800b006a2b2c13a8b670a26480c59e8463024a127c7474acb806a002c1f287f704ea285e2148a98853300d41f287f700162b2c6269073229a08247868809142e04bc14c480984222c7499c8808989b313405080a3266e2d8a626c27516512c769c68c1c95970f943fb825f00d64b54924801f1b6628945948fad192e2da2404c8091a012b1609981031e5920260518808951f04cc0cf429987ca4aac3fb80a3004e10a422687c30e5239940e08a8f0a26108414c4a8f81463414404c3b726764c7a1d6c3ad260516168d78fac8a4f028c8bc93810486005c14a8093011e0edc7f192308a4717bc12f806b03be4d7454743ed8d7a418a01ac013006a2f3c01a8b1c87d7149c404857f0b490d7618b835c8747149c1f640358016313401a8acb1d6a43043df873b1c5a1f046e887ab0e963adc21483d107ca33547728feb08062b145608c4524821fdc90c812b213a082c000800522960fac643846f0a46127c937916d20e2495c08b84670b0a0e8a772ca3516ce28942af91cb16b9335651a90c10f7e1f043e187290f561f1c3fc842907a2009c00e9073103a3a9c82b90e300920704133848b0a36082402f8125190e1084289920308d211ac84a85f319161bec37c84ab19a93ad686087c11c62017c21483d1041e499c94f84ab272d2b2e0058acb159e3ad46978e9320e6082c2af8d069d6b10a4748ca27191137f635093b91cb1371e23888c2992f016464b4dab96163fac5cf4c97885211343df83d1254e4b52626c0350016004c5238a43085211343e08eb7189a2f6c210851307c62e9c231849f0962049c2af8bd0989b004c74a47c5a5ae2e9a01ac7c5006a2c72613cfe10fed2ece21091fa963b002c214844d0f8237442308b5b1fd620be4178cf688c3208c63d40358f8a118401a4b139fba1fda230c00b08520f9423080311fba3fac3fb844d0f82374427c91cf1b8e321a27cc20f239d) (ReplayFast.packedGroup 6 0x502412b92b9002e47c2131c01307ca010c131858d0731098e1058aaf04c516367d58a2e8a8f079c1cb888a86cf0d9c588451d817a129a27cd099083d12fe1c9869b0cb64bf438c86fa87cf10849e18d9d1972128c956426f87ce09ba23ac1cd025a0e443af43e787ce004c68d43e793ca0a7a1dfd25519d90ef6979801a86570f94195439796c249346784367a49a2f3a14fc01317a909be0098c3e84c70e6467f41d3a1463eea0e5c41d152906fe0978cec82e741940674153880a02d445d414b8db61fb2088c69d0a12168a072c1cb072e09c206dc64b0c9e433a01ac6db1f6500be2c68b708027004c214803501ca00bc5ed88190f821f1c3df8eb71c621fe439d87ab01b6052c5888027217a415c8718bdd0a3611b40888b93238e432c1df813b045a05cc5eb4111802603940a58b11006a00bc40c80db20ae146c85e8bdd0f823adc0888bd717b6054c1268d9917be409c5d341539622419c5e7411180260394088814b81b600d400980e5005e2f6c40c87bf0f561f1c3fc87c11c623adc0a5815317ae074c5c9802d238e432c9a08549027608b4236851b02e70d9c35e86d517be1a5c37a86f70a8e05cc0df85a283a70394009815317ae052c01a802f10321f042a28429174e00c4050874b07a20f9424f90710af64a1c12b813b23d63a2c1af415381ca004c0178bdb10321efc39d80db077e2e4c0508bcf09721fd20a5c01301ca00bc74a8bda81b700d400980e5005e2f6c40c87bf0f561f1c3fc87c108520f943fb80db1622009c85e905721c62f7428d846d02962f5c0a98b93238e432c09d822d06ce1af436a829f17bd054e2a2842907a23b6c5d390710af62c4a0a5c01301ca036c088d2491621036e01a801301ca00bc5ed88190f7e1eac3e387f90f8238c45208a4502222f740a58bd71fc22e4c01691c721964d042a4813b06d6036c116846d0a3614841b386bd0daa2f7c34b86f50dee151c32e85ab0f0a098c76e414b8026039408886e517b9044601a801301ca00bc5ed88190f7e1eac08891ad17ae3f845c9402f8026039401a84f9005e2f5c0a58045148e290c2a283e50842420a0a5c42907ca03940098b1102961fdc22687c109f200bc5eb84430779052e27c801301ca00bc5eb84430b12291c5218fe1172600b47b28bdf08aa4d0485f89990f8e1efc236822d0a361fe439d8fcd0bca413c2f586bd02762f3c8e981d317a100be27c8589002603945208a45006a10a422987c70f7e1fe439d87ab0cea2f7c137802f1622459c87181c7039e073428d854b08ea2f3c9d385eb172650148278153097e1e1437c86f50f421a6c1ce402f84de0394009867517be00d422987c30f9a1efc3ed87ab0e7612645208a4508520f943a987f7077e2e4c0508bcf0396071496a84710cb6295c01783e70982123c0a5871b0a3a1afc3aac46708ca1fea137c0e50026114c3df87ab04de4804588426f81ca004c33a8bdf08a61f2476387bf0e761f1c72384f907ca1d4c3fb83bf172602840188bcf073609bc1168d93027622b4935475381ca004c27c86e59fba19ee6968b928ceb114c3df87ab240203940098b1109f217a422987bf0b1203940098675172600b49f4467589f217a422987bf0fb6126421488ec89f30f9400980e5006a2f7485d802d172642f458884f917ae3f843fb8445085243043e083bd87a22e9c5238a43077913e600980e5192e2f7225dd1af07323a22230cfed2145074e2c7821f21fa074a1dec4211d6e41c4937857b08c63f0c82883e283a7080400c80170352074c09990e8873310842c4821f23f50d9e22184e9083a179214fc6971f810a2659080a117410556281849f1d16006a088c8190f7e1eac3e3880b0852147c2be90bb1fae172425d934c81cb00d40aa80e5103a0494955801d004e017c21483d1249211345ec87bf01f203cc39d829f1d4e415c85f904f038e193469440e5806a055440e90730412007408890bd07ca4aac09287f719120a24924914d06ce33cc0728c408513055401a90bd103a049464483e525561fdc00e8111229a0a241b3c3bd08c10a260aa801d006a41cc08883e525561fdc9248cf31012348a0aac05f08520f440aa828906ce0e642f584f9024a127c88c84210f822aec6e8820900d913e627c815506ce0e642f5858922ca0a2227cc2891a5a320a1ccc3670b3600d41448f0508520f445648acd22321f043df8eb70f5615244c9851d08de3224092849f20e2495c747867108ce3e7a1b3c035051244643df87ab0a92148428e873b1b4a413c1b587c11d6e3c140aa825f08520f4411d876d0ee21d5c1b38a2720e2495c33887b686cf0a2488c87bf0e763694827836b0f56264c06d87c11d6e374427c839906ce017c21483d102ae05c409591cf0cea125c3c484b30b3e321a33ac7ab132611b439d904f0276110c71044f98dca0e66696828886cf00d41448f050cf50a260aa805f08520f4422687c11ba20d9c565828908420e6413085eb09f20ef4092849f00da170e1048aba89f305541cc826106ce2b2c22182890b1217ac891825f006a10a422687c1084201ac6e8805f0a8a0f441f287f726fa473c1048abb1f024c32144c1550852296414443bd9db630721ccc155085200d41b38acb089a1f046e883e5217600043a94367806a10a40aa844d0f7e1f6c3e08dd107ca4b5423893872456)) (q (ReplayFast.packedGroup 6 0x208c3df87db0f8e1c742158499007a25c44f2825703b6079c00590d51cda02d41318c7b1916493404949e58bd2490a4ccce6d0276253464144d98bd610fc1268dc51cda13648314971885600f421f8533206e0fec35e846d21992536092849f1a9922be20784c08b633f0c45782570b61188623684c08b6310fc31040938bd200f421f858921aa39b48be8093027606242d884c512da1bbc4c04621807a39b48be84d707f625e428d862091db00f421f8ff112e625c42e9917c915f02d441a888f099613ba44ac42b007a17ac1268e671cda4bfc13148778842196c31c8894905f28fc21f85892246166c51a8b9d181a008488c87bf0e76450c11685df0bc214e436d90a3202240f49014819884210fc2c491df102717ac758821b1ab641da406c49f024e46a237cc42f0e761f6c538912c8def049c71144bb8cb6375c2768a0284d30e1413440938972111c0498d9322fa04ec0af8189098a355c4b685e50de21be20edc1db149612ec0b8880d26521bda25dc4bb03b63f7465d480d8976074468544bb83b6292c25d81db1fba166c51a86f68ebf118c67a8cbc8977076c2cd8a3509751bde41786f68123298404846f79032204a25dcfeb09750e6e602865b18150a1e86d86f683b720340ed93290ebd0a0624f915283b7203401b81db1caa22ba0edc80d084247cc01b83ff1dd2115c21f8a0d0082488c86d839b0272076c6fc8281016221da140c1231df1076e4768cff101a10fc1ff8a0d006e3ba421092230a1e47cc1cd8f6924fe02c40ed8281050e048c6e1831f0d063aca49bc75b0eb21d2c39d910a925f04fc0a48c8291db2034476859b146a1d7e4178589084a3bec6ee90db006e47cc1ff84590ebe3ba248cc00d1b4523b6476859b146a22ba476c80d11da166c51a882e921b44640a490e491db20341cd881291934d6c2b4870e915f203486d843f006e0e6c21091f324460ffc2878ee9008228347598ee101623da443bcdaf1e3520be21f83ff141a395a40ec7c11ba21b9240cd0db087e00dc21091f324460ffc2878ee90082283422b8eb31dc21d4a409c43f006e162421091f307fe3f0c774845901c63624240813905823f42406c1d1101a342a407c13f18fd20360e8839b0f7a1fda404c39124b11fd65448a768fdb2a2464647bd987a1ede5448c7e87373e941cd479b855a07923b6cc3b041630e237cc51b0aa10eae677820b19f90e6e7f583ab07360ffc02086f902060aec0f2927e8ebf01043a9cdf90e3349fc0f282c109011be621091f307fe00dc774843f141a115c0208feb020649fc0f282c11cae12021cdc1d11a16074437c839b0842166c51a8aa7187a31fc217849f024a40fc2318d9d07c50e6e5cb8bad093e29442cd8a351b3a480c231846b1d1e0e6c0938bee8df30eac37c81d10b663fac2108589001633bc68684530f8237448e58cfd02661c641048f711f6e13b43318d150cb631fc09289448e334e5c37fc12518fd1be60e88bd28def0ffc7b48f1b008236ba1d5c12301563fac7cd83aa8c8f049411e45dd824e08f2152c691054916ce215842f18b50eae2f584210b12091410d8eaf1ee2370c14a850303560eac37f85dc8a171f0475b932688cf16cc348932683b7076c802864724050f9e23384650f350e6e90184210b12087c1cd83e70b6e06ac2e98200873710842c4821f1ee20722193c49f18490a7e093880c84bb1bc44a641d183a20a7c12e822521250a7e0e883e504ba069e2f582450436069c83b8d5b1d620c9c14f8f8881df03bc71180051f210a7e1b8855b052107460e891d7053e4ffc0e8429f802633c40e8842504ba16241cd8443083e128c14f439b802607442128f5d1fe633fc0098a4b0736309461987df18c50a7e2f385890886448c21290f10442142a0e8c1d1053d142e65c850b1efd0f160a483c487db32047d48d1683a30fb40e84675a27e428a327c0af117507460098b61002609742f385130b12108445183e3212618fc1048e770e5e1eac555913f03a2480468b43ed9fd609721ccc163101d0cae09a8cfe84c7111c09d808b07da131212ec26300260f94195802d00d6193c12e83990bd61bdc5b08c811a2e00749fd439996da0e5c98c8c8e84bb098c195864f0732097433a46e5a0de427463a4675802632ec7fb8c808c9f0cac32780130dca00b421a801317aa32ec6408227027e048433a46f788423bd428785890886448c7a786db2146101482d46e59f2e2f5233ac9f11025193e009826319e10cae131801307320cac61f4399802633c2131c00b04c60e647f78ff30262004c67f839b802632eca058c808733098c03e825f00260f941cc840507350e66327826304be0a7c210807d0b36004c9fb8aaf073233fc097806d0e5e1eac73085491a2e146c22190391b3a19767f690a324050e662108589043e36ec7b886631a3e196c6408399024a04cc48c464f84c6097c14f842100fa1624009820904163dc467f8dbb1a3e198c32d8399026632040928877126e2514028819b121a099c4974547824a32021cdc0af0a8d098e0098c3f04c60e6c009825f072e0f942c6c4050a750e6e1f28bc109750d7e979835e84df04ac8e787370e6a391c75e839b1dc5098e0058013187e010c2cd826f07ca098c25dc42109750e6627a80b11191098e21083e504c616bc77a426384c610846e284470b12) (q (ReplayFast.packedGroup 6 0x248417b86ef0c2d0c4e3758a072566386418946e18dd61b82162c21b05891bbe37588c705061b86494831393923a62162c09305ae108437582c50dc205c4276825f0dd6166c4d388c71f7e05bc34189c7257209ec13c89cf12fa0c4c16f876a8dc3108491642d78dd6024c11282d70dde1b0427986e08ddf0b5c21086eb0126089416284f110c2218c3778f6b0af648f2377c8c7044a1bac33283b104f6185c49083392571185e30b8e050a2e16d2332ca070dd6273c49486410dde1ac433282fd11ee330c0bbc17704ed0b5e7d3809308421bac11282c510d613b435883b702e20894187825f0dd6166c320866505ae1daa4f3d3ad10691b8637589e7140e0e1470c91e31d32383414846858d0a1b84343841e8b9f1f1c3df880b0fb6173a194c329199d289e310845494130f2c2b989ce8c43110401e86c108561efc31091810fb608b428d8e6d22260fea4fac81d08991886220803d086e1b043e387bf2302202c3ed851b1de60fec207862093df04bc13b49e7940e4acc4e749e5824a320a4ead35f21611e8e0498d1c8ed7273c4d38a0706c60e743d1876b042521be057886d83ce0e5c449486b88420894916431990da21bc18c886a93a33de420390b09293272c4f586f113dd24b6276864084bb252412e892c93931b9c37082bd0c1619920a5c4430295271625289f491af49345b446f380ca38ea171c6f305c5194e32988d682533bf409445238806148a4e1c6571d65270620e8ccc82eb0b840ba487f858e21fa2d9c4290b650dc619c83708b9f10dc2e749bd80c2385a3c8c2d90f2126ee04991ea8e470b84391455f8dfa157a4dcc3d9223d07ce03081f290ff0b3c43f49b387fe4472383c19d0e0e06824d6c9b3025e049c5d646b58c1a186435a496d89da278a4b0c961135a25b24dac0b1118d26ce5f78125192926a63fb8cd0837f06fc5f0499b878a4db46194991887e00dc48280410212016a490ca03124228124b2c9cf134e099c4be47e588da1f9246ac8d111aa1bb44694929940e281437789ce924f0c7c67f49238e2e4b4c38749218dda281a0d3c041034d247e49c892112512476493891d12460c5c48f491793024f8c4bf47e793aa1f9c50486ef13a1241632b925091cf239c4d4848b13490ca61c989ce863b0c744e089c8863b2414194831d138524164da8317137124065f9812f024a32621c5c38b19fd17ae684812f0bd5235e31f8e0290271b5427587148c83281c50186f1139d17ae0938bb88bd3235c480848d120907460e88991136626ec18c89c4865b24e448b832d12510c964de899b0666279a0edd149230e3b320e8c385064a26420d3d2391ff63ba2049c0931fe6024c0ed81d1044201dc0d380931fe6024c2f480931fe6204a285c4ef111d0c8e82e84ae8637118c18ac50b08a5069e0d38093044e17ac5348eae85d7224c4ae896900e2242c18d8315064625944b7898705d619024b8c0b326f52236256888c8bd307440ed905280ef109472190b500ed0746561809381262f542a381db01262d844b88c3f0bd207446858a3f072e18ec5ea497181262f542a381db0bd2024c0e88d0b147e079c1cb825721aa39b405a818b030224222f4c5e901262f540ed8b61003a08942108dc30d2232040928a6c8df34c4400545e981262f540ed8b61003a07446858cff025e25c403487330e5228fc1cb85e91f2630fa2f4c09317aa076c5b0801d19e201a439b8e4703a2342c51f800b19fe082c1cb92fd1a3e17a40f38421087e00f437c4971812607446858813887e204a44ac6eb09d921de09992248df3379437c80b4905f1a6c92b46f99baa242c1168f8c8b6300f473445898e661ca47c944c998f601fc61c409383b607440498b5f162210fc2648421147e002c2c48b6308a61be459480af0b6217a45b584ed0c72477237cc1db012607445af8b110b122d8c22987c10e96374436f800504ae2c44736813b22122cf236fd06f16791626210843f144a166c51a8589167a049424f84550f82374475b806d24ae12c4104869108c63dc42dd901115cd132621f8b110bd613245b18499112a2ca488c85b1893216243df86f909b3053c59e44c9884217ac02f84d916522cf42178125093e44643e08dd120de01b400485c28127024c2d88b930992114c2f3c7bf0e7601fc5d344c983a22f4c0ed84c90bd217ac2f38bdf179e02bc00581e7249a21da264cbd71726008421f8589084228fc41791190f7e1cec8a1822d0dbe418c5ef8639099116c60e8809317a610fc0ed858913ca126444a8bcf08a625c43e387c30016079c926871d0e5216c24f2c1d101262f4c0ed8bd70c362f5c21084d88127024c4f24a17904631fa4f2c1d1278a31fa1bbce351045024e1bb8093147e002c4cc91c513e1266661c911909771f049df8c7a81270ddc04981db1e0e186c6a0825713310dde21f801d03b616242f589e5097612e421584531c721f043df87c30412374439d8729104630747358f93045a07041499063052202b41e183771f8512ee4f285eb087e00740ed8a3f001612ec87f89f1085e446471c87c10f8e1efc3e182091ba21fe439d87291e1a39ac7c9812f045a07041499063052202b435e8385076e363468449f188aa20663e093bf183912ee51f800b0bd6162421088190976349a4f2c03d1cd2098e00e8e7f0dc9024e22987c11ba2) (ReplayFast.packedGroup 6 0x32ec24c8d0b209630fa09ac027026a02d4436415381ee1cc209ac62d004e04d40a943538c1e411212dd0b91fd104d60fb84ef04b604d44da425b89de47bc12d938317ed096e8f7846309de083c4fc879508e226a209ac02717aa07dc09a84470062201c12b8595250e096c1af85de826b017c31a849909de1eec4f988631a3a15f481090ad0e5e12b4036403f86a6249a013c1f7080200fc01383fd229e1dac30b83fd229e118c6c88507150e04d424c84e7041230fc21c87df0d9e33fc1d187cf0dee32a23efc9bd203d04d624c811b026a33fc10686a11ba51dae27787df01661daa3efc4ef07da4f1c5048cde87db263c1e343a389321a842574027807e10040fb87df0746342c01392010f6a1d1454383ed187d0e8e2a28b790d9e33fc5438b2f00c20e8c3e78cd316851f7e01f840103ee1f7c6858cbb24021eb475b916b103d1f7e5a88b79278e33fc3ef8b4286570824106832b09cd1e5624c9152807f00fc5ea43c9886e1f6c3f484c31e6640aa01fc86b0f2a10040fb88d51e061cbc02f83fd11ee02bc4148915079210fc02087a90c2e14cc32b862301c600fc83f93331e1238748a08eff0cc24da406749159e061cbc39d8c6700fe32a247bcf030e5e1f6c39b880b07fa3d6c7f88dcf08da146c47b8d1c91f737e406548f7886e40ac1168e6d0276492c26148d588022d82435c4010c9d20a62be883b20411e5620081f716c2342c3378bd487471f6c3d5873b08e210c424c92052236130426185810afe2e1435e836f0d92201c4168b2f0f2a00b46d2822f07451dae0b5899b10f919be8ff8f028803100c337876b080249ea3b5c66f25ce1daa40fd3c719fd1dae201866f229e07dc8f784ef13f228e43b58471135205249e3925b19fd1dae2388c5880af00c404f80568e17039c943466f8cde2f52358c4030ac649fc3588df91d424cb4209855720911ac68f983e108263c8c72e4563806e100c2b4856327ce4122337c66f02061c2c86d86b1103e070461f86771a391c2e0fb866f0d6a100c4f086ef88e2342a360cbf708e21ad44f040ef824a03ba35ac48505824992358c66f0806027c45d466f89de245231ac20f17a907de0fb8cf285d3014c47d8489091627dc5088a0e83ef348c360866f0c6a0ba40f3800b0d6a1ac404d8973080a1b3c680820d05d625740fb81f112c61bb4692823318811bb621f92850bc11b8672c812f0d8710249cb46c18cde345c5eb92c716c519be31a92e71a2e18d43378d228d7f489c081927e8cdf19bc620842f17ae279407a466f8026150c6864665827e49da31acd170c6a0ba433786648d6b079c35888928cdf19bc0f386b109de25f2358d38916c519be2118fcb05f9199631a8d1700260ba46b38a9f17123384331d24d228d18d631a864f816a4a2a31ac6351a2d192e1ff938f088207cc7f8463585fa18b61ff927a89e737e41f042e999e60ba469144018846029419c42e988020ba468b82fd07fa364428384f308a9185e1fe8533087e34ac70544f38f821b3c71892bd1a01100669184f31a2e10041fe864f1b9e2f5c30b842d1c6e00745b14617a58e2e32279cd170802004c5bd92c717f110066918d1705d210042a190db188210bc5eb8d25041e22d218dc7c706361efa25ed1750979100617e8d1685d30ba427b8d1705d21004279454b84664b7a200c40124f513de059928a89e71fdc0098c5b15123272174cd1705d2021c17e8d27078f108c22083fd229e364401e83f70a623d6c4e1867f08ae14dc6e789b709de120438b93c71ad10ba667982e91a450ce682490db065326e48f9431b8cde12f217ec0131a190ba61828d1705fa373c174430589de26d217ecd25197a2f5c216921a85d31fdc0098bf905af083c0d7ce7f239d00a6107857d046610ec54586771b7a386c7168d51239a172c0d784f700520dbc7c342c5884602cc6f641f3a33a03a20f5c74503e505de8e78e590e6a103c6e4882881f7225416280fb0a263fac3488177118e07ac16b80b483d7024c37582c51c3203ec0bb85130d2207ac16bc31b246507ae0498a070d820b5c46380130d7e1a440f58a3f17fe27bc6a741eb8dd60b6c8f38db905f6087c4b241978842488c4dc937481f7225404986eb058a38640bb8313118e1b0407d819703d6483c1a58664832f024c05281e712fa235c67c40fb81260c4c36086eb058a38640bb80fb032e07ae50483cb0652332a0cbc6eb0d62198c320834b12860626661812b17b903ee0498177058a1bac70c8013118e0c4c35f86c105fa05c4361864b0d6a07ac022809f1592479450186410312065c1e3922f12ae23dc29e89b101aa0ba450091390e8e03ea0f5c6eb23ca280c3208189032e0f1c0f5895711ee14f44be80d505d228042a581af0a562c247c342fd8dd61ac433182db861e280c320834b068a0ce40c48197128626fc4e3895711ee0b6c3168304858b0b1417e4331802633ba17ec6eb012613b417e431193ae066c46a42fd8dd6281418986e10dda37ac50142d7802628fc69b42c58b1e228a0bbcfa7058a1bac04981770d8213cc1894177858a0b5c37580930c2e386427988c70d22166c51a86eb02ee190414189a723d226fc683833104ed05de35a8e1f0d22194470786351c0a1c2c31289bf05fa273c34188f7138e0c440bb8cce8c2f024c16286eb09e61bac18986e10d7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x116c0c5862d0661000e095842b243242c413b859f0005062e013818b179d0df634683548317062c22d81f7004e2d6c25d8452831707dc22d8411004e33ec0c5837d0a860ffc5ca849900c2015c86d8beb10b6499a247c86324ce2faa1bec1f7004e33ec208845b03160d660098be08317062c198805706733da401b83ff21b60ce4209835907e9062e04f83bb020604cc198805721b61ac41be818b18f630e40928eef029e1f3c7d785e88823009c20881f688ff19541fc4411979e44cc2088cec88b7009c6784411893203ba206c6a113dd100643192668053391c405873b00510f260098c3c878f004c68943a180262e5a197c43108210c560008dbc860b45dc67e43038fee0b9e00987bc83d7004c67e41c382d613bc4ab408383d638b2013c1c30106009c171c0131a21070e18182e703ee009c041830303860b8c27b84ef15f60f1c67593c714110b8e1fe914f0c2e2a1c2318cf508a6046c3e087bf0f863d1475b873b0f9a0b8c59a8b8f046638a45a342e388c64c9c30b83fd0a8a0c1442c885b13c648f40c5819b0ce2254c4e5832f05c627ac247870325810c166398f411b09070e04181c309de079c97b897c8387009c04181f706060c140f392f7038625f40cc818b033623844a7896f0016211c42484550f8e1c743e08eb70742118c1ec8985247a0c5419786710c5e1e9c49243a1a46625dc283848d0aa50c1697b853a86070c14316830286e7489c72e430586060c14013808306e607da1bec7151f1e0e0c0cf43738a86436c6978c45046638a4643430580ae0c0e01381f7010610ac5ed8b6708a20bde3e08dd114b5070e0f392f71125020e0e18083004e07dc9e384530f8238c475b80130605070e04181c305cf0dcc052862c83870bdc041802703ee0df418287f708a61f047188eb70026126481a83a105ce070c5af42e788a61f0475b801308c60f249378c948387004c2a2914f0ace15ac2ac84ef10c62184501897d140227cc933862b05ce070c40d852a8793118c67a811b16c90e86919846309de218c43089ff062a167491e437d83ee009c04182f700260c145af87f708a61f1c7238013249a45c49e38cfc860b009c00981f701060bdc36784530f823adc718830394ba33f2001c003001248f217bc2f709ee020c0fb80270d9e0c0c1fe914f0c2e453c2318d910a0e114c67a87c102363adc71884e714ba08246218d06860712640f386cf0856114c3e087c70f7e3adc7188e4714ba0efc424884712fa224c3c39121032606640c5819b0af61604273890b11c2253c4b7820905c20d841d0826b0f3a08b43c6882706061b244b489890d120df437686e885ef020c01381f7131e2a1c17b83c707fa13c44f142f7950e00f421581e709de2184431844b12fa1f043df91030fb612642be924311ad020e013840106be0bdc18281f70932009c04183ff006e1004215938f1fe211b428d84530f7e1f6c1e484c717b910060fb802705ee083c22987c11ba24df4036435f80262f4a17bc1f7004e020c20082f70cf607dc013808305ee0d7c5e9440186be0bdc04f80310932392c22987bf0f562f4c727934d17b90d9e6698bac86bf0bdc21585431726015c03090db08a22f743df857d137a103491e4359a22a13ca17bc42b041e0bdc1a8c4510f823744036832b80261bfa17bc05721b610ac22887c11c6e00241078dd100da017c24c812524ce3222175c1ab2145020e041864e837b41fc9994083804e07dc041801317a606f41fe84530f8e22ec4f1880b015e062c6e78ff11cda146c116902b17b90af67ad92db1cd906f60f38367112602bc4b98405088200f4423884912fa45f412b849924ce2f72041c083041e10ac3f840838856020a0c8c03708b6115c99a801a82e704c42734027804e346a09ac41323e5014607188fb01a1009e028802703ce0e5c09a819106561b3c67f86a1130e37d4919863f02e506460c8802700a20e5c0f381350c6a25741158635001606f45ea886f007a11046ea822d22fa0d7a0dec1e7072e2c640998e01121506460138051072e16320b9c6b905d503be0978e9e80a3009c02b805080bb02941b9405787fe00dc7e5841307ea397407181bd00ae115c1a983e080af362438c4051826a4b9c02b8135004e07dc31a86b500a201741158d0b008a18740818d1f0776002c3778aad155230fc24c88f5139a25ec7ba82e502ea0d840e281511c1101460288dc71a15017637789a480af07dc02b83e123de04d423186350d8212641ac4057804e07dc0b9861f0c1a13f423f835100ae23cc0774057804e0d440b9861f08fe13f4306813503ee017483280ef05e219a417b82bd1be6015c06581331be233fc11587d503a103be4f490311abd015e02b8635019e0334077865f032604cc0c88df50e2d0d4609a810302e6187c09a81f706a2118c360847f0c6a07dc9258359a3f240c464d4351826a009c86c81730c3e11fc27f859707ba0d44176900503ca06d49bc43518c6a0d6406988e706a237d20b9c0270b2e04d47aa8f530a3218f430786450c6e11fc1ac810302e50d6631a855b0206239c11588eb082613b41dd870f06b2064c45d435986aa0d649f040ef9816359463480ef195504d6013813509de0d7e0f3839712f904d609a8423004e3f2c1af4373884647cc91182871371063e1b9818e86bf04d40fb928b0132) (ReplayFast.packedGroup 6 0x10f4482826919a6324a12accd3191903d60ba80590a3214ac00980f5183632cc6b8812504a903d67f080f507fe2f7c0998fe10ac639246154563841e10bc22887c11ba23cf4645455987660ea416a40f5802630046508c61024a10bc07a452b820613ac09983bb033e058c0ae931d15ca15642ad801317fa14ac64f4559820613ac09983bb033e058c0ae813b263a2b947f085590ab700dc21e83ff24fe41ac1fa84db21ad15660098559175a2e5c031849f085e114420087bf17fe1cec22186d50b2a4d5489645598026083c2ac852b18451566009853b885e31fc0928727000a2462295c1251285146602c810302ea146468480130d6e17ac2958f69180214946b8452b9fc214ac60d8c730e12472a295c6a11296064c5024525841a1b8228cc05909d608ac28c9351134d146640a89a682eb4b9c678817517a913de21e8e5d0d7e488a0bac5471a3e016427b81750d5e13ac1dd87171fd60bc410f918889ef01640ba80931fc2040c21084f7087a397493f9227244513de67f87a3041630fc263c06d0e5e1cec256ce2d1a15121e64d84ad195110ce21d843318b105d60ba8cf088cf3f846258c8f093e051221bc3d1093e1e1c3e78cd2828b10d401681030266067c09d8145000a368a0bac17517a909a686d86d5006e13ac1ff927f1dd2010486b847d075d09561ff8133126905d668f8d1b00b205d412a8fe1086e09a498d8cff09d604cc4a14437886e04946548103090e19da21bc26919fe0eec10784eb00da1cdc401880b1a3a3e846d38e1a85e7158c86c4269887a083c09786a100da1cdc39a88031b924a84654849f096a118c08183ff1cba0f84913927e84ab3f840e5826926360952134c3bb09d609540928ca908ce326a12ac4eb1fc2083c03683bb086e0fe409d8103151d072e67f820f01df396420780ee82eb016436a84eb0396436c0ba83bb10263c7c86b86ad11e649fa0bac05903961b542759125088633fc1c5820b05e62bec03687371c8e436c2ca8175215e08b412a810924fe070413490d685e733fc1058059071601b439b87351b92391c35081cb21b600dc36a84eb224a110c2ca8175215e08b412a84c7093e12d423183ff23e63954774899127d6276c17990d6898f29e4084826b090f070493f41cb9a36083c0e583bb1e3e1a4427b84c71936049424344ff8206464227bcfe1187d131e107848b8a8e062a0e5c20f19fe0e2c35081cb1936121e03687351b92495a0e5ccff0716083c7f0818b184a127c077418b8daa13ac21a818b00da04ec39781cb1021119e119857d005a38b43a1873d0d7a38c45058712886f1cdc40588030e5e017c7d086910e261af470d8c59237e30921fccd630316319a0f6c1ed00d90ba671992a083db1cbc39d873710064a846328e2d1ac105d62ca91451d7101660428fa5010a024c19583f902ea02147f5809300b22f9c5f58be5270e2f8202cc3f902ea01640098bf880b3021435a810302ea024c1fc937f0b3628d47f58059086e004c528849921821f043e387bf1d6e1c7426382e924822fc40e081ed175a018c27b848708d611a47ea8466890f480c2838553090e122c47844678842118c1ec846689ef217c4fe90cf0b821e1a174c103172e4eec45d88651186007c244848b05d23c2a263c09f172e08cc7148bac886f004c5ff4059982e01645fd43f982ea2f52195c10307f105d6042809302060fe40ba832b19de004c0ba432b8656004c049810307f23432195c42b0126040c1fc86b508a21f043df8dd10e760f1c0ca809f24822fc443288c309161224174c8d10ae222f20cac013187a08cc6db832b218905d602f808502ea34e424c8d39012634fc21b8feb1a76040c1fc86731a661ad41e884711fd21eb43d887890fc213042e289fd25e226ba0c1c05505823caa0bac0851fd6024c08183f90d6a05d46bb8d5d1ae6147c6df8c63013e49045f881ed05d227f20bac0850126040c1fc86b50f46131c7f5809f02062fc40f680451a1611c44fc88f513fa1934292851f15e63294092893d030606540ba44c7810a1e8c0498103098e0fe62108feb07fe47cc911927f006e11a42878d8b07f224441678752898f3fac35a8d0b08e227e42568125127a064c46144ad984a36fc652417592aa2734391874702e90166238805910ba3ab222dc42f18d90e8e6338ca91dde35da14bcc0903ef2fdc6df8c04831729d40364085804e021467b417f804e021469e8be902fe33240fb842b031642845b7418b810a009c5f4817f199204ac69e80131a6a07dc21584ef07fe062c9c7846d1922498c8d887dc831702c445c417f810a009c69e81f702fe2fa4215818b16de007422687c11ba241bc648418b8a86313c3238c9082ff34f40098d34810b02140c583a3004e07dc22d817f085611343e08eb7052d05fe277842b0fee00f424c844d0f7e21843ed84012486332a042c0850746009c0bf84ef09ee0ffc4f141c3988612b467a417f802631243f687f6810b0e8c01381f7198e312c0a481c2805710e424c916b00561f3c2be91308057052424c916b025a1f3c3ec873b0fb644c47638ff923420214262858102f600ac86f836d02fd0e8e0fb80270746062a25dc6a10f710e8e67884530f823adc24c86cf19da1a841d184b3095b08249d543a39c623adc3508cc5074510461fe8617229d062e0c5864f004e)) (q (ReplayFast.packedGroup 6 0x3f9c16182ed036a16ec08b83d91aba35dc6b9851f1346268424488e4836b010c35285ad0cb9045e21085bb03a2141c1ec82ff019e02dc68e81b5022e1d343a787af0e6a01bc0008d0b1e22002a0dacc9b04b632920cecfe1249601642fe85430f7616bc9018463033a04ec0df8d16833b18740818031013e4fcc0da81ef1fce006c060819c837f3dec3e787db0dde130a09acfdd00bb04d402e81019fd6436c080405d826a016402e85fd03171084911850f020649fc0f6832a80bb016417e813500ba024c21f8e5d0ba20c7c6764135a5ce0174678842900262f840df83ab272d01760c583ff006e0174136810187fe016402185fd0bfe072c93f8101026a19542aa825524460f8420984151d42476c6fc413587fe00dc72e932d068604d21a7c6b90a2a18fc1f0405d8316016404990db087e0bf472e85d10ba60ffc01b810300b60bcc02090db087e397429c805d00ae4ef47f384eb27d63a147f18eb8863f0ffc01b810300b60bcc02090db1d9610fc72e853900ba015c11593bd1fce079427593eb1d0a0bb40c08fe3063d0c9e21e9038863704bc105806d0e6e1cd44018dc90b190a5e179871084db3fac210922302060cac287805b03db10f46c58e5c839715842b28e5d0826488a0c5c059031609b47f585ff039607b402792e7052e3fac022834f1742339c6d541ed8dd63fac02792e700260dcc17481ed1a9e2b7425e42e9802635bc5fe8233116d07b6009852517fe293418d90c0839733fc0c58feb03da319410684030d42072c971811b064d072e0c58feb03da31940e58b9883db062c7f592e703da35840e58bf683db062c973826d1fd633fc0f68c0905d2301a0f6ccff225e072c6bf812f03d90d3e009852518b909b61368059031617b47f5804f0026100c7f592e706e615bc2018feb25ce004c1b9834f066b112c71a91ca84db062c67f826d06690c9e1938dd2866b3fac632820d25ce03bc5cc426d99fe062c7f592e704da2fdc6b0837301dd09b60c5826d19fe4b9c02c85ed18160e4c7f58c070d3208344fd822d1d720bfc1c58baf066a1e64669426d83164b9c67f805908063fac897838b00da1cdc39a88031b921634136882f194d0a5e0098c5283170a5c0c592e70792004c67e801317a610bc10588b5078d0a5e61f8059031617f417e83671f4a0a5a1b3c10319fe082c021812f00da1cbc39d87ab095a2c0c6b183f9086a00b46d2813b1c9e0fa41168d7708da13ac27187010da6356c4778e812145062e9738093031614641d092e706cd05d6350817486cf004c5f78bfd22321f0475b83668a33062c9738bd48317024c027818b002633f489785268317024c67f912f00b20bf4097806d0e5e1eac077809318ca35840c585188b1b04bc95e93af1bf90d3e0098c01069e2ff22b7cd090f263412214c429224d15ae2168c5088b710ac22d44c7a7762f7219fc019067d12562178453093226f43df443397a22f5c5d386f717250dce7618d05041e2fba18ac031013e040c2b742fd8c06024c30040298e6e00a4397426d812617b46c042698c6a346a07ac43d1df1016602c80f50842488c0498103065649fc21e837283ef082c45340fb8a3e1f1c3e1871d0f9a15342a885070382480c02a846301da125202cc05919de004c678805981ea07dc1348fe100b203ec7f082fc84d309a41e481f684d303d404981f71f4a004c1e38bd3085e01f413441f783ee01643758c3f013e3f8454c41f781ea01647d28feb0f4607dc3d1826d00fa10cc03084211fd6024c0998487024a127c2568841098e170c39e426d846633fc1c5820b04da1dd43b98dd10e760c54037426d872609b41058bd489ef1bfc85840f581ea33dc02c856b0b1a017407a84f68ac70ffc2b144f78a8613dc86d8bdb188a10bc2288d2f0f821efc1198c871ba21cec542914289ef0ffc005810309ee343a2c6c56b01ea0b8a2b5c0f51a3514ae2958a048ac7376c27b43118dd613b4188843d099a0fd227bc2f324fd05d6a008af9081e469a07ad2e701ea2f3c0ba80f500b213dc2a18c39085e11443e08eb727aa31ea2a5d2b707c113de0ba80f5066105d667880f581ea05d402c869706be150c1ff8b93085e112c3e3880b09ee436c5ee85630a9610f428d919889ef1bac005865b13d647944f6434f8026293c5288b730ad639445ff40f589ee0ffc02c820f0dd61a5c07a810302660d3a27bc05902ea083c00984f718fd15c6217842b173515ae0098793085e2e5a0bac05917aa18d40ba434f8dd6267c4f68349069e032c069906508d61acc33e925f129105d6640854702e9159e11985ce8ac74dfc5eb8bdd0466173c228455b8cb64cf422a452b8336276228cce611ae913de09281759b964f5207ac6b7045626aa02cd2e702ea016407a809309ee0cc402c80f50126146427bc42109ed14660ba801317a605d407a8059091f024c7f083c7085a09a686087c10f7e374439d819484ab14dc0f0810924fd03d60ba805901ea33ec12a810309d60eec099819f02c6057498e8a970ab60cc212ac0f5152e33ec02c810302ea4fb412a8be915b63244009849f1a6a10f41ff8e5d24fe09a491383e108c63214883425581ea01640ba8cfb27da13ac54b81031fc2004c12a8a49172a2ea45f0826900c2127c2474255802633b43508a97226601b439b87351006372494f8255006e) (ReplayFast.packedGroup 6 0x7b60498bc903a3007440e9118833b07449b3809317b506560ce8c4701264a645cf413d81ea04f40ca8cc303a34d9c5ee4195827a03d40ca87f726ce0d7a0cac0f5015a04f40e893670df20074010842f223244449db91950f821efc834822d041207040e781c71ba21cec149828f104602042f8838506d6035411d876f0ee21d5c0ab81950932036c549878483a32eec8468ba6832b1a5c2ad413d81ea04f49e28b92827b2e4494c8c7481eb3d240358195093e04f40e887f7033a06d46748a91044e390c08d8e8f047a118c6729233202203d20e8ca89002606c4623809303a231ac9c88ed508a50746049818f18de092468281bf1fb631ca0dfc69b072a156a09ec195027a44643e08eb719a642341248cb6827b311c6168013027a09240c58c52827b01ac0c7813d0492315c7418cd2827b004c090845503161f043e187c91d6e1d2c39487cd1d8e49bc813829d15be03dc7528465009a05e40e781c7028204f41cf87a10f961e1423b8649092506560ca8c890126321a0dac093198106c662f809318b9067661a8093186d065663a818b20e9063e1fe8d910a1a453c2118e0b0c2e32e44e1418b88aa060e53987c0828b15f424f842d2182499c3e087bf07aa0f4c75b8f15096637ec34e8693201d04d624c9130822f440c3e0410184364ae207dc12f237a3c3206fc7c91d8e1f043a58eb7024249bc8b6817908c64162067c68d083d029617e84f1118d027e1e586b71cf5020e018827f031e015202ed2a1046620141c3877a80b31bac2f68084806704b4019405784160834603403382923b9c9e7402d80ae040402e80a5006600b41ac8be2805b015c02e802d0066040406f40338066016402b8101066101666788033805a015c7f5805d0106040402c80330bfe13ac1dd80131fd634847f081030266067c09d81168067015c080802d00263fac69080831fc2100c02c85ed05c6004c61e8013085e1e4c68a402d805a015c0808d0a805b020c7f08c3f010600b402e81330206015c2018feb00b2010c2ff8aaf077613ac0cf815d02c6078487d906521d100b602c80570106110c02e81330206100c0218aaf138a00b428a856520ca033423483db1d4500b602b840307c211a4824841700b2020c2218435005a01747f580a504d2010c01981c10ac23d6411685e50db619d2019c1330206016c832803321d22afc87d408380ae040402e80a5010603ec1ac80fb00ae3fac02e80a5010604040678059062a004c04f40fb80ae3fac080805d014a016418a80cf01060cc41e480131a420ba46868013092a344a041c0570202033c02c83151fd6017405280fb17c6301c5fb8c03173230241e88499010503ee02c8057062a33c402b81011a16015c7f5805d019e30fc052826901f61cbc2a3806c81f71cec71683a281bf02941af40cf80b2015c2f684ed0202100c02e810302661ad4475856d1f7a4194065409f97f22e5c5fe849517fd015e02e81330206016417e83bb00ae13ac0cf809f006e0ffc21e927f07ea0bcc26d87110d5e033c2fe4057813e015c049818a813f027c02e80a506be03ec02c80df0bfa027c0c5833081f7016406f85fd0316027c02c80df0bfa123c02c80df0bfa017417e809f00261abc3dd8d1308aa1f043df8dd10e7603ec0ca40df80ba016417e8093019e037c198809e819f00dc21f8905019d037e7ee809f0126017402c82fd0776037c27581030266067c09d80131a42045e009853b1879037e2d980131a420d42067c43f1cba14e42e883ff006e3ba41dd804300ae4ef42758479082a4fac72f8399034e3a1417d8990813f016406785fd013e062c68540cf80ba033c68b844300b20bf436a84eb0126027c1dd8043155e342c01b83ff1dd23f2c72e8479082a14e41cc8e5f052e2642067c093013e12e402b8d0a813f01740528bd500ba016417e83bb01be027c7f080cf1a7634e47ee8d3f1fd21ec43f0847108620174915813b1a31033e06f80cf00b20bf402e85fd0d5e03ee10f8ae10c3a1e6c8c440df80ba016417e83bb01f6037c69c8c8f09d6049423340df987e016406785fd05fa0174357842107ca0eec2438125093e05142c7821f09d6037c0d840fb81f6323c6818c4a81f7016417e805d019e17f435783bb09720f94224858f043e3f0c06fc10302660d5c18484a70a3a116406640a5814a4632067cfdd00b20bf40678d17187e024c03282690915033e02e809300b20bf4067870d097204cc081806507ca1ad413484710972492c640812511b224fc2469106819f0174099805905fa040c1dd819f0276033c6818c3e819f12e49258f751849017602e8059062a01747f0854300b204d42fe87bb01f6037c30e92e702063f84679858f27da114c24c87c1207e1d2c23192030b5e40148a480cf040a02dc17f8da118f5037e2a1809f00623f8402c80df0f7634ec3398d331a7e34e424c84711fd21ec43f084c302764fcc70388c081f7017402c81350bfa292c07d40df890a037c0c140fb822e01742a18fe1026a1eec02c85fd03d6150c19a8fe101f626b40938d5912024e1c5db40fb8a860cd47f08031013e03ec22987bf0f562f4c5ee8fe9001503ee6088bf9181a2ec486080fb093e1efc81f87ab2725045e67f805d026a0e2c5ea820b00b217f42c785430c3a28540e08fe10d6a4904081842105fa492c0ce8ae103ca))) (q (q (ReplayFast.packedGroup 6 0x3adc7188136849731d42be802100c210b486090cb0f821f1c11b8eb70e96202c14e930519a605120a3c249028d091e2349410828f3d240a381d184ca33020a3c219004210b407d90c10f821efc3e1874b0e761ca404083c5197a443464140fb8b1e3dc4211843d1f8640e425189c1002e06ac482862481b7036c07d81d1003a41b40a34215835608020e8cbd121821f0475b8156833f11a4808415799a62e9a07dc0db013a01ac07d8157172506262c78421087a267401782eb1eed055e5ed8421004210b452390c10f7e1cec6db822d1f6206ac219843d133a00bc85140fb81b603ec00e8147885a42c40928c7c822f118c104910682230ff41f083dd20222ae49f540db813a036c0568111028e045c5c9859b085a16fc0108bbb089a1efc3e1873b0e5236dc116821702a20ee4952828e82a313d42fd88c6828f10b400e89f4822f0ff445d81471171044606d80ad013a04445c9830f07ca10b42df80610042045c11290c10f7e1cec6db822d046e184c27a8bbb21162a248d0889b107222e410a87690ece1f2c3c6830111521b8c46585c70b8a231484483ef093611dc45f411797922a245da411181b610b400e8111216630b2088c1d101b7036c08b8111172615f42cd83b7085a16fc01090cb218208b43e387bf10161cec9828081174e3ea496b814d0012465c0e08217052217ec375817114822f5c6f784eb109d04462168157003a166c1db842d0b7e0084088911922224edc8ca90690f821efc1168209038203b46e8873b0522208c78680810bf6046c09d819f09d6320a088c021003a017c2be859b076e05c421685bf27f648f4229921721621f043e387bf0412046c718880b0e764c1475f8081045a08d411b813b02a20624375800b0222465483481c1039e03b49a2819f0e0a29bc1e983d51bde1e2c42986c50c0d062625c85fb09da095208bc0db0afa02741fe81170312091c5d185f910b2278c42d84eb247a2e6a123c42d089a1f047188eb70d2e3c642838b91093e152a0c4c09d07fa15f40c4824b17ae091c5ef424b80c212e491e84530f7e1cec12585f910b5062634b90c10f823adc7188f190a0e0f8423184af093e2e9a08bc3fd085a00744ea8545022e06241238ad315a2322c4108822831300742be842d242e062486081250f8e1efc3e1880b0e761ca49828a6f21d5045e2a2857d022e2ad455888211046320a08bc05f247a045c42d85f909d9036e04e806b04d2036c5c9842d004243043df873b1b6e08b45ed82250b1e3ec495c8a47174e06ac1848fa91ee218945eb8469042710f44ce40db885a036c0abc819089d036e00e83b702e20c3c216806b004209b422793b7232e41a43e087bf0412084c0e081c7039e03b46e8873b0ece208c7868ebf01021d4408d822d046e04ec06a81570522067c25c849909da036c2fb8ac127e909b6216826d22321f043df8dd10e76208c7868ebf023608b411282411f624ae400c81a903560c2453e819484db44643e08dd1104632ba134c09d147e2f6c51f8228848f17e427589e28453007421693632161027604e902d048e0274114939d00ea492499b8bd6848f0274816807517a507b603183f082533bfc8b0409d813a01d421681290fee11343e08e311d6e004c0f68b97206a092462941ed885a04a43fb844d0f8238c475b8013211a2f4c81a8249192904a60098f4917a502a6054918c81eb004c63f409d80ea02740098c3d0fee4304009842d021a31fa04ec013013a3e5c5e9409d9e922ff203ad0c10f8237440098a16804b0ddc860402381ea04a40f68023004a4a3c07b8bdd0846027403a883502361d8a012c1292532330a011c1ed01ea004c12381ed01ea04a43fb801315d22bac00e909f02561ccc39a8dd10e523af46e487c104d235bc0c480f71a8e102c752844d02f20094011836105be3aac5094269a13e1ce40958e4504c7118c901905b0a2610120f6c0f5025209340f6803d1cda482c09d826304d211543e48ec701ee22b40bc4269807a482c5dd40ef842203ba0f6c0f503da09a2089c75b0eba1d2c39492bb022509a6816835e84b71a5c13b41ed81ea04a43fb824d003a04ac84f87330e521cd475e80f7081626540bc4129825207b211dc2432702005c04741ed9dfa0f1a0dec42b245504a60358128827b108c33f8df11bea48ca094c585025103d607a81bd027a2f7488c87c11ba2208c644413d812607b409e81d785ee446209ec1ed027a01ac11d81d7001617bc9da801d0026084467e83b726264cc20ebc00b033b075c0ce423b803a008421781712232444412d87bf232e12649fd873b038e073c06d808102a20dac11d876f14de1e1212dc01d004210bc88c91110f821efc83491971ba21cec0e3882301020dac06a858683db03d40f6825a833b10fc1fe8a0d0339096e217844f0bce2f5a0caceff03290956431923c822f114c42b81168497304c03f8bb883db024c07a8bdb027a03d40f641d78bde110c1fe8e0b0a66283423e847920fe176c70e86db03ae3bdc2ba41ed804210bc0359111089e08b43e087bf1d6e1cec040813b03da2f7c5238697174e127c66984af09662f44231811b265e085c00c81a920ee3aec06641ed8be213820dec0f513e22e4a0cec5ef07fa092c0de4195a14603320c4c69713a104f607a813d032a06740f68bcb22321f046e881891e19) (ReplayFast.packedGroup 6 0x2d2204ec09316d1008e0118249004610b4035809d1e9206268a88189035b11443e08eb71c6204da0c4c825169e2a2459f4137a06a334c63a409d9f2e027412a8a1d14422a2450f409d9566046c1138f97085a2d140b58137235613bc0c4809d164e2cc4592814312ad0276211842d00c2114443191588103052404e8134804701ac58881c7004606b404041c7885a060422880090f7e4ecc5b341bda3be455c28b8fd4835b10f451281bc81032ca421684510f7e1cec0c08001010213645b1418188a21f046e886de822b10840cf843d0b1e267477c84630645008e01180ad027231dc0c081150afa4f7c5968b3f222e2d3a08ac115026f10b45968b3f169e04348604115822a2d9c2168137092e46ac43a81898bee11345a58b59021a2ce20c0cc77015a04e441b8b0d017a4b5c58f4137887a47b208ac12f085a045459a8b55121a2e2a08ac42d08a24a2c3e085f71d6e2d8c3bc8b6a81b7017c2169267001242c206bd0c11cf2334a011c02316224f7c5ae40d18b1e4dca011cb670842008c82d83df08d202f4068843d141a3be2068d36101a1008e210842d017a4d8401180d101b611ac23483d921824e5c3e082091ba201a400480d7078613ac2fb931d1fa5036e21e80db022a06040c992d11339045651f82130caa0b0c16886511466233c0f4889281b7480c2d78a25031103465b18b29047a2cf2011c0d1087a036c8089203004600544828ef881b7034421e9361085a11a41ec80db21824e5c42087c1041204dc85580d709d639ba06dc3d926c210b42fb90c1272e1f041048dd100d2002406bc43d084200bc7b7923f0b7605042bd9071143d03469b08421085a2d1406884630046006406b93970412175206bc5f709da487443940d199ea3a3c59840bd884210b450d8b0b162a2c3424f8127207e08f42318d8f16364044193903c813b38948964023a4060bbc83080d0801f008c06d902d001d024641a8441007a0242007c02301b60274035800f0179033e34580ce801f035c04e80db022a3bf42548c75093e018c2be8ba5088200f403e842d2182499c3e087c70f86002400780111ba21d2c405872910464c1451e804900960b9407982410276022c08c81ad099e3d6c1fd83fd0a362f1c96f81c7047106b651e842d0afa43043e3880b260a499c42681ad04730d9411c4241a1821f1c40592670afa10b49d48e6d10861004116827b09ea17342e588510dd60dbc1d24115813a036c06b806b1dfa1104929842d037a0904850842d04822ed408a844d02424e843e4424198ea47f45e441bd844a26740a08463092e414491f869127b6430208ac0f71791035e04e80db1dfa0454254857d09de10b42df81ff21821f043e387bf0f86374440587db0e524c149a3813b011631d4031849f2526208c200934d0012213451e8bc5051a0a2c31081bd109e211402480d71bdd045604e80db1dfa10b42df81f5268e110401e8217022a3d6c1fd83fd079e487c1de41158276110401e80e701c605b4240810b0036493c22b811b082e3c9408a41f5888200f42108a3f268e07d4120816c812307d404841ff888200f48ea883525e6006c04880e704d102f605e84a90afa10b49a38efd089a1efc63b81fe84d33d6c1fd83fd079d07fe09d8f1318e9061e220803d0b7e13bc439808b123607d40b682cb0706251c2e38187128107d616780e707f6061e29e850109f105be8bc8f6723d90506210802f133a162c85141378842267477c93ca817b3bf463b8139088200f49298243174a4d1c05e83fd147e3fc47ad8d050a6e14c4073810b02ce11e42679019026e006c0a0846b0186428c06c8599069e0a0c48f414187ba105c103834f13b904de073810b09b6135c00c82ef08d6428c58b8d4b07b604dc101868f050a1adc3308578826f00640738d05069e07d409b80cb030e247a09bd2ed0659042e7c18dde817b4d1c5d282431dfa31dc09c8441007a494c21685bf026e059c0b282692702006c68280bd03fe0504085816f08d6030c85180d90d72166481c828307ae247a0b7c0d320c20acc1f1860b082e1f54103414184864d1c0b381ff007a16fc134801b017a4e045d2844124a60afc29e8ff107f6135c0a0816e83ff18647ab416f9a0a133c26d826d01b2081c0ff860b055e105c14282831d1a24740b783e284db0c342cc8285128509a60b38441007a494c00c81a9079e467480483fb09ae11e4177814188d60f5c6a54137888200f409b801b01c64bcc070927307f504de2778441007a0f3c1fd844d1bbe01443e08463018e374467a88db1e1a03dc5e24115879e0fec226846d0f821efc6e887db1e1a48ac60740db81b6092409b80db013a01ac7a481150afa108c2169033023609a422687c10f8e3adc718874b101640d453193051842018c42a8141028909a66188c750d42127c8d34255844e108c21e802f133a11ac2348fd5207a08662dd85b70bee3dba08acf49084610b410c9033022a046c1fe8a3f229e30d468280f708c60324062881711c60ccc47441159e92086408a80fb1889092e67a8c40822b13bc211903302363d0c10c842d089a1f043e48eb70e963b1c6168c41218e1a4408a8adf185104562c785b90bee0a3413e863925720bfc6ad81150fce30aa0a3d0c11cf20e3209bc0db049201ac04e80db028e3d242119033023610b4125844d0f82)) (q (ReplayFast.packedGroup 6 0x354257838108c64fac0cc80cd067e034a0cdccfb0d2e2fb40928c908317101c207849f0b96324a0afc3fd07be056681c8ef680a304cc54383fd1fe214dc2988f5b088200f492980e301d2014415882ad1c7e078c73681ef03f607e41298c551dfe11ec066862502b20f6c0af85ff2419057e1dd8e5f06ad05661fe83df0cfe107c2ab85550d0e05fc188892082a328fc54380ba822313ac1d781110db2428c32993eb0cfd04de3e087c71ba2202c7868beb25be2fa207ec53107fa17fc2aa84eb02220f7c85186d327d502ee73893ed19da374475b8f0d1752334c5f44025817603f40128de708aa1f0475b8e31026e33da05dc0fd01761104929806b02de01ac07d40fd804a02ec220803d00d602d495a883523aa455482a819f01fa17f40a88455118e1bac3e08781099637441fd86811bb243d45be88cd07ae22f43198159061e0ab41da88a511661e4484f8bce82b34fb409c887481fb20d4220803d24a601ac4ce81410996135c1fd83cf003605bc06093ed10e502ee012844109de02ec21180fd0bfa02143758685020a37ac8f28928820b021437584ef125a24841e583490696139a07ec025017613bc7f98ced0186108c220803d0442163c2138f712132270434081f907f6117424084a7058235a433f82b30639030e220803d031102ee01280a9816a07fa052c5fd010a1bac0524025950e009406180bb061e00f4848816125c212e42cd85fd24a601f4035813301fa33ec34b80d523ca094c08286bb033609740548bce820b058401e92e124a6093c12986bb09c6190423e855881ab05c4502852b12b206641b088fd01aa0b840ac87a5073903f609984eb07763b1408280fd18a902ee2cd85fd19da1a8422a80bb01de1efc2758beb1752218c94940c38b3617f4035817f0dd61a5c05d86eb088200f492981330186478c2768313140a479449683a907660dc41a289c700a219e41fd82db03763e12061c6eb088200f4736809722fa057c50286e723ca24b205dd3ed0d6e28148bf894a804b02ec5f48d45004a324205dc18b018602ea0b7c4210b1e087c8f693c920a228c2061c03d0882108401792e124a601ac0cf899d1df2428c10f816f1fd902ee9f68ced007a062c2208421005e494c035819f133a3be485192e10842093c12981ab1dfe1f5400d80bb0182030c62a81ad1ede13ac1d78ec4835b247492283c10c01062e0c5806b03190656071889f0901063693481330842110401e92530b1e087c8f68ae1249e426477f853d07f6038c22e80cd094e0f6435485ba8317110401e8187031339b48f68f6709ae402c150418782e649a42108441007a163c8f6824f213214f41fd80e308ba006c253848103de182c33f82c1056616ec1ec818c82e720d486a8441007a47b4127909909ae41020b7c5d71bb22992011c00f02de008c0498187189e05cc0598c2f1bc6062c80141738126061c627816f183e1b3c676812702ea08240b9418782de061c0598093032a108c2178ded031106566648a891921061e0b7806b031e061c035818302e60084217844f21961f041168e310f72108c65c8209087e1a842d585950a0e26ec89a85391e5d061e217844f0f7e1cec2648cf28307024c67b4023801e05bc0c180b31bc6061c0118cf7043a06260d68cec830f4e7c0b74183801e008c0b78183030e313c60f844d0f823adc66987b8830f475c0b74183801e05bc0c1802319f2113c3e08e3102e6082467b84bb253d060e0b7806b0b4e33b463d85dd19e603ee11080fa813b10bc24c809d252105be4cc8bce81af22e426685e48153049463d409d8e761f6c6db84c1045a4a52011c42f0ad5003e0078023013900ae096825b0055020639d8080813b004c5af4023801e008c816800f013a008c01e824d1b2604ec6e785b1015216c45a6803d049a364c09d8b3d1ce202b66e8874b251a4272054c093161a2c7c587849f024211543e087c901be3adc76382f1204e12cc0bd8b230d220e140c1409d801e01ac0118b69013a3bf42209253085a02b406b80a924a6110421681c701af067c0a08225133a3be424b923f08c61a449f240ad813a3bf40fa80a916762d1406d8b8b168e41e45aa40a9963e12a4587409d9dfa02745b48c770882494c05480ad24a6110405481c6815b2c3458a80d7163d02a62168141133a125c7ef409d9dfa31dc09c8441013a2d245bb8b57171a050c11c84ef02de240a04ecb4518ee04e4054939509522d3c5878b5320da017c04e40a9885a108451f84ef012220fc41e8187089a4ea473687c104e62aea04ec00922d1008e0358023013a02a47a48189164e02b41248824815b02b40ce8b330d4204b413b8b31037e3f6c59c4189849210bc7a480a9012606220c1c5f1124502b67a4809322a102a659b842f032a060c5bb80a90159060e7a48b57030611320cacb37171e3e5c056c21316ad02760358023044e02740ca80ad16d206748a88b29085e09149978217035248d42f884510f823adc59e8b4d204e2daa0cac023013a06545b48b2916ce09547ed8b3d16d6446473c93d484ab2d8c22987bf1dde2cf20cac06b0046089c5908a1b265e085c83b8019035206ac184830702660652113c09d044e2c2c5968b35048304bc72c82110d85089e5ae842f08a21f046e8822684732c845c7840d1719089e588812f00da08445b342139512) (q (ReplayFast.packedGroup 6 0x26c0b983c7085a04563678114830301dc0098bd302ff2a1c0b9c0131352004c03a84550f823adc71893c7022f40d467e409b80ee004c5e9809b001e01d42cd86cf009e04560f580fb80ea003c22887c101533adc7188a5c8137026c009808713522cac3fa8a6a813702a404d800f002626a407d820909ce046c22a91470f92099c8dd40fb8846004c03a84550f8235549388d1481534b3c04dc01317a601de03a92c7001d01d6009807500ee2d7a03ac07705c6004c03b80931a2601d403b80a9001e03ec9268fa3013646dc3fb40a9a1821f0475b8513258501d603b807500262f4c04987bb015101d603b807501260f1a03ac00f2386004c03b8115187a11148f684a3084211140178077146a101403a801314a241ea08ac01300ee30f403b844523da125c21680750a26004c52892030abe118c4d6903e8153004c00e84f680ef02a403b8b66817b14cc83f85ed033205fa054c0a9017a03ee0fc800e817b28d403b80a9017a024c5b4809308b62c4422a87bf0e76003c5948dbd0002060205ec093147e289422a87c11d6e2da4210858f07ca066c21e800f04be024c0b78115133a02f49b08116815301dc5b380a9146a024c51f8425007a1104007825f0b1e0884546842701f62b847b884ef213214f41fd845d0902129c160867f0d0e19a42dc86010e223fcc6b440a980ee28d40548b668187405c4cb40a983a228fc049800f04be030c0c680a8818707440498a3f0186061c049800f04be02d40b941d1947e024c007825f24a611040b781f5045a075c2c78421064e267485181d103564b2a0ebc42d16d10746007825f089e39cc3e083bf1ba2472c58841c9839a23b20c4c17f112a25f2085c00f04be087a048c0970e2101de0858077012211543df873b188a348c03f8c868123003c04880770216062412f81e7249a31142178c8703a21b3c0988d05024e203448484eb1a610626048842307fa36440858077001e28d40c4818f001e34bc6228f410e761efc56341898a2a14341fe83dd146a10f41938a0d1dee270c0e484a307e6107c28d857b1a5e3d1c622410b801e01dc0858091150e198c660410b80ee0244007825f150e0ff46c88423007a11049298a3507ba1854085824680ef0244007825f044201dc0488a8d0882109c1108ae1007a10942c78093146a003c12f8a3f249a079c7b880fb213213bc29e895b07f6117424084a7058219b433f868d0d0e19a44c089671306245c4bf832106d237ec31386a281f71104929809302de03ea048c18901222f6a0c4c1890122075c007924d003a465c62241c784be493490341898122075c007803d03122dd409d924d129a321a0c4c1ff0123075c048800f0312024c01084c683134714005409183ae28d410c8b930882494c00780930842097c048800f007a1104926821d0312097c0f38227038e025c1094227801e097c0f3924d0126061c10fc0b50a150626007809326fe00f422081891ce50876007858f08823f0c92692530126108412f92b5064e4144251822d1cfa09ac10493c9043a270210cc58f001e097c10c80af001e097c04981e7249a224c300801d0842087c44582090eda311c357842d0b76225c85883d91119087e73f8e76831308b40c442198882494c2108093001e097c10c809182de063405a8090831b024c0c642198126087c10c842d0856349210fc58f08823f0c92984210126003c12f92b5064e4144251822d04a61f540058dd504124f24102821d8b7618040d586aa84330074007844f276e1f041058dd120de31f2109d17d12c1075e1098a3f03ae2f6a109c2130126373c6224213947e2f6c0ffc2291a5d0666221819883f70c846d041f984be414a0e3c44121aa39b40e380b483eb110495a8e6d038f08842138f67257101c611280710d5e17dc46491568377277c76941ada7e2500c5a7419b892e127c20f843d1681066636a85ed0bb50656216842b1a85062e051923a82bf289c042415b8c4233ca0a8c4a91a2104de21692e8820b084467e40bb8cae11fa038c5111bc21abc1ab40238b1e086c10c400f801e008c5ad402581024702011c00f0662003c01181370846009405d8fff24ea00f4929806b033e041489b8f2f2146189432292c51c96022c9e38e4b0faa16541018fc700e24c8a082c025026e108c0ad92c5004902ee0a880bb026e00946e78441007a057c1fd81051cda13bc2118093278e3c040f38ced1ece4fc43a4820900e224246a0845302ea1f246648c911d8e4e42082c4230126174c2ec80850dd618e4082415f88464b140adc4d71e01054674b8024826f02ec97a802481772a1c012803d1c9a009405d8f5b04ae0446220803d21aa39b47c6815b030a065205dc02504ae00940498441007a494c03590d51cda3e3404b815b030a065495491371c7e02ec06ac2ad01a60f5c234846b2146411c33f837c80a32fac3108be4804b00941fe8ff10a623d6c220806b00a228fc06a84231b22453c4e1810b8cfe40e407ec3fd229e11a47f88d910aaa155c7ad84ef09020fb40428e2b1d3103560128051147e0ff47f8851b1eb602d486a8835045a039c8aa810b08aa046c09b4051804a28fc54383fd1fe214dc298851b1eb6110401e925300fa01ac0a8830f0266014425c92e102c2424423e8479045a03f408884550f821f1c09b8eb71016057c20b818b0336) (ReplayFast.packedGroup 6 0x29619c80a4818701d4026845b04be166c00783ff1b22453c2838463013a02147768697089608243e084e71d6e40ea04ec00f07fe453c6c880370bfa072c2aa809780b637e4996404d80ea097c2cd800f006e11049ee8077010a0134216842b26fe3394107826e809b01d42cd825f00ee021400793dd012e083c5b9804c812f01d404b4077801e0ffc7f8938f006e17f49758076812f003c1ff8ff10a364f7422887c70f7e202c3ed8bdd0afa172c11682bd17ad01de2aa84f300b501d612f80870b36003c0218091016201dc2168075041e2f7203ac075012d026e0b382531cd9025e00780870086097c2cd8091016201dc2168409080e2f2c00783ff04be166c5db81212762367c090800f07fe00dc21e83f508fa397405d80971cda094c127906b1f1617f48ce83e10036030449a4097806e10f41fa847d017604ec0b3916d20d602dc8ce801a8123003c1ff843d010e010c01b83f508fa397405d8f691e36445408382f325d60f844668d9711a202fc06380c506b618a40d588a510ea428c16e8c7715fa19b4184829b0e3e22aa03bc00f010e010c03b820f1776003c21e8087008601dc10784510f8e202c72e851b17ba15f42e5822d218604ec42a8ba680ef11443e08dd100ee486479e8c7480ef003c0438043001e10f422887c710161f043a58e311cba146c25c8077179615f45b9929f0b92172c950869306da1b2c116882b21861e3c09d8c7509a241c424f8011023101de00783ff08a21f2476387c11d6e021c03b8c430a0e4b941f040779d6e2edc00783ff006e10f41fa847d1cba02ec090926f08c60f84913805b01da041c2394075835e047a026cbdd2432330a021c3ff006e10f41fa84791cba02ec2118d91229e13f432190390c49003e026804326c2003c026910500e9013602680431621013622a87c11d6e38c40218075001e29742944043801e004c0218077009a026c8e28c3c80ef010c0c0404d808602441af4043801e01d4963804d008602442b8844f0f7e1cec5c9802101222f5c7d48ba6809b12e4048800f04be010c057809b039a01dc00980750b36079c0e385fd05fa16fc37586d51132025c2e98891013a1df4026409d8fd6209c36686c7056e181429640978122003c12f80af00ee079c0e680750b36071c2fe82fd0daa226437585bf0972220c1b686cd10561dfc026c04d09d6223a026c077001e097c03a81c705fa1bac2cd85fd0b7e02440f381cd009a2204107906717750136115830f0bc6221c1a0833b066e225c442888905b218c2021c00f00ea4b1c048800f0136073403b825f03ce025c04e810b088200f403a859b0312010c17e804d102a0eec12b8212809b026c00781cd08aa1f0c394804d01da1f1c723807500ee097c0f381c924a6110401e80910b3639d41c2826b045a39b47c6917d0186044411592a9226e035471f409d801e097c048861a812f0244007825f00ee01d42cd85fd039a079c42487c517b9024604e809b001e073404b8091085e4444227822f0f821f1c3df87c31c8e1cec3949101009a108c007807501f203ec54e8aa127ea04c43ce84e7041209c46aa8924812302740488c3b00ea003c1068175024e307204ec6cf001e097c16280918122150404bc097278e003c03a84550f823adc7189300812f025c04dc07700150246048800f04be01dc03a859b0bfa071c059924d03ce026c03a884710921154933897d0f82064c71884e712160824255929e8137003c12f807700ea166c2fe81c702fe02ca04bd067001d0246543800f00ee002c03a924d0b36097c2fe81e71092024496b906718e902468338cc280ef01dc06b801317a6026c03b80d7012e02441fe8533087e1ea47058a0d003e11b4311907f17ae02745c94097802601dc06b80911b9e2f4a048c0770136035c0488bd717ba01d406b8077001e12545c9409180ee035c0098bd301ae0ff47f8851b02e608b408a800f04be01d42cd809b01fa1bac04292eb088200f403b937f02b2025c8be8961012105ce06b8077030d024603a800f00ee035c04d937f08a21f1c40587c11c620ff47f8859b04be1bac042855d0a36110401e8bdd23024a7c96f86bd0d2208b40484159801e11443df87db01ae0ff412f80b5093246ca08ac0d7013601dc5eb40fd813601d4007825f0b3617fc4b640c38186262a06bc0d7013603f42d9811502e503f61fe914f0136185c1fe80d7013603f40ac817f229e118c6c88507038601d20bfc6cf03190566007825f12e103f622d800f089e1efc39d8d251e82310206bc09b02fe108c007825f00ea166c01e844124a62a1c1fe898f07ea36448a7845701fa19fc77b409b8336063c04d81591c161ea400f8533001e097c057843d07fa01dc22a85950f7e1cec5c9842f1b6e08b406b419b82b2063c03b8bdd054e003c22787bf0e763d045c9418f813605641fe8077001e097c95a8dcf1fe208b428d818780ea4cfc5ee415981360564299800f04be063c1fe82a905460aec16386110086021c0f18a810262032c2bb81851e7e199a0acc159030e1b3c0c6842d001e470c07d8c3a831b003c03a84550f823adc7188a5d1a0d061e04d83fd08460f7c286843d07ba0564007825f0166021c19389c307e6155445d41598136456c0439253087a108c1fe83df033e056204dc077001e004c04d8181030e2e5c8e18bfe830f))))) (q (q (q (ReplayFast.packedGroup 6 0x1460038302809b004c5448bac804b001c1e3800705c6001c01287f7001e00b40558f43000e0f2400380250fee003c01680ab009a03d486087bf0e761f046e88013093e4a4c9a68009107620e47d4906f0bf613ac5fc404d84ea003a013c42d08a21f047188eb70026045a012c2e7000f014400783ff0102009c032804d004a014400380a5016201dc0428d23144e34ba013c051001e0ffc03380271fd649a40078067004e065c0268025016237a40338027001e01349ba80510ebd009e026802500a2001c00783ff19c62f246648ce927ba027422a80270ace30d2033c051001e0ffc03380819fd649a400783ff009a4dd40cb80250162014422d808108c611443e08eb71fde088408d8cf5096e1a447f980c9064a3402040c051009a13ba033c04d000e003c0338c1927ba31c45448cb080cf0144012804d000e003c03393dd00ee057c607406780a201340038137004a003c1ff80a508a202c43e0914f013a3adc231808524de1bac278816b195a255a028c051009a009400380670102332404684550f8237441ba806c8103019c028800f07fe00dc21e83f5009a009404380431cba04ac04080910bfa467400d89e3126a133c0608e6d1bb20f82048c04d004a003c21e808700860ffc01b83f508fa0144033812b0102026c0484081801e0ffc0404091817641aa040ce5d01623da478d91150121019e0338051801e0ffc01b843d07ea11e4026808701760142033c04d001e021c021800717b50096061800f009a001c04380250102019c04b8ce880cf003c0508097025600dc1ff8c711b06019c23191f308261f941fa4081801e030c02680870102025e1ff842107be145c287819726ea00dc05d89b31fd6086c0c880d70c4a4cb46fc805b04f20a2c080868301a10206040804d000e3302040c025001e0284061808126ea118c04b812b0495025e007937508c6019c5448c828103003c05080c3009a001c622800f0142116c22687bf0102348a012c00f0142030c22d80fd009a01140128c1105122f2c229810d176d0096061800f01fa0134050845b000e021c1ff8037017600945e48bc51fd626cc9ba81970842118c1ef84510f823adc993869101a2086c14580d7012d0096061800f01fa01340508007004a4dd423180d5173633d40908b9081ab430454487bf01022ec2012c00f0142303c0128b9e8187013400783ff006e10f41fa8479010e02ec028804d000e34bc061800f07fe00dc21e83f508f2013400380870176014466040c3885a003c1ff8037087a0fd423c80a1009a001c04380bb08a21f0475b80c31df2099462240c387fe0f7c1f0842108c649bc6434051884200bc83d404d801e00ae1ff8037005a02ac765400780a2001c22d804d0b3600ac22887c11d6e38c405280b10b360274042800f07fe453c23180c315de350a052c0a5001d030e2cd800f07fe364404e85071e320212015c051000e030c0158cc300063492015cac9001e03f422d859b07fe011460882891796297c0a4802b01aa2fd42cb84510f7e1cec896822d01f64dda061c0070186042c65e849926fa036a085c12b0006036c24f8c8281fb0ffc0538d911372453a06ac45b001e0ffc01b80450672077c053805b18220a2407681491c7a04845db40c3800e166c00780d50186003c19c80a717750356028800708b6166c007844d0f821efc75b8e3101aa030a07dc3ff0356467420993bc81af0f3c11f8f8a818700dc1ff80c31f9503562be800f006e0ffc19c81df014e016c03a85071e32168c580869101aa17e45d18135182503560078339014e15f42cd84ef0d62218c430902118262adc68040c3882639740f983f480eb00dc1ff8f4c800f01442cd8075000e330c003800f008a46941304091a5d60f84062887480eb003c043804301620242003c42d0afa003c21e8e5d0a36030c02f8e59000e2a0c53f90c10f8e202c2e585c906da4df40a28c74800f15f40618075085a003c1ff843d1cba146c25c808702561134859921901b61f043e380070412127c24e849b1d6e202c98285cb0b9208b41b680d707c2118c82184b70d96168434e882b09f629bc3fd40c3801e021c0218bbb00ea030c104842d0afa003c21e8e5d0a36021c02190c10f8e202c2e486bd0b9608b41ff803707ea11f405d80d707be035420a84170dd6080410184f5079e13941bd906a81af0ffc01b843d07ea11e423e8e5d0176489c27e805b01ae47cc20b8201040606a41e785551dee0a44184830b05e9035e1ed83271385035628d857d085a43043e3880b0b9608b43e08eb7001e0ffc1ef83e1082e118c100814724de0f3c0ef8bb926962eaa061c42d0afa003c21e8e5d0a36021c02190c10f8e202c2e485cb06da1f047188075097201345b9929f0d424614418872101862efc5e682b50772085c425907118e9030e0078087008643043e083ff1886141c9b583e080eb003c1ff843d1cba021c0218051009a166c0588f691e36445486092eb07c21efc41d80c5252621d43798ba880a301342cd800f01424f7403a819500ee114404280510186350c0018cca8187003c05084510b36056c0424075801e028402692b1009a01d42be800f07fe3fc428d80a127ba43043e387bf1016172c11690c30276030c3798f1318f5030e5de8855175101d600780a119f20136026807504be166c00780c30162) (ReplayFast.packedGroup 6 0xc5bc41178006342a08ac0031abd04360018bf68217000c699410980062b8a082c0031ac903f60018b8681f7000c5a840f580062db2075c0031459037e0018d1681b7000c67840d78006347a06ac0031a3903460018aaa8193000c55740c380062f8a060c0031809029e0018a54813f000c61f409d800632ea048c00316c1021e0018bd480ef08147be801a80a317dc84740278d36027a012cced0d3633ea009c3f7036e36c2007c2231549001e1db825f00d648a40124003801e004c01380070126000c052401380260142029c4791cbe0ed4388870f099e0302001c09d0122003c001802d010e009c01b83ff000e3ba423e80bb0082014c009805124da0b5403b809308aa1f046e891cb1a0a0ab49438c870276037a04ec007000601dc0c14091800e024c007800300ee00b466040538026001c03b800f0126014402993dd17b5014e0188ed717f9009e0098077004e001a028c07700a2001c2df8053036101de0078077000e024c048809d014b00dc1ff8ee921b60294053409d813a000c007802d01860b5c107811e8187003c03b83ff000e000c01b802d013a021c774847d01760104048926d05aa030c0d79133250e0ab463d813b01be1152061c00f005a32d2060d0e11cd902760078007012601dc86d8091014a00dc1ff8ee9013a029e3858480814b0ffc1a9819107c10276007800700ee436c005800f000e01dc001802d087e397428d809127ba021c5dd84550f823adc3e3871d006e0ffc774847d0176010493682d5020e2e9c93f926f0382118c50c854e8123014c03b408187ce20b203bc077001e000c016809d0fed01de03b835f001e000c01687f70102108c00780071dbe1152040c01300a230f203bc00f000601440038077002616f4624407780060d62028c07700a201f402980910102027616b8013000633ba048c07701224f1c1af409186be0204009842f22321f0475b8e31060a000c81a8cec8103003c001802d0fee01de03e8053800e003c21f8e5d0a72436c1ff8003005a024c1438f55084602c2026c0ab076e3464099810302c63bac7ce40038006001c02680931546003a026c04d000e024c0018264809b001c026800303690146003809305c5013600780ab1f32004c0038003004f024c6884009827e4bea001c003009a002c003932f0352005c013800f0246100c0ef85ef26ba016c99883b11ff9000e003804d265e06ac00b80270012003c09180a101261514029805107fe10fc77480bb277a397478e8415185a000c0408c4080a30144029c545000e013499781ab002e009c004800f0246024c02983ff087e3ba405d93bd1cba3c7420a800f01424df403b8a8900060204641407798ea003c0508081047a32f2029c0130a8a013402987b70fed014e0038217048a003c09180ab076e009414a85f11589014600780a10791013602980510012003c0509325009a06bc616405180ee0134003800900a2003c86d83ff196e2a240018c831fb6158c68484f51d9101de1208008809b01340284053800e014400790db001501460048013020a1b8467e404d9f36003a004c00f00a6001c00480510246067405083a1001e001c029852300120144091819d009a1fda029c00f0012014402980a100ee50345e340778012001c10b9077060e024c0078077087e397429c93bd082a00dc1ff8ee900a2014c050808109de05ac4f189510be2158c0488ec917450246217844b078a2f140868bb0810310fc7ed847d09ea05a44f185d109c901de02987f70012001c10b9077060e0c2499781ab0352003c02881230142013451d8067a1464a2419e81da80a7003c05580090246001c02983ff006e01047b480bb004e0422029c00f001201441db80ab000e024c09180a10b2a085c122932f262a41dc1478503035617c42b682ff004a16cc3c184ed089617943e084130e963d5402981a3034a04ec164811b0fce3cc45dc4025848a165422191350049009e10b830720ed009622183b70156165410b8245265e41dc1478019002e140c0d483071b0e1794084815d01d613340d14009801e048c003902f001206741af4009800e024c004800f0142009460a8d0517922e7c88c8013037e1efc5fe8c1b07fe10fc7ed91f5181d00965e880070012003c1af83ff0d4231dc09c8093127224cc35b8fdb09dd002600780ab1f32003c817835e800f001c1e38013001210b4003800f004a028401687f7004e019c5e94027801e009c5258024804f001c007802501420024216802d0fee009c03b921906e644cc69a4027804a003c04c8de3014200b40048f4501060824003842d0fee020451c80270bfa1ffc6824081801e00b43fb8ced1b8234d203bc00f005a1fdc5f08bef22ee2ff2004c013085a001c0078025014200b43fb8bc100ee42cc22880050f821d2c0048feb154e01cc63f92ef1a190026216800f014200b43fb90b300124864688820f25ae323203bc025000e003c8148bd280e711140b74051814e01ca012c025000e0f1a012c007079201440128077000e020488c408d8212137479d408180261f043a58eb71ba2003c0168f97085a02044d6806900da001467e8c7f03f6495a040c00f005a086c2c78f9708422fbc4d68bad093e20342598c010d22408a03bc051004a003c01683b7015610842c791df09fe346427684cb09a647b2033c3ab2431)) (q (ReplayFast.packedGroup 6 0x97c03e80030166010c10980091bc64fbc104804d0eb6025c058ceb70d4207642d4404d9e1e19940ae4043801e097c03e800301664fe4004c0030202003c0018043010e0024048404383a2083c0ae815303a1000e007804d04264fbc0018043016205cc0df813f093e199421a89368163065c1094003a7de084c007825f00fa02c409c800302d6219c09f817302ee0742026d3c7001e097c03e80b1017607ec0b9804d1fee03b47b481be8177003c12f807d016202ec14381a902d210d4090813f093e3c9c49b873d0e7e1ebc07541a9861e004c086815b1a4235248e7804d027e127c082872f01da1c9c8a986d51b3e02dc2318f6d069a178c44e419782d2334c3e8866480ab041c17d805482d7097c10993ef1c5e0e44438410183f605cc00481c2818f1a5c32d81bc801f003c06d40438846436c7e5400f801e40bc02140ad882e164c2c890a307c5010e0218086801f003c04bc1c301ee1cac0b940358b2600d2007c0430122021c21180970236003a04bc0f70492084c0b4813f27ae334a007c07b025a003a004c11d01ee00749a4800880cf1644731846d03a5017670a806c80af01ac0ce404380860702026c13f015a1d6c00440438086036c019806b0256013403680c9041208447579077042606a40d58309060e019a026c0330e5e367c0778213042e41dc17f8f6d02d1010e6b5809080670354009c04d00260272014c12b072207da009c101002600a47f98213025a0e44119918f0066015c7f5817f1b7e058c0218c7e80af3fcc132804d02ba06b48c740298026025c03e804d016209942df80911fd6065c0058097048d004e009810100524f1c109402984660e4402e8fe502e5004e080809704ca00a403e804d016208cc2df80bb018e00dc1ff8f1b00ae10f400940c7824210ec063873d0e7e1d043d78ebd01d50486090812b03a103ae3a58eb702d204fc937916d015a406c00683e90219031e716880f1aa102ee03e84ef02d624bc43e4057880600dc12283391e363da49948e410176104c20a841701fe06cc88a83e100ae0314063830b0dba1a3c07582130d4e13d41bf88a081d70c3c096822b063100a60e181db045203ac1078029239d040606d8097812e080c6b58100812f025c10181011f4e09a204bc00b04da092c048842104be01ac2df937507fe00dc9118469017640f4210825f00d6025a136c203020209a60e0857d222e05a2125c101022e092c0b441018202080e10182658876099407b872502d10996026809c84070244817808682030194080404d8406475c026420384ca013410186cf0425080e1018f410e7a099e7188261a5420702101c26103864a843fe815d093e080a132c0db1e920132130c17125ce0402029c65500a5020e1a38082838f01140e3425d87a20cba021d329008508de15f887e846b11148044203887626f20eac5c50981073e28b846b240506f646891e511a50406026809c812f0c9c04b40b98a8a101412e4071884206f2011c421033e10f4193903d0046267202bc3fd2656428c1f0404d810e0134016809103aa007439e8dd100a341bc0b4404d809a0244028821300ae0704112801d00420344064843b0b1e05a49fd906f01be1cbc39d87ab1f4e3dc475f800b045a46b495c91f7022e0c240d5819f0c49015e09983b7003a008406880c9087601842be821702d2127c09293fb20de037c39787350e763c5488d8dc91d7e0bfc08b93d5045a080c1ab819f01ae1ab458b4051803a078c0ef843b025e01a439787330e6a1cec6cf87291b923afc1168235046e4e8c0e08fa70202002c17f863b1d8205a40e780f324ae3c546d0871b0d3e1a542c180b90ff5013606880c9087601842df8103015601441db8133009a4dc468c80df09da04ec24c8071038215f47b4811707a23f148e84051842609840e08fa7042609840e0812f0016086c2c780ab020603447cd84211ee2045c8d687ad0f663adc38e805108c60f8c28380570baa005c8a48fd91e15015e2fb80570cb6035a130c0ab020610ec030857d1ed2045c21b816883ab036c7a08090811b1a8492b40519f92037c064858f00a2035c32d84b720be1532028c58f015617dc1e1938b00a213ac7e781d50ad20eb4046871484bb08fc7dc425b805a024212ac21100dd092e71391ac848f036c6df8116848b0ca491140578a9a42dc8d640038006015a01fc003007d0906001838a847f000c1cb423d8006492a11cc003073508a60018a28844f000c5154223800635fa110c00315e9087e0018a2e843b000c53d421980062bfa109c00319fd08160018a5283ff000c60441fb8006301a0fcc00315e107d60018aec83e7000c66e41eb80062c120f1c0031551077e0018aac83b7000c58c41d780062f0a0e8c003175d072e0018b068393000c6bd41c380062e0a0e0c0031a3506fe0018d60836f000c6ba41b5800636020d8c00319b506be0018d3c8347000c56b419b80062b520cac00315b1064e0018c028323000c6bc418f8006335a0c6c00316fd06260018d76830f000c5c24183800634e20c0c003198d05fe0018ca482eb000c66f41738006329a0b4c0031901059e0018a7882c7000c651415f800632aa0aec0031685056e0018c9a82b3000c6474149800634ea0a3c003170105160018cd8826f000c6be413580062bda091c0031ac5047e0018d5c8233) (q (ReplayFast.packedGroup 6 0x3600e80690e6a3af4787809c800f00d4003800c807f074408681ed0325003695f8086800f001c01a802d0122035406d800d02d2007402f849f20de1cbc0e0911b022d000e3d587bb0f0e15f400181b6801b00b4099803f07fa003201fc5fd047e079c485812502d1003600e800d02d23d6c4c79253007a04cc032802d093e0494837872f0e6a367c6e48047256a026c23e824f05aa3bfc2ac82ad019600fc00c81fd00ed011e7ad8ff1131e494c09992690222038c29b82531dfe03342319096801b3d6c4c792530266019401682091cee1cdc39a88031b92003495a809b08fa093c0f882d51dfe156415680d306aa118c34890971f4205ca006cf5b1fe203a40f78110800f00d40038079010d001e06d8035005a02440b4801d20de1cd46e487330e521cbc6cf8125026600b40b88043047e079c0058e5b1216399407c925722f60bf400689070dd6001a021c0c90abd00d601a8043150e021a021c213190a03540168091003a010c83681ae808704bc00e806f0e6e200c130403581aa00d454680868083144c2f992032782228a01ac0350426108401680d10192036c0488117025e082c51b806d00161cbc28987ab240648048cd80df0a36111481c8460806f046411f8ef5028e141c9644035842611040168091025e036c8f68497041601b439a8dc90e661ca43978d9f003a28fc11f800b02d2354c0259257062e3d8a019c20d04e100ae35b83cb0ae6274a013c213041a036a010c1af0362084c1c880270369004e10986b707961a8473d4001802603540498000800748040df400183820004001802b088600842118cb90066084c01a81311d3a128c3508169024e0324068803704be011492681e7121e3b646fa8f2e806f44fca08402b81be000401080350066084c015841101521eb490081168057000c00080350056008409884e70412011411f80330426004c00584bf00ea05a201ac02b01b500ce00086cf000500ae0008f4900050086048800125ce000a003c35d1b4100060e08033000601f40008007005a02bc0438021003a010401a820f1e061cdc39787330e6a200c3d587291b9200dc015815b02be10d476883cc806f3c0c39a8dc90e5e1eac00185ed006e056c092808d26ca084a01bc00309d6137a01ac44300d606540ac810b009241bc2f6872f006a00da020c087006600040038003005a01f40578021003a110c1fe87a90a6636a40208a0d008e012478187351b9201449ea808d03d6010c10940518f520ff40208da902ce010c18d8212809305640338cfa80873b3c02140478b2a0662010c003005a02ec1078021023205749b0806d0e5e1cd439d8dc91b4a4f54116893101f90086113821f07fa382c299907f008211f40cc80fd0d2e0c6c0ae9361042615640104043802a21dc7fd40218266110c438887310f2133426785e510f648dc38386f106f2043a003c0010066001c04380470e5e097c02b800300d617bc2218043006a008401b849f0439011e00e8050808700740ad906f0e6a37249ea9257054a041201bc0371f9a14540564021886a0f4403087870af63f32003c0030a460242000c03300fa00040228007015e021c01082fd0086071c0a4404385fa010c0638cfa80430074010800309d601240a4817f1e06049439787330e6a1cec3948dc9011a084c1dd8133034a068443880ed0276011a024c01d0042000c021815920de1ccc39a87291b92012404680ed2326084a033c1250d2e29b2003c001010e001c00e816920de1cd46e4802ba7aa035a003cfdb00650006001807d0056000401680b9028d000601580870122002c0198fdb000e084c108824100c21a8406b865b15f2019c000800503c6077c0b4811727aa10dc3eb87cf0afe160440187f91b3e1eac2d586fb0dea44241f485490a120e3c1b1814d08de14846d640678d42084412a8e530e6a103c6e48ea8800f000c05580068057000c03e802b00ce00b405d80af041e4d840f3823f110232fc434406780063e6c048402b8056076a019c1c10066021c05880970a8a019c0598013023e060c0fc81f5086a083c781873110661cdc39780f901e608c411788030f560ae42a487ef07d5019e05e8087006602c404b80671e061cbc39d87ab240201fc0ad40678a8a10e4085819b0346019a05ec03304b6000a05dc02d01e902ce001802d031902c60438033000610fc016809707fa382c30b8a0d0c463ce428380b1030606341078f030e6e200c7b080bd032102c630b8f390a0e382c311843f07fa283483f846d0a66000c016843901b6083c0488f0310661cbc11687db0bca1af44578d9a812f000c019802d010e036c04880211e061ccc394823f1cc901d624c843900fe053c39e874112263adc3f0800519a613142f184188067021c01980df00ea000c291825f00d60674058403381be021c0198075804200749fd81688067021c0018033016202ac03a84ed02064dc41098211012d02c608c8d0302b901d62f88003078602ac03a9315012f126410982411d521f3c3ec8d9f0e7201bc002829f02d101d605585f107864c3a019c003012202ac0194067a4021eb43da8dd10e5a1d1487c404d8266439a021c01d1e0607342c440378f563f344c9841d00cd00ce21f803707fe3da41fa807506a63622001c09d0066024c001400f8fb23b1c787400981621d6a001c033001e) (ReplayFast.packedGroup 6 0x5a201fc4031c810016048800102e201942318004805f079c11f88dc8047008c0484025a4a60422011c037004600940434023806e028406d800108c6082c14081688017111c1218237174a36d43b28095002e06ea001c0110b7a00da000c001006e008c0008003010e00dc01f80a100160ffc06d8093008204ac02f8037250e04ec018859504ae16fc05081e303be070408b820f239e1cbc0178d9f01be26ec0aa8168808300dc050802d0139002e1f08507006e4a1c09d8093007e028401681e3013a077c00580db038204ac107806d0e6e1cd44018e470e3a3af42d280e5081e15fc2c0915302f605e43aa8389091a03c438d81c50aa500fe01f8037178202840168feb08060f741f08413082e141c04e80db0382021c095820f00da1cdc39a88031d7a01042838037014200b40188257250e46bc800813b0706078402d80ed008e010c0ba8f610361011e36a8058808704ac0bc404183823fd406a403f800200dc001803f000200dc0018041059e0b04050802d09de1c2c47780430ad23c840f24043800200dc050802d09de000c04980a50e1601044778447059e0b0402184030cd219ac30686370dd614fc1f18085082e1c04743404385a60b341608bc121f6010606e9286807f059494340378002027a002c23d024212c43e787d91b3e1ce404386e5000a05a480680de806b00040018093038100be218847109321cbc39a87db240a372494b84c10afe16047bd93d309660dbc04090d280570964222816109d6437409440298002024c00140258002008e04c80311c96000a008c00100050036012802a80132c5c10a86248007000c04f400789420972001c007205a001c001800900460044017800d003a427c39987291d360544091402383ae07ec25481fe8023001c01493a500060272006c0a1006d0026001825f00d602840048445001a075c0ff80a703b6048407b939d021a108451f8141133a067c008802300e208e431c8945018a23e2011c0a704be01ac011401184be01ac8d184cb0021003600180a1001a00bc01a8037830e4e7408c4035803a427c39987350e52372474d815b04c649ba017c77703e50036006802981420242006c003001900464f393c8801b00749be9179268e0bfc09d86e50e5e1cd46cf8ebd1e621d8463a40098006097c035800d03fe4e74004810c801b097c03580a1001a061c9ce8009023100360088029005e26a4006815a805f4e747a581f28053063c0c4929b023d004612f806b0011003684f8e13272100269298441043645e49c0934715c203841bd816d0582037407390d11eb644ec1d383cf0bea16d2001c0090142090c77e818b000607ec0ff800d03b5000e06a805f0486062c77e80a100064d84092801080070284048805f0486062c11e8efd000600460b9815b04a2058a001c0a30486062c77e8003027600444c680de80233bf408b4003803a017c04a808f0836005c103820105fe0824037872f1b3e000c0088da08013002412084210146028412182991dfa08ec7d3818b0bee1014812863909da416c9ab88ea801b15f401f4009844a0edc05180a105324e04570931f0bea006417c804d03d1001e06d800701aa00a4004809d001a40a40e0812102d22f04031849f010e032410790f7220e1cbc231911b022e00c422083ff1cba0f84913805b01da03fc083927900b900a600493c7013a021c09080b50052024400e909f0e661cd43948ebd1d3605e409d8835022d00a607b8090801b002404e800d00523fcc7f580a7006239540238073021a07440909007032500a60068009013a3fac02380311caa032403981690256045c80380de801b00247f980b5001a010c202823f1f69003637e8ff3016a11049298a3f047e079c0b7850a8013036c014800d0426027401780090132497404c8bc10062084c1c893091472378c2fe8083139e13d42778609088a460c80c813d09aa0154387400984260034014809d005e084c0968035030e088c10680091e1d00d601a8037038620046e48cd302b900d678782670eb500be0fd81ff254220046e481568053036c00680291496021a014c0d5013a0034014809104263c3c07b875d0e52396c01a80f704263c3c3ae87290eb21eac72d842521e2032408b800b2402466c28980df0a36480c222802f08c100d651f800a8053084c1c8812d040a076c05380b51e1e03dc0e791290eb61d7475b87291cb603042898041214e480a006c213025e0034109802901de06ba014d12f042601b439b872f0e6a200c75e8dc9006a3c3c8c5813b006e01240278029253a088a014c04907224a840df804b0052430a025c7db00be06dc0fb8499240a11c40ea403783864a840c3403583e64a840d8400d81b6003401a8213041602741c88421042604bc03687351d7a05f407680311caa019409c8037088a47b424b915308c60f8c06987e320a100de0328139042604bc03687351d7a05f4277823d1256454c6b48489090a24ea006c035042604bc105806d0e6a372439b871d001a019407d80b5030e0e4489484210b1e010401b4035842604bc105806d0e6a3af4006804700690126105806d0e6a3af4404813b1cda00a61168028808f4ca49298441147e47b451184a50c9500d603280fb016a20d409d8808801b0194022801d016a01a439987350e523af400681811d3603dc08592dd02f1)))) (q (q (ReplayFast.packedGroup 5 0x1ae088803680d3001c11f4067a69e00da032cdcf006d018e543803680c3263c01b405f91fe00da02ecf5b006d016e725803680af39b401b4055a2fa00da029c0071d7101464038036809f38fc01b404b800e02d2024c447006d010e00381ae8083001c0c1403f800e060201ec00702b100ee12b80368073001c0854031800e079a016c00701b500ae00380c28047110401b401d807a00da00dc8df12ea12244bc400b88d211ac01190a2800f00a4003800b002a037a005c09d001600dc00d81c100ca00b2005c169005600c401b8007023e093400d81c10142024400e811d00d21cd46e4802504be01ac8138105212e002c1558463080a31e2018c03700360284048801d02d2047455e8068805705a401c809c801700dc2f7824d00563664155852f082e02b485186d6800f00c401d8117006e002c0b4801b0382017c0508091000e15f406a403b806e3bf4018c169013a00c401b400b806e028c0054039806e0284048801b003a04748094031803604740508091003a128456f81430225006e00d8086805b12a406a402b806e111c36885930bc1008e06780d8803f0e442839260803740b401b4017a36a427a00ac03700224b3c72680390076005c00a8edb02c2111400d84150842484447f87971d9e08ac43b8e108037111474e841d1ffe393401d803d002e3b6c7f0801f00d6065400d401f9fc210747ff8e4d007600f400b8edb003e029c102801b80363bd46fb82571375006e251841d0035007e7f080911ffe393401e8017003e024c251841d02ce056c0b9821d1b2a006c0bf401f9fc2024400e8e4d003e41bc399872922ba024c251841d1ffe393400b8fe10046086457d801b0391008e7f08091003a41bc39a8dc90e6e200c251841d1ffe393400b8161041e008c015802d0062006c9ea81ea80634f540e5401b9dee0f8c1ef90a300361412016c4eb20f900ae726803b007a3b6c7f082211dea04d42838df71ec226ec09b80890055008e7268039007a120a00dc5390a5e1012004c02d014200da002d26f0fa24e42000c091006e008c10980012052021a000c091006e00c472a80010046084c002820908d211ac00882570e920c248d78008800b0044048800108c60014140821c800b0014048800102e200dc2358469088e01940188e550142008c1098e630036428c2528fff0db60f5c0ee8041057e041c01f805b21b2010c04585e5029617849c7805305f9010e16084e925b213941a1805309e9010601b8257000200dc0188e5521463ffc1eb86db08d611a4731926d088e028445885e5046a069c29a845f037202fc02d401b812200dc01881ab00364a1c09d80b70e4e) (ReplayFast.packedGroup 4 0x1c01284bf02ea00cc1358385045a015c26b83fb226e146c85185510cfe32e4368865909de1c4200fc0a90425003e00f86a1025a003c25a4005800e00942348011208e125c231801d042600fc02186a1025a12d407b87d30f9a12442369137214632e401e80050081004e1098063002600fc02186a1025a0082009c5070426018c00981b10d424fbc01040138122004c00fc4750391004e0178090801b02440038115007206fc0e6820d0d42018c21189a9003e3bd2003c3e5005a02740008045006a001c01584230026084c0068ef5025a00a402182130d4200866fa8027006201a44af400d8026001c0168029013a008427a800c804300a401b8010802700d400393c70055001e008802d013a011c21183e500264f1c0338213072200040228069006210144b5806f01ee001a009c029002200ec009893100b1004e0238029005a02749e3805104260e44010811b0025014601381c0804300b404e8047278e084c1c88423005201ec10493ef0027004c0104047810e00d6016809d22c60002016c063010e00d40048091002a00b433780de806f011c2f68050805f083409686a11e1e16a43ad4025804a00da003c007005d011e0038046801b001c0064027800e009a02cc00700b101be0038d6c8043001c0104013800e004a036ce97006d)) (q (ReplayFast.packedGroup 2 0x12400a8025003a01b4035805700aa017489b92a9030a013c0348031003600ec02f804907ae428c00580cf00320134029400d8006021a002c007022d000e0148003278e084c00680610122001c012806308460044009923321de118c2349047092e0014007814503621e7c0e6801f0eea1fcc008801d0046) (q (ReplayFast.packedGroup 1 0x2400680070006045401c89a9002e0002001c00900060074008800b008a012c02d400b8012000404e4009800e045c003800300520024008803b00be) (ReplayFast.packedGroup 0 0xa000403280108003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31810 : (runProg 6 (evenMask 217) (s31810,get4 s31810 0) p31810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h46 h48 h56 h74 h77 h82 h85 h98 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u74 (R u65 Z70 65) 74) 98)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s31810 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3814,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z5843 u48 48) u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1854,Z7008,Z1854,Z1854⟩,(R Z2910 u104 104)⟩,⟨⟨(R Z322 u8 8),(R Z4784 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1239,(R (R Z6294 u18 18) u82 82),Z1239,Z1239⟩,⟨(R Z2219 u108 108),(R (R (R (R Z7312 u18 18) u77 77) u82 82) u104 104),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z596,Z5064,Z596,Z596⟩,⟨(R Z1468 u21 21),(R Z6622 u104 104),(R Z1468 u21 21),(R Z1468 u21 21)⟩,⟨(R u121 Z2525 121),(R (R Z7517 u18 18) u82 82),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3295⟩,⟨⟨Z805,(R Z5401 u48 48),Z805,Z805⟩,⟨(R u91 Z1597 91),(R Z6859 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2708 37),(R Z7816 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3874,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1131 85),Z5972,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 (R u98 Z1937 98) 101),(R Z7057 u77 77),(R u101 (R u98 Z1937 98) 101),(R u101 (R u98 Z1937 98) 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z385,(R (R Z4819 u8 8) u48 48),Z385,Z385⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6359 u18 18) u82 82),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2291 37),(R Z7369 u77 77),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u46 Z675 46),(R Z5117 u36 36),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1509,Z6729,Z1509,Z1509⟩,⟨Z2604,(R (R Z7557 u18 18) u82 82),Z2604,Z2604⟩,Z3339⟩,⟨⟨Z827,Z5476,Z827,Z827⟩,⟨Z1629,Z6899,Z1629,Z1629⟩,Z2771,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4175 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1176 85),(R (R Z6045 u18 18) u82 82),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z1997 101),(R (R Z7090 u18 18) u82 82),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u74 Z492 74),(R Z4878 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1381 91),(R (R Z6389 u18 18) u82 82),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2403 u48 48),(R (R Z7408 u18 18) u82 82),(R Z2403 u48 48),(R Z2403 u48 48)⟩,Z3219⟩,⟨⟨Z727,(R Z5173 u48 48),Z727,Z727⟩,⟨Z1535,(R Z6770 u77 77),Z1535,Z1535⟩,⟨Z2645,Z7678,Z2645,Z2645⟩,Z3386⟩,⟨⟨Z989,(R Z5636 u48 48),Z989,Z989⟩,⟨Z1651,Z6937,Z1651,Z1651⟩,Z2817,Z3690⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z4657 u48 48) u56 56),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1202,Z6098,Z1202,Z1202⟩,⟨(R Z2112 u97 97),Z7144,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z3096⟩,⟨⟨(R u91 Z550 91),(R Z4948 u56 56),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1400 27),(R Z6570 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2430,Z7479,Z2430,Z2430⟩,Z3258⟩,⟨⟨Z759,(R Z5333 u48 48),Z759,Z759⟩,⟨(R u27 Z1559 27),(R (R (R Z6798 u18 18) u82 82) u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2680,(R Z7773 u104 104),Z2680,Z2680⟩,Z3473⟩,⟨⟨Z1035,(R (R Z5764 u36 36) u56 56),Z1035,Z1035⟩,⟨(R u98 (R (R Z1762 u66 66) u97 97) 98),Z6973,(R u98 (R (R Z1762 u66 66) u97 97) 98),(R u98 (R (R Z1762 u66 66) u97 97) 98)⟩,Z2856,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1095,(R Z5850 u48 48),Z1095,Z1095⟩,⟨(R u37 Z1880 37),(R Z7014 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2930 121)⟩,⟨⟨Z332,(R Z4788 u8 8),Z332,Z332⟩,⟨Z1245,Z6314,Z1245,Z1245⟩,⟨(R u44 Z2227 44),(R (R (R Z7318 u18 18) u77 77) u82 82),(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z3144 121)⟩,⟨⟨Z608,(R Z5081 u48 48),Z608,Z608⟩,⟨(R u85 Z1482 85),Z6693,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2552,(R (R Z7521 u18 18) u82 82),Z2552,Z2552⟩,Z3302⟩,⟨⟨Z811,(R Z5414 u56 56),Z811,Z811⟩,⟨Z1614,Z6874,Z1614,Z1614⟩,(R u101 Z2729 101),Z3577⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1141,(R Z5997 u104 104),Z1141,Z1141⟩,⟨(R u37 Z1959 37),(R Z7065 u77 77),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2948 57)⟩,⟨⟨Z393,(R (R Z4842 u8 8) u48 48),Z393,Z393⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 Z2336 46),(R (R Z7375 u77 77) u104 104),(R u46 Z2336 46),(R u46 Z2336 46)⟩,Z3193⟩,⟨⟨Z685,(R Z5138 u36 36),Z685,Z685⟩,⟨Z1513,(R (R Z6734 u18 18) u82 82),Z1513,Z1513⟩,⟨Z2618,(R (R Z7561 u18 18) u82 82),Z2618,Z2618⟩,Z3353⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5503 u56 56),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1635,(R Z6920 u77 77),Z1635,Z1635⟩,(R Z2778 u38 38),Z3620⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4299 u56 56),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1182,Z6056,Z1182,Z1182⟩,⟨(R Z2009 u104 104),Z7109,(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u74 Z504 74),(R (R Z4886 u8 8) u48 48),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1385 91),(R (R Z6393 u18 18) u82 82),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2411,Z7431,Z2411,Z2411⟩,Z3233⟩,⟨⟨Z733,(R Z5187 u56 56),Z733,Z733⟩,⟨Z1541,(R Z6777 u77 77),Z1541,Z1541⟩,⟨Z2651,Z7700,Z2651,Z2651⟩,Z3441⟩,⟨⟨Z1006,(R Z5691 u48 48),Z1006,Z1006⟩,⟨Z1655,Z6943,Z1655,Z1655⟩,(R Z2827 u56 56),Z3696⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),(R Z4752 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1222 u8 8),Z6124,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u98 (R u74 Z2152 74) 98),(R Z7151 u104 104),(R u98 (R u74 Z2152 74) 98),(R u98 (R u74 Z2152 74) 98)⟩,(R Z3102 u108 108)⟩,⟨⟨(R u91 Z558 91),(R Z4981 u36 36),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1404 27),Z6593,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2434,Z7486,Z2434,Z2434⟩,Z3263⟩,⟨⟨(R Z771 u77 77),(R Z5359 u56 56),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u27 Z1566 27),(R (R Z6804 u18 18) u82 82),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2688,Z7788,Z2688,Z2688⟩,Z3530⟩,⟨⟨(R Z1039 u82 82),(R (R Z5779 u36 36) u56 56),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1787 u36 36),Z6979,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2887,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R Z5869 u56 56),Z1115,Z1115⟩,⟨(R (R u37 Z1888 37) u38 38),Z7029,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2934 121)⟩,⟨⟨(R Z348 u69 69),(R Z4794 u8 8),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1249,Z6344,Z1249,Z1249⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R Z7340 u77 77),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,Z3158⟩,⟨⟨Z634,Z5089,Z634,Z634⟩,⟨Z1501,(R (R Z6717 u18 18) u82 82),Z1501,Z1501⟩,⟨Z2578,(R (R Z7536 u18 18) u82 82),Z2578,Z2578⟩,Z3313⟩,⟨⟨Z817,Z5441,Z817,Z817⟩,⟨Z1620,(R Z6885 u77 77),Z1620,Z1620⟩,(R u101 Z2738 101),Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1156,Z6014,Z1156,Z1156⟩,⟨(R u37 Z1969 37),Z7071,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z403 u104 104),(R Z4854 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u74 Z1352 74),(R (R Z6381 u18 18) u82 82),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R u46 (R Z2351 u38 38) 46) u48 48),(R Z7395 u77 77),(R (R u46 (R Z2351 u38 38) 46) u48 48),(R (R u46 (R Z2351 u38 38) 46) u48 48)⟩,Z3202⟩,⟨⟨(R u74 Z708 74),Z5146,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1517,Z6743,Z1517,Z1517⟩,⟨Z2623,(R (R Z7565 u18 18) u82 82),Z2623,Z2623⟩,Z3373⟩,⟨⟨(R u27 Z954 27),(R (R Z5568 u48 48) u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1643,(R Z6927 u77 77),Z1643,Z1643⟩,Z2793,Z3647⟩⟩,⟨⟨⟨Z186,(R Z4539 u56 56),Z186,Z186⟩,⟨(R u85 Z1187 85),Z6068,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),Z7116,(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z4898 u8 8) u56 56),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1391 91),(R (R Z6397 u18 18) u82 82),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2416,(R Z7453 u104 104),Z2416,Z2416⟩,Z3239⟩,⟨⟨Z742,(R (R Z5270 u36 36) u48 48),Z742,Z742⟩,⟨Z1546,(R Z6785 u104 104),Z1546,Z1546⟩,⟨(R (R Z2672 u36 36) u56 56),Z7704,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3460⟩,⟨⟨(R Z1011 u18 18),(R Z5735 u48 48),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6948 u18 18) u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2837,Z3743⟩⟩,⟨⟨⟨Z287,(R Z4757 u8 8),Z287,Z287⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R (R Z6238 u18 18) u77 77) u82 82),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2175 44),Z7170,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u44 Z572 44),(R Z5025 u56 56),(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u91 Z1424 91),(R Z6611 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2485 u104 104) u110 110),(R (R (R Z7504 u18 18) u82 82) u104 104),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,Z3271⟩,⟨⟨Z777,(R (R Z5375 u36 36) u48 48),Z777,Z777⟩,⟨(R u91 Z1580 91),Z6827,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2693,Z7795,Z2693,Z2693⟩,Z3542⟩,⟨⟨(R u85 Z1070 85),(R Z5789 u48 48),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1811,(R Z6984 u104 104),Z1811,Z1811⟩,Z2894,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 Z1124 85),Z5955,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1895 101),Z7034,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z380,(R Z4798 u8 8),Z380,Z380⟩,⟨Z1253,(R (R Z6355 u18 18) u82 82),Z1253,Z1253⟩,⟨(R u46 (R u37 Z2278 37) 46),(R Z7349 u77 77),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3173⟩,⟨⟨Z644,Z5099,Z644,Z644⟩,⟨Z1505,(R Z6723 u104 104),Z1505,Z1505⟩,⟨(R Z2589 u82 82),(R (R (R Z7542 u18 18) u82 82) u104 104),(R Z2589 u82 82),(R Z2589 u82 82)⟩,Z3317⟩,⟨⟨Z821,Z5462,Z821,Z821⟩,⟨Z1624,(R Z6893 u104 104),Z1624,Z1624⟩,(R u101 (R u85 Z2746 85) 101),Z3604⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4023 u8 8) u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1169 u21 21),Z6026,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1973 37),(R (R Z7083 u18 18) u82 82),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4861 u8 8) u36 36) u48 48),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u27 Z1377 27),(R (R Z6385 u18 18) u82 82),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,(R (R Z7402 u18 18) u82 82),Z2382,Z2382⟩,(R Z3209 u110 110)⟩,⟨⟨(R (R Z721 u77 77) u110 110),(R Z5155 u36 36),(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1530,Z6747,Z1530,Z1530⟩,⟨Z2632,(R Z7662 u104 104),Z2632,Z2632⟩,Z3380⟩,⟨⟨(R u91 Z977 91),(R Z5601 u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1647,(R Z6931 u77 77),Z1647,Z1647⟩,Z2803,Z3663⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z4573 u36 36) u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1193,Z6088,Z1193,Z1193⟩,⟨(R u121 Z2096 121),(R Z7137 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z3052⟩,⟨⟨(R u27 Z524 27),Z4913,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u27 Z1395 27),(R Z6464 u104 104),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2424,(R Z7464 u104 104),Z2424,Z2424⟩,Z3247⟩,⟨⟨Z749,(R Z5308 u56 56),Z749,Z749⟩,⟨Z1552,Z6792,Z1552,Z1552⟩,⟨Z2676,(R Z7710 u104 104),Z2676,Z2676⟩,Z3469⟩,⟨⟨Z1025,(R Z5748 u56 56),Z1025,Z1025⟩,⟨(R u98 Z1752 98),(R (R Z6955 u18 18) u82 82),(R u98 Z1752 98),(R u98 Z1752 98)⟩,Z2850,Z3749⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4766 u8 8),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1233,(R (R Z6262 u77 77) u104 104),Z1233,Z1233⟩,⟨Z2207,(R Z7304 u77 77),Z2207,Z2207⟩,(R u57 Z3118 57)⟩,⟨⟨(R u44 Z585 44),(R Z5039 u48 48),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u91 Z1428 91),(R Z6617 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u57 Z2499 57),(R (R Z7510 u18 18) u82 82),(R u57 Z2499 57),(R u57 Z2499 57)⟩,(R (R Z3289 u48 48) u56 56)⟩,⟨⟨(R (R Z799 u8 8) u48 48),(R Z5390 u48 48),(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u91 Z1590 91),(R Z6848 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2699,(R Z7811 u104 104),Z2699,Z2699⟩,Z3550⟩,⟨⟨(R u85 Z1079 85),(R (R Z5819 u48 48) u56 56),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R Z1815 u97 97),Z7004,(R Z1815 u97 97),(R Z1815 u97 97)⟩,Z2903,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3816,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z5847 u48 48) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u98 Z1860 98),(R Z7011 u104 104),(R u98 Z1860 98),(R u98 Z1860 98)⟩,(R Z2911 u104 104)⟩,⟨⟨(R Z323 u8 8),(R Z4785 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1241,(R (R Z6295 u18 18) u82 82),Z1241,Z1241⟩,⟨(R Z2220 u108 108),(R (R (R Z7315 u18 18) u77 77) u82 82),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z602 74),(R Z5066 u48 48),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1469 u21 21),(R Z6624 u104 104),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u121 Z2529 121),(R (R Z7518 u18 18) u82 82),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3296⟩,⟨⟨Z807,(R Z5402 u48 48),Z807,Z807⟩,⟨(R u91 Z1598 91),(R Z6860 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2712 37),Z7846,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3875,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1135,(R (R Z5974 u18 18) u82 82),Z1135,Z1135⟩,⟨(R u101 (R u98 Z1938 98) 101),(R Z7059 u77 77),(R u101 (R u98 Z1938 98) 101),(R u101 (R u98 Z1938 98) 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z387,(R Z4827 u8 8),Z387,Z387⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z6360 u18 18) u82 82),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),(R (R Z7372 u77 77) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3180⟩,⟨⟨Z679,Z5125,Z679,Z679⟩,⟨Z1510,Z6730,Z1510,Z1510⟩,⟨Z2606,(R (R Z7558 u18 18) u82 82),Z2606,Z2606⟩,Z3341⟩,⟨⟨Z828,Z5483,Z828,Z828⟩,⟨Z1630,Z6900,Z1630,Z1630⟩,(R (R Z2774 u38 38) u56 56),Z3617⟩⟩,⟨⟨⟨Z139,(R Z4239 u56 56),Z139,Z139⟩,⟨(R u85 Z1177 85),(R (R Z6046 u18 18) u82 82),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z1998 101),(R (R Z7091 u18 18) u82 82),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u74 Z495 74),(R (R Z4879 u8 8) u56 56),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1382 91),(R (R Z6390 u18 18) u82 82),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2404 u48 48),(R (R Z7409 u18 18) u82 82),(R Z2404 u48 48),(R Z2404 u48 48)⟩,Z3221⟩,⟨⟨Z728,(R (R Z5174 u48 48) u56 56),Z728,Z728⟩,⟨Z1536,(R (R Z6771 u77 77) u104 104),Z1536,Z1536⟩,⟨Z2646,Z7680,Z2646,Z2646⟩,Z3388⟩,⟨⟨Z995,(R Z5656 u48 48),Z995,Z995⟩,⟨Z1652,(R Z6938 u104 104),Z1652,Z1652⟩,Z2819,Z3691⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z4659 u48 48) u56 56),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1203,(R Z6105 u77 77),Z1203,Z1203⟩,⟨Z2117,(R Z7147 u104 104),Z2117,Z2117⟩,(R Z3099 u108 108)⟩,⟨⟨(R u91 Z554 91),(R Z4956 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1401 27),(R Z6572 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2431,Z7480,Z2431,Z2431⟩,Z3259⟩,⟨⟨Z760,(R Z5336 u56 56),Z760,Z760⟩,⟨(R u27 Z1560 27),(R (R Z6801 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2682,(R Z7774 u104 104),Z2682,Z2682⟩,Z3475⟩,⟨⟨(R Z1036 u82 82),(R (R (R Z5770 u36 36) u48 48) u56 56),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u98 (R (R Z1763 u66 66) u97 97) 98),(R Z6974 u104 104),(R u98 (R (R Z1763 u66 66) u97 97) 98),(R u98 (R (R Z1763 u66 66) u97 97) 98)⟩,Z2857,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3824,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1109,(R Z5851 u48 48),Z1109,Z1109⟩,⟨(R u37 Z1881 37),(R Z7015 u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z334,(R (R Z4789 u8 8) u36 36),Z334,Z334⟩,⟨Z1246,(R Z6318 u104 104),Z1246,Z1246⟩,⟨(R u44 Z2233 44),(R (R (R Z7319 u18 18) u77 77) u82 82),(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z616 u108 108),(R Z5084 u56 56),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u85 Z1488 85),Z6713,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2568,(R (R (R Z7531 u18 18) u82 82) u104 104),Z2568,Z2568⟩,Z3303⟩,⟨⟨Z812,(R Z5424 u48 48),Z812,Z812⟩,⟨Z1617,Z6875,Z1617,Z1617⟩,(R u101 Z2732 101),Z3579⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3882,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1147 u82 82),(R Z5998 u104 104),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u37 Z1960 37),(R Z7067 u77 77),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2949 57)⟩,⟨⟨Z396,(R (R Z4845 u8 8) u56 56),Z396,Z396⟩,⟨(R Z1330 u10 10),(R (R (R Z6370 u18 18) u82 82) u104 104),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 Z2339 46),(R (R Z7376 u77 77) u104 104),(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3195⟩,⟨⟨(R u46 Z686 46),(R Z5141 u48 48),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1514,Z6736,Z1514,Z1514⟩,⟨Z2619,(R (R Z7562 u18 18) u82 82),Z2619,Z2619⟩,Z3355⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5504 u56 56),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1640,(R Z6921 u77 77),Z1640,Z1640⟩,(R (R Z2779 u38 38) u56 56),Z3642⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4327,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1183,Z6058,Z1183,Z1183⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R Z7110 u104 104),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z4888 u8 8) u48 48),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1387 91),(R (R Z6394 u18 18) u82 82),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2412,Z7432,Z2412,Z2412⟩,Z3234⟩,⟨⟨Z734,(R Z5188 u56 56),Z734,Z734⟩,⟨Z1542,(R Z6778 u77 77),Z1542,Z1542⟩,⟨Z2656,Z7701,Z2656,Z2656⟩,Z3443⟩,⟨⟨Z1007,(R (R Z5713 u36 36) u56 56),Z1007,Z1007⟩,⟨Z1656,Z6944,Z1656,Z1656⟩,(R Z2829 u56 56),Z3719⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z4753 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R Z1224 u8 8) u56 56),Z6136,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u98 (R u74 Z2163 74) 98),Z7164,(R u98 (R u74 Z2163 74) 98),(R u98 (R u74 Z2163 74) 98)⟩,(R Z3103 u108 108)⟩,⟨⟨Z560,(R (R Z5014 u36 36) u48 48),Z560,Z560⟩,⟨(R u91 Z1421 91),Z6595,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2471,Z7487,Z2471,Z2471⟩,Z3264⟩,⟨⟨(R Z772 u77 77),(R Z5363 u36 36),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u27 Z1570 27),(R (R Z6805 u18 18) u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2689,Z7789,Z2689,Z2689⟩,Z3531⟩,⟨⟨Z1040,(R (R Z5783 u36 36) u56 56),Z1040,Z1040⟩,⟨(R Z1788 u36 36),Z6980,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2889,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1117 u18 18) u21 21),(R Z5870 u56 56),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R u101 Z1889 101),Z7030,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2935 121)⟩,⟨⟨(R Z349 u69 69),(R (R Z4795 u8 8) u56 56),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1250,Z6345,Z1250,Z1250⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),(R Z7341 u77 77),(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,(R u46 Z3166 46)⟩,⟨⟨Z640,Z5090,Z640,Z640⟩,⟨Z1502,Z6719,Z1502,Z1502⟩,⟨(R u98 Z2579 98),(R (R Z7537 u18 18) u82 82),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3314⟩,⟨⟨Z818,Z5443,Z818,Z818⟩,⟨Z1621,(R (R Z6887 u18 18) u82 82),Z1621,Z1621⟩,(R u101 Z2740 101),Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3890,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,Z6016,Z1158,Z1158⟩,⟨(R u37 Z1970 37),(R Z7074 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z2954 57)⟩,⟨⟨(R Z404 u104 104),(R (R Z4855 u8 8) u56 56),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R Z1355 u82 82),(R (R Z6382 u18 18) u82 82),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R u46 (R Z2353 u38 38) 46) u48 48),(R Z7396 u77 77),(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R u46 (R Z2353 u38 38) 46) u48 48)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u74 Z709 74),(R (R Z5150 u36 36) u48 48),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1518,Z6744,Z1518,Z1518⟩,⟨Z2626,(R Z7652 u104 104),Z2626,Z2626⟩,Z3375⟩,⟨⟨(R u91 Z964 91),Z5587,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1644,(R Z6928 u77 77),Z1644,Z1644⟩,Z2800,Z3649⟩⟩,⟨⟨⟨Z187,Z4551,Z187,Z187⟩,⟨(R u85 Z1188 85),(R Z6070 u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),Z7119,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z4899 u8 8) u56 56),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1392 91),(R (R Z6399 u18 18) u82 82),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2417,Z7458,Z2417,Z2417⟩,Z3240⟩,⟨⟨Z744,(R (R Z5273 u36 36) u56 56),Z744,Z744⟩,⟨Z1547,Z6788,Z1547,Z1547⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z7707 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3462⟩,⟨⟨Z1014,(R Z5736 u48 48),Z1014,Z1014⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6950 u18 18) u82 82),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2839,Z3745⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4761 u8 8) u48 48),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1230,(R (R (R Z6240 u18 18) u77 77) u82 82),Z1230,Z1230⟩,⟨(R u44 Z2179 44),Z7171,(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u44 Z574 44),(R Z5029 u48 48),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u91 Z1425 91),(R Z6613 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7507 u18 18) u82 82),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3277⟩,⟨⟨Z780,(R (R Z5378 u36 36) u56 56),Z780,Z780⟩,⟨(R u91 Z1584 91),Z6830,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2695,(R Z7808 u104 104),Z2695,Z2695⟩,Z3545⟩,⟨⟨(R u85 Z1072 85),(R (R Z5798 u48 48) u56 56),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1812 u97 97),Z6988,(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2896,Z3794⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z3862,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨(R u85 Z1125 85),Z5956,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1896 101),Z7035,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z381,(R (R Z4806 u8 8) u48 48),Z381,Z381⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6356 u18 18) u82 82),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z7362 u77 77) u104 104),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,(R u46 Z3174 46)⟩,⟨⟨Z671,(R Z5108 u48 48),Z671,Z671⟩,⟨Z1506,Z6726,Z1506,Z1506⟩,⟨Z2594,(R (R (R Z7543 u18 18) u82 82) u104 104),Z2594,Z2594⟩,Z3319⟩,⟨⟨Z823,(R (R Z5466 u36 36) u48 48),Z823,Z823⟩,⟨Z1626,Z6896,Z1626,Z1626⟩,Z2753,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4035 u8 8) u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1170 u21 21),Z6032,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z1974 37),(R (R Z7084 u18 18) u82 82),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1378 91),(R (R Z6386 u18 18) u82 82),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2394,(R (R (R Z7403 u18 18) u82 82) u104 104),Z2394,Z2394⟩,(R Z3210 u110 110)⟩,⟨⟨Z724,(R Z5165 u48 48),Z724,Z724⟩,⟨Z1531,(R Z6764 u77 77),Z1531,Z1531⟩,⟨Z2639,(R Z7663 u104 104),Z2639,Z2639⟩,Z3382⟩,⟨⟨(R u91 Z980 91),Z5606,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1648,(R (R Z6932 u18 18) u82 82),Z1648,Z1648⟩,Z2804,Z3665⟩⟩,⟨⟨⟨(R Z191 u66 66),(R (R Z4575 u36 36) u56 56),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1194,Z6092,Z1194,Z1194⟩,⟨(R u121 Z2100 121),Z7140,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u27 Z531 27),(R Z4914 u48 48),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),Z6484,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2427,(R Z7465 u104 104),Z2427,Z2427⟩,Z3251⟩,⟨⟨Z755,(R Z5320 u48 48),Z755,Z755⟩,⟨Z1553,(R (R Z6794 u18 18) u82 82),Z1553,Z1553⟩,⟨Z2677,(R Z7711 u104 104),Z2677,Z2677⟩,Z3470⟩,⟨⟨Z1032,(R Z5749 u56 56),Z1032,Z1032⟩,⟨(R u98 Z1755 98),(R (R Z6956 u18 18) u82 82),(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2853,Z3750⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4767 u8 8),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1235,(R (R Z6264 u77 77) u104 104),Z1235,Z1235⟩,⟨Z2211,(R (R (R Z7308 u18 18) u77 77) u82 82),Z2211,Z2211⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z586 u10 10),(R Z5047 u56 56),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1429 91),(R Z6618 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2511,(R (R Z7511 u18 18) u82 82),Z2511,Z2511⟩,(R (R Z3290 u48 48) u56 56)⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z5393 u56 56),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u91 Z1591 91),Z6851,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2700,(R Z7812 u104 104),Z2700,Z2700⟩,Z3551⟩,⟨⟨(R u85 Z1081 85),(R Z5820 u48 48),(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨(R Z1817 u97 97),Z7005,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2906 u104 104),Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3817,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R Z5848 u48 48) u56 56),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z7012 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u57 Z2923 57)⟩,⟨⟨(R Z324 u8 8),(R Z4786 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1243,(R (R Z6296 u18 18) u82 82),Z1243,Z1243⟩,⟨(R Z2221 u108 108),(R (R (R Z7316 u18 18) u77 77) u82 82),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u74 Z603 74),Z5070,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1470,(R Z6626 u104 104),Z1470,Z1470⟩,⟨(R Z2537 u97 97),(R (R Z7519 u18 18) u82 82),(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3298⟩,⟨⟨Z808,(R Z5404 u56 56),Z808,Z808⟩,⟨Z1606,(R Z6861 u104 104),Z1606,Z1606⟩,⟨(R u37 Z2714 37),Z7852,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1136,(R (R Z5976 u18 18) u82 82),Z1136,Z1136⟩,⟨(R u101 Z1941 101),(R (R Z7060 u77 77) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z390,(R (R Z4834 u8 8) u56 56),Z390,Z390⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z6366 u18 18) u82 82),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),(R (R Z7373 u77 77) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3186⟩,⟨⟨(R u46 Z680 46),Z5127,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1511,(R Z6732 u77 77),Z1511,Z1511⟩,⟨Z2613,(R (R Z7559 u18 18) u82 82),Z2613,Z2613⟩,Z3351⟩,⟨⟨Z829,(R Z5484 u56 56),Z829,Z829⟩,⟨Z1631,(R Z6917 u77 77),Z1631,Z1631⟩,(R (R Z2776 u38 38) u56 56),Z3618⟩⟩,⟨⟨⟨Z141,(R Z4287 u48 48),Z141,Z141⟩,⟨(R u85 Z1178 85),(R (R Z6047 u18 18) u82 82),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z1999 101),(R (R Z7092 u18 18) u82 82),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u74 Z498 74),(R (R Z4884 u8 8) u48 48),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1383 91),(R (R Z6391 u18 18) u82 82),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2406 u48 48),Z7425,(R Z2406 u48 48),(R Z2406 u48 48)⟩,Z3225⟩,⟨⟨Z729,(R Z5175 u48 48),Z729,Z729⟩,⟨Z1539,(R Z6774 u77 77),Z1539,Z1539⟩,⟨Z2647,Z7685,Z2647,Z2647⟩,Z3390⟩,⟨⟨Z996,Z5661,Z996,Z996⟩,⟨Z1653,Z6941,Z1653,Z1653⟩,Z2821,Z3692⟩⟩,⟨⟨⟨Z247,(R (R Z4747 u8 8) u56 56),Z247,Z247⟩,⟨Z1206,(R (R Z6114 u18 18) u82 82),Z1206,Z1206⟩,⟨(R u46 (R u44 Z2118 44) 46),(R Z7149 u104 104),(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,Z3100⟩,⟨⟨(R u91 Z555 91),Z4961,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1402 27),Z6590,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2432,Z7481,Z2432,Z2432⟩,Z3260⟩,⟨⟨Z768,(R Z5348 u56 56),Z768,Z768⟩,⟨(R u27 Z1564 27),(R (R Z6802 u18 18) u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2686,(R Z7775 u104 104),Z2686,Z2686⟩,Z3508⟩,⟨⟨(R Z1037 u82 82),(R (R Z5771 u36 36) u48 48),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1765,Z6977,Z1765,Z1765⟩,Z2858,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3830,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1110,(R Z5852 u48 48),Z1110,Z1110⟩,⟨(R u37 Z1882 37),Z7027,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z336,(R Z4790 u8 8),Z336,Z336⟩,⟨Z1247,Z6338,Z1247,Z1247⟩,⟨(R u44 Z2239 44),(R Z7334 u77 77),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u121 Z3150 121)⟩,⟨⟨Z619,Z5085,Z619,Z619⟩,⟨(R Z1496 u77 77),(R Z6715 u77 77),(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u98 Z2570 98),(R (R Z7534 u18 18) u82 82),(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3307⟩,⟨⟨Z814,Z5431,Z814,Z814⟩,⟨Z1618,Z6876,Z1618,Z1618⟩,(R u101 Z2734 101),Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3883,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1148,(R Z5999 u104 104),Z1148,Z1148⟩,⟨(R u37 Z1961 37),(R (R Z7068 u18 18) u82 82),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2950 57)⟩,⟨⟨(R Z401 u104 104),(R Z4846 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u74 Z1345 74),(R (R (R Z6371 u18 18) u82 82) u104 104),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u46 Z2348 46),(R Z7389 u77 77),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3197⟩,⟨⟨(R u46 Z687 46),(R Z5144 u56 56),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1515,Z6737,Z1515,Z1515⟩,⟨Z2620,(R (R Z7563 u18 18) u82 82),Z2620,Z2620⟩,Z3359⟩,⟨⟨(R u27 Z941 27),(R Z5535 u48 48),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1641,(R Z6923 u77 77),Z1641,Z1641⟩,Z2790,Z3644⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4395 u48 48),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1184,Z6065,Z1184,Z1184⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),Z7113,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z4890 u8 8) u56 56),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1388 91),(R (R Z6395 u18 18) u82 82),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,Z7435,Z2414,Z2414⟩,Z3236⟩,⟨⟨Z735,(R Z5189 u56 56),Z735,Z735⟩,⟨Z1543,(R (R Z6779 u18 18) u82 82),Z1543,Z1543⟩,⟨(R (R Z2668 u36 36) u56 56),Z7702,(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3445⟩,⟨⟨Z1008,(R Z5728 u56 56),Z1008,Z1008⟩,⟨Z1657,Z6945,Z1657,Z1657⟩,(R Z2830 u56 56),Z3727⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R Z4755 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z6138 u104 104),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2170,Z7165,Z2170,Z2170⟩,Z3105⟩,⟨⟨Z565,(R Z5019 u36 36),Z565,Z565⟩,⟨(R u91 Z1422 91),(R Z6609 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R Z7501 u18 18) u82 82),(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,Z3265⟩,⟨⟨(R Z773 u77 77),(R Z5366 u48 48),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u27 Z1571 27),(R Z6821 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2691,Z7791,Z2691,Z2691⟩,Z3538⟩,⟨⟨(R Z1041 u82 82),(R (R Z5784 u36 36) u56 56),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1791,Z6981,Z1791,Z1791⟩,Z2890,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1119 u21 21),(R Z5871 u56 56),(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u101 Z1891 101),Z7031,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z350 u69 69),(R Z4796 u8 8),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1251,(R (R Z6353 u18 18) u82 82),Z1251,Z1251⟩,⟨(R (R u44 (R Z2249 u36 36) 44) u48 48),(R Z7344 u77 77),(R (R u44 (R Z2249 u36 36) 44) u48 48),(R (R u44 (R Z2249 u36 36) 44) u48 48)⟩,(R u46 Z3168 46)⟩,⟨⟨Z642,Z5091,Z642,Z642⟩,⟨Z1503,Z6720,Z1503,Z1503⟩,⟨(R u98 Z2581 98),(R (R Z7538 u18 18) u82 82),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3315⟩,⟨⟨Z819,Z5452,Z819,Z819⟩,⟨Z1622,Z6889,Z1622,Z1622⟩,(R u101 (R u85 Z2742 85) 101),Z3602⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3891,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1167,Z6018,Z1167,Z1167⟩,⟨(R u37 Z1971 37),Z7079,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z405 u104 104),(R Z4857 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u27 Z1363 27),(R (R Z6383 u18 18) u82 82),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z7399 u18 18) u82 82),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,(R Z3207 u110 110)⟩,⟨⟨Z711,(R (R Z5153 u36 36) u56 56),Z711,Z711⟩,⟨Z1524,Z6745,Z1524,Z1524⟩,⟨Z2627,Z7657,Z2627,Z2627⟩,Z3376⟩,⟨⟨(R u91 Z967 91),(R Z5591 u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1645,(R Z6929 u77 77),Z1645,Z1645⟩,Z2801,Z3651⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4561 u36 36) u48 48),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u85 Z1189 85),(R Z6072 u104 104),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R Z7120 u104 104),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u27 Z518 27),(R (R Z4900 u8 8) u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1393 91),(R Z6461 u104 104),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2418,Z7459,Z2418,Z2418⟩,Z3245⟩,⟨⟨Z745,(R Z5288 u56 56),Z745,Z745⟩,⟨Z1549,Z6790,Z1549,Z1549⟩,⟨Z2674,(R Z7708 u104 104),Z2674,Z2674⟩,Z3463⟩,⟨⟨Z1021,(R Z5737 u48 48),Z1021,Z1021⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R Z6951 u18 18) u82 82) u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2842,Z3746⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z4764 u8 8) u56 56),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1231,(R Z6258 u77 77),Z1231,Z1231⟩,⟨Z2188,(R (R (R Z7293 u18 18) u77 77) u82 82),Z2188,Z2188⟩,(R u57 Z3116 57)⟩,⟨⟨Z582,(R Z5032 u56 56),Z582,Z582⟩,⟨(R u91 Z1426 91),(R Z6614 u104 104),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R Z7508 u18 18) u82 82),(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,(R (R Z3285 u48 48) u56 56)⟩,⟨⟨Z783,(R Z5383 u48 48),Z783,Z783⟩,⟨(R u91 Z1585 91),(R Z6831 u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2696,(R Z7809 u104 104),Z2696,Z2696⟩,Z3546⟩,⟨⟨(R u85 Z1073 85),(R Z5799 u48 48),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1813 u97 97),Z6990,(R Z1813 u97 97),(R Z1813 u97 97)⟩,Z2898,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1129 85),Z5960,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z1901 101),(R (R (R Z7054 u18 18) u77 77) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z382,(R Z4812 u8 8),Z382,Z382⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6357 u18 18) u82 82),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z7365 u77 77),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R u46 Z3175 46)⟩,⟨⟨Z673,Z5115,Z673,Z673⟩,⟨Z1507,Z6727,Z1507,Z1507⟩,⟨Z2597,(R (R (R Z7544 u18 18) u82 82) u104 104),Z2597,Z2597⟩,Z3326⟩,⟨⟨Z824,(R Z5468 u36 36),Z824,Z824⟩,⟨Z1627,Z6897,Z1627,Z1627⟩,Z2758,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4161 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1174 u21 21),Z6041,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1995 101),(R (R Z7086 u18 18) u82 82),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R Z4872 u8 8) u56 56),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1379 91),(R (R Z6387 u18 18) u82 82),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2398,(R (R Z7406 u18 18) u82 82),Z2398,Z2398⟩,Z3211⟩,⟨⟨Z725,(R Z5168 u56 56),Z725,Z725⟩,⟨Z1532,(R (R (R Z6765 u18 18) u77 77) u82 82),Z1532,Z1532⟩,⟨Z2642,(R Z7664 u104 104),Z2642,Z2642⟩,Z3384⟩,⟨⟨(R u91 Z982 91),(R (R Z5610 u36 36) u48 48),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1649,Z6934,Z1649,Z1649⟩,Z2805,Z3670⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z4633 u56 56),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1199,Z6094,Z1199,Z1199⟩,⟨(R u121 Z2102 121),Z7142,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3070⟩,⟨⟨(R u91 Z544 91),(R Z4942 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1398 27),Z6497,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2428,(R Z7466 u104 104),Z2428,Z2428⟩,Z3253⟩,⟨⟨Z757,(R Z5323 u56 56),Z757,Z757⟩,⟨(R u27 Z1554 27),(R (R Z6795 u18 18) u82 82),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2678,(R Z7771 u104 104),Z2678,Z2678⟩,Z3471⟩,⟨⟨Z1033,(R (R Z5754 u36 36) u48 48),Z1033,Z1033⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),(R (R Z6957 u18 18) u82 82),(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,Z2854,Z3752⟩⟩,⟨⟨⟨Z300,(R (R Z4777 u8 8) u48 48),Z300,Z300⟩,⟨Z1237,(R Z6280 u77 77),Z1237,Z1237⟩,⟨Z2214,(R (R (R Z7309 u18 18) u77 77) u82 82),Z2214,Z2214⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z592 74),(R Z5052 u56 56),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1430 91),(R Z6619 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u121 Z2516 121),(R (R Z7513 u18 18) u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3292⟩,⟨⟨(R (R Z803 u8 8) u48 48),(R (R Z5399 u48 48) u56 56),(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u91 Z1592 91),Z6853,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2703 37),(R Z7814 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3563⟩,⟨⟨(R u85 Z1083 85),(R Z5828 u56 56),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u98 Z1847 98),Z7006,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R Z2908 u104 104),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z5849 u48 48) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1879 37),(R Z7013 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2929 57)⟩,⟨⟨Z331,(R Z4787 u8 8),Z331,Z331⟩,⟨Z1244,Z6306,Z1244,Z1244⟩,⟨(R u44 Z2226 44),(R (R (R Z7317 u18 18) u77 77) u82 82),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z605 74),Z5077,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1475 85),(R Z6628 u104 104),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2541,(R (R Z7520 u18 18) u82 82),Z2541,Z2541⟩,Z3299⟩,⟨⟨Z809,(R Z5413 u56 56),Z809,Z809⟩,⟨Z1608,(R Z6862 u104 104),Z1608,Z1608⟩,(R Z2722 u21 21),Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1137,Z5994,Z1137,Z1137⟩,⟨Z1958,(R Z7063 u77 77),Z1958,Z1958⟩,(R u57 Z2947 57)⟩,⟨⟨Z391,(R Z4838 u8 8),Z391,Z391⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6368 u18 18) u82 82),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2325 u77 77) u110 110),(R (R Z7374 u77 77) u104 104),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,Z3188⟩,⟨⟨(R u46 Z681 46),Z5136,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1512,Z6733,Z1512,Z1512⟩,⟨Z2616,(R (R Z7560 u18 18) u82 82),Z2616,Z2616⟩,Z3352⟩,⟨⟨Z830,(R (R Z5490 u48 48) u56 56),Z830,Z830⟩,⟨Z1632,(R (R (R Z6918 u18 18) u77 77) u82 82),Z1632,Z1632⟩,(R (R Z2777 u38 38) u56 56),Z3619⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4297 u56 56),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1180,(R (R Z6048 u18 18) u82 82),Z1180,Z1180⟩,⟨(R u101 Z2000 101),(R (R Z7093 u18 18) u82 82),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u74 Z501 74),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1384 91),(R (R Z6392 u18 18) u82 82),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2407 u48 48),(R Z7426 u104 104),(R Z2407 u48 48),(R Z2407 u48 48)⟩,Z3232⟩,⟨⟨Z732,(R Z5177 u48 48),Z732,Z732⟩,⟨Z1540,(R Z6776 u77 77),Z1540,Z1540⟩,⟨Z2649,(R Z7697 u104 104),Z2649,Z2649⟩,Z3432⟩,⟨⟨Z999,(R (R Z5689 u48 48) u56 56),Z999,Z999⟩,⟨Z1654,Z6942,Z1654,Z1654⟩,Z2824,Z3694⟩⟩,⟨⟨⟨Z264,(R Z4751 u8 8),Z264,Z264⟩,⟨Z1212,(R (R Z6116 u18 18) u82 82),Z1212,Z1212⟩,⟨(R u46 (R u44 Z2129 44) 46),(R Z7150 u104 104),(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,(R Z3101 u108 108)⟩,⟨⟨(R u91 Z557 91),(R Z4962 u56 56),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1403 27),Z6592,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2433,Z7483,Z2433,Z2433⟩,Z3262⟩,⟨⟨Z770,(R Z5356 u48 48),Z770,Z770⟩,⟨(R u27 Z1565 27),(R (R Z6803 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2687,Z7787,Z2687,Z2687⟩,Z3527⟩,⟨⟨(R Z1038 u82 82),(R (R Z5772 u36 36) u48 48),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R Z1786 u36 36),Z6978,(R Z1786 u36 36),(R Z1786 u36 36)⟩,Z2886,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1111,(R Z5863 u56 56),Z1111,Z1111⟩,⟨(R u37 Z1885 37),Z7028,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z347 u69 69),(R (R Z4792 u8 8) u48 48),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1248,Z6342,Z1248,Z1248⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R Z7335 u77 77) u104 104),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,Z3155⟩,⟨⟨Z621,Z5086,Z621,Z621⟩,⟨Z1500,Z6716,Z1500,Z1500⟩,⟨(R u98 Z2573 98),(R (R Z7535 u18 18) u82 82),(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3312⟩,⟨⟨Z815,Z5432,Z815,Z815⟩,⟨Z1619,Z6881,Z1619,Z1619⟩,(R u101 (R u85 Z2736 85) 101),Z3591⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3884,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1154,(R Z6000 u104 104),Z1154,Z1154⟩,⟨(R u37 Z1962 37),Z7070,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z402 u104 104),(R (R Z4852 u8 8) u48 48),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u74 Z1349 74),(R (R (R Z6372 u18 18) u82 82) u104 104),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u48 48),(R Z7392 u77 77),(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R u46 (R Z2350 u38 38) 46) u48 48)⟩,Z3199⟩,⟨⟨(R u46 Z691 46),Z5145,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1516,(R Z6740 u104 104),Z1516,Z1516⟩,⟨Z2621,(R (R Z7564 u18 18) u82 82),Z2621,Z2621⟩,Z3372⟩,⟨⟨(R u27 Z945 27),(R Z5562 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1642,(R (R Z6924 u77 77) u104 104),Z1642,Z1642⟩,Z2792,Z3645⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4527 u48 48),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u85 Z1186 85),Z6066,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z7115,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z4894 u8 8) u56 56),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1390 91),(R (R Z6396 u18 18) u82 82),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2415,Z7442,Z2415,Z2415⟩,Z3237⟩,⟨⟨Z739,(R Z5204 u56 56),Z739,Z739⟩,⟨Z1544,Z6782,Z1544,Z1544⟩,⟨(R (R Z2670 u36 36) u56 56),Z7703,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3446⟩,⟨⟨Z1009,(R (R Z5734 u48 48) u56 56),Z1009,Z1009⟩,⟨Z1658,(R (R Z6947 u18 18) u82 82),Z1658,Z1658⟩,(R Z2831 u56 56),Z3742⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4756 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R (R Z6237 u18 18) u77 77) u82 82),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u44 Z2172 44),Z7167,(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u57 Z3106 57)⟩,⟨⟨Z570,(R Z5022 u48 48),Z570,Z570⟩,⟨(R u91 Z1423 91),(R Z6610 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R Z7503 u18 18) u82 82),(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,Z3268⟩,⟨⟨(R Z774 u77 77),(R Z5369 u56 56),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u27 Z1572 27),Z6826,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2692,Z7794,Z2692,Z2692⟩,Z3539⟩,⟨⟨(R u85 Z1069 85),(R (R Z5785 u36 36) u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1799,Z6983,Z1799,Z1799⟩,Z2892,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3859,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1123 85),Z5953,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1892 101),Z7032,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2938 121)⟩,⟨⟨(R Z352 u69 69),(R Z4797 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1252,(R (R Z6354 u18 18) u82 82),Z1252,Z1252⟩,⟨Z2276,(R (R Z7345 u77 77) u104 104),Z2276,Z2276⟩,(R u46 Z3172 46)⟩,⟨⟨Z643,(R Z5092 u36 36),Z643,Z643⟩,⟨Z1504,Z6722,Z1504,Z1504⟩,⟨(R u98 Z2584 98),(R (R (R Z7541 u18 18) u82 82) u104 104),(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3316⟩,⟨⟨Z820,(R Z5457 u48 48),Z820,Z820⟩,⟨Z1623,Z6892,Z1623,Z1623⟩,(R u101 (R u85 Z2745 85) 101),Z3603⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3979 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1168,Z6022,Z1168,Z1168⟩,⟨(R u37 Z1972 37),Z7080,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2974 121)⟩,⟨⟨Z406,(R Z4858 u8 8),Z406,Z406⟩,⟨(R u27 Z1371 27),(R (R Z6384 u18 18) u82 82),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R Z7400 u18 18) u82 82),(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R u46 (R Z2355 u38 38) 46) u48 48)⟩,(R Z3208 u110 110)⟩,⟨⟨(R u74 Z714 74),(R Z5154 u36 36),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1528,Z6746,Z1528,Z1528⟩,⟨Z2630,Z7658,Z2630,Z2630⟩,Z3378⟩,⟨⟨(R u91 Z971 91),Z5596,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1646,(R Z6930 u77 77),Z1646,Z1646⟩,Z2802,Z3661⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R Z4563 u36 36) u48 48),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u85 Z1190 85),Z6086,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2093 121),Z7124,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u27 Z522 27),Z4904,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1394,(R Z6463 u104 104),Z1394,Z1394⟩,⟨Z2421,(R Z7463 u104 104),Z2421,Z2421⟩,Z3246⟩,⟨⟨Z747,(R (R Z5294 u48 48) u56 56),Z747,Z747⟩,⟨Z1550,Z6791,Z1550,Z1550⟩,⟨Z2675,(R Z7709 u104 104),Z2675,Z2675⟩,Z3465⟩,⟨⟨Z1022,(R Z5747 u56 56),Z1022,Z1022⟩,⟨(R u98 Z1749 98),(R (R Z6954 u18 18) u82 82),(R u98 Z1749 98),(R u98 Z1749 98)⟩,Z2845,Z3747⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4765 u8 8),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨Z1232,(R Z6260 u77 77),Z1232,Z1232⟩,⟨Z2196,(R Z7296 u77 77),Z2196,Z2196⟩,(R u57 Z3117 57)⟩,⟨⟨(R u44 Z583 44),(R (R Z5038 u48 48) u56 56),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1427 91),(R Z6616 u104 104),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2490 57),(R (R Z7509 u18 18) u82 82),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R (R Z3288 u48 48) u56 56)⟩,⟨⟨Z789,(R Z5386 u56 56),Z789,Z789⟩,⟨(R u91 Z1586 91),Z6837,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2698,(R Z7810 u104 104),Z2698,Z2698⟩,Z3548⟩,⟨⟨(R u85 Z1077 85),(R Z5807 u56 56),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1814 u97 97),(R Z7001 u104 104),(R Z1814 u97 97),(R Z1814 u97 97)⟩,Z2900,Z3803⟩⟩⟩,⟨⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨(R u85 Z1130 85),(R Z5968 u77 77),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z7056 u77 77),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z384,(R Z4815 u8 8),Z384,Z384⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6358 u18 18) u82 82),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z7367 u77 77),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,(R u46 Z3177 46)⟩,⟨⟨Z674,Z5116,Z674,Z674⟩,⟨Z1508,Z6728,Z1508,Z1508⟩,⟨Z2600,(R (R (R Z7545 u18 18) u82 82) u104 104),Z2600,Z2600⟩,Z3333⟩,⟨⟨Z826,(R (R Z5469 u36 36) u56 56),Z826,Z826⟩,⟨Z1628,Z6898,Z1628,Z1628⟩,Z2762,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4163 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1175 85),Z6042,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z1996 101),(R (R (R Z7087 u18 18) u82 82) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u74 Z489 74),(R (R Z4876 u8 8) u48 48),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1380 91),(R (R Z6388 u18 18) u82 82),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,(R (R Z7407 u18 18) u82 82),Z2401,Z2401⟩,Z3214⟩,⟨⟨Z726,Z5169,Z726,Z726⟩,⟨Z1533,(R Z6768 u77 77),Z1533,Z1533⟩,⟨Z2644,(R Z7665 u104 104),Z2644,Z2644⟩,Z3385⟩,⟨⟨Z985,(R (R Z5634 u48 48) u56 56),Z985,Z985⟩,⟨Z1650,Z6935,Z1650,Z1650⟩,Z2806,Z3689⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4635 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1201,Z6095,Z1201,Z1201⟩,⟨(R u121 Z2106 121),Z7143,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3074⟩,⟨⟨(R u91 Z548 91),(R Z4945 u48 48),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1399 27),Z6500,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2429,(R Z7467 u104 104),Z2429,Z2429⟩,Z3257⟩,⟨⟨Z758,Z5325,Z758,Z758⟩,⟨(R u27 Z1558 27),(R (R Z6797 u18 18) u82 82),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2679,(R Z7772 u104 104),Z2679,Z2679⟩,Z3472⟩,⟨⟨Z1034,(R (R Z5761 u36 36) u48 48),Z1034,Z1034⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),(R (R Z6958 u18 18) u82 82),(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,Z2855,Z3753⟩⟩,⟨⟨⟨(R Z321 u8 8),(R Z4781 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1238,(R (R Z6293 u18 18) u82 82),Z1238,Z1238⟩,⟨(R Z2217 u108 108),(R (R (R Z7311 u18 18) u77 77) u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u74 Z593 74),Z5062,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1447,(R Z6620 u104 104),Z1447,Z1447⟩,⟨(R u121 Z2523 121),(R (R (R Z7514 u18 18) u82 82) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3294⟩,⟨⟨Z804,(R Z5400 u48 48),Z804,Z804⟩,⟨(R u91 Z1596 91),(R Z6858 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2706 37),(R Z7815 u104 104),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3564⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),(R (R Z5839 u48 48) u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u98 Z1848 98),Z7007,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R Z2909 u104 104),Z3811⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31810 ok31810)
